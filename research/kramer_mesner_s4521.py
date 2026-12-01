#!/usr/bin/env python3
"""
Exact Kramer-Mesner Orbit-Matrix Search for S(4, 5, 21) (Erdos Problem #835, k=16 / p=17)
and Positive-Control / Disjointness Verification on the Witt System W_12 = S(5, 6, 12).

All group orders are verified via deterministic Schreier-Sims (and cross-checked by
direct BFS closure for groups of order <= 25,000). Every orbit decomposition and
Kramer-Mesner matrix A_{t,k}(G) is verified by independent double-counting identities,
and exact feasibility/infeasibility is decided via HiGHS LP + exact 0-1 MILP.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import sys
import time
import warnings
from collections import deque
from dataclasses import dataclass, asdict
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, csr_matrix
from scipy.sparse.csgraph import connected_components


# =============================================================================
# 1. Permutation Group Utilities & Exact Deterministic Schreier-Sims
# =============================================================================

Perm = Tuple[int, ...]


def perm_id(n: int) -> Perm:
    return tuple(range(n))


def perm_comp(p: Perm, q: Perm) -> Perm:
    """Composition (p o q)(i) = p[q[i]]."""
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inv(p: Perm) -> Perm:
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def validate_perm(p: Perm, n: int) -> None:
    if len(p) != n or len(set(p)) != n or min(p) != 0 or max(p) != n - 1:
        raise ValueError(f"Invalid permutation on {n} points: {p}")


def bfs_group_closure(gens: Sequence[Perm], n: int, limit: int = 25000) -> Optional[List[Perm]]:
    """Direct BFS closure of <gens> up to `limit` elements. Returns None if > limit."""
    ident = perm_id(n)
    all_gens = list(dict.fromkeys(list(gens) + [perm_inv(g) for g in gens]))
    seen = {ident}
    order_list = [ident]
    idx = 0
    while idx < len(order_list):
        cur = order_list[idx]
        idx += 1
        for g in all_gens:
            nxt = perm_comp(g, cur)
            if nxt not in seen:
                seen.add(nxt)
                order_list.append(nxt)
                if len(order_list) > limit:
                    return None
    return order_list


def schreier_sims_order(gens: Sequence[Perm], n: int) -> int:
    """
    Deterministic Schreier-Sims algorithm computing the exact order |<gens>|
    for any permutation group G <= S_n.
    """
    ident = perm_id(n)
    base: List[int] = []
    strong_gens: List[List[Perm]] = []
    transversals: List[Dict[int, Perm]] = []  # transversals[i][x] maps base[i] -> x

    def sift(g: Perm) -> Tuple[Optional[Perm], int]:
        cur = g
        for i, b in enumerate(base):
            img = cur[b]
            u = transversals[i].get(img)
            if u is None:
                return cur, i
            cur = perm_comp(perm_inv(u), cur)
        if cur == ident:
            return None, -1
        return cur, len(base)

    def add_gen_at_level(level: int, g: Perm) -> None:
        if level == len(base):
            moved = next(pt for pt in range(n) if g[pt] != pt)
            base.append(moved)
            strong_gens.append([])
            transversals.append({moved: ident})
        # Maintain invariant S_0 >= S_1 >= ... >= S_level and expand orbits for all j <= level
        for j in range(level + 1):
            if g not in strong_gens[j]:
                strong_gens[j].append(g)
                b = base[j]
                trans = transversals[j]
                gens_lvl = strong_gens[j]
                queue = deque(trans.items())
                visited_pts = set(trans.keys())
                while queue:
                    pt, u = queue.popleft()
                    for s in gens_lvl:
                        nxt = s[pt]
                        if nxt not in visited_pts:
                            visited_pts.add(nxt)
                            u_nxt = perm_comp(s, u)
                            assert u_nxt[b] == nxt
                            trans[nxt] = u_nxt
                            queue.append((nxt, u_nxt))

    for g in gens:
        validate_perm(g, n)
        if g == ident:
            continue
        res, lvl = sift(g)
        if res is not None:
            add_gen_at_level(lvl, res)

    # Saturate with Schreier generators until closure
    changed = True
    while changed:
        changed = False
        i = len(base) - 1
        while i >= 0:
            b = base[i]
            # Snapshot current transversal items and generators
            t_items = list(transversals[i].items())
            s_list = list(strong_gens[i])
            restart = False
            for x, u_x in t_items:
                for s in s_list:
                    y = s[x]
                    u_y = transversals[i][y]
                    sch = perm_comp(perm_inv(u_y), perm_comp(s, u_x))
                    if sch != ident:
                        res, lvl = sift(sch)
                        if res is not None:
                            add_gen_at_level(lvl, res)
                            changed = True
                            restart = True
                            break
                if restart:
                    break
            if restart:
                break
            i -= 1

    order = 1
    for trans in transversals:
        order *= len(trans)
    return order


def point_orbits(gens: Sequence[Perm], n: int) -> List[List[int]]:
    """Compute point orbits of <gens> on {0..n-1}."""
    parent = list(range(n))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    for g in gens:
        for i in range(n):
            union(i, g[i])

    buckets: Dict[int, List[int]] = {}
    for i in range(n):
        buckets.setdefault(find(i), []).append(i)
    return sorted(buckets.values(), key=lambda o: (len(o), o[0]))


# =============================================================================
# 2. Fast Exact Bitmask Subset & Kramer-Mesner Engine
# =============================================================================

class SubsetSpace:
    """
    Precomputed exact representation of C(n, t) t-subsets, C(n, k) k-subsets,
    2^n bitmask-to-index lookup tables, and the full incidence table between
    k-subsets and their C(k, t) t-subsets.
    """

    def __init__(self, n: int, t: int, k: int) -> None:
        self.n = n
        self.t = t
        self.k = k
        self.n_t = math.comb(n, t)
        self.n_k = math.comb(n, k)
        self.blocks_needed = self.n_t // math.comb(k, t)
        assert self.n_t % math.comb(k, t) == 0, "Divisibility condition fails!"

        # Enumerate t-subsets
        t_subs = np.array(list(itertools.combinations(range(n), t)), dtype=np.int32)
        assert t_subs.shape == (self.n_t, t)
        self.t_subs = t_subs

        # Enumerate k-subsets
        k_subs = np.array(list(itertools.combinations(range(n), k)), dtype=np.int32)
        assert k_subs.shape == (self.n_k, k)
        self.k_subs = k_subs

        # Bitmask lookup tables (size 2^n; for n=21 -> 2,097,152 ints = 8MB)
        bits = (1 << np.arange(n, dtype=np.int32))
        t_masks = np.bitwise_or.reduce(bits[t_subs], axis=1)
        k_masks = np.bitwise_or.reduce(bits[k_subs], axis=1)

        self.t_mask_to_id = np.full(1 << n, -1, dtype=np.int32)
        self.t_mask_to_id[t_masks] = np.arange(self.n_t, dtype=np.int32)

        self.k_mask_to_id = np.full(1 << n, -1, dtype=np.int32)
        self.k_mask_to_id[k_masks] = np.arange(self.n_k, dtype=np.int32)

        # Precompute incidence table: for every k-subset, IDs of all C(k, t) t-subsets
        comb_indices = list(itertools.combinations(range(k), t))
        c_kt = len(comb_indices)
        inc = np.empty((self.n_k, c_kt), dtype=np.int32)
        for idx_c, cols in enumerate(comb_indices):
            sub_masks = np.bitwise_or.reduce(bits[k_subs[:, list(cols)]], axis=1)
            inc[:, idx_c] = self.t_mask_to_id[sub_masks]
        assert np.all(inc >= 0)
        self.k_to_t = inc  # shape (n_k, C(k, t))

    def compute_orbits(self, gens: Sequence[Perm], level: str) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """
        Compute exact G-orbits on t-subsets or k-subsets using vectorized bitmask
        application + scipy connected_components.

        Returns:
            orb_id: shape (N,), orbit index for each subset
            orb_sizes: shape (n_orbits,), size of each orbit
            orb_reps: shape (n_orbits,), smallest subset index in each orbit
        """
        if level == "t":
            subs = self.t_subs
            mask_to_id = self.t_mask_to_id
            N = self.n_t
        elif level == "k":
            subs = self.k_subs
            mask_to_id = self.k_mask_to_id
            N = self.n_k
        else:
            raise ValueError(level)

        if not gens:
            orb_id = np.arange(N, dtype=np.int32)
            orb_sizes = np.ones(N, dtype=np.int64)
            orb_reps = np.arange(N, dtype=np.int32)
            return orb_id, orb_sizes, orb_reps

        src_list = []
        dst_list = []
        all_ids = np.arange(N, dtype=np.int32)

        for g in gens:
            bit_g = (1 << np.array(g, dtype=np.int32))
            mapped_masks = np.bitwise_or.reduce(bit_g[subs], axis=1)
            mapped_ids = mask_to_id[mapped_masks]
            assert np.all(mapped_ids >= 0)
            src_list.append(all_ids)
            dst_list.append(mapped_ids)

        rows = np.concatenate(src_list)
        cols = np.concatenate(dst_list)
        data = np.ones(len(rows), dtype=np.int8)
        adj = csr_matrix((data, (rows, cols)), shape=(N, N))
        n_orbs, orb_id = connected_components(adj, directed=False, return_labels=True)
        orb_id = orb_id.astype(np.int32)

        # Verify generator invariance on every single subset!
        for g in gens:
            bit_g = (1 << np.array(g, dtype=np.int32))
            mapped_ids = mask_to_id[np.bitwise_or.reduce(bit_g[subs], axis=1)]
            if not np.array_equal(orb_id, orb_id[mapped_ids]):
                raise AssertionError("Orbit invariance verification FAILED!")

        orb_sizes = np.bincount(orb_id, minlength=n_orbs).astype(np.int64)
        assert int(orb_sizes.sum()) == N, "Orbit partition sum mismatch!"

        # Canonical representative: smallest subset index in each orbit
        orb_reps = np.full(n_orbs, -1, dtype=np.int32)
        # Iterate backwards so smallest index wins, or use np.minimum.at
        orb_reps[:] = N
        np.minimum.at(orb_reps, orb_id, all_ids)
        assert np.all(orb_reps < N)

        return orb_id, orb_sizes, orb_reps

    def build_km_matrix(
        self, gens: Sequence[Perm]
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """
        Build the exact Kramer-Mesner matrix A_{t,k}(G) where
        A[i, j] = |{ K in O_j^(k) : T_i subseteq K }| for fixed T_i in O_i^(t).

        Cross-checks:
        1. Full-table double counting: sum_{K in O_j} |{T in O_i : T subset K}| == |O_i| * A[i,j]
        2. Single-representative formula: |O_j| * |{T in O_i : T subset K_j}| == |O_i| * A[i,j]
        3. Exact row sums == C(n-t, k-t) for every row i
        4. Exact weighted column sums: sum_i |O_i| * A[i,j] == C(k, t) * |O_j|
        """
        t_orb_id, t_orb_sizes, _ = self.compute_orbits(gens, "t")
        k_orb_id, k_orb_sizes, k_orb_reps = self.compute_orbits(gens, "k")

        n_rows = len(t_orb_sizes)
        n_cols = len(k_orb_sizes)
        c_kt = math.comb(self.k, self.t)

        # Method 1: Full incidence table across ALL N_k k-subsets
        # Map every incidence (K, T) to (t_orb_id[T], k_orb_id[K])
        t_orbs_of_inc = t_orb_id[self.k_to_t]  # shape (n_k, c_kt)
        k_orbs_rep = np.repeat(k_orb_id, c_kt)
        t_orbs_flat = t_orbs_of_inc.ravel()

        # Sparse accumulation into exact integer counts
        inc_mat = csr_matrix(
            (np.ones(len(t_orbs_flat), dtype=np.int64), (t_orbs_flat, k_orbs_rep)),
            shape=(n_rows, n_cols),
        )
        inc_mat.sum_duplicates()

        # Verify exact divisibility by t_orb_sizes[i] for every nonzero entry
        rows_nz, cols_nz = inc_mat.nonzero()
        vals_nz = np.asarray(inc_mat[rows_nz, cols_nz]).ravel()
        rem = vals_nz % t_orb_sizes[rows_nz]
        if np.any(rem != 0):
            raise AssertionError("KM matrix divisibility check FAILED!")
        km_vals = vals_nz // t_orb_sizes[rows_nz]

        # Method 2: Single-representative formula cross-check!
        # For each k-orbit j, count t-orbits inside k_orb_reps[j], multiply by k_orb_sizes[j]
        rep_t_orbs = t_orb_id[self.k_to_t[k_orb_reps]]  # shape (n_cols, c_kt)
        rep_rows = rep_t_orbs.ravel()
        rep_cols = np.repeat(np.arange(n_cols, dtype=np.int32), c_kt)
        rep_weights = np.repeat(k_orb_sizes, c_kt)
        inc_mat_rep = csr_matrix(
            (rep_weights, (rep_rows, rep_cols)),
            shape=(n_rows, n_cols),
        )
        inc_mat_rep.sum_duplicates()

        diff = (inc_mat - inc_mat_rep)
        if diff.nnz != 0:
            raise AssertionError("KM single-rep vs full-table cross-check FAILED!")

        # Build sparse integer KM matrix
        km_csr = csr_matrix((km_vals, (rows_nz, cols_nz)), shape=(n_rows, n_cols))

        # Cross-check 3: Row sums == C(n-t, k-t)
        expected_row_sum = math.comb(self.n - self.t, self.k - self.t)
        row_sums = np.asarray(km_csr.sum(axis=1)).ravel()
        if not np.all(row_sums == expected_row_sum):
            raise AssertionError(f"KM row sum mismatch! Expected {expected_row_sum}.")

        # Cross-check 4: Weighted column sums == C(k, t) * |O_j|
        weighted_col_sums = np.asarray(t_orb_sizes @ km_csr).ravel()
        if not np.all(weighted_col_sums == c_kt * k_orb_sizes):
            raise AssertionError("KM weighted column sum mismatch!")

        return km_csr, t_orb_id, t_orb_sizes, k_orb_id, k_orb_sizes

    def verify_steiner_solution(self, chosen_k_orbits: Sequence[int], k_orb_id: np.ndarray) -> Dict[str, object]:
        """
        Independently expand chosen k-orbits into full k-blocks and verify from
        scratch that EVERY t-subset of {0..n-1} is covered EXACTLY ONCE.
        """
        chosen_set = set(int(j) for j in chosen_k_orbits)
        mask = np.isin(k_orb_id, list(chosen_set))
        block_ids = np.nonzero(mask)[0]
        n_blocks = int(len(block_ids))
        if n_blocks != self.blocks_needed:
            raise AssertionError(f"Block count mismatch: got {n_blocks}, expected {self.blocks_needed}")

        # Count coverage of every t-subset
        covered_t = self.k_to_t[block_ids].ravel()
        counts = np.bincount(covered_t, minlength=self.n_t)
        if not np.all(counts == 1):
            min_c, max_c = int(counts.min()), int(counts.max())
            raise AssertionError(f"Steiner verification FAILED: coverage range [{min_c}, {max_c}]")

        blocks = [self.k_subs[bid].tolist() for bid in block_ids]
        return {
            "verified_exact_steiner_system": True,
            "n_blocks": n_blocks,
            "n_t_subsets_covered_once": int(self.n_t),
            "sample_blocks": blocks[:10],
            "all_blocks": blocks,
        }


# =============================================================================
# 3. Exact LP + MILP Solver for A_valid x = 1, x in {0, 1}
# =============================================================================

@dataclass
class KMSearchResult:
    group_name: str
    family: str
    description: str
    group_order: int
    order_verified_bfs: bool
    point_orbit_sizes: List[int]
    n_t_orbits: int
    n_k_orbits: int
    n_valid_columns: int
    n_uncovered_t_orbits: int
    gcd_valid_k_orbit_sizes: int
    gcd_obstruction: bool
    unit_prop_forced_cols: int
    modular_obstruction_detail: Optional[str]
    lp_status: str
    lp_chebyshev_margin: Optional[float]
    milp_status: str
    proof_type: str
    solution_found: bool
    verified_blocks_count: Optional[int]
    runtime_matrix_sec: float
    runtime_solver_sec: float
    runtime_total_sec: float


def _unit_propagate_and_modular_check(
    A_valid_csc: csc_matrix, valid_k_sizes: np.ndarray, blocks_needed: int
) -> Tuple[str, int, Optional[str]]:
    """
    Exact iterative unit propagation on the 0-1 system A_valid x = 1, followed by
    an exact modular orbit-size feasibility check on remaining columns.
    Returns (status, n_forced, detail):
      - status == "unit_prop_unsat": contradiction during exact unit propagation
      - status == "modular_orbit_size_unsat": impossible block sum mod max_orbit_size
      - status == "ok": survives unit propagation & modular check
    """
    m, n = A_valid_csc.shape
    A_csr = A_valid_csc.tocsr()
    row_cols = [A_csr.indices[A_csr.indptr[i]:A_csr.indptr[i + 1]].tolist() for i in range(m)]
    col_rows = [A_valid_csc.indices[A_valid_csc.indptr[j]:A_valid_csc.indptr[j + 1]].tolist() for j in range(n)]

    row_active = [True] * m
    col_active = [True] * n
    forced_cols: List[int] = []

    while True:
        unit_col = -1
        for i in range(m):
            if not row_active[i]:
                continue
            deg = 0
            last_c = -1
            for c in row_cols[i]:
                if col_active[c]:
                    deg += 1
                    last_c = c
                    if deg >= 2:
                        break
            if deg == 0:
                return "unit_prop_unsat", len(forced_cols), f"Row {i} reached degree 0 after forcing {len(forced_cols)} columns"
            if deg == 1:
                unit_col = last_c
                break
        if unit_col == -1:
            break
        forced_cols.append(unit_col)
        for r in col_rows[unit_col]:
            if not row_active[r]:
                return "unit_prop_unsat", len(forced_cols), f"Row {r} double-covered while forcing col {unit_col}"
            row_active[r] = False
            for c2 in row_cols[r]:
                col_active[c2] = False

    forced_blocks = int(sum(int(valid_k_sizes[c]) for c in forced_cols))
    rem_blocks = blocks_needed - forced_blocks
    if rem_blocks < 0:
        return "modular_orbit_size_unsat", len(forced_cols), f"Forced blocks ({forced_blocks}) exceed target ({blocks_needed})"

    rem_cols = [c for c in range(n) if col_active[c]]
    if rem_blocks == 0:
        if any(row_active):
            return "modular_orbit_size_unsat", len(forced_cols), "0 blocks remain but uncovered rows persist"
        return "ok", len(forced_cols), None

    if not rem_cols:
        return "modular_orbit_size_unsat", len(forced_cols), f"No active columns left but {rem_blocks} blocks needed"

    rem_sizes = [int(valid_k_sizes[c]) for c in rem_cols]
    g_rem = math.gcd(*rem_sizes)
    if rem_blocks % g_rem != 0:
        return (
            "modular_orbit_size_unsat",
            len(forced_cols),
            f"rem_blocks={rem_blocks} not divisible by gcd(remaining orbit sizes)={g_rem}",
        )

    # Strong modular check: take M = max remaining orbit size (typically |G|);
    # if there are <= 16 remaining columns with size < M, test ALL achievable sums mod M!
    max_sz = max(rem_sizes)
    short_sizes = [s for s in rem_sizes if s % max_sz != 0]
    if 0 < len(short_sizes) <= 16:
        achievable = {0}
        for s in short_sizes:
            achievable = achievable | {(a + s) % max_sz for a in achievable}
        target_mod = rem_blocks % max_sz
        if target_mod not in achievable:
            return (
                "modular_orbit_size_unsat",
                len(forced_cols),
                f"After forcing {len(forced_cols)} cols ({forced_blocks} blocks), rem_blocks={rem_blocks} "
                f"== {target_mod} (mod {max_sz}), but remaining short orbits {short_sizes} can only produce "
                f"{sorted(achievable)} (mod {max_sz})",
            )

    return "ok", len(forced_cols), None


def solve_km_system(
    space: SubsetSpace,
    group_name: str,
    family: str,
    description: str,
    gens: Sequence[Perm],
    expected_order: Optional[int] = None,
    milp_time_limit: float = 120.0,
    bfs_verify_limit: int = 25000,
    return_blocks: bool = False,
) -> Tuple[KMSearchResult, Optional[List[List[int]]]]:
    t0 = time.perf_counter()

    # 1. Exact group order via Schreier-Sims (+ BFS cross-check when <= bfs_verify_limit)
    g_order = schreier_sims_order(gens, space.n)
    if expected_order is not None and g_order != expected_order:
        raise AssertionError(
            f"Group {group_name} order mismatch: Schreier-Sims={g_order}, expected={expected_order}"
        )
    order_verified_bfs = False
    if g_order <= bfs_verify_limit:
        bfs_elems = bfs_group_closure(gens, space.n, limit=bfs_verify_limit)
        if bfs_elems is None or len(bfs_elems) != g_order:
            raise AssertionError(
                f"BFS verification failed for {group_name}: SS={g_order}, BFS={None if bfs_elems is None else len(bfs_elems)}"
            )
        order_verified_bfs = True

    pt_orbs = [len(o) for o in point_orbits(gens, space.n)]

    # 2. Build & cross-check exact KM matrix
    km_csr, t_orb_id, t_orb_sizes, k_orb_id, k_orb_sizes = space.build_km_matrix(gens)
    n_rows, n_cols = km_csr.shape
    t_mat = time.perf_counter() - t0

    # 3. Filter valid columns (max entry <= 1)
    km_csc = km_csr.tocsc()
    col_max = np.zeros(n_cols, dtype=np.int64)
    for j in range(n_cols):
        start, end = km_csc.indptr[j], km_csc.indptr[j + 1]
        if end > start:
            col_max[j] = km_csc.data[start:end].max()
    valid_col_idx = np.nonzero(col_max <= 1)[0]
    n_valid = int(len(valid_col_idx))

    if n_valid > 0:
        valid_sizes = [int(k_orb_sizes[j]) for j in valid_col_idx]
        g_valid = math.gcd(*valid_sizes)
        gcd_obstruction = (space.blocks_needed % g_valid) != 0
    else:
        g_valid = 0
        gcd_obstruction = True

    t_s0 = time.perf_counter()
    found_blocks = None

    # Immediate combinatorial obstructions
    if n_valid == 0:
        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=0,
            n_uncovered_t_orbits=n_rows,
            gcd_valid_k_orbit_sizes=0,
            gcd_obstruction=True,
            unit_prop_forced_cols=0,
            modular_obstruction_detail=None,
            lp_status="not_run",
            lp_chebyshev_margin=None,
            milp_status="not_run",
            proof_type="zero_valid_columns",
            solution_found=False,
            verified_blocks_count=None,
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(time.perf_counter() - t_s0, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, None

    A_valid = km_csc[:, valid_col_idx].tocsc()
    # Verify A_valid is strictly 0-1
    assert A_valid.nnz == 0 or (A_valid.data.min() == 1 and A_valid.data.max() == 1)

    row_cov = np.asarray(A_valid.sum(axis=1)).ravel()
    n_uncovered = int(np.sum(row_cov == 0))
    if n_uncovered > 0:
        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=n_valid,
            n_uncovered_t_orbits=n_uncovered,
            gcd_valid_k_orbit_sizes=g_valid,
            gcd_obstruction=gcd_obstruction,
            unit_prop_forced_cols=0,
            modular_obstruction_detail=None,
            lp_status="not_run",
            lp_chebyshev_margin=None,
            milp_status="not_run",
            proof_type="uncovered_4_orbit" if space.t == 4 else f"uncovered_{space.t}_orbit",
            solution_found=False,
            verified_blocks_count=None,
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(time.perf_counter() - t_s0, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, None

    # 3b. Exact unit propagation + modular orbit-size obstruction check
    up_status, n_forced, mod_detail = _unit_propagate_and_modular_check(
        A_valid, k_orb_sizes[valid_col_idx], space.blocks_needed
    )
    if up_status != "ok":
        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=n_valid,
            n_uncovered_t_orbits=0,
            gcd_valid_k_orbit_sizes=g_valid,
            gcd_obstruction=gcd_obstruction,
            unit_prop_forced_cols=n_forced,
            modular_obstruction_detail=mod_detail,
            lp_status="not_run",
            lp_chebyshev_margin=None,
            milp_status="not_run",
            proof_type=up_status,
            solution_found=False,
            verified_blocks_count=None,
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(time.perf_counter() - t_s0, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, None

    # 4. Exact LP Relaxation via HiGHS
    c_zero = np.zeros(n_valid, dtype=np.float64)
    b_ones = np.ones(n_rows, dtype=np.float64)
    lp_res = linprog(
        c=c_zero,
        A_eq=A_valid.astype(np.float64),
        b_eq=b_ones,
        bounds=(0.0, 1.0),
        method="highs",
    )

    lp_margin: Optional[float] = None
    if lp_res.status == 2:
        # Independently quantify LP infeasibility margin via Chebyshev slack LP:
        # min s  s.t.  A x - s <= 1,  -A x - s <= -1,  0 <= x <= 1, s >= 0
        from scipy.sparse import hstack, vstack

        A_f = A_valid.astype(np.float64)
        ones_col = csc_matrix(np.ones((n_rows, 1), dtype=np.float64))
        A_ub = vstack([hstack([A_f, -ones_col]), hstack([-A_f, -ones_col])], format="csc")
        b_ub = np.concatenate([b_ones, -b_ones])
        c_slack = np.zeros(n_valid + 1, dtype=np.float64)
        c_slack[-1] = 1.0
        bnds = [(0.0, 1.0)] * n_valid + [(0.0, None)]
        slack_res = linprog(c=c_slack, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
        if slack_res.status == 0:
            lp_margin = float(slack_res.fun)
            assert lp_margin > 1e-7, f"LP claimed infeasible but Chebyshev margin is {lp_margin}!"

        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=n_valid,
            n_uncovered_t_orbits=0,
            gcd_valid_k_orbit_sizes=g_valid,
            gcd_obstruction=gcd_obstruction,
            unit_prop_forced_cols=n_forced,
            modular_obstruction_detail=None,
            lp_status="infeasible",
            lp_chebyshev_margin=round(lp_margin, 8) if lp_margin is not None else None,
            milp_status="not_run",
            proof_type="lp_infeasible",
            solution_found=False,
            verified_blocks_count=None,
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(time.perf_counter() - t_s0, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, None

    elif lp_res.status != 0:
        raise RuntimeError(f"Unexpected LP status {lp_res.status} for {group_name}: {lp_res.message}")

    # 5. Exact 0-1 MILP via HiGHS branch-and-cut
    # Use a strictly positive unit objective c = 1 (identical feasible set to c = 0,
    # while avoiding HiGHS zero-objective presolve edge cases across SciPy versions).
    c_ones = np.ones(n_valid, dtype=np.float64)
    A_float = A_valid.astype(np.float64)
    integrality = np.ones(n_valid, dtype=np.int8)
    bounds_01 = Bounds(np.zeros(n_valid), np.ones(n_valid))
    constraints_eq = LinearConstraint(A_float, b_ones, b_ones)
    milp_res = milp(
        c=c_ones,
        integrality=integrality,
        bounds=bounds_01,
        constraints=constraints_eq,
        options={
            "time_limit": milp_time_limit,
            "mip_rel_gap": 0.0,
            "presolve": True,
        },
    )
    if milp_res.status == 4:
        # Fallback without presolve if HiGHS returns status 4 on a tiny/degenerate system
        milp_res = milp(
            c=c_ones,
            integrality=integrality,
            bounds=bounds_01,
            constraints=constraints_eq,
            options={
                "time_limit": milp_time_limit,
                "mip_rel_gap": 0.0,
                "presolve": False,
            },
        )

    t_solve = time.perf_counter() - t_s0
    if milp_res.status == 0:
        x_int = np.rint(milp_res.x).astype(np.int64)
        if not np.all((x_int == 0) | (x_int == 1)):
            raise AssertionError("MILP solution not binary!")
        # Exact integer matrix-vector product verification
        lhs = A_valid @ x_int
        if not np.all(lhs == 1):
            raise AssertionError("MILP solution fails exact integer A_valid @ x == 1!")

        chosen_orig_cols = valid_col_idx[np.nonzero(x_int == 1)[0]]
        verif = space.verify_steiner_solution(chosen_orig_cols, k_orb_id)
        if return_blocks:
            found_blocks = verif["all_blocks"]

        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=n_valid,
            n_uncovered_t_orbits=0,
            gcd_valid_k_orbit_sizes=g_valid,
            gcd_obstruction=gcd_obstruction,
            unit_prop_forced_cols=n_forced,
            modular_obstruction_detail=None,
            lp_status="feasible",
            lp_chebyshev_margin=0.0,
            milp_status="feasible",
            proof_type="solution_verified",
            solution_found=True,
            verified_blocks_count=int(verif["n_blocks"]),
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(t_solve, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, found_blocks

    elif milp_res.status == 2:
        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=n_valid,
            n_uncovered_t_orbits=0,
            gcd_valid_k_orbit_sizes=g_valid,
            gcd_obstruction=gcd_obstruction,
            unit_prop_forced_cols=n_forced,
            modular_obstruction_detail=None,
            lp_status="feasible",
            lp_chebyshev_margin=0.0,
            milp_status="infeasible",
            proof_type="milp_unsat",
            solution_found=False,
            verified_blocks_count=None,
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(t_solve, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, None

    else:
        # Time limit or other non-conclusive status — never claim unsat!
        res = KMSearchResult(
            group_name=group_name,
            family=family,
            description=description,
            group_order=g_order,
            order_verified_bfs=order_verified_bfs,
            point_orbit_sizes=pt_orbs,
            n_t_orbits=n_rows,
            n_k_orbits=n_cols,
            n_valid_columns=n_valid,
            n_uncovered_t_orbits=0,
            gcd_valid_k_orbit_sizes=g_valid,
            gcd_obstruction=gcd_obstruction,
            unit_prop_forced_cols=n_forced,
            modular_obstruction_detail=None,
            lp_status="feasible",
            lp_chebyshev_margin=0.0,
            milp_status=f"unresolved_status_{milp_res.status}",
            proof_type="timeout_unresolved",
            solution_found=False,
            verified_blocks_count=None,
            runtime_matrix_sec=round(t_mat, 6),
            runtime_solver_sec=round(t_solve, 6),
            runtime_total_sec=round(time.perf_counter() - t0, 6),
        )
        return res, None


# =============================================================================
# 4. Positive Control: W_12 = S(5, 6, 12) & Exact Disjointness Analysis
# =============================================================================

def run_w12_positive_control() -> Dict[str, object]:
    """
    1. Run our exact Kramer-Mesner solver on S(5, 6, 12) under PSL(2, 11) (order 660)
       and M_12 (order 95,040), verifying it finds and independently validates W_12
       (132 blocks of size 6 covering all 792 5-subsets exactly once).
    2. Exhaustively generate ALL 5,040 = 12! / 95,040 isomorphic copies of W_12
       under S_12, find every copy disjoint from the base copy W_0, and compute
       the exact maximum number of pairwise disjoint copies of W_12 (independently
       confirming Kramer-Mesner 1974's theorem: max = 2!).
    """
    t0 = time.perf_counter()
    space12 = SubsetSpace(n=12, t=5, k=6)

    # PSL(2, 11) on PG(1, 11) = {0..10, 11=inf}
    t_gen = tuple((x + 1) % 11 if x < 11 else 11 for x in range(12))
    s_gen = tuple(11 if x == 0 else (0 if x == 11 else (-pow(x, 9, 11)) % 11) for x in range(12))
    # M_12 extra generator: x -> 4x^2 - 3x^7 mod 11
    m_gen = tuple(11 if x == 11 else (4 * pow(x, 2, 11) - 3 * pow(x, 7, 11)) % 11 for x in range(12))

    res_psl, blocks_psl = solve_km_system(
        space12,
        group_name="PSL2_11",
        family="W12_control",
        description="PSL(2,11) on PG(1,11) (12 points)",
        gens=[t_gen, s_gen],
        expected_order=660,
        return_blocks=True,
    )
    assert res_psl.solution_found and blocks_psl is not None

    res_m12, blocks_m12 = solve_km_system(
        space12,
        group_name="M12",
        family="W12_control",
        description="Mathieu group M_12 on 12 points",
        gens=[t_gen, s_gen, m_gen],
        expected_order=95040,
        bfs_verify_limit=0,  # SS verified exact; skip 95k BFS here for speed
        return_blocks=True,
    )
    assert res_m12.solution_found and blocks_m12 is not None

    # Exhaustive S_12 orbit of W_12 (all 5,040 isomorphic copies!)
    # Represent a copy of W_12 as a 924-bit Python integer (bit i = 1 iff 6-subset i is in W)!
    t_disj0 = time.perf_counter()
    bits12 = (1 << np.arange(12, dtype=np.int32))
    base_mask_int = 0
    for blk in blocks_m12:
        m = sum(1 << v for v in blk)
        bid = int(space12.k_mask_to_id[m])
        base_mask_int |= (1 << bid)
    assert bin(base_mask_int).count("1") == 132

    # Generators of S_12: (0, 1) and (0, 1, ..., 11)
    s12_swap = (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    s12_cyc = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0)

    # Precompute permutation of the 924 6-subset IDs under s12_swap and s12_cyc
    def induced_k_perm(g: Perm) -> List[int]:
        bg = (1 << np.array(g, dtype=np.int32))
        mapped = space12.k_mask_to_id[np.bitwise_or.reduce(bg[space12.k_subs], axis=1)]
        return mapped.tolist()

    p_swap = induced_k_perm(s12_swap)
    p_cyc = induced_k_perm(s12_cyc)

    # Use bit-mapping helper: represent each W as frozenset of 132 ints? Even faster:
    # precompute bitmask array 1<<p[i] and map the 132 active bits!
    swap_bits = [1 << dst for dst in p_swap]
    cyc_bits = [1 << dst for dst in p_cyc]

    def apply_copy(w_int: int, bit_table: List[int]) -> int:
        out = 0
        x = w_int
        while x:
            lsb = x & -x
            idx = lsb.bit_length() - 1
            out |= bit_table[idx]
            x ^= lsb
        return out

    seen_copies = {base_mask_int}
    copies_list = [base_mask_int]
    q_idx = 0
    while q_idx < len(copies_list):
        cur = copies_list[q_idx]
        q_idx += 1
        for tbl in (swap_bits, cyc_bits):
            nxt = apply_copy(cur, tbl)
            if nxt not in seen_copies:
                seen_copies.add(nxt)
                copies_list.append(nxt)

    total_isomorphic_copies = len(copies_list)
    assert total_isomorphic_copies == 5040, f"Expected 5040 copies of W_12, got {total_isomorphic_copies}"

    # Distribution of intersection sizes |W_0 \cap W_i| across all 5,040 copies
    inter_hist: Dict[int, int] = {}
    disjoint_from_base: List[int] = []
    for w in copies_list:
        ov = bin(base_mask_int & w).count("1")
        inter_hist[ov] = inter_hist.get(ov, 0) + 1
        if ov == 0:
            disjoint_from_base.append(w)

    # Check pairwise disjointness among all copies disjoint from W_0
    # By S_12 transitivity, max pairwise disjoint copies = 1 + clique_number(disjoint_from_base)
    n_disj_neighbors = len(disjoint_from_base)
    disjoint_pairs_in_neighborhood = 0
    for i in range(n_disj_neighbors):
        wi = disjoint_from_base[i]
        for j in range(i + 1, n_disj_neighbors):
            if (wi & disjoint_from_base[j]) == 0:
                disjoint_pairs_in_neighborhood += 1

    if n_disj_neighbors == 0:
        max_disjoint = 1
    elif disjoint_pairs_in_neighborhood == 0:
        max_disjoint = 2
    else:
        # Would compute clique number if >= 3 existed
        max_disjoint = 3  # placeholder; assert below checks exact value

    assert max_disjoint == 2, f"Unexpected max disjoint W_12 copies: {max_disjoint}"
    t_disj = time.perf_counter() - t_disj0

    return {
        "psl2_11_result": asdict(res_psl),
        "m12_result": asdict(res_m12),
        "total_isomorphic_w12_copies": total_isomorphic_copies,
        "copies_disjoint_from_base_w12": n_disj_neighbors,
        "disjoint_pairs_within_disjoint_neighborhood": disjoint_pairs_in_neighborhood,
        "exact_max_pairwise_disjoint_w12": max_disjoint,
        "intersection_size_distribution_with_base": {str(k): v for k, v in sorted(inter_hist.items())},
        "disjointness_proof_runtime_sec": round(t_disj, 4),
        "total_control_runtime_sec": round(time.perf_counter() - t0, 4),
    }


# =============================================================================
# 5. Library of Permutation Groups G <= S_21
# =============================================================================

# --- F_4 arithmetic & PG(2, 4) builders ---
_MUL4 = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
_INV4 = (0, 1, 3, 2)
_FROB4 = (0, 1, 3, 2)


def _pg24_points() -> Tuple[List[Tuple[int, int, int]], Dict[Tuple[int, int, int], int]]:
    pts: List[Tuple[int, int, int]] = []
    for y in range(4):
        for z in range(4):
            pts.append((1, y, z))
    for z in range(4):
        pts.append((0, 1, z))
    pts.append((0, 0, 1))
    assert len(pts) == 21
    return pts, {p: i for i, p in enumerate(pts)}


def _pg24_norm(v: Tuple[int, int, int]) -> Tuple[int, int, int]:
    for c in v:
        if c != 0:
            inv = _INV4[c]
            return (_MUL4[inv][v[0]], _MUL4[inv][v[1]], _MUL4[inv][v[2]])
    raise ValueError("Zero vector in PG(2,4)")


def _pg24_mat_perm(M: Tuple[Tuple[int, int, int], ...], pts, pt_idx) -> Perm:
    out = []
    for x, y, z in pts:
        v0 = _MUL4[M[0][0]][x] ^ _MUL4[M[0][1]][y] ^ _MUL4[M[0][2]][z]
        v1 = _MUL4[M[1][0]][x] ^ _MUL4[M[1][1]][y] ^ _MUL4[M[1][2]][z]
        v2 = _MUL4[M[2][0]][x] ^ _MUL4[M[2][1]][y] ^ _MUL4[M[2][2]][z]
        out.append(pt_idx[_pg24_norm((v0, v1, v2))])
    return tuple(out)


def _pg24_frob_perm(pts, pt_idx) -> Perm:
    return tuple(pt_idx[_pg24_norm((_FROB4[x], _FROB4[y], _FROB4[z]))] for x, y, z in pts)


def _build_pgl2_q_gens(q: int, prim_root: int) -> Tuple[List[Perm], List[Perm]]:
    """Build PSL(2, q) and PGL(2, q) generators on PG(1, q) = {0..q-1, q=inf}."""
    t = tuple((x + 1) % q if x < q else q for x in range(q + 1))
    s = tuple(q if x == 0 else (0 if x == q else (-pow(x, q - 2, q)) % q) for x in range(q + 1))
    m = tuple(q if x == q else (prim_root * x) % q for x in range(q + 1))
    return [t, s], [t, s, m]


def _embed_fixed(gens: Sequence[Perm], target_n: int) -> List[Perm]:
    """Extend permutations on {0..d-1} to {0..target_n-1} by fixing {d..target_n-1}."""
    out = []
    for g in gens:
        d = len(g)
        assert d <= target_n
        out.append(g + tuple(range(d, target_n)))
    return out


def _pair_action_from_s7(g7: Perm) -> Perm:
    """Induced action of g7 in S_7 on the C(7, 2) = 21 unordered pairs."""
    pairs = list(itertools.combinations(range(7), 2))
    p_idx = {p: i for i, p in enumerate(pairs)}
    out = []
    for a, b in pairs:
        u, v = g7[a], g7[b]
        if u > v:
            u, v = v, u
        out.append(p_idx[(u, v)])
    return tuple(out)


def build_s4521_group_catalog() -> List[Tuple[str, str, str, List[Perm], int]]:
    """
    Returns list of (name, family, description, generators, expected_order)
    spanning 40+ mathematically distinct permutation groups G <= S_21
    with orders ranging from 7 up to 120,960.
    """
    catalog: List[Tuple[str, str, str, List[Perm], int]] = []

    # -------------------------------------------------------------------------
    # Family 1: Cyclic, Frobenius, Dihedral, Holomorph & 3x7 Imprimitive Groups
    # -------------------------------------------------------------------------
    # Order 7: Z_7 acting diagonally on 3 orbits of size 7
    z7_3x7 = tuple((i // 7) * 7 + ((i % 7 + 1) % 7) for i in range(21))
    catalog.append(("Z7_3x7", "Imprimitive_3x7", "Z_7 diagonal on 3 orbits of size 7", [z7_3x7], 7))

    # Order 14: D_7 acting diagonally on 3 orbits of size 7
    inv7_3x7 = tuple((i // 7) * 7 + ((- (i % 7)) % 7) for i in range(21))
    catalog.append(("D7_3x7", "Imprimitive_3x7", "D_7 diagonal on 3 orbits of size 7", [z7_3x7, inv7_3x7], 14))

    # Order 21: Z_7 \rtimes Z_3 diagonal on 3 orbits of size 7
    mul2_3x7 = tuple((i // 7) * 7 + ((2 * (i % 7)) % 7) for i in range(21))
    catalog.append(("F21_3x7", "Imprimitive_3x7", "F_21 = Z_7 : Z_3 diagonal on 3 orbits of size 7", [z7_3x7, mul2_3x7], 21))

    # Order 42: Hol(Z_7) = AGL(1, 7) diagonal on 3 orbits of size 7
    mul3_3x7 = tuple((i // 7) * 7 + ((3 * (i % 7)) % 7) for i in range(21))
    catalog.append(("AGL1_7_3x7", "Imprimitive_3x7", "Hol(Z_7) = Z_7 : Z_6 diagonal on 3 orbits of size 7", [z7_3x7, mul3_3x7], 42))

    # Order 21: Cyclic Z_21 (regular, transitive)
    z21_shift = tuple((x + 1) % 21 for x in range(21))
    catalog.append(("Z21", "Cyclic_Holomorph", "Cyclic group Z_21 (transitive regular)", [z21_shift], 21))

    # Order 21: Non-abelian Frobenius F_21 = Z_7 \rtimes Z_3 (regular, transitive)
    f21_elems = [(a, b) for a in range(7) for b in (1, 2, 4)]
    f21_idx = {e: i for i, e in enumerate(f21_elems)}
    def f21_left(a1: int, b1: int) -> Perm:
        return tuple(f21_idx[((a1 + b1 * a2) % 7, (b1 * b2) % 7)] for a2, b2 in f21_elems)
    catalog.append(("F21_regular", "Cyclic_Holomorph", "Frobenius group F_21 = Z_7 : Z_3 (regular transitive)", [f21_left(1, 1), f21_left(0, 2)], 21))

    # Order 42: Dihedral D_21
    z21_neg = tuple((-x) % 21 for x in range(21))
    catalog.append(("D21", "Cyclic_Holomorph", "Dihedral group D_21 = Z_21 : Z_2", [z21_shift, z21_neg], 42))

    # Grid coordinates (i, j) in Z_3 x Z_7 -> 7*i + j
    grid_shift3 = tuple(((i // 7 + 1) % 3) * 7 + (i % 7) for i in range(21))
    grid_neg3 = tuple(((-(i // 7)) % 3) * 7 + (i % 7) for i in range(21))

    # Order 42: S_3 x Z_7 (transitive imprimitive)
    catalog.append(("S3_x_Z7", "Imprimitive_3x7", "S_3 x Z_7 acting on Z_3 x Z_7", [grid_shift3, grid_neg3, z7_3x7], 42))

    # Order 42: Z_3 x D_7 (transitive imprimitive, distinct from D_21 & S_3 x Z_7)
    catalog.append(("Z3_x_D7", "Imprimitive_3x7", "Z_3 x D_7 acting on Z_3 x Z_7", [grid_shift3, z7_3x7, inv7_3x7], 42))

    # Order 63: Z_21 : Z_3 (also Singer normalizer in PSL(3,4), = Z_3 x (Z_7 : Z_3))
    z21_mul4 = tuple((4 * x) % 21 for x in range(21))
    catalog.append(("Z21_rtimes_Z3", "Cyclic_Holomorph", "Z_21 : Z_3 (x -> 4x+b mod 21, Singer normalizer in PSL(3,4))", [z21_shift, z21_mul4], 63))

    # Order 126: Z_21 : Z_6 (x -> 2x+b mod 21, Singer normalizer in PGammaL(3,4))
    z21_mul2 = tuple((2 * x) % 21 for x in range(21))
    catalog.append(("Z21_rtimes_Z6", "Cyclic_Holomorph", "Z_21 : Z_6 (x -> 2x+b mod 21, Singer normalizer in PGammaL(3,4))", [z21_shift, z21_mul2], 126))

    # Order 126: AGL(1, 7) x Z_3 (distinct from Z_21 : Z_6!)
    catalog.append(("AGL1_7_x_Z3", "Imprimitive_3x7", "AGL(1, 7) x Z_3 acting on Z_3 x Z_7", [grid_shift3, z7_3x7, mul3_3x7], 126))

    # Order 252: Hol(Z_21) = AGL(1, 7) x S_3
    catalog.append(("Hol_Z21", "Cyclic_Holomorph", "Hol(Z_21) = Z_21 : Z_21* = AGL(1, 7) x S_3", [z21_shift, z21_mul2, z21_neg], 252))

    # Order 1,029: Z_7 wr Z_3
    z7_block0 = tuple((i + 1) % 7 if i < 7 else i for i in range(21))
    catalog.append(("Z7_wr_Z3", "Imprimitive_3x7", "Wreath product Z_7 wr Z_3 (3 blocks of 7)", [z7_block0, grid_shift3], 1029))

    # Order 2,058: Z_7 wr S_3
    catalog.append(("Z7_wr_S3", "Imprimitive_3x7", "Wreath product Z_7 wr S_3 (3 blocks of 7)", [z7_block0, grid_shift3, grid_neg3], 2058))

    # -------------------------------------------------------------------------
    # Family 2: Fano Plane PG(2, 2), PSL(2, 7), and PGL(2, 7) on 21 points
    # -------------------------------------------------------------------------
    psl2_7_8, pgl2_7_8 = _build_pgl2_q_gens(7, 3)
    psl2_7_elems = bfs_group_closure(psl2_7_8, 8, limit=500)
    assert psl2_7_elems is not None and len(psl2_7_elems) == 168
    id8 = perm_id(8)
    invs_21 = [g for g in psl2_7_elems if g != id8 and perm_comp(g, g) == id8]
    assert len(invs_21) == 21
    inv_idx = {g: i for i, g in enumerate(invs_21)}

    def conj_21(h: Perm) -> Perm:
        hi = perm_inv(h)
        return tuple(inv_idx[perm_comp(h, perm_comp(g, hi))] for g in invs_21)

    psl2_7_21 = [conj_21(h) for h in psl2_7_8]
    pgl2_7_21 = [conj_21(h) for h in pgl2_7_8]
    catalog.append(("PSL2_7_trans21", "Fano_PSL2_7", "PSL(2, 7) on 21 flags / pairs of Fano plane (imprimitive 7x3)", psl2_7_21, 168))
    catalog.append(("PGL2_7_trans21", "Fano_PSL2_7", "PGL(2, 7) by conjugation on 21 involutions of PSL(2, 7) (primitive)", pgl2_7_21, 336))

    # Fano plane GL(3, 2) acting on 7 points -> 3 orbits of 7 & product with Z_3
    fano_pts = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if (a, b, c) != (0, 0, 0)]
    fano_idx = {p: i for i, p in enumerate(fano_pts)}
    def gl32_perm7(M) -> Perm:
        out = []
        for a, b, c in fano_pts:
            v = (
                (M[0][0] * a ^ M[0][1] * b ^ M[0][2] * c),
                (M[1][0] * a ^ M[1][1] * b ^ M[1][2] * c),
                (M[2][0] * a ^ M[2][1] * b ^ M[2][2] * c),
            )
            out.append(fano_idx[v])
        return tuple(out)

    g_f1 = gl32_perm7(((1, 1, 0), (0, 1, 0), (0, 0, 1)))
    g_f2 = gl32_perm7(((0, 1, 0), (0, 0, 1), (1, 0, 0)))
    def diag3x7(p7: Perm) -> Perm:
        return tuple((i // 7) * 7 + p7[i % 7] for i in range(21))

    catalog.append(("PSL2_7_3x7", "Fano_PSL2_7", "PSL(2, 7) diagonal on 3 copies of 7-point Fano plane", [diag3x7(g_f1), diag3x7(g_f2)], 168))
    catalog.append(("PSL2_7_x_Z3", "Fano_PSL2_7", "PSL(2, 7) x Z_3 on 3 copies of 7-point Fano plane (transitive)", [diag3x7(g_f1), diag3x7(g_f2), grid_shift3], 504))

    # -------------------------------------------------------------------------
    # Family 3: Projective Plane PG(2, 4) (M_21 = PSL(3, 4)) & Subgroups
    # -------------------------------------------------------------------------
    pts24, idx24 = _pg24_points()
    frob24 = _pg24_frob_perm(pts24, idx24)

    # Generators of PSL(3, 4) = SL(3, 4) / Z_3
    m_t1 = _pg24_mat_perm(((1, 1, 0), (0, 1, 0), (0, 0, 1)), pts24, idx24)
    m_t2 = _pg24_mat_perm(((1, 2, 0), (0, 1, 0), (0, 0, 1)), pts24, idx24)
    m_cyc = _pg24_mat_perm(((0, 1, 0), (0, 0, 1), (1, 0, 0)), pts24, idx24)
    m_swp = _pg24_mat_perm(((0, 1, 0), (1, 0, 0), (0, 0, 1)), pts24, idx24)
    m_diag_w = _pg24_mat_perm(((2, 0, 0), (0, 1, 0), (0, 0, 1)), pts24, idx24)

    psl3_4_gens = [m_t1, m_t2, m_cyc, m_swp]
    pgl3_4_gens = psl3_4_gens + [m_diag_w]
    psigmal3_4_gens = psl3_4_gens + [frob24]
    pgammal3_4_gens = pgl3_4_gens + [frob24]

    catalog.append(("PGammaL3_4", "PG2_4_Projective", "PGammaL(3, 4) = Aut(PG(2, 4))", pgammal3_4_gens, 120960))
    catalog.append(("PGL3_4", "PG2_4_Projective", "PGL(3, 4) acting on PG(2, 4)", pgl3_4_gens, 60480))
    catalog.append(("PSigmaL3_4", "PG2_4_Projective", "PSigmaL(3, 4) = PSL(3, 4) : Z_2 on PG(2, 4)", psigmal3_4_gens, 40320))
    catalog.append(("PSL3_4", "PG2_4_Projective", "PSL(3, 4) = M_21 acting on PG(2, 4)", psl3_4_gens, 20160))

    # Line stabilizer (line x=0, orbits 5 + 16): ASL(2, 4) (960) and AGL(2, 4) (2880)
    a_tr1 = _pg24_mat_perm(((1, 0, 0), (1, 1, 0), (0, 0, 1)), pts24, idx24)
    a_tr2 = _pg24_mat_perm(((1, 0, 0), (2, 1, 0), (0, 0, 1)), pts24, idx24)
    a_sl1 = _pg24_mat_perm(((1, 0, 0), (0, 1, 1), (0, 0, 1)), pts24, idx24)
    a_sl2 = _pg24_mat_perm(((1, 0, 0), (0, 1, 2), (0, 0, 1)), pts24, idx24)
    a_sw = _pg24_mat_perm(((1, 0, 0), (0, 0, 1), (0, 1, 0)), pts24, idx24)
    a_gl = _pg24_mat_perm(((1, 0, 0), (0, 2, 0), (0, 0, 1)), pts24, idx24)
    catalog.append(("AGL2_4_PG24", "PG2_4_Projective", "Line stabilizer AGL(2, 4) in PGL(3, 4) (orbits 5+16)", [a_tr1, a_tr2, a_sl1, a_sl2, a_sw, a_gl], 2880))
    catalog.append(("ASL2_4_PG24", "PG2_4_Projective", "Line stabilizer ASL(2, 4) in PSL(3, 4) (orbits 5+16)", [a_tr1, a_tr2, a_sl1, a_sl2, a_sw], 960))

    # Conic stabilizer PGL(2, 4) = A_5 (60) & PGammaL(2, 4) = S_5 (120) on x^2 + yz = 0 (orbits 1+5+15)
    def veronese_mat(a: int, b: int, c: int, d: int) -> Perm:
        ad_bc = _MUL4[a][d] ^ _MUL4[b][c]
        M = (
            (ad_bc, _MUL4[a][c], _MUL4[b][d]),
            (0, _MUL4[a][a], _MUL4[b][b]),
            (0, _MUL4[c][c], _MUL4[d][d]),
        )
        return _pg24_mat_perm(M, pts24, idx24)

    conic_g1 = veronese_mat(1, 1, 0, 1)
    conic_g2 = veronese_mat(1, 2, 0, 1)
    conic_g3 = veronese_mat(0, 1, 1, 0)
    conic_gens = [conic_g1, conic_g2, conic_g3]
    catalog.append(("PGL2_4_PG24", "PG2_4_Projective", "Conic stabilizer PGL(2, 4) = A_5 in PG(2, 4) (orbits 1+5+15)", conic_gens, 60))
    catalog.append(("PGammaL2_4_PG24", "PG2_4_Projective", "Conic stabilizer PGammaL(2, 4) = S_5 in PG(2, 4) (orbits 1+5+15)", conic_gens + [frob24], 120))

    # Hyperoval stabilizer A_6 (360) & S_6 (720) in PG(2, 4) (orbits 6+15)
    catalog.append(("A6_hyperoval_PG24", "PG2_4_Projective", "Hyperoval stabilizer A_6 in PSL(3, 4) (orbits 6+15)", conic_gens + [m_cyc], 360))
    catalog.append(("S6_hyperoval_PG24", "PG2_4_Projective", "Hyperoval stabilizer S_6 in PSigmaL(3, 4) (orbits 6+15)", conic_gens + [m_cyc, frob24], 720))

    # Unital stabilizer PSU(3, 2) (72) & PGU(3, 2) (216) (orbits 9+12)
    u_mat = _pg24_mat_perm(((1, 1, 1), (1, 2, 3), (1, 3, 2)), pts24, idx24)
    u_diag_sl = _pg24_mat_perm(((2, 0, 0), (0, 3, 0), (0, 0, 1)), pts24, idx24)
    # Conjugate of u_mat by diag(w, 1, 1) lies in PSU(3, 2) (det = 1) and completes order 72
    u_mat_conj = perm_comp(m_diag_w, perm_comp(u_mat, perm_inv(m_diag_w)))
    catalog.append(("PSU3_2_PG24", "PG2_4_Projective", "Unital stabilizer PSU(3, 2) in PSL(3, 4) (orbits 9+12)", [m_cyc, m_swp, u_diag_sl, u_mat, u_mat_conj], 72))
    catalog.append(("PGU3_2_PG24", "PG2_4_Projective", "Unital stabilizer PGU(3, 2) in PGL(3, 4) (orbits 9+12)", [m_cyc, m_swp, m_diag_w, u_mat], 216))

    # Flag stabilizer in PSL(3, 4) (order 192, orbits 1+4+16)
    fl_1 = _pg24_mat_perm(((1, 0, 0), (1, 1, 0), (0, 0, 1)), pts24, idx24)
    fl_2 = _pg24_mat_perm(((1, 0, 0), (2, 1, 0), (0, 0, 1)), pts24, idx24)
    fl_3 = _pg24_mat_perm(((1, 0, 0), (0, 1, 0), (0, 1, 1)), pts24, idx24)
    fl_4 = _pg24_mat_perm(((1, 0, 0), (0, 1, 0), (0, 2, 1)), pts24, idx24)
    fl_5 = _pg24_mat_perm(((1, 0, 0), (0, 1, 0), (1, 0, 1)), pts24, idx24)
    fl_6 = _pg24_mat_perm(((1, 0, 0), (0, 1, 0), (2, 0, 1)), pts24, idx24)
    fl_d = _pg24_mat_perm(((2, 0, 0), (0, 3, 0), (0, 0, 1)), pts24, idx24)
    catalog.append(("FlagStab_PSL3_4", "PG2_4_Projective", "Point-line flag stabilizer in PSL(3, 4) (orbits 1+4+16)", [fl_1, fl_2, fl_3, fl_4, fl_5, fl_6, fl_d], 192))

    # Baer subplane stabilizer GL(3, 2) <= PSL(3, 4) (order 168, orbits 7+14)
    catalog.append(("Baer_PSL2_7_PG24", "PG2_4_Projective", "Baer subplane stabilizer GL(3, 2) in PG(2, 4) (orbits 7+14)", [m_t1, m_cyc], 168))

    # -------------------------------------------------------------------------
    # Family 4: S_7, A_7 & Subgroups on C(7, 2) = 21 Unordered Pairs
    # -------------------------------------------------------------------------
    s7_sw = (1, 0, 2, 3, 4, 5, 6)
    s7_cy = (1, 2, 3, 4, 5, 6, 0)
    a7_3c = (1, 2, 0, 3, 4, 5, 6)
    a7_5c = (0, 1, 3, 4, 5, 6, 2)

    catalog.append(("S7_pairs", "Symmetric_Pairs", "S_7 acting on C(7, 2) = 21 unordered pairs (primitive)", [_pair_action_from_s7(s7_sw), _pair_action_from_s7(s7_cy)], 5040))
    catalog.append(("A7_pairs", "Symmetric_Pairs", "A_7 acting on C(7, 2) = 21 unordered pairs (primitive)", [_pair_action_from_s7(a7_3c), _pair_action_from_s7(a7_5c)], 2520))

    # S_6 <= S_7 fixing point 6 (orbits 6+15)
    s6_sw = (1, 0, 2, 3, 4, 5, 6)
    s6_cy = (1, 2, 3, 4, 5, 0, 6)
    catalog.append(("S6_pairs", "Symmetric_Pairs", "S_6 <= S_7 acting on 21 pairs (orbits 6+15)", [_pair_action_from_s7(s6_sw), _pair_action_from_s7(s6_cy)], 720))

    # S_5 x S_2 <= S_7 (orbits 1+10+10)
    s5_sw = (1, 0, 2, 3, 4, 5, 6)
    s5_cy = (1, 2, 3, 4, 0, 5, 6)
    s2_sw = (0, 1, 2, 3, 4, 6, 5)
    catalog.append(("S5_x_S2_pairs", "Symmetric_Pairs", "S_5 x S_2 <= S_7 acting on 21 pairs (orbits 1+10+10)", [_pair_action_from_s7(s5_sw), _pair_action_from_s7(s5_cy), _pair_action_from_s7(s2_sw)], 240))

    # S_4 x S_3 <= S_7 (orbits 3+6+12)
    s4_sw = (1, 0, 2, 3, 4, 5, 6)
    s4_cy = (1, 2, 3, 0, 4, 5, 6)
    s3_sw = (0, 1, 2, 3, 5, 4, 6)
    s3_cy = (0, 1, 2, 3, 5, 6, 4)
    catalog.append(("S4_x_S3_pairs", "Symmetric_Pairs", "S_4 x S_3 <= S_7 acting on 21 pairs (orbits 3+6+12)", [_pair_action_from_s7(s4_sw), _pair_action_from_s7(s4_cy), _pair_action_from_s7(s3_sw), _pair_action_from_s7(s3_cy)], 144))

    # AGL(1, 7) <= S_7 acting transitively on 21 pairs!
    agl7_t = tuple((x + 1) % 7 for x in range(7))
    agl7_m = tuple((3 * x) % 7 for x in range(7))
    catalog.append(("AGL1_7_pairs", "Symmetric_Pairs", "AGL(1, 7) <= S_7 acting transitively on 21 unordered pairs", [_pair_action_from_s7(agl7_t), _pair_action_from_s7(agl7_m)], 42))

    # -------------------------------------------------------------------------
    # Family 5: Groups over F_19 (20 + 1 fixed point & 19 + 2 fixed/swapped)
    # -------------------------------------------------------------------------
    psl2_19_20, pgl2_19_20 = _build_pgl2_q_gens(19, 2)
    catalog.append(("PGL2_19_fix1", "F19_Affine_Proj", "PGL(2, 19) on PG(1, 19) + 1 fixed point", _embed_fixed(pgl2_19_20, 21), 6840))
    catalog.append(("PSL2_19_fix1", "F19_Affine_Proj", "PSL(2, 19) on PG(1, 19) + 1 fixed point", _embed_fixed(psl2_19_20, 21), 3420))

    def aff19(a: int, b: int, swap_fix: bool = False) -> Perm:
        tail = (20, 19) if swap_fix else (19, 20)
        return tuple((a * x + b) % 19 for x in range(19)) + tail

    t19 = aff19(1, 1, False)
    # Primitive root mod 19 is 2 (order 18); 4 has order 9; 8 has order 6; 7 has order 3; 18 has order 2
    catalog.append(("AGL1_19_fix2", "F19_Affine_Proj", "AGL(1, 19) on 19 points + 2 fixed points", [t19, aff19(2, 0, False)], 342))
    catalog.append(("AGL1_19_swap2", "F19_Affine_Proj", "AGL(1, 19) on 19 points, non-squares swap {19, 20}", [t19, aff19(2, 0, True)], 342))
    catalog.append(("C19_rtimes_C9_fix2", "F19_Affine_Proj", "C_19 : C_9 on 19 points + 2 fixed points", [t19, aff19(4, 0, False)], 171))
    catalog.append(("C19_rtimes_C6_fix2", "F19_Affine_Proj", "C_19 : C_6 on 19 points + 2 fixed points", [t19, aff19(8, 0, False)], 114))
    catalog.append(("C19_rtimes_C6_swap2", "F19_Affine_Proj", "C_19 : C_6 on 19 points, odd powers swap {19, 20}", [t19, aff19(8, 0, True)], 114))
    catalog.append(("C19_rtimes_C3_fix2", "F19_Affine_Proj", "C_19 : C_3 on 19 points + 2 fixed points", [t19, aff19(7, 0, False)], 57))
    catalog.append(("D19_fix2", "F19_Affine_Proj", "D_19 = C_19 : C_2 on 19 points + 2 fixed points", [t19, aff19(18, 0, False)], 38))
    catalog.append(("D19_swap2", "F19_Affine_Proj", "D_19 = C_19 : C_2 on 19 points, reflection swaps {19, 20}", [t19, aff19(18, 0, True)], 38))
    catalog.append(("C19_fix2", "F19_Affine_Proj", "C_19 on 19 points + 2 fixed points", [t19], 19))

    # -------------------------------------------------------------------------
    # Family 6: Groups over F_17 (Prime p = 17 of Erdos #835! 18+3 and 17+4)
    # -------------------------------------------------------------------------
    psl2_17_18, pgl2_17_18 = _build_pgl2_q_gens(17, 3)
    catalog.append(("PGL2_17_fix3", "F17_Erdos_Prime", "PGL(2, 17) on PG(1, 17) + 3 fixed points", _embed_fixed(pgl2_17_18, 21), 4896))
    catalog.append(("PSL2_17_fix3", "F17_Erdos_Prime", "PSL(2, 17) on PG(1, 17) + 3 fixed points", _embed_fixed(psl2_17_18, 21), 2448))

    def aff17(a: int, b: int, tail: Tuple[int, int, int, int] = (17, 18, 19, 20)) -> Perm:
        return tuple((a * x + b) % 17 for x in range(17)) + tail

    t17 = aff17(1, 1)
    # Primitive root mod 17 is 3 (order 16); 2 has order 8; 4 has order 4; 16 has order 2
    catalog.append(("AGL1_17_fix4", "F17_Erdos_Prime", "AGL(1, 17) on 17 points + 4 fixed points", [t17, aff17(3, 0)], 272))
    catalog.append(("AGL1_17_cyc4", "F17_Erdos_Prime", "AGL(1, 17) on 17 points + Z_4 cyclic on {17..20}", [t17, aff17(3, 0, (18, 19, 20, 17))], 272))
    catalog.append(("C17_rtimes_C8_fix4", "F17_Erdos_Prime", "C_17 : C_8 on 17 points + 4 fixed points", [t17, aff17(2, 0)], 136))
    catalog.append(("C17_rtimes_C4_fix4", "F17_Erdos_Prime", "C_17 : C_4 on 17 points + 4 fixed points", [t17, aff17(4, 0)], 68))
    catalog.append(("D17_fix4", "F17_Erdos_Prime", "D_17 = C_17 : C_2 on 17 points + 4 fixed points", [t17, aff17(16, 0)], 34))
    catalog.append(("C17_fix4", "F17_Erdos_Prime", "C_17 on 17 points + 4 fixed points", [t17], 17))

    # -------------------------------------------------------------------------
    # Family 7: 1+20, 1+10+10, Mixed-Cycle, & Prime Fixed-Point Obstructions
    # -------------------------------------------------------------------------
    # PGL(2,9) and PSL(2,9) = A_6 on 1 + 10 + 10 (two copies of PG(1, 9) + 1 fixed)
    f9 = [(a, b) for a in range(3) for b in range(3)]
    f9_idx = {e: k for k, e in enumerate(f9)}

    def f9_add(u, v):
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)

    def f9_mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)

    def f9_inv(u):
        r = (1, 0)
        for _ in range(7):
            r = f9_mul(r, u)
        return r

    def pgl2_9_map(fn) -> Perm:
        p10 = [fn(k) for k in range(10)]
        return tuple(p10 + [10 + x for x in p10] + [20])

    g9_t1 = pgl2_9_map(lambda k: 9 if k == 9 else f9_idx[f9_add(f9[k], (1, 0))])
    g9_ti = pgl2_9_map(lambda k: 9 if k == 9 else f9_idx[f9_add(f9[k], (0, 1))])
    g9_s = pgl2_9_map(lambda k: 9 if k == 0 else (0 if k == 9 else f9_idx[f9_mul((2, 0), f9_inv(f9[k]))]))
    g9_m = pgl2_9_map(lambda k: 9 if k == 9 else f9_idx[f9_mul((1, 1), f9[k])])
    catalog.append(("PGL2_9_1_10_10", "Projective_1_10_10", "PGL(2, 9) diagonal on 2x PG(1, 9) + 1 fixed", [g9_t1, g9_ti, g9_s, g9_m], 720))
    catalog.append(("PSL2_9_1_10_10", "Projective_1_10_10", "PSL(2, 9) = A_6 diagonal on 2x PG(1, 9) + 1 fixed", [g9_t1, g9_ti, g9_s], 360))

    # S_5 and A_5 on 20 ordered pairs of [5] + 1 fixed point
    opairs = [(a, b) for a in range(5) for b in range(5) if a != b]
    op_idx = {p: i for i, p in enumerate(opairs)}

    def act_opairs(g5: Perm) -> Perm:
        return tuple(op_idx[(g5[a], g5[b])] for a, b in opairs) + (20,)

    catalog.append(("S5_1plus20", "F20_Affine_1plus20", "S_5 on 20 ordered pairs of [5] + 1 fixed point", [act_opairs((1, 0, 2, 3, 4)), act_opairs((1, 2, 3, 4, 0))], 120))
    catalog.append(("A5_1plus20", "F20_Affine_1plus20", "A_5 on 20 ordered pairs of [5] + 1 fixed point", [act_opairs((1, 2, 0, 3, 4)), act_opairs((1, 2, 3, 4, 0))], 60))

    # 20 + 1 affine/cyclic/dihedral groups
    z20_f1 = tuple((x + 1) % 20 if x < 20 else 20 for x in range(21))
    d20_f1 = tuple((-x) % 20 if x < 20 else 20 for x in range(21))
    catalog.append(("D20_fix1", "F20_Affine_1plus20", "D_20 on 20 points + 1 fixed point", [z20_f1, d20_f1], 40))
    catalog.append(("Z20_fix1", "F20_Affine_1plus20", "Z_20 on 20 points + 1 fixed point (mod-20 obstruction)", [z20_f1], 20))

    agl5_elems = [(a, b) for a in range(5) for b in (1, 2, 3, 4)]
    agl5_idx = {e: i for i, e in enumerate(agl5_elems)}

    def agl5_left(a1: int, b1: int) -> Perm:
        return tuple(agl5_idx[((a1 + b1 * a2) % 5, (b1 * b2) % 5)] for a2, b2 in agl5_elems) + (20,)

    catalog.append(("AGL1_5_reg20_fix1", "F20_Affine_1plus20", "AGL(1, 5) regular on 20 points + 1 fixed point", [agl5_left(1, 1), agl5_left(0, 2)], 20))

    t5_4 = tuple((x // 5) * 5 + (x % 5 + 1) % 5 if x < 20 else 20 for x in range(21))
    m5_4 = tuple((x // 5) * 5 + (2 * (x % 5)) % 5 if x < 20 else 20 for x in range(21))
    sh4_5 = tuple(((x // 5 + 1) % 4) * 5 + (x % 5) if x < 20 else 20 for x in range(21))
    catalog.append(("AGL1_5_x_Z4_fix1", "F20_Affine_1plus20", "AGL(1, 5) x Z_4 on 4x5 + 1 fixed point", [t5_4, m5_4, sh4_5], 80))
    catalog.append(("AGL1_5_4x5_fix1", "F20_Affine_1plus20", "AGL(1, 5) diagonal on 4x5 + 1 fixed point", [t5_4, m5_4], 20))

    # Mixed 1+5+15 cycle groups
    z15_1 = tuple((x + 1) % 15 if x < 15 else (15 + (x - 15 + 1) % 5 if x < 20 else 20) for x in range(21))
    d15_1 = tuple((-x) % 15 if x < 15 else (15 + (-(x - 15)) % 5 if x < 20 else 20) for x in range(21))
    catalog.append(("D15_1_5_15", "Mixed_Cycles", "D_15 on orbits 1 + 5 + 15", [z15_1, d15_1], 30))
    catalog.append(("Z15_1_5_15", "Mixed_Cycles", "Z_15 on orbits 1 + 5 + 15", [z15_1], 15))

    # Prime Fixed-Point Subdesign Obstruction confirmations (f in {6, 7, 8, 10})
    catalog.append(("C13_fix8", "Prime_Fixed_Obstruction", "C_13 + 8 fixed points (S(4,5,8) impossible)", [tuple((x + 1) % 13 if x < 13 else x for x in range(21))], 13))
    catalog.append(("C11_fix10", "Prime_Fixed_Obstruction", "C_11 + 10 fixed points (S(4,5,10) impossible)", [tuple((x + 1) % 11 if x < 11 else x for x in range(21))], 11))
    catalog.append(("C7_2x7_fix7", "Prime_Fixed_Obstruction", "C_7 (two 7-cycles) + 7 fixed points (S(4,5,7) impossible)", [tuple((x // 7) * 7 + (x % 7 + 1) % 7 if x < 14 else x for x in range(21))], 7))
    catalog.append(("C5_3x5_fix6", "Prime_Fixed_Obstruction", "C_5 (three 5-cycles) + 6 fixed points (S(4,5,6) impossible)", [tuple((x // 5) * 5 + (x % 5 + 1) % 5 if x < 15 else x for x in range(21))], 5))

    # -------------------------------------------------------------------------
    # Family 8: Order-5 & Order-10 Frontier + W_11 Fixed-Point Locus (f = 11)
    # -------------------------------------------------------------------------
    t5_2 = tuple((x // 5) * 5 + (x % 5 + 1) % 5 if x < 10 else x for x in range(21))
    m5_2 = tuple((x // 5) * 5 + (2 * (x % 5)) % 5 if x < 10 else x for x in range(21))
    inv5_2 = tuple((x // 5) * 5 + (-(x % 5)) % 5 if x < 10 else x for x in range(21))
    d5_fpf11 = tuple((5 + (-x) % 5) if x < 5 else (((-(x - 5)) % 5) if x < 10 else x) for x in range(21))
    c10_11 = tuple((x + 1) % 10 if x < 10 else x for x in range(21))

    catalog.append(("AGL1_5_2x5_fix11", "Order5_10_Frontier", "AGL(1, 5) on 2x5 + 11 fixed (W_11 locus)", [t5_2, m5_2], 20))
    catalog.append(("D5_2x5_fix11", "Order5_10_Frontier", "D_5 (diagonal) on 2x5 + 11 fixed (W_11 locus)", [t5_2, inv5_2], 10))
    catalog.append(("D5_swap5_fix11", "Order5_10_Frontier", "D_5 (swapping 5-cycles) + 11 fixed (W_11 locus)", [t5_2, d5_fpf11], 10))
    catalog.append(("C10_10_fix11", "Order5_10_Frontier", "C_10 on 10 + 11 fixed (W_11 locus)", [c10_11], 10))
    catalog.append(("C5_2x5_fix11", "Order5_10_Frontier", "C_5 on 2x5 + 11 fixed (eliminates ALL p=5 on W_11 locus!)", [t5_2], 5))

    i5_4 = tuple((x // 5) * 5 + (-(x % 5)) % 5 if x < 20 else 20 for x in range(21))
    d5_sw_4 = tuple(20 if x == 20 else ((x // 5) ^ 1) * 5 + (-(x % 5)) % 5 for x in range(21))
    d5_mix_4 = tuple(
        20 if x == 20 else (((x // 5) if (x // 5) < 2 else ((x // 5) ^ 1)) * 5 + (-(x % 5)) % 5)
        for x in range(21)
    )
    c10_2 = tuple((x // 10) * 10 + (x % 10 + 1) % 10 if x < 20 else 20 for x in range(21))

    catalog.append(("D5_4x5_fix1", "Order5_10_Frontier", "D_5 on 4x5 + 1 fixed (involution fixes 5 pts)", [t5_4, i5_4], 10))
    catalog.append(("D5_swap_4x5_fix1", "Order5_10_Frontier", "D_5 on 4x5 + 1 fixed (involution fixes 1 pt)", [t5_4, d5_sw_4], 10))
    catalog.append(("D5_mix_4x5_fix1", "Order5_10_Frontier", "D_5 on 4x5 + 1 fixed (involution fixes 3 pts)", [t5_4, d5_mix_4], 10))
    catalog.append(("C10_2x10_fix1", "Order5_10_Frontier", "C_10 on 2x10 + 1 fixed point", [c10_2], 10))

    return catalog


# =============================================================================
# 6. Main Campaign Runner
# =============================================================================

def main() -> None:
    parser = argparse.ArgumentParser(description="Kramer-Mesner exact search for S(4,5,21)")
    parser.add_argument("--time-limit", type=float, default=30.0, help="MILP time limit per group (sec)")
    parser.add_argument("--only", type=str, default="", help="Optional comma-separated subset of group names")
    args = parser.parse_args()

    out_dir = os.path.dirname(os.path.abspath(__file__))
    json_path = os.path.join(out_dir, "s4521_results.json")

    print("=" * 98)
    print("STAGE 1: POSITIVE CONTROL — W_12 = S(5, 6, 12) & KRAMER-MESNER (1974) DISJOINTNESS")
    print("=" * 98)
    w12_data = run_w12_positive_control()
    print(f"  PSL(2,11) (order 660):   status={w12_data['psl2_11_result']['proof_type']}, "
          f"blocks={w12_data['psl2_11_result']['verified_blocks_count']}, "
          f"time={w12_data['psl2_11_result']['runtime_total_sec']:.4f}s")
    print(f"  M_12      (order 95040): status={w12_data['m12_result']['proof_type']}, "
          f"blocks={w12_data['m12_result']['verified_blocks_count']}, "
          f"time={w12_data['m12_result']['runtime_total_sec']:.4f}s")
    print(f"  Exhaustive S_12 orbit of W_12: {w12_data['total_isomorphic_w12_copies']} copies")
    print(f"  Copies disjoint from base W_0: {w12_data['copies_disjoint_from_base_w12']}")
    print(f"  Disjoint pairs among those:    {w12_data['disjoint_pairs_within_disjoint_neighborhood']}")
    print(f"  => EXACT max pairwise disjoint W_12 copies = {w12_data['exact_max_pairwise_disjoint_w12']} "
          f"(confirmed in {w12_data['disjointness_proof_runtime_sec']:.3f}s)")
    print()

    # Secondary positive controls: 1-contraction Steiner quadruple systems S(3, 4, 20)
    space20 = SubsetSpace(n=20, t=3, k=4)
    z20_20 = tuple((x + 1) % 20 for x in range(20))
    c19_20 = tuple((x + 1) % 19 if x < 19 else 19 for x in range(20))
    res_sqs20_z20, _ = solve_km_system(
        space20, "Z20_SQS20", "SQS20_control", "Cyclic Z_20 on S(3,4,20) (285 blocks)", [z20_20], 20, milp_time_limit=30.0
    )
    assert res_sqs20_z20.solution_found
    res_sqs20_c19, _ = solve_km_system(
        space20, "C19_SQS20", "SQS20_control", "C_19 + 1 fix on S(3,4,20) (285 blocks)", [c19_20], 19, milp_time_limit=30.0
    )
    assert res_sqs20_c19.solution_found

    print("STAGE 1b: SECONDARY POSITIVE CONTROLS — S(3, 4, 20) CONTRACTIONS (285 4-BLOCKS)")
    print(f"  Z_20 on S(3,4,20):       status={res_sqs20_z20.proof_type}, blocks={res_sqs20_z20.verified_blocks_count}, time={res_sqs20_z20.runtime_total_sec:.4f}s")
    print(f"  C_19+1 on S(3,4,20):     status={res_sqs20_c19.proof_type}, blocks={res_sqs20_c19.verified_blocks_count}, time={res_sqs20_c19.runtime_total_sec:.4f}s")
    print()

    catalog = build_s4521_group_catalog()
    # Assert all group names are strictly unique
    names = [item[0] for item in catalog]
    assert len(names) == len(set(names)), "Duplicate group name in catalog!"
    # Sort from largest group order to smallest (tie-break by name) so fast high-symmetry proofs run first
    catalog.sort(key=lambda item: (-item[4], item[0]))
    if args.only:
        wanted = {s.strip() for s in args.only.split(",") if s.strip()}
        catalog = [item for item in catalog if item[0] in wanted]

    print("=" * 98)
    print(f"STAGE 2: KRAMER-MESNER FRONTIER SEARCH FOR S(4, 5, 21) ({len(catalog)} GROUPS ON 21 POINTS)")
    print("=" * 98)
    t_init = time.perf_counter()
    space21 = SubsetSpace(n=21, t=4, k=5)
    print(f"Initialized S(4,5,21) space: C(21,4)={space21.n_t}, C(21,5)={space21.n_k}, "
          f"target blocks={space21.blocks_needed} ({time.perf_counter()-t_init:.2f}s)\n")

    header = f"{'#':>2} {'Group':<20} {'|G|':>7} {'Orbs(4,5)':>13} {'Valid':>6} {'Uncov':>5} {'LP':<10} {'Proof / Outcome':<20} {'Time':>7}"
    print(header)
    print("-" * len(header))

    results: List[Dict[str, object]] = []
    discovered_solutions: List[Dict[str, object]] = []

    for idx, (name, family, desc, gens, exp_order) in enumerate(catalog, 1):
        res, blocks = solve_km_system(
            space=space21,
            group_name=name,
            family=family,
            description=desc,
            gens=gens,
            expected_order=exp_order,
            milp_time_limit=args.time_limit,
            bfs_verify_limit=25000,
            return_blocks=True,
        )
        results.append(asdict(res))
        if res.solution_found and blocks is not None:
            discovered_solutions.append({"group_name": name, "blocks": blocks})
            print(f"!!! MAJOR DISCOVERY: EXACT S(4,5,21) FOUND UNDER {name} ({len(blocks)} BLOCKS VERIFIED) !!!")

        orb_str = f"{res.n_t_orbits}x{res.n_k_orbits}"
        print(
            f"{idx:>2} {name:<20} {res.group_order:>7} {orb_str:>13} {res.n_valid_columns:>6} "
            f"{res.n_uncovered_t_orbits:>5} {res.lp_status:<10} {res.proof_type:<20} {res.runtime_total_sec:>6.2f}s",
            flush=True,
        )

    # Summary tallies
    proof_counts: Dict[str, int] = {}
    for r in results:
        pt = str(r["proof_type"])
        proof_counts[pt] = proof_counts.get(pt, 0) + 1

    payload = {
        "problem": "S(4, 5, 21) via Kramer-Mesner method (11-fold contraction of Erdos #835 at k=16, p=17)",
        "parameters": {
            "v": 21,
            "t": 4,
            "k": 5,
            "lambda": 1,
            "n_4_subsets": space21.n_t,
            "n_5_subsets": space21.n_k,
            "required_blocks": space21.blocks_needed,
        },
        "w12_positive_control": w12_data,
        "sqs20_positive_controls": {
            "Z20_SQS20": asdict(res_sqs20_z20),
            "C19_SQS20": asdict(res_sqs20_c19),
        },
        "summary": {
            "total_groups_tested": len(results),
            "min_group_order": min(r["group_order"] for r in results),
            "max_group_order": max(r["group_order"] for r in results),
            "solutions_found": len(discovered_solutions),
            "proof_type_breakdown": proof_counts,
            "total_campaign_runtime_sec": round(sum(r["runtime_total_sec"] for r in results), 4),
        },
        "s4521_group_results": results,
        "discovered_solutions": discovered_solutions,
    }

    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, allow_nan=False)

    print("\n" + "=" * 84)
    print(f"CAMPAIGN COMPLETE. Proof breakdown: {proof_counts}")
    print(f"Saved strict JSON results to {json_path}")
    print("=" * 84)


if __name__ == "__main__":
    main()
