#!/usr/bin/env python3
"""
Algebraic Combinatorics & Obstruction Analysis for Erdos Problem #835.

Investigates single Steiner systems S(k-1, k, 2k) and Large Sets LS(k-1, k, 2k)
at prime p = k + 1, testing five concrete obstruction families:
  1. Exact Mendelsohn & external intersection closed forms (and derived S(t, t+1, p+t)).
  2. Johnson scheme J(2k, k) spectral analysis, Eberlein/Hahn eigenvalues,
     Krein parameters, and Delsarte LP bounds (for single designs & unions of r copies).
  3. Exact disjointness graphs, alternating-group (A_{2k}) bipartiteness,
     O^+(6,2) hyperbolic quadric / extended Hamming H_8 proof for S(3,4,8),
     extended ternary Golay G_12 & M_12 double-coset structure for W_12 = S(5,6,12)
     and W_11 = S(4,5,11), Paley PGL(2, 2k-1) disjoint pairs, and contrast with S(3,4,10).
  4. Wilson's Diagonal Form & modular q-rank theorem on inclusion matrices W_{t,k}(v).
  5. Exact 3-way intersection systems (single-design & 3-disjoint-design) and
     universal structural lemmas (perfect-matching bijection, transposition/3-cycle overlap).

Run:
    python3 research/algebraic_obstructions.py
"""

from __future__ import annotations

import itertools
import math
from collections import Counter, deque
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


# =============================================================================
# Helpers
# =============================================================================

def catalan(k: int) -> int:
    return math.comb(2 * k, k) // (k + 1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def cycle_type(perm: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    n = len(perm)
    seen = [False] * n
    lens = []
    for i in range(n):
        if not seen[i]:
            j = i
            c = 0
            while not seen[j]:
                seen[j] = True
                j = perm[j]
                c += 1
            lens.append(c)
    return tuple(sorted(lens, reverse=True))


def perm_sign(perm: tuple[int, ...] | list[int]) -> int:
    return 1 if sum(c - 1 for c in cycle_type(perm)) % 2 == 0 else -1


def compose_perm(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def inv_perm(p: tuple[int, ...]) -> tuple[int, ...]:
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def apply_perm_design(perm: tuple[int, ...] | list[int], design: tuple[int, ...]) -> tuple[int, ...]:
    n = len(perm)
    out = []
    for m in design:
        nm = 0
        for i in range(n):
            if (m >> i) & 1:
                nm |= 1 << perm[i]
        out.append(nm)
    return tuple(sorted(out))


# =============================================================================
# Section 1: Exact Mendelsohn & External Intersection Closed Forms
# =============================================================================

def n_j_closed(k: int, j: int) -> Fraction:
    """Exact internal intersection number n_j(k) of any S(k-1, k, 2k)."""
    c = math.comb(k, j)
    return Fraction(c * (c + ((-1) ** (k - j)) * k), k + 1)


def m_j_closed(k: int, j: int) -> Fraction:
    """Exact external intersection number m_j(k) of any S(k-1, k, 2k)."""
    c = math.comb(k, j)
    return Fraction(c * (c - ((-1) ** (k - j))), k + 1)


def mendelsohn_derived(t: int, p: int, internal: bool = True) -> list[Fraction]:
    """Exact Mendelsohn intersection numbers for derived S(t, t+1, p+t)."""
    k = t + 1
    v = p + t
    ck = Fraction(1 if internal else 0)
    out = []
    for j in range(k + 1):
        val = ((-1) ** (k - j)) * math.comb(k, j) * ck
        for s in range(j, t + 1):
            lam_s = Fraction(math.comb(v - s, t - s), k - s)
            val += ((-1) ** (s - j)) * math.comb(s, j) * math.comb(k, s) * lam_s
        out.append(val)
    return out


def run_section_1() -> dict:
    print("=" * 78)
    print("SECTION 1: Exact Mendelsohn & External Intersection Closed Forms")
    print("=" * 78)
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    for p in primes:
        k = p - 1
        ns = [n_j_closed(k, j) for j in range(k + 1)]
        ms = [m_j_closed(k, j) for j in range(k + 1)]
        assert all(x.denominator == 1 and x >= 0 for x in ns)
        assert all(x.denominator == 1 and x >= 0 for x in ms)
        assert ns[0] == 1 and ns[1] == 0 and ns[k - 1] == 0 and ns[k] == 1
        assert ms[0] == 0 and ms[1] == k and ms[k - 1] == k and ms[k] == 0
        assert ns == ns[::-1] and ms == ms[::-1]
        assert sum(ns) == catalan(k) and sum(ms) == catalan(k)
        # Verify full Mendelsohn linear system sum_{j>=s} C(j,s) c_j = C(k,s) lambda_s
        for s in range(k):
            lam_s = Fraction(math.comb(2 * k - s, k - s), k + 1)
            assert lam_s.denominator == 1
            lhs_n = sum(math.comb(j, s) * ns[j] for j in range(s, k + 1))
            lhs_m = sum(math.comb(j, s) * ms[j] for j in range(s, k + 1))
            assert lhs_n == math.comb(k, s) * lam_s
            assert lhs_m == math.comb(k, s) * lam_s
        print(f"  p={p:2d} (k={k:2d}): C_k={catalan(k):11d} | n_0..4={[int(x) for x in ns[:5]]} | m_0..4={[int(x) for x in ms[:5]]}")

    # Verify composite k+1 ALWAYS fails integrality of lambda_{k-q}
    for comp in [4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25]:
        k = comp - 1
        # Smallest prime factor q of comp
        q = next(d for d in range(2, comp) if comp % d == 0)
        lam_kq = Fraction(math.comb(k + q, q), k + 1)
        assert lam_kq.denominator > 1, f"Expected non-integer at composite k+1={comp}"
    print("  Verified composite k+1 in [4..25] ALL fail lambda_{k-q} integrality.")

    # Verify all derived S(t, t+1, p+t) for 2 <= t <= p-2 have nonnegative integer Mendelsohn numbers
    for p in [5, 7, 11, 13, 17, 19, 23]:
        for t in range(2, p - 1):
            ns = mendelsohn_derived(t, p, True)
            ms = mendelsohn_derived(t, p, False)
            assert all(x.denominator == 1 and x >= 0 for x in ns)
            assert all(x.denominator == 1 and x >= 0 for x in ms)
    print("  Verified ALL derived S(t, t+1, p+t) (2 <= t <= p-2, p <= 23) pass Mendelsohn integrality/nonnegativity.")
    return {"section1_ok": True}


# =============================================================================
# Section 2: Johnson Scheme J(2k, k), Eberlein/Hahn, Krein, and Delsarte LP
# =============================================================================

def eberlein_P(k: int, d: int, i: int) -> int:
    """Eberlein eigenvalue P_d(i) in J(2k, k)."""
    return sum(((-1) ** r) * math.comb(i, r) * (math.comb(k - i, d - r) ** 2) for r in range(d + 1))


def hahn_Q(k: int, i: int, d: int) -> Fraction:
    """Dual Hahn eigenvalue Q_i(d) = (f_i / v_d) * P_d(i) in J(2k, k)."""
    f_i = math.comb(2 * k, i) - (math.comb(2 * k, i - 1) if i > 0 else 0)
    v_d = math.comb(k, d) ** 2
    return Fraction(f_i * eberlein_P(k, d, i), v_d)


def run_section_2() -> dict:
    print("\n" + "=" * 78)
    print("SECTION 2: Johnson Scheme J(2k, k) Spectral Analysis, Krein & Delsarte LP")
    print("=" * 78)

    # Verify dual distribution for unions of r disjoint S(k-1, k, 2k)
    for p in [3, 5, 7, 11, 13, 17]:
        k = p - 1
        # Check P_d(k) == (-1)^d * C(k, d)
        for d in range(k + 1):
            assert eberlein_P(k, d, k) == ((-1) ** d) * math.comb(k, d)
        ns = [n_j_closed(k, j) for j in range(k + 1)]
        ms = [m_j_closed(k, j) for j in range(k + 1)]
        for r in [1, 2, 3, k + 1]:
            a = [ns[k - d] + (r - 1) * ms[k - d] for d in range(k + 1)]
            size_U = r * catalan(k)
            ap = [sum(hahn_Q(k, i, d) * a[d] for d in range(k + 1)) / size_U for i in range(k + 1)]
            expected = [Fraction(1)] + [Fraction(0)] * (k - 1) + [Fraction(k + 1 - r, r)]
            assert ap == expected
        # Krein parameters q^l_{k,k}
        N = math.comb(2 * k, k)
        qs = []
        for ell in range(k + 1):
            f_ell = math.comb(2 * k, ell) - (math.comb(2 * k, ell - 1) if ell > 0 else 0)
            val = sum((math.comb(k, d) ** 2) * (hahn_Q(k, k, d) ** 2) * hahn_Q(k, ell, d) for d in range(k + 1))
            val /= (N * f_ell)
            qs.append(val)
        nonzero_l = [ell for ell, x in enumerate(qs) if x != 0]
        assert nonzero_l == list(range(0, k + 1, 2))
        assert all(qs[ell] > 0 for ell in nonzero_l)
        print(f"  p={p:2d} (k={k:2d}): dual dist = (1,0,...,0,(k+1-r)/r) EXACT | q^l_{{k,k}}>0 at even l={nonzero_l}, q^k_{{k,k}}={qs[k]}")

    # Delsarte LP for distance-2 codes (a_1 = 0) in J(2k, k)
    print("  Delsarte LP upper bound on independent sets (a_1 = 0) in J(2k, k):")
    for p in [3, 5, 7, 11, 13]:
        k = p - 1
        c = -np.ones(k - 1)
        A_ub = np.zeros((k, k - 1))
        b_ub = np.zeros(k)
        for i in range(1, k + 1):
            b_ub[i - 1] = float(hahn_Q(k, i, 0))
            for idx, d in enumerate(range(2, k + 1)):
                A_ub[i - 1, idx] = -float(hahn_Q(k, i, d))
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
        assert res.success
        bound = 1.0 - res.fun
        ck = catalan(k)
        assert abs(bound - ck) < 1e-6 * ck
        print(f"    p={p:2d} (k={k:2d}): Delsarte LP = {bound:10.3f}, C_k = {ck:7d}, rel_gap = {abs(bound - ck)/ck:.2e}")

    return {"section2_ok": True}


# =============================================================================
# Section 3: Disjointness Graphs, A_{2k}-Bipartiteness, O^+(6,2), G_12, M_12
# =============================================================================

def verify_bijection_lemma(k: int, d1: tuple[int, ...], d2: tuple[int, ...]) -> None:
    """Verify Perfect-Matching Bijection Lemma between two disjoint S(k-1, k, 2k)'s."""
    full_mask = (1 << (2 * k)) - 1
    s2 = set(d2)
    assert set(d1).isdisjoint(s2)
    for A in d1:
        pts_A = [i for i in range(2 * k) if (A >> i) & 1]
        pts_bar = [i for i in range(2 * k) if not ((A >> i) & 1)]
        img = []
        for x in pts_A:
            base = A ^ (1 << x)
            hits = [y for y in pts_bar if (base | (1 << y)) in s2]
            assert len(hits) == 1
            img.append(hits[0])
        assert sorted(img) == pts_bar
        # Check complement inversion
        Abar = full_mask ^ A
        for x, y in zip(pts_A, img):
            assert ((Abar ^ (1 << y)) | (1 << x)) in s2


def verify_universal_small_perm_overlap(k: int, design: tuple[int, ...]) -> None:
    """Verify |tau(D) cap D| = 2*lambda_2 for transpositions and 2*lambda_3 for 3-cycles."""
    v = 2 * k
    lam2 = math.comb(2 * k - 2, k - 2) // (k + 1)
    lam3 = math.comb(2 * k - 3, k - 3) // (k + 1)
    dset = set(design)
    # Test all transpositions (0, j)
    for j in range(1, v):
        perm = list(range(v))
        perm[0], perm[j] = perm[j], perm[0]
        img = apply_perm_design(perm, design)
        assert len(dset.intersection(img)) == 2 * lam2
    # Test sample 3-cycles (0, 1, j)
    for j in range(2, v):
        perm = list(range(v))
        perm[0], perm[1], perm[j] = perm[1], perm[j], perm[0]
        img = apply_perm_design(perm, design)
        assert len(dset.intersection(img)) == 2 * lam3


def run_section_3() -> dict:
    print("\n" + "=" * 78)
    print("SECTION 3: Disjointness Graphs & Alternating-Group Bipartiteness")
    print("=" * 78)

    # --- 3A. k=2: S(1, 2, 4) (Positive control: LS(1,2,4) EXISTS!) ---
    base_s124 = tuple(sorted([0b0011, 0b1100]))
    copies_4 = {}
    for p in itertools.permutations(range(4)):
        img = apply_perm_design(p, base_s124)
        copies_4.setdefault(img, set()).add(perm_sign(p))
    assert len(copies_4) == 3
    assert all(len(v) == 2 for v in copies_4.values())  # Aut = D_4 NOT <= A_4!
    c4_list = [set(d) for d in copies_4]
    assert all(c4_list[i].isdisjoint(c4_list[j]) for i in range(3) for j in range(i + 1, 3))
    print("  [k=2] S(1,2,4): 3 copies, Aut=D_4 not<= A_4 (1 A_4-orbit), disjoint graph = K_3, omega = 3 = p (LS EXISTS).")

    # --- 3B. k=4: S(3, 4, 8) / Extended Hamming H_8 / O^+(6,2) ---
    base_s348 = tuple(sorted(
        sum(1 << x for x in comb)
        for comb in itertools.combinations(range(8), 4)
        if (comb[0] ^ comb[1] ^ comb[2] ^ comb[3]) == 0
    ))
    assert len(base_s348) == 14
    s348_signs: dict[tuple[int, ...], set[int]] = {}
    for p in itertools.permutations(range(8)):
        img = apply_perm_design(p, base_s348)
        s348_signs.setdefault(img, set()).add(perm_sign(p))
    assert len(s348_signs) == 30
    assert all(len(v) == 1 for v in s348_signs.values())
    s348_par = {d: next(iter(v)) for d, v in s348_signs.items()}
    assert Counter(s348_par.values()) == Counter({1: 15, -1: 15})

    b8 = set(base_s348)
    b8_code = b8 | {0, 255}
    by_par8 = {1: Counter(), -1: Counter()}
    disj8 = []
    for d, sgn in s348_par.items():
        inter = len(b8.intersection(d))
        by_par8[sgn][inter] += 1
        # Verify O^+(6,2) hyperbolic quadric theorem:
        # dim((C1 cap C2)/<1>) = log2(|C1 cap C2|) - 1 === 1 (mod 2) iff same family (sgn == +1)!
        code_inter = len(b8_code & (set(d) | {0, 255}))
        dim_quot = code_inter.bit_length() - 2
        assert (1 << (dim_quot + 1)) == code_inter
        assert (dim_quot % 2 == 1) == (sgn == 1)
        if inter == 0:
            disj8.append(d)

    assert by_par8[1] == Counter({2: 14, 14: 1})
    assert by_par8[-1] == Counter({0: 8, 6: 7})
    # Verify disjointness graph on all 30 copies is 8-regular bipartite (0 triangles)
    d8_list = list(s348_par.keys())
    same_edges_8 = 0
    opp_edges_8 = 0
    for i in range(30):
        for j in range(i + 1, 30):
            if set(d8_list[i]).isdisjoint(d8_list[j]):
                if s348_par[d8_list[i]] == s348_par[d8_list[j]]:
                    same_edges_8 += 1
                else:
                    opp_edges_8 += 1
    assert same_edges_8 == 0 and opp_edges_8 == 120
    # Verify contraction to S(2,3,7) Fano planes preserves exact 30-vertex bipartite graph
    fano_list = [frozenset(m & 0x7F for m in d if (m >> 7) & 1) for d in d8_list]
    assert len(set(fano_list)) == 30
    assert all(fano_list[i].isdisjoint(fano_list[j]) == set(d8_list[i]).isdisjoint(d8_list[j])
               for i in range(30) for j in range(i + 1, 30))
    # Verify bijection lemma & transposition/3-cycle formula on S(3,4,8)
    verify_bijection_lemma(4, base_s348, disj8[0])
    verify_universal_small_perm_overlap(4, base_s348)
    print("  [k=4] S(3,4,8) & S(2,3,7): 30 copies, Aut=AGL(3,2)<=A_8 (15+15 split),")
    print(f"        same-orbit={dict(sorted(by_par8[1].items()))}, opp-orbit={dict(sorted(by_par8[-1].items()))},")
    print("        O^+(6,2) dim-parity VERIFIED, 8-regular BIPARTITE (120 edges, 0 triangles, omega=2 < 5).")

    # --- 3C. k=6: W_12 = S(5, 6, 12) / Extended Ternary Golay Code G_12 & W_11 ---
    A_golay = np.array([
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, 2, 2, 1],
        [1, 1, 0, 1, 2, 2],
        [1, 2, 1, 0, 1, 2],
        [1, 2, 2, 1, 0, 1],
        [1, 1, 2, 2, 1, 0],
    ], dtype=int)
    G_golay = np.hstack([np.eye(6, dtype=int), A_golay])
    assert np.all((G_golay @ G_golay.T) % 3 == 0)

    cws_g12 = set()
    w12_supports = set()
    for coeffs in itertools.product(range(3), repeat=6):
        cw = tuple((np.array(coeffs) @ G_golay) % 3)
        cws_g12.add(cw)
        if sum(x != 0 for x in cw) == 6:
            w12_supports.add(sum(1 << i for i in range(12) if cw[i] != 0))
    base_w12 = tuple(sorted(w12_supports))
    assert len(base_w12) == 132

    # Verify S(5, 6, 12) exact cover of all 792 5-subsets
    five_cov = Counter()
    for m in base_w12:
        pts = [i for i in range(12) if (m >> i) & 1]
        for c5 in itertools.combinations(pts, 5):
            five_cov[c5] += 1
    assert len(five_cov) == 792 and all(v == 1 for v in five_cov.values())

    # Enumerate ALL 5,040 copies of W_12 via BFS with S_12 generators
    gens12 = [
        (tuple([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), -1),
        (tuple([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]), -1),
    ]
    gmaps12 = []
    for gperm, sgn in gens12:
        mp = [0] * 4096
        for m in range(4096):
            nm = 0
            for i in range(12):
                if (m >> i) & 1:
                    nm |= 1 << gperm[i]
            mp[m] = nm
        gmaps12.append((gperm, mp, sgn))

    id12 = tuple(range(12))
    vis12: dict[tuple[int, ...], tuple[int, tuple[int, ...]]] = {base_w12: (1, id12)}
    q12 = deque([base_w12])
    conflict12 = False
    while q12:
        cur = q12.popleft()
        cs, cp = vis12[cur]
        for gperm, mp, sgn in gmaps12:
            nxt = tuple(sorted(mp[m] for m in cur))
            ns = cs * sgn
            if nxt not in vis12:
                vis12[nxt] = (ns, compose_perm(gperm, cp))
                q12.append(nxt)
            elif vis12[nxt][0] != ns:
                conflict12 = True

    assert len(vis12) == 5040 and not conflict12
    assert Counter(s for s, _ in vis12.values()) == Counter({1: 2520, -1: 2520})

    b12 = set(base_w12)
    by_par12 = {1: Counter(), -1: Counter()}
    disj12 = []
    class_rep12 = {}
    for d, (sgn, rep_p) in vis12.items():
        inter = len(b12.intersection(d))
        by_par12[sgn][inter] += 1
        class_rep12.setdefault((sgn, inter), (d, rep_p))
        if inter == 0:
            disj12.append((d, sgn, rep_p))

    assert by_par12[1] == Counter({12: 1584, 24: 440, 36: 495, 132: 1})
    assert by_par12[-1] == Counter({0: 144, 12: 990, 24: 1320, 60: 66})
    assert len(disj12) == 144 and all(sgn == -1 for _, sgn, _ in disj12)

    # Verify ZERO triangles containing base_w12 (and by S_12 transitivity, ZERO triangles anywhere!)
    disj12_sets = [set(d) for d, _, _ in disj12]
    pair_inters_12 = Counter()
    for i in range(144):
        for j in range(i + 1, 144):
            pair_inters_12[len(disj12_sets[i].intersection(disj12_sets[j]))] += 1
    assert pair_inters_12[0] == 0
    assert pair_inters_12 == Counter({12: 6336, 36: 3960})

    # Verify O^+(12, 3) dimension parity of G_12 cap p(G_12) for all 8 double-coset classes
    for (sgn, inter), (_, rep_p) in sorted(class_rep12.items()):
        ip = inv_perm(rep_p)
        p_cws = {tuple(cw[ip[j]] for j in range(12)) for cw in cws_g12}
        common = cws_g12 & p_cws
        dim_f3 = round(math.log(len(common), 3))
        assert 3 ** dim_f3 == len(common)
        assert (dim_f3 % 2 == 0) == (sgn == 1)  # m=6 even in O^+(12, 3)!

    # Verify Paley PGL(2, 11) construction of a disjoint W_12 pair!
    # Points: 0..10 in F_11 and 11 = inf. Quadratic residues + inf = {11, 1, 3, 4, 5, 9}
    def psl2_11_orbit(seed_pts):
        blocks = set()
        for a in range(11):
            for b in range(11):
                for c in range(11):
                    for d in range(11):
                        det = (a * d - b * c) % 11
                        # Squares in F_11: {1, 3, 4, 5, 9}
                        if det not in (1, 3, 4, 5, 9):
                            continue
                        img = []
                        for x in seed_pts:
                            if x == 11:
                                val = 11 if c == 0 else (a * pow(c, -1, 11)) % 11
                            else:
                                den = (c * x + d) % 11
                                val = 11 if den == 0 else ((a * x + b) * pow(den, -1, 11)) % 11
                            img.append(val)
                        blocks.add(sum(1 << i for i in img))
        return tuple(sorted(blocks))

    paley_plus = psl2_11_orbit([11, 1, 3, 4, 5, 9])
    # Odd involution x -> -x mod 11 (fixes 0 and 11; 5 transpositions => sign -1)
    neg_perm = tuple([0] + [(11 - x) % 11 for x in range(1, 11)] + [11])
    assert perm_sign(neg_perm) == -1
    paley_minus = apply_perm_design(neg_perm, paley_plus)
    assert len(paley_plus) == 132 and len(paley_minus) == 132
    assert set(paley_plus).isdisjoint(paley_minus)
    verify_bijection_lemma(6, paley_plus, paley_minus)
    verify_universal_small_perm_overlap(6, base_w12)

    # Verify W_11 = S(4, 5, 11) has exact same 144-regular bipartite structure on 5,040 copies
    w11_set_map = {}
    for d, (sgn, _) in vis12.items():
        w11 = tuple(sorted(m & 0x7FF for m in d if (m >> 11) & 1))
        assert len(w11) == 66
        w11_set_map[w11] = sgn
    assert len(w11_set_map) == 5040
    base_w11 = tuple(sorted(m & 0x7FF for m in base_w12 if (m >> 11) & 1))
    b11 = set(base_w11)
    by_par11 = {1: Counter(), -1: Counter()}
    for d, sgn in w11_set_map.items():
        by_par11[sgn][len(b11.intersection(d))] += 1
    assert by_par11[1] == Counter({6: 1584, 12: 440, 18: 495, 66: 1})
    assert by_par11[-1] == Counter({0: 144, 6: 990, 12: 1320, 30: 66})

    print("  [k=6] W_12 = S(5,6,12): 5,040 copies, Aut=M_12<=A_12 (2520+2520 split),")
    print(f"        same-orbit={dict(sorted(by_par12[1].items()))}, opp-orbit={dict(sorted(by_par12[-1].items()))},")
    print("        144-regular BIPARTITE (0 triangles, omega=2 < 7); Paley PGL(2,11) pair & W_11 VERIFIED.")

    # --- 3D. Contrast Case: S(3, 4, 10) (double contraction of W_12, D(3,4,10) = 5 < 7) ---
    F9 = [(a, b) for a in range(3) for b in range(3)]
    def f9_add(x, y): return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
    def f9_mul(x, y): return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    def f9_inv(x):
        n = (x[0] * x[0] + x[1] * x[1]) % 3
        ni = 1 if n == 1 else 2
        return ((x[0] * ni) % 3, (-x[1] * ni) % 3)
    pts10 = F9 + ["inf"]
    pidx10 = {pt: i for i, pt in enumerate(pts10)}
    base_circ = [(0, 0), (1, 0), (2, 0), "inf"]
    blk10 = set()
    for a in F9:
        for b in F9:
            for c in F9:
                for d in F9:
                    bc = f9_mul(b, c)
                    det = f9_add(f9_mul(a, d), ((-bc[0]) % 3, (-bc[1]) % 3))
                    if det == (0, 0):
                        continue
                    img = []
                    for x in base_circ:
                        if x == "inf":
                            val = "inf" if c == (0, 0) else f9_mul(a, f9_inv(c))
                        else:
                            den = f9_add(f9_mul(c, x), d)
                            val = "inf" if den == (0, 0) else f9_mul(f9_add(f9_mul(a, x), b), f9_inv(den))
                        img.append(pidx10[val])
                    blk10.add(sum(1 << i for i in img))
    base_s3410 = tuple(sorted(blk10))
    assert len(base_s3410) == 30

    gens10 = [
        ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9], -1),
        ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0], -1),
    ]
    gmaps10 = []
    for gperm, sgn in gens10:
        mp = [0] * 1024
        for m in range(1024):
            nm = 0
            for i in range(10):
                if (m >> i) & 1:
                    nm |= 1 << gperm[i]
            mp[m] = nm
        gmaps10.append((mp, sgn))

    vis10 = {base_s3410: 1}
    q10 = deque([base_s3410])
    conflict10 = False
    while q10:
        cur = q10.popleft()
        cs = vis10[cur]
        for mp, sgn in gmaps10:
            nxt = tuple(sorted(mp[m] for m in cur))
            if nxt not in vis10:
                vis10[nxt] = cs * sgn
                q10.append(nxt)
            elif vis10[nxt] != cs * sgn:
                conflict10 = True
    assert len(vis10) == 2520 and conflict10  # Aut = PGammaL(2,9) NOT <= A_10!

    b10 = set(base_s3410)
    disj10 = [set(d) for d in vis10 if b10.isdisjoint(d)]
    assert len(disj10) == 144
    # Build adjacency among the 144 disjoint neighbors of base_s3410 and find exact max clique!
    adj10 = [0] * 144
    edges10 = 0
    for i in range(144):
        for j in range(i + 1, 144):
            if disj10[i].isdisjoint(disj10[j]):
                adj10[i] |= 1 << j
                adj10[j] |= 1 << i
                edges10 += 1
    assert edges10 == 576

    # Exact Bron-Kerbosch / branch-and-bound max clique on 144-vertex sparse graph (deg=8)
    best_clique = 0
    def popcount(x: int) -> int:
        return bin(x).count("1")

    def bk(r_size: int, p_mask: int):
        nonlocal best_clique
        if p_mask == 0:
            if r_size > best_clique:
                best_clique = r_size
            return
        if r_size + popcount(p_mask) <= best_clique:
            return
        m = p_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            bk(r_size + 1, p_mask & adj10[v])
            p_mask ^= lsb
            if r_size + popcount(p_mask) <= best_clique:
                return

    bk(0, (1 << 144) - 1)
    omega_s3410 = 1 + best_clique
    assert omega_s3410 == 5
    print(f"  [contrast] S(3,4,10): 2,520 copies, Aut=PGammaL(2,9) not<= A_10 (1 A_10-orbit),")
    print(f"             144 disjoint neighbors, 576 triangles, EXACT omega = {omega_s3410} < 7 (Kramer-Mesner 1974).")

    return {
        "omega_s124": 3,
        "omega_s348": 2,
        "omega_w12": 2,
        "omega_w11": 2,
        "omega_s3410": omega_s3410,
    }


# =============================================================================
# Section 4: Wilson's Diagonal Form & Modular q-Rank Theorem
# =============================================================================

def wilson_rank_mod_q(t: int, k: int, v: int, q: int) -> int:
    assert t <= k <= v - t
    rank = 0
    for i in range(t + 1):
        diag_entry = math.comb(k - i, t - i)
        mult = math.comb(v, i) - (math.comb(v, i - 1) if i > 0 else 0)
        if diag_entry % q != 0:
            rank += mult
    return rank


def wilson_z_solvable(t: int, k: int, v: int) -> bool:
    return all(math.comb(v - i, t - i) % math.comb(k - i, t - i) == 0 for i in range(t + 1))


def direct_rank_mod_q(t: int, k: int, v: int, q: int) -> int:
    t_sets = list(itertools.combinations(range(v), t))
    k_sets = list(itertools.combinations(range(v), k))
    t_idx = {s: i for i, s in enumerate(t_sets)}
    M = np.zeros((len(t_sets), len(k_sets)), dtype=int)
    for j, ks in enumerate(k_sets):
        for ts in itertools.combinations(ks, t):
            M[t_idx[ts], j] = 1
    M %= q
    nrows, ncols = M.shape
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i, c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), q - 2, q)
        M[r] = (M[r] * inv) % q
        for i in range(r + 1, nrows):
            if M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % q
        r += 1
    return r


def run_section_4() -> dict:
    print("\n" + "=" * 78)
    print("SECTION 4: Wilson's Diagonal Form & Modular q-Rank Theorem")
    print("=" * 78)
    for (t, k, v) in [(2, 3, 7), (3, 4, 8), (4, 5, 9)]:
        for q in [2, 3, 5]:
            assert direct_rank_mod_q(t, k, v, q) == wilson_rank_mod_q(t, k, v, q)
    print("  Direct Gaussian elimination over F_2, F_3, F_5 matches Wilson's formula 100% on (2,3,7), (3,4,8), (4,5,9).")

    print("  W_{k-1, k}(2k) ranks:")
    for p in [5, 7, 11, 13, 17, 19]:
        k = p - 1
        rows = math.comb(2 * k, k - 1)
        r2 = wilson_rank_mod_q(k - 1, k, 2 * k, 2)
        r3 = wilson_rank_mod_q(k - 1, k, 2 * k, 3)
        rp = wilson_rank_mod_q(k - 1, k, 2 * k, p)
        assert rp == rows and wilson_z_solvable(k - 1, k, 2 * k)
        print(f"    p={p:2d} S({k-1:2d},{k:2d},{2*k:2d}): rows={rows:11d}, rk_F2={r2:11d}, rk_F3={r3:11d}, rk_Fp=FULL, Z-solv=True")

    print("  Derived W_{4, 5}(p+4) ranks:")
    for p in [5, 7, 11, 13, 17, 19]:
        v = p + 4
        rows = math.comb(v, 4)
        r2 = wilson_rank_mod_q(4, 5, v, 2)
        r3 = wilson_rank_mod_q(4, 5, v, 3)
        r5 = wilson_rank_mod_q(4, 5, v, 5)
        rp = wilson_rank_mod_q(4, 5, v, p)
        z_ok = wilson_z_solvable(4, 5, v)
        assert z_ok == (p >= 7)
        print(f"    p={p:2d} S(4,5,{v:2d}): rows={rows:5d}, rk_F2={r2:5d}, rk_F3={r3:5d}, rk_F5={r5:5d}, rk_Fp={rp:5d}, Z-solv={z_ok}")

    return {"section4_ok": True}


# =============================================================================
# Section 5: Exact 3-Way Intersection Systems (Single-Design & 3-Design)
# =============================================================================

def rref_exact(eqs: list[list[Fraction]], rhs: list[Fraction]):
    nvars = len(eqs[0])
    M = [row + [r] for row, r in zip(eqs, rhs)]
    nrows = len(M)
    r = 0
    piv_cols = []
    for col in range(nvars):
        piv = None
        for i in range(r, nrows):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][col]
        M[r] = [x * inv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(nvars + 1)]
        piv_cols.append(col)
        r += 1
    inconsistent = any(all(M[i][j] == 0 for j in range(nvars)) and M[i][nvars] != 0 for i in range(nrows))
    return inconsistent, piv_cols, M


def run_section_5() -> dict:
    print("\n" + "=" * 78)
    print("SECTION 5: Exact 3-Way Intersection Systems (Single & 3-Disjoint Designs)")
    print("=" * 78)

    # 5A. (A1 in C1, A2 in C2, |A1 cap A2|=k-1) against C3
    print("  5A. Three disjoint designs: (A1 in C1, A2 in C2, |A1 cap A2|=k-1) vs C3:")
    for p in [5, 7, 11, 13, 17, 19, 23]:
        k = p - 1
        vlist = [(a, b, c) for a in range(k) for b in (0, 1) for c in (0, 1)]
        vidx = {v: i for i, v in enumerate(vlist)}
        nvars = len(vlist)
        eqs, rhs = [], []
        for b0 in (0, 1):
            for c0 in (0, 1):
                for s0 in range(k):
                    s = s0 + b0 + c0
                    if s <= k - 1:
                        lam_s = math.comb(2 * k - s, k - s) // (k + 1)
                        row = [Fraction(0)] * nvars
                        for (a, b, c), idx in vidx.items():
                            if a >= s0 and b >= b0 and c >= c0:
                                row[idx] = Fraction(math.comb(a, s0))
                        eqs.append(row)
                        rhs.append(Fraction(math.comb(k - 1, s0) * lam_s))
        fixed = {
            (k - 1, 1, 1): 0, (0, 0, 0): 0,
            (k - 1, 1, 0): 0, (0, 0, 1): 0,
            (k - 1, 0, 1): 0, (0, 1, 0): 0,
            (k - 1, 0, 0): 1, (0, 1, 1): 1,
        }
        for key, val in fixed.items():
            row = [Fraction(0)] * nvars
            row[vidx[key]] = Fraction(1)
            eqs.append(row)
            rhs.append(Fraction(val))
        for (a, b, c), idx in vidx.items():
            comp = (k - 1 - a, 1 - b, 1 - c)
            if comp > (a, b, c):
                row = [Fraction(0)] * nvars
                row[idx] = Fraction(1)
                row[vidx[comp]] = Fraction(-1)
                eqs.append(row)
                rhs.append(Fraction(0))
        inc, pc, M = rref_exact(eqs, rhs)
        assert not inc and len(pc) == nvars
        sol = {vlist[pc[i]]: M[i][nvars] for i in range(nvars)}
        assert all(v.denominator == 1 and v >= 0 for v in sol.values())
        assert sol[(1, 1, 1)] == math.comb(k - 2, 2)
        print(f"    p={p:2d} (k={k:2d}): UNIQUE nonnegative integral sol; t(1,1,1)=C(k-2,2)={int(sol[(1,1,1)])}, t(k-2,1,1)=1")

    # 5B. Single design: (A1, A2 in C1, |A1 cap A2|=k-2) vs C1
    print("  5B. Single design: (A1, A2 in C1, |A1 cap A2|=k-2) vs C1:")
    for p in [5, 7, 11, 13, 17, 19, 23]:
        k = p - 1
        vlist = [(a, b, c) for a in range(k - 1) for b in range(3) for c in range(3)]
        vidx = {v: i for i, v in enumerate(vlist)}
        nvars = len(vlist)
        eqs, rhs = [], []
        for b0 in range(3):
            for c0 in range(3):
                for s0 in range(k - 1):
                    s = s0 + b0 + c0
                    if s <= k - 1:
                        lam_s = math.comb(2 * k - s, k - s) // (k + 1)
                        row = [Fraction(0)] * nvars
                        for (a, b, c), idx in vidx.items():
                            if a >= s0 and b >= b0 and c >= c0:
                                row[idx] = Fraction(math.comb(a, s0) * math.comb(b, b0) * math.comb(c, c0))
                        eqs.append(row)
                        rhs.append(Fraction(math.comb(k - 2, s0) * math.comb(2, b0) * math.comb(2, c0) * lam_s))
        for (a, b, c), idx in vidx.items():
            if a + b + c < 2 or a + b + c > k:
                row = [Fraction(0)] * nvars
                row[idx] = Fraction(1)
                eqs.append(row)
                rhs.append(Fraction(0))
        for (a, b, c), idx in vidx.items():
            comp = (k - 2 - a, 2 - b, 2 - c)
            if comp > (a, b, c):
                row = [Fraction(0)] * nvars
                row[idx] = Fraction(1)
                row[vidx[comp]] = Fraction(-1)
                eqs.append(row)
                rhs.append(Fraction(0))
        fixed = {(k - 2, 2, 0): 1, (k - 2, 0, 2): 1}
        for (a, b, c) in vlist:
            if a + b in (1, k - 1) or a + c in (1, k - 1):
                fixed[(a, b, c)] = 0
        for key, val in fixed.items():
            row = [Fraction(0)] * nvars
            row[vidx[key]] = Fraction(1)
            eqs.append(row)
            rhs.append(Fraction(val))
        inc, pc, M = rref_exact(eqs, rhs)
        assert not inc and len(pc) == nvars
        sol = {vlist[pc[i]]: M[i][nvars] for i in range(nvars)}
        assert all(v.denominator == 1 and v >= 0 for v in sol.values())
        assert sol[(k - 2, 0, 0)] == (k - 2) // 2 and sol[(k - 3, 1, 1)] == 4 * (k - 2)
        print(f"    p={p:2d} (k={k:2d}): UNIQUE nonnegative integral sol; t(k-2,0,0)={int(sol[(k-2,0,0)])}, t(k-3,1,1)={int(sol[(k-3,1,1)])}")

    return {"section5_ok": True}


def main() -> None:
    r1 = run_section_1()
    r2 = run_section_2()
    r3 = run_section_3()
    r4 = run_section_4()
    r5 = run_section_5()
    assert r1["section1_ok"] and r2["section2_ok"] and r4["section4_ok"] and r5["section5_ok"]
    assert r3 == {"omega_s124": 3, "omega_s348": 2, "omega_w12": 2, "omega_w11": 2, "omega_s3410": 5}
    print("\nALL ALGEBRAIC OBSTRUCTION COMPUTATIONS & ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
