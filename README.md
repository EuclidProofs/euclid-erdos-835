# Euclid Erdős #835

Machine-checked **pure Lean 4** formalization (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms, `warningAsError = true`), algebraic combinatorics obstruction analysis, and exact Kramer–Mesner computational search for **Erdős Problem #835**.

## Problem Statement

> **Erdős Problem #835.** Does there exist an integer $k > 2$ such that the $k$-element subsets of $\{1, \dots, 2k\}$ can be $(k+1)$-colored so that every $(k+1)$-element subset contains $k$-subsets of all $k+1$ colors?

For $k = 2$, the answer is **yes**: partition the $\binom{4}{2} = 6$ pairs of $\{1,2,3,4\}$ into the 3 complementary pairs $\{\{1,2\},\{3,4\}\}$, $\{\{1,3\},\{2,4\}\}$, $\{\{1,4\},\{2,3\}\}$; every $3$-subset sees all $3$ colors.

Equivalently (both proved formally in `Erdos835/Structure.lean`):
1. **Johnson graph chromatic number:** $\chi(J(2k, k)) = k + 1$ (every $(k+1)$-subset forms a $(k+1)$-clique in $J(2k, k)$).
2. **Large Set of Steiner systems:** Passing to complements in $\{1,\dots,2k\}$, an Erdős #835 coloring exists if and only if there exists a **Large Set** $LS(k-1, k, 2k)$ — a partition of all $\binom{2k}{k}$ $k$-subsets into $k+1$ pairwise disjoint Steiner systems $S(k-1, k, 2k)$.

---

## Status of Known Cases ($k \le 16$)

| $k$ | $p = k+1$ | Status | Mechanism / Reference | Verification in this Repo |
|---:|---:|---|---|---|
| $2$ | $3$ | **Exists** | Complementary pair coloring; $LS(1,2,4)$ | **Lean 4 kernel** (`erdos835_k2_exists`) |
| $3,5,7,8,9,11,13,14,15$ | composite | **False** | Primality theorem: $S(k-1,k,2k) \implies k+1$ prime (Kummer / Ma–Tang) | **Lean 4 kernel** (`erdos835_implies_prime` & corollaries) |
| $4$ | $5$ | **False** | Contraction to $LS(2,3,7)$; $\max$ disjoint $S(2,3,7)$ is $2 < 5$ (Cayley 1850) | **Lean 4 kernel, unconditional** (`erdos835_k4_false`) |
| $6$ | $7$ | **False** | $W_{12} = S(5,6,12)$ exists, unique (Witt 1938), $\max$ disjoint copies $= 2 < 7$ (Kramer–Mesner 1974) | **Lean 4 kernel**: constructive `w12_is_steiner`, `no_three_disjoint_w12_isomorphic`, and `erdos835_k6_false_of_w12_unique` (explicit Witt uniqueness hypothesis); plus exhaustive 5,040-copy audit in Python |
| $10$ | $11$ | **False** | No $S(4,5,15)$ exists (Mendelsohn–Hung 1972), ruling out $S(9,10,20)$ via 5-fold contraction | Literature (cited; contraction theorem proved in Lean 4) |
| $12$ | $13$ | **False** | No $S(4,5,17)$ exists (Östergård–Pottonen 2008), ruling out $S(11,12,24)$ via 7-fold contraction | Literature (cited; contraction theorem proved in Lean 4) |
| **$16$** | **$17$** | **First Open Case** | 11-fold contraction requires $S(4,5,21)$ (`1,197` 5-blocks) and 12-fold requires $LS(3,4,20)$ — **both open** | **Exact KM search across 82 groups** (75/82 proven infeasible, 0 found) + algebraic obstruction analysis |

---

## Repository Layout

```text
.
├── lean_project/
│   ├── lean-toolchain          # leanprover/lean4-nightly:nightly-2026-11-17
│   ├── lakefile.toml           # pure Lean 4 core (zero Mathlib), warningAsError = true
│   ├── Erdos835.lean           # umbrella module importing all 5 Lean files
│   └── Erdos835/
│       ├── Defs.lean           # Subset, KSubset, kSubsets, choose, Prime, IsErdos835Coloring, IsSteiner, IsLargeSet
│       ├── Structure.lean      # k=2 existence, Johnson & Large-Set equivalences, contraction, double-counting divisibility
│       ├── Primality.lean      # Kummer / Ma–Tang primality theorem (all k ≥ 1) + composite corollaries
│       ├── CaseK4.lean         # Unconditional disproof ¬ Erdos835Exists 4 via Cayley's 30 Fano planes & A_7 parity
│       └── CaseK6.lean         # Constructive W_12 from ternary Golay code, M_12 Schreier chain, Kramer–Mesner ω=2
├── research/
│   ├── algebraic_obstructions.py   # Exact symbolic/combinatorial obstruction verification suite
│   ├── OBSTRUCTION_REPORT.md       # Algebraic combinatorics & obstruction research memo
│   ├── kramer_mesner_s4521.py      # Exact Kramer–Mesner + HiGHS MILP/LP search for S(4,5,21) + positive controls
│   ├── s4521_results.json          # Structured exact search results (82 groups + 4 positive controls)
│   └── S4521_SEARCH_REPORT.md      # Computational frontier report for S(4,5,21)
├── tests/
│   └── test_erdos835.py            # Independent formal-methods & mathematical QA audit suite
└── README.md
```

---

## 1. Pure Lean 4 Formalization (`lean_project/`)

Built directly on Lean 4 core (`leanprover/lean4-nightly:nightly-2026-11-17`) with `warningAsError = true`, **zero Mathlib dependencies**, **zero `sorry` / `admit` / custom axioms**, and **zero `native_decide`** (so `Lean.trustCompiler` never appears). Every audited theorem depends strictly on Lean's core axioms `[propext, Classical.choice, Quot.sound]`.

### Key Verified Theorems

- **`Erdos835/Defs.lean`**
  - Inductive length-indexed `Subset n`, `KSubset n k`, canonical duplicate-free enumeration `kSubsets n k` (`kSubsets_length`, `kSubsets_nodup`, `kSubsets_mem`) with decidable quantifiers.
  - `IsErdos835Coloring`, `Erdos835Exists`, `IsSteiner`, `IsLargeSetColoring`, `IsLargeSet`, `IsJohnsonAdjacent`, `IsJohnsonProperColoring`.
- **`Erdos835/Structure.lean`**
  - `erdos835_k2_exists : Erdos835Exists 2` — constructive kernel-checked 3-coloring on `Fin 4`.
  - `erdos835_iff_johnsonProper` — `IsErdos835Coloring k c ↔ IsJohnsonProperColoring k c`.
  - `erdos835_iff_steiner_compl` & `erdos835_iff_largeSet` — complement bijection with `IsLargeSet (k - 1) k (2 * k)` for all $k \ge 1$.
  - `steiner_contract`, `largeSet_contract`, `erdos835_contract` — one-point and iterated $s$-point contraction: `Erdos835Exists k → IsLargeSet (k - 1 - s) (k - s) (2 * k - s)` for all $0 \le s \le k - 1$.
  - `steiner_card_mul_choose`, `steiner_divisibility`, `erdos835_divisibility` — double-counting block count $|B| \binom{k}{t} = \binom{v}{t}$ and replication divisibility $(k + 1) \mid \binom{k + r}{r}$ for all $1 \le r \le k$.
- **`Erdos835/Primality.lean`**
  - `steiner_implies_prime` & `erdos835_implies_prime (k : Nat) (hk : k ≥ 3) (h : Erdos835Exists k) : Nat.Prime (k + 1)` — self-contained elementary proof via the rising-product identity $p! \binom{k+p}{p} = (k+1)\prod_{i=1}^{p-1}(k+1+i)$ and Euclid's lemma (ruling out every composite $k+1$, with explicit corollaries `erdos835_k3_false`, ..., `erdos835_k15_false`).
- **`Erdos835/CaseK4.lean`** (unconditional disproof of $k = 4$)
  - `CaseK4.steiner237_eq_canonical` — structural proof that every `IsSteiner 2 3 7 B` on `Fin 7` is one of the 30 canonical Fano planes (`allFanoParams_length : allFanoParams.length = 30`).
  - `CaseK4.fano_disjoint_opp_sign` — kernel-verified over all $30 \times 30$ pairs that any two disjoint Fano planes have opposite permutation parity in $S_7 / A_7$.
  - `CaseK4.no_three_disjoint_steiner_2_3_7` (Cayley 1850) & `CaseK4.not_isLargeSet_2_3_7 : ¬ IsLargeSet 2 3 7`.
  - **`erdos835_k4_false : ¬ Erdos835Exists 4`** (via `erdos835_contract 4 1` + `not_isLargeSet_2_3_7`).
- **`Erdos835/CaseK6.lean`** (constructive $W_{12}$ and Kramer–Mesner parity obstruction for $k = 6$)
  - `CaseK6.golay_min_distance_and_w12` & `CaseK6.w12_block_count` — kernel verification over all $3^6 = 729$ codewords of the extended ternary Golay code $\mathcal{G}_{12}/\mathbb{F}_3$ yielding $132$ weight-6 supports (`w12Table`).
  - `CaseK6.w12_is_steiner : IsSteiner 5 6 12 w12Design` — pure kernel verification over all $4{,}096$ subsets of `Fin 12` (showing constructively why $k = 6$ is not obstructed by single-design nonexistence).
  - `CaseK6.w12_two_disjoint_exist` — explicit odd permutation `tau0` witnessing two disjoint copies of $W_{12}$ ($D(5,6,12) \ge 2$).
  - `CaseK6.exists_even_aut_fixing_prefix` — kernel-verified 50-element Schreier stabilizer chain establishing 5-transitivity of $M_{12} = \mathrm{Aut}(W_{12}) \le A_{12}$.
  - `CaseK6.w12_even_perm_intersects` & `CaseK6.no_three_disjoint_w12_isomorphic` (Kramer–Mesner 1974) — kernel proof over all $7!/2 = 2{,}520$ even tail permutations that every $\sigma \in A_{12}$ satisfies $\sigma(W_{12}) \cap W_{12} \neq \emptyset$, so no 3 isomorphic copies of $W_{12}$ can be pairwise disjoint.
  - `CaseK6.erdos835_k6_false_of_w12_unique` — proves `¬ Erdos835Exists 6` **explicitly conditional** on Witt's (1938) uniqueness theorem for $S(5,6,12)$ (passed as a hypothesis `h_unique`, never assumed as an axiom).

---

## 2. Algebraic Obstruction Analysis (`research/OBSTRUCTION_REPORT.md`)

Run `python research/algebraic_obstructions.py` to reproduce all exact symbolic and combinatorial verifications:

1. **Unified Alternating-Group Bipartiteness Mechanism ($k = 4$ and $k = 6$):**
   - For both $S(3,4,8)$ ($30$ copies, $\mathrm{Aut} = AGL(3,2) \le A_8$) and $W_{12} = S(5,6,12)$ ($5{,}040$ copies, $\mathrm{Aut} = M_{12} \le A_{12}$), copies partition into two equal $A_{2k}$-orbits ($15 + 15$ and $2{,}520 + 2{,}520$), and **every same-orbit pair has nonempty intersection** ($\{2^{14}, 14^1\}$ for $S(3,4,8)$; $\{12^{1584}, 24^{440}, 36^{495}, 132^1\}$ for $W_{12}$).
   - Both disjointness graphs are therefore **strictly bipartite** ($8$-regular for $S(3,4,8)$ and $S(2,3,7)$; $144$-regular for $W_{12}$ and $W_{11}$), forcing clique number $\omega = 2$ (zero triangles).
   - For $k=4$, this admits a zero-computation proof via the hyperbolic quadric $O^+(6,2)$ (odd Witt index $m=3$) on the extended Hamming $[8,4,4]$ code. For $k=6$, all $8$ double cosets of $M_{12}$ in $S_{12}$ are determined; the unique disjoint double coset (size $144$, stabilizer $PSL(2,11)$ of order $660$) lies in $S_{12} \setminus A_{12}$ and is realized by the Paley odd involution $x \mapsto -x \in PGL(2,11) \setminus PSL(2,11)$ on $\mathbb{P}^1(\mathbb{F}_{11})$.
2. **Exact Closed-Form Intersection Numbers & Four Ruled-Out Linear Obstruction Families (All Odd Primes $p = k+1$):**
   - Proved exact internal and external intersection numbers $n_j(k) = \frac{\binom{k}{j}(\binom{k}{j} + (-1)^{k-j} k)}{k+1}$ and $m_j(k) = \frac{\binom{k}{j}(\binom{k}{j} - (-1)^{k-j})}{k+1}$ for all odd primes $p = k+1$.
   - Demonstrated that **four classical linear/modular obstruction families do not obstruct ANY prime $p$**: (a) Mendelsohn equations for $S(k-1,k,2k)$ and derived $S(t,t+1,p+t)$ ($p \le 23$), (b) Johnson-scheme $J(2k,k)$ Delsarte LP / Hoffman / 2-point Krein bounds (exact dual distribution $(1,0,\dots,0,\frac{p-r}{r})$ for $r$ disjoint designs), (c) Wilson's Diagonal Form / modular $q$-rank on $W_{k-1,k}(2k)$ and $W_{4,5}(p+4)$ (full $\mathbb{F}_p$-rank for all $p \ge 7$), and (d) 3-way intersection linear systems.
3. **Sharpest Nonlinear Frontier & $p = 17$ Boundary:**
   - Krein parameters $q^\ell_{k,k} > 0$ for all even $\ell \in \{0,2,\dots,k\}$, yet any true design obeys the nonlinear Schur-algebra constraint $w_{\mathcal{D}}^{\circ 2} \in V_0 \oplus V_k$, making **Terwilliger semidefinite programming** the lowest-degree unobstructed algebraic tool.
   - At $p = 17$ ($k = 16$): $LS(2,3,19)$ exists (Lu 1983/1984; Teirlinck 1987/1991), whereas **both** $LS(3,4,20)$ and $S(4,5,21)$ remain open (Keevash 2018 is asymptotic as $v \to \infty$ for fixed $(t,k)$, while Erdős #835 sits on the exact Tits boundary $v = 2(t+1)$).

---

## 3. Computational Kramer–Mesner Search for $S(4,5,21)$ (`research/S4521_SEARCH_REPORT.md`)

Because $k = 16$ ($p = 17$) contracts 11 times to $S(4,5,21)$ (`1,197` 5-blocks covering all `5,985` 4-subsets of 21 points), `research/kramer_mesner_s4521.py` conducts an exact symmetry-group search backed by HiGHS LP/MILP (`scipy.optimize.milp`) and deterministic Schreier–Sims group verification (`research/s4521_results.json`):

- **4/4 Positive Controls Passed (zero false negatives):**
  - Independently rediscovered and verified $W_{12} = S(5,6,12)$ (`132` blocks) under `PSL(2,11)` (`0.0059 s`) and `M_12` (`0.0034 s`), and confirmed all $5{,}040$ isomorphic copies yield exact $\omega = 2$ (144 disjoint copies from $W_0$, 0 disjoint pairs among them).
  - Found and verified two $S(3,4,20)$ quadruple systems (`285` blocks each) under `Z20_SQS20` and `C19_SQS20`.
- **82 Distinct Permutation Groups $G \le S_{21}$ Tested (orders $5$ to $120{,}960$):**
  - Every group satisfies $\sum |\mathcal{O}_4| = 5{,}985$ and $\sum |\mathcal{O}_5| = 20{,}349$ plus row/column double-counting invariants.
  - **0 solutions found.**
  - **75 / 82 groups rigorously proven infeasible:** `uncovered_4_orbit` (50), `zero_valid_columns` (5), `unit_prop_unsat` (6), `modular_orbit_size_unsat` (1, `Z20_fix1`), `lp_infeasible` (4 with certified Chebyshev slack $s^* > 0.095$, including `C5_2x5_fix11` with $s^* = 6/11$), and exact `milp_unsat` (9, solved to optimality in `0.01–1.59 s`).
  - **7 / 82 small-order LP-feasible groups timed out at 20 s** (`F21_regular`, `Z21`, `C19_fix2`, `D7_3x7` — previously eliminated by Kolotoğlu–Magliveras 2013 — plus 3 genuinely open frontier groups inside Kolotoğlu–Magliveras's surviving order set $\{1,2,3,4,5,6,7,10\}$: `C10_2x10_fix1`, `D5_mix_4x5_fix1`, and `Z7_3x7`).
- **Analytic Fixed-Point Theorems:** Any nontrivial $g \in \mathrm{Aut}(S(4,5,21))$ with $f \ge 4$ fixed points forces a subdesign $S(4,5,f)$ with $f \in \{5, 11\}$ only (ruling out primes $p \in \{11, 13, 17\}$), and combined with the LP proof for `C5_2x5_fix11`, every order-5 automorphism of $S(4,5,21)$ must have cycle type $(5^4, 1^1)$.

---

## Reproducing All Verification Steps

```bash
# 1. Build and kernel-verify the entire Lean 4 library (warningAsError = true)
cd lean_project && lake build Erdos835

# 2. Run the algebraic combinatorics verification suite
python research/algebraic_obstructions.py

# 3. Run the Kramer-Mesner S(4,5,21) computational search & positive controls
python research/kramer_mesner_s4521.py

# 4. Run the full automated formal-methods & QA audit suite
pytest -v tests/test_erdos835.py
```

---

## Literature Attribution

- **A. Cayley (1850):** Nonexistence of 3 pairwise disjoint Steiner triple systems $S(2,3,7)$ ($\max = 2$).
- **E. Witt (1938):** Existence and uniqueness (up to isomorphism) of the Mathieu–Witt design $W_{12} = S(5,6,12)$ with $\mathrm{Aut}(W_{12}) = M_{12}$.
- **N. S. Mendelsohn & S. H. Y. Hung (1972):** Nonexistence of $S(4,5,15)$ (ruling out $k = 10$).
- **E. S. Kramer & D. M. Mesner (1974):** Maximum number of mutually disjoint $W_{12} = S(5,6,12)$ designs is $2$ (ruling out $k = 6$); maximum mutually disjoint $S(3,4,10)$ is $5$.
- **J. X. Lu (1983, 1984) & L. Teirlinck (1987, 1991):** Existence of large sets $LS(2,3,v)$ for all admissible $v \neq 7$, including $LS(2,3,19)$.
- **P. R. J. Östergård & O. Pottonen (2008):** Nonexistence of $S(4,5,17)$ (ruling out $k = 12$).
- **E. Kolotoğlu & S. S. Magliveras (2013):** Automorphism group order restrictions for $S(4,5,21)$ (surviving orders $\subseteq \{1,2,3,4,5,6,7,10\}$).
- **P. Keevash (2018):** Asymptotic existence of large sets of $t$-designs for fixed $(t,k)$ as $v \to \infty$.
- **J. Ma & Q. Tang:** Necessary primality condition $k+1$ prime for Erdős Problem #835.
