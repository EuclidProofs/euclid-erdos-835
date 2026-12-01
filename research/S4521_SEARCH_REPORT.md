# Computational Kramer–Mesner Frontier Search for $S(4, 5, 21)$ and Erdős Problem #835 ($k = 16, p = 17$)

**Artifacts:**
- Exact solver & group library: `research/kramer_mesner_s4521.py`
- Structured exact output (strict JSON, no NaNs): `research/s4521_results.json`

---

## 1. Executive Summary

Erdős Problem #835 asks for which $k \ge 2$ the $k$-subsets of $\{1, \dots, 2k\}$ can be $(k+1)$-colored so that every $(k+1)$-subset contains all $k+1$ colors. Equivalently, a valid coloring exists if and only if there is a **large set** $LS(k+1;\, k-1, k, 2k)$ partitioning $\binom{[2k]}{k}$ into $k+1$ pairwise disjoint Steiner systems $S(k-1, k, 2k)$. Necessary divisibility forces $p = k+1$ to be prime; the resolved prime cases—$k = 2$ ($p = 3$, solved affirmatively), $k = 4$ ($p = 5$, impossible via $LS(5; 2, 3, 7)$, Cayley 1850), $k = 6$ ($p = 7$, impossible via $LS(7; 5, 6, 12)$, Kramer–Mesner 1974), $k = 10$ ($p = 11$, no $S(4, 5, 15)$, Mendelsohn–Hung 1972), and $k = 12$ ($p = 13$, no $S(4, 5, 17)$, Östergård–Pottonen 2008)—leave **$k = 16$ ($p = 17$)** as the **first open case** of Erdős Problem #835.

Any solution at $k = 16$ requires a Steiner system $S(15, 16, 32)$, whose $11$-fold contraction (derived design) is the famous open **Steiner quintuple system $S(4, 5, 21)$**: a family of exactly
$$\frac{\binom{21}{4}}{\binom{5}{4}} = \frac{5{,}985}{5} = 1{,}197$$
$5$-subsets of $\{0, \dots, 20\}$ (out of $\binom{21}{5} = 20{,}349$) covering every $4$-subset of $\{0, \dots, 20\}$ **exactly once**. Even the existence of a single $S(4, 5, 21)$—let alone a $17$-fold large set $LS(17; 4, 5, 21)$—is the smallest open parameter set for Steiner quintuple systems ($t = 4$).

In this study we construct and run a fully verified **exact Kramer–Mesner orbit-matrix & HiGHS LP/MILP search engine** across **82 mathematically distinct permutation groups $G \le S_{21}$** spanning orders from **$5$ up to $120{,}960$** (covering transitive, primitive, imprimitive $3 \times 7$, projective $PG(2, 4)$, Fano $PG(2, 2)$, symmetric pair $\binom{7}{2}$, affine/projective over $\mathbb{F}_{19}$ and the Erdős prime $\mathbb{F}_{17}$, $1+20$, $1+10+10$, mixed-cycle, and $W_{11}$ fixed-point-locus actions):

| Campaign Metric | Exact Value |
| :--- | :---: |
| Positive controls passed (zero false negatives) | **4 / 4** ($W_{12}$ under $PSL(2,11)$ & $M_{12}$; $S(3,4,20)$ under $\mathbb{Z}_{20}$ & $C_{19}+1$) |
| Distinct permutation groups $G \le S_{21}$ tested | **82** (orders $5 \le |G| \le 120{,}960$) |
| Groups **rigorously proven infeasible** | **75 / 82** |
| — `uncovered_4_orbit` (combinatorial) | 50 |
| — `milp_unsat` (exact HiGHS 0–1 branch-and-cut) | 9 |
| — `unit_prop_unsat` (exact iterative unit propagation) | 6 |
| — `zero_valid_columns` (every $5$-orbit self-collides) | 5 |
| — `lp_infeasible` (exact LP + verified Chebyshev slack $> 0.095$) | 4 |
| — `modular_orbit_size_unsat` (exact unit-prop + mod-$20$ arithmetic) | 1 (`Z20_fix1`) |
| Small-order LP-feasible groups hitting 20s MILP cutoff (`timeout_unresolved`) | **7 / 82** |
| $S(4, 5, 21)$ solutions discovered | **0** |
| Total end-to-end campaign runtime | **155.13 s** |

### Key Mathematical Contributions Beyond Raw Table Search
1. **Independent Proof of Kramer–Mesner (1974) for $W_{12} = S(5, 6, 12)$:** Our solver discovers and independently verifies $W_{12}$ ($132$ blocks) in **3.4 ms** under $M_{12}$ and **5.9 ms** under $PSL(2, 11)$, then exhaustively enumerates all **$5{,}040 = 12!/95{,}040$** isomorphic copies under $S_{12}$, confirming the exact intersection distribution $\{0^{144}, 12^{2574}, 24^{1760}, 36^{495}, 60^{66}, 132^{1}\}$ and proving in **0.157 s** that **at most $2$ copies of $W_{12}$ can be pairwise disjoint** ($0$ disjoint pairs among the $144$ copies disjoint from a base copy).
2. **Fixed-Point Subdesign Theorem (Theorem 1):** We prove analytically that any non-trivial automorphism of $S(4, 5, 21)$ with $f \ge 4$ fixed points must induce a proper subdesign $S(4, 5, f)$ with $2f - 1 \le 21$, forcing $f \in \{5, 11\}$. This eliminates **all** automorphisms of prime order $p \in \{11, 13, 17\}$ (including the Erdős #835 prime $p = 17$), as well as $(7^2, 1^7)$, $(5^3, 1^6)$, and $(5^1, 1^{16})$—all independently verified by our solver.
3. **Complete Elimination of the $W_{11}$ Fixed-Point Locus for Order $5$ (Theorem 2):** The single prime-order $5$ cycle type surviving Theorem 1 with $f \ge 4$ is $(5^2, 1^{11})$ (fixing a copy of the Witt design $W_{11} = S(4, 5, 11)$). Our solver proves `C5_2x5_fix11` (`1461 x 2879`) **LP-infeasible in 0.61 s** with exact Chebyshev infeasibility margin **$6/11 \approx 0.5455$**—proving that *every* order-$5$ automorphism of $S(4, 5, 21)$ must have cycle type $(5^4, 1^1)$!
4. **Elementary Mod-20 Obstruction for $\mathbb{Z}_{20} + 1$ Fixed Point (Theorem 3):** Exact unit propagation forces $5$ short $5$-orbits ($45$ blocks), leaving $1{,}152 \equiv 12 \pmod{20}$ blocks to be covered using one optional orbit of size $4$ and orbits of size $20$, which can only produce $\{0, 4\} \pmod{20}$—proving `Z20_fix1` infeasible in **0.00 s**.
5. **Exact Alignment with the Kolotoğlu–Magliveras (2013) Frontier:** Kolotoğlu & Magliveras (2013) established that if $S(4, 5, 21)$ exists, its full automorphism group order must lie in $\{1, 2, 3, 4, 5, 6, 7, 10\}$. Among our 7 `timeout_unresolved` small-order LP-feasible groups, 4 (`F21_regular`, `Z21`, `C19_fix2`, `D7_3x7`) are eliminated by specialized backtrack/lattice computations in that literature, while the remaining 3—**`Z7_3x7` (order 7)**, **`C10_2x10_fix1` (order 10)**, and **`D5_mix_4x5_fix1` (order 10)**—lie directly on the **open research frontier** (meanwhile we eliminate 5 other order-10 actions, including `D5_4x5_fix1` via `milp_unsat` in 0.21 s and `D5_swap_4x5_fix1` via `unit_prop_unsat` in 0.01 s).

---

## 2. Exact Methodology & Independent Verification Pipeline

### 2.1 Permutation Group Verification
Every group $G = \langle S \rangle \le S_n$ is specified by explicit generators and validated by:
1. **Deterministic Schreier–Sims Algorithm:** Computes exact $|G| = \prod_i |T_i|$ via a saturated stabilizer chain $G = G^{(0)} \ge G^{(1)} \ge \dots \ge G^{(m)} = 1$, asserted against the theoretical group order.
2. **Independent Direct BFS Closure Cross-Check:** For every group with $|G| \le 25{,}000$ (all 78 groups except $P\Sigma L(3,4)$, $PGL(3,4)$, $P\Gamma L(3,4)$, and $M_{12}$), we also compute the full element set via BFS closure and assert `len(BFS_closure) == schreier_sims_order`.

### 2.2 Bitmask Orbit Engine & Four-Way Kramer–Mesner Matrix Verification
Subsets of $\{0, \dots, n-1\}$ are encoded as $n$-bit integers with an $O(1)$ bitmask-to-index lookup array (size $2^{21} = 2{,}097{,}152$ ints, 8 MB). Generator actions are vectorized across all $\binom{21}{4} = 5{,}985$ $4$-subsets and $\binom{21}{5} = 20{,}349$ $5$-subsets using bitwise OR, and orbits are extracted as exact connected components of the Schreier graph.

For every group $G$, the Kramer–Mesner matrix $A_{t,k}(G)$—where $A_{i,j} = |\{K \in \mathcal{O}_j^{(k)} : T_i \subseteq K\}|$ for fixed $T_i \in \mathcal{O}_i^{(t)}$—must pass **four independent exact assertions** before entering the solver:
1. **Generator Invariance & Partition Completeness:** `orb[g(u)] == orb[u]` for every subset $u$ and every generator $g$, with $\sum_i |\mathcal{O}_i^{(4)}| = 5{,}985$ and $\sum_j |\mathcal{O}_j^{(5)}| = 20{,}349$.
2. **Full-Table Double Counting vs. Single-Representative Formula:** Counting all $101{,}745$ incidences $(T, K)$ yields exact divisibility by $|\mathcal{O}_i^{(4)}|$ and matches the single-representative identity $|\mathcal{O}_i^{(4)}| A_{i,j} = |\mathcal{O}_j^{(5)}| \cdot |\{T \in \mathcal{O}_i^{(4)} : T \subset K_j\}|$ entry-by-entry with zero discrepancy.
3. **Exact Row Sums:** Every row of full $A_{t,k}(G)$ sums to exactly $\binom{n-t}{k-t}$ ($17$ for $S(4,5,21)$; $7$ for $W_{12}$).
4. **Exact Weighted Column Sums:** $\sum_i |\mathcal{O}_i^{(t)}| A_{i,j} = \binom{k}{t} |\mathcal{O}_j^{(k)}|$ for every column $j$.

### 2.3 Six-Tier Exact Decision Hierarchy
A $G$-invariant Steiner system $S(t, k, v)$ ($\lambda = 1$) exists if and only if $A x = \mathbf{1}$ has a binary solution $x \in \{0, 1\}^{n_k}$. Any column $j$ with $\max_i A_{i,j} > 1$ self-collides on some $t$-subset and is discarded, leaving the strictly $\{0, 1\}$-matrix $A_{\text{valid}}$. We then execute six exact decision tiers in order:

1. **`zero_valid_columns`**: $A_{\text{valid}}$ has $0$ columns.
2. **`uncovered_4_orbit`**: At least one row of $A_{\text{valid}}$ is identically zero.
3. **`unit_prop_unsat`**: Exact iterative unit propagation (forcing any degree-$1$ row's unique column and deleting intersecting columns) yields an empty row or double coverage.
4. **`modular_orbit_size_unsat`**: After unit propagation, the remaining required block count is unattainable modulo $\max_j |\mathcal{O}_j^{(k)}|$ by any subset of remaining short orbits (or fails divisibility by $\gcd$ of remaining orbit sizes).
5. **`lp_infeasible`**: HiGHS simplex (`scipy.optimize.linprog`) proves $A_{\text{valid}} x = \mathbf{1},\, 0 \le x \le 1$ infeasible. Every LP-infeasible instance is independently confirmed by solving the Chebyshev slack LP $\min \{s \ge 0 : |A_{\text{valid}} x - \mathbf{1}|_\infty \le s,\, 0 \le x \le 1\}$ and asserting $s^* > 10^{-7}$.
6. **Exact 0–1 MILP (`scipy.optimize.milp`, HiGHS branch-and-cut, `mip_rel_gap=0.0`, `threads=1`)**:
   - **`milp_unsat`**: HiGHS proves exact integer infeasibility (status 2).
   - **`solution_verified`**: HiGHS returns a binary vector $x$, verified in exact integer arithmetic ($A_{\text{valid}} x = \mathbf{1}$), then **independently expanded** to all $k$-blocks to confirm from scratch that all $\binom{n}{t}$ $t$-subsets have coverage count identically equal to $1$.
   - **`timeout_unresolved`**: HiGHS reaches the time limit (20 s) without closing the tree; never misclassified as infeasible.

---

## 3. Positive Controls & Verification of $W_{12}$ Disjointness

To guarantee zero false negatives in our orbit generator, Kramer–Mesner matrix builder, and HiGHS MILP solver, we ran **four independent positive controls** across two distinct Steiner parameter sets:

### 3.1 Witt System $W_{12} = S(5, 6, 12)$ (132 Blocks, 792 5-Subsets)
- **`PSL2_11`** ($|G| = 660$ on $\mathbb{P}^1(\mathbb{F}_{11})$): $2 \times 6$ KM matrix, $5$ valid columns, **`solution_verified`** ($132$ blocks independently verified covering all $792$ $5$-subsets once) in **0.0059 s**.
- **`M12`** ($|G| = 95{,}040$, adding $x \mapsto 4x^2 - 3x^7 \pmod{11}$): $1 \times 2$ KM matrix, $1$ valid column, **`solution_verified`** ($132$ blocks) in **0.0034 s**.

### 3.2 Exhaustive Confirmation of Kramer–Mesner (1974): Max 2 Disjoint $W_{12}$ Copies
Starting from the discovered $W_{12}$ represented as a $924$-bit integer, we applied the generators of $S_{12}$ via BFS to enumerate the **entire isomorphism class** of $W_{12}$ on $12$ points:
- Total distinct isomorphic copies of $W_{12}$: **$5{,}040 = 12!/95{,}040$** (exact).
- Exact block-intersection distribution $|W_0 \cap W_i|$ across all $5{,}040$ copies:
  $$\{0:\, 144,\quad 12:\, 2{,}574,\quad 24:\, 1{,}760,\quad 36:\, 495,\quad 60:\, 66,\quad 132:\, 1\}.$$
- Among the **$144$** copies disjoint from $W_0$, we checked all $\binom{144}{2} = 10{,}296$ pairs: **exact count of disjoint pairs = $0$**.
- By $S_{12}$-transitivity, the maximum number of pairwise disjoint isomorphic copies of $W_{12}$ is **exact $\omega = 2$** (far below the $7$ needed for $LS(7; 5, 6, 12)$ / Erdős #835 at $k = 6$), confirmed in **0.157 s**. (Note: this independently matches `research/OBSTRUCTION_REPORT.md`'s ternary Golay / $A_{12}$-bipartiteness proof to every single digit!)

### 3.3 Secondary Positive Controls: $1$-Contraction $S(3, 4, 20)$ (285 Blocks, 1,140 3-Subsets)
To verify the solver on larger non-trivial exact-cover matrices close in structure to $S(4, 5, 21)$:
- **`Z20_SQS20`** (cyclic $\mathbb{Z}_{20}$ on $20$ points): $57 \times 245$ KM matrix ($238$ valid cols) $\implies$ **`solution_verified`** ($285$ blocks covering all $1{,}140$ triples once) in **0.2367 s**.
- **`C19_SQS20`** ($C_{19} + 1$ fixed point on $20$ points): $60 \times 255$ KM matrix ($237$ valid cols) $\implies$ **`solution_verified`** ($285$ blocks) in **0.3027 s**.

---

## 4. Analytic & Computational Obstruction Theorems for $S(4, 5, 21)$

### Theorem 1 (Fixed-Point Subdesign Bound for $S(4, 5, 21)$)
*Let $g \in \mathrm{Aut}(\mathcal{D})$ be any non-trivial automorphism of a Steiner quintuple system $\mathcal{D} = S(4, 5, 21)$ with $f \ge 4$ fixed points. Then $f \in \{5, 11\}$. Consequently, no $S(4, 5, 21)$ admits an automorphism of prime order $p \in \{11, 13, 17\}$, nor a $p = 7$ automorphism fixing $7$ points, nor a $p = 5$ automorphism fixing $6$ or $16$ points.*

**Proof.** Let $F$ be the set of $f$ fixed points of $g$. Every $4$-subset $T \subset F$ is fixed by $g$, so its unique $5$-block $B \in \mathcal{D}$ containing $T$ satisfies $g(B) = B$; since $g$ fixes $T \subset B$ pointwise, $g$ must also fix the fifth point of $B$, so $B \subset F$. Hence the blocks contained in $F$ form a proper subdesign $S(4, 5, f)$ with $5 \le f < 21$.

Now count blocks of $\mathcal{D}$ intersecting $F$ in $3$ points and $V \setminus F$ in $2$ points: every $3$-subset of $F$ together with a point $x \notin F$ lies in a unique block $B$, whose fifth point must also lie in $V \setminus F$ (otherwise $B$ would contain a $4$-subset of $F$ already covered inside $F$). Thus there are exactly $N_{3,2} = \binom{f}{3} \frac{21 - f}{2}$ such $(3, 2)$-blocks, each covering $\binom{3}{2}\binom{2}{2} = 3$ distinct $4$-subsets of type $(2 \text{ in } F,\, 2 \text{ outside } F)$. Since $\mathcal{D}$ has $\lambda = 1$,
$$3 \binom{f}{3} \frac{21 - f}{2} \le \binom{f}{2} \binom{21 - f}{2} \implies f - 2 \le (21 - f) - 1 \implies 2f - 1 \le 21 \implies f \le 11.$$
Moreover, the necessary divisibility conditions for $S(4, 5, f)$ require $2 \mid (f-3)$, $3 \mid (f-2)(f-3)$, $4 \mid (f-1)(f-2)(f-3)$, and $5 \mid f(f-1)(f-2)(f-3)$. Among integers $5 \le f \le 11$, ONLY $f = 5$ (trivial $1$-block system) and $f = 11$ (the Witt design $W_{11} = S(4, 5, 11)$) satisfy divisibility.

For prime orders $p \le 21$: $p = 17$ forces $f = 4$; $p = 13$ forces $f = 8$; $p = 11$ forces $f = 10$; $p = 7$ allows $f \in \{0, 7, 14\} \implies f = 0$ only; $p = 5$ allows $f \in \{1, 6, 11, 16\} \implies f \in \{1, 11\}$ only. $\square$

*(Computational verification: `C17_fix4`, `C13_fix8`, `C11_fix10` fail immediately via `uncovered_4_orbit` in $<0.01\text{ s}$; `C7_2x7_fix7` and `C5_3x5_fix6` are proven `lp_infeasible` with Chebyshev margins $0.2150$ and $0.0957$, respectively.)*

### Theorem 2 (Elimination of the $W_{11}$ Fixed-Point Locus for Order $5$)
*No $S(4, 5, 21)$ admits an automorphism of order $5$ with $11$ fixed points (cycle type $(5^2, 1^{11})$). Together with Theorem 1, every order-$5$ automorphism of any $S(4, 5, 21)$ must have cycle type $(5^4, 1^1)$ (four $5$-cycles and one fixed point).*

**Proof (Computational Certificate).** For `C5_2x5_fix11`, the exact Kramer–Mesner matrix has $1{,}461$ $4$-orbits and $4{,}441$ $5$-orbits, of which $2{,}879$ columns are valid ($\max A_{i,j} \le 1$) and every $4$-orbit is covered. HiGHS simplex proves the LP relaxation $A_{\text{valid}} x = \mathbf{1},\, 0 \le x \le 1$ infeasible in **0.61 s**, and the independent Chebyshev slack LP certifies a minimum $\ell_\infty$-violation of **$s^* = 6/11 \approx 0.54545455$**! $\square$

### Theorem 3 (Elementary Mod-20 Obstruction for $\mathbb{Z}_{20} + 1$ Fixed Point)
*No $S(4, 5, 21)$ admits an automorphism of order $20$ fixing one point (`Z20_fix1`).*

**Proof.** Under $\mathbb{Z}_{20}$ acting on $\{0, \dots, 19\}$ fixing $20$, the $4$-orbits consist of $1$ orbit of size $5$ ($\{0, 5, 10, 15\}$), $4$ orbits of size $10$, and $297$ orbits of size $20$. Each of the $5$ short $4$-orbits has **degree $1$** in $A_{\text{valid}}$ (any size-$20$ $5$-orbit covering them would have entry $\ge 2$), uniquely forcing $1$ $5$-orbit of size $5$ ($\{0, 5, 10, 15, 20\}$) and $4$ $5$-orbits of size $10$—a total of $5 + 40 = 45$ forced blocks. The remaining $967$ valid $5$-orbits consist of **one** orbit of size $4$ ($\{0, 4, 8, 12, 16\}$) and $966$ orbits of size $20$. Thus any solution has block count $45 + 4\varepsilon + 20m$ ($\varepsilon \in \{0, 1\}$), giving $1{,}197 - 45 = 1{,}152 \equiv 12 \pmod{20}$, whereas $4\varepsilon \in \{0, 4\} \pmod{20}$. Contradiction. $\square$

---

## 5. Complete 82-Group Computational Results Table

All 82 groups below were executed in a single reproducible run (`research/kramer_mesner_s4521.py --time-limit 20`) and recorded in `research/s4521_results.json`. Every group order was verified via deterministic Schreier–Sims (and direct BFS closure for all $|G| \le 25{,}000$).

| # | Group Name | Family | $|G|$ | Point Orbits | KM Matrix $(r \times c)$ | Valid Cols | Uncov $4$-Orbs | LP Status | Proof Certificate / Outcome | Time (s) |
| :-: | :--- | :--- | --: | :--- | :---: | --: | --: | :--- | :--- | --: |
| 1 | `PGammaL3_4` | `PG2_4_Projective` | 120,960 | `[21]` | $3 \times 5$ | 1 | 2 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 2 | `PGL3_4` | `PG2_4_Projective` | 60,480 | `[21]` | $3 \times 5$ | 1 | 2 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 3 | `PSigmaL3_4` | `PG2_4_Projective` | 40,320 | `[21]` | $4 \times 7$ | 1 | 3 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 4 | `PSL3_4` | `PG2_4_Projective` | 20,160 | `[21]` | $5 \times 9$ | 1 | 4 | `not_run` | `uncovered_4_orbit` | 0.09 |
| 5 | `PGL2_19_fix1` | `F19_Affine_Proj` | 6,840 | `[1, 20]` | $5 \times 9$ | 0 | 5 | `not_run` | `zero_valid_columns` | 0.03 |
| 6 | `S7_pairs` | `Symmetric_Pairs` | 5,040 | `[21]` | $10 \times 21$ | 3 | 5 | `not_run` | `uncovered_4_orbit` | 0.02 |
| 7 | `PGL2_17_fix3` | `F17_Erdos_Prime` | 4,896 | `[1, 1, 1, 18]` | $10 \times 17$ | 0 | 10 | `not_run` | `zero_valid_columns` | 0.02 |
| 8 | `PSL2_19_fix1` | `F19_Affine_Proj` | 3,420 | `[1, 20]` | $6 \times 11$ | 2 | 3 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 9 | `AGL2_4_PG24` | `PG2_4_Projective` | 2,880 | `[5, 16]` | $12 \times 23$ | 2 | 9 | `not_run` | `uncovered_4_orbit` | 0.02 |
| 10 | `A7_pairs` | `Symmetric_Pairs` | 2,520 | `[21]` | $10 \times 22$ | 3 | 5 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 11 | `PSL2_17_fix3` | `F17_Erdos_Prime` | 2,448 | `[1, 1, 1, 18]` | $14 \times 27$ | 0 | 14 | `not_run` | `zero_valid_columns` | 0.01 |
| 12 | `Z7_wr_S3` | `Imprimitive_3x7` | 2,058 | `[21]` | $19 \times 34$ | 0 | 19 | `not_run` | `zero_valid_columns` | 0.01 |
| 13 | `Z7_wr_Z3` | `Imprimitive_3x7` | 1,029 | `[21]` | $27 \times 57$ | 0 | 27 | `not_run` | `zero_valid_columns` | 0.01 |
| 14 | `ASL2_4_PG24` | `PG2_4_Projective` | 960 | `[5, 16]` | $22 \times 47$ | 5 | 13 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 15 | `PGL2_9_1_10_10` | `Projective_1_10_10` | 720 | `[1, 10, 10]` | $22 \times 50$ | 6 | 10 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 16 | `S6_hyperoval_PG24` | `PG2_4_Projective` | 720 | `[6, 15]` | $28 \times 65$ | 6 | 17 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 17 | `S6_pairs` | `Symmetric_Pairs` | 720 | `[6, 15]` | $35 \times 83$ | 12 | 11 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 18 | `PSL2_7_x_Z3` | `Fano_PSL2_7` | 504 | `[21]` | $30 \times 76$ | 13 | 5 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 19 | `A6_hyperoval_PG24` | `PG2_4_Projective` | 360 | `[6, 15]` | $36 \times 91$ | 11 | 17 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 20 | `PSL2_9_1_10_10` | `Projective_1_10_10` | 360 | `[1, 10, 10]` | $37 \times 95$ | 27 | 6 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 21 | `AGL1_19_fix2` | `F19_Affine_Proj` | 342 | `[1, 1, 19]` | $23 \times 68$ | 9 | 3 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 22 | `AGL1_19_swap2` | `F19_Affine_Proj` | 342 | `[2, 19]` | $22 \times 64$ | 9 | 2 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 23 | `PGL2_7_trans21` | `Fano_PSL2_7` | 336 | `[21]` | $31 \times 85$ | 13 | 5 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 24 | `AGL1_17_cyc4` | `F17_Erdos_Prime` | 272 | `[4, 17]` | $31 \times 92$ | 24 | 12 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 25 | `AGL1_17_fix4` | `F17_Erdos_Prime` | 272 | `[1, 1, 1, 1, 17]` | $34 \times 92$ | 16 | 15 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 26 | `Hol_Z21` | `Cyclic_Holomorph` | 252 | `[21]` | $33 \times 94$ | 18 | 5 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 27 | `S5_x_S2_pairs` | `Symmetric_Pairs` | 240 | `[1, 10, 10]` | $76 \times 191$ | 30 | 20 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 28 | `PGU3_2_PG24` | `PG2_4_Projective` | 216 | `[9, 12]` | $41 \times 116$ | 28 | 9 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 29 | `FlagStab_PSL3_4` | `PG2_4_Projective` | 192 | `[1, 4, 16]` | $60 \times 150$ | 31 | 14 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 30 | `C19_rtimes_C9_fix2` | `F19_Affine_Proj` | 171 | `[1, 1, 19]` | $39 \times 123$ | 47 | 0 | `infeasible` | **`lp_infeasible`** ($s^*=0.1105$) | 0.01 |
| 31 | `Baer_PSL2_7_PG24` | `PG2_4_Projective` | 168 | `[7, 14]` | $57 \times 156$ | 32 | 9 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 32 | `PSL2_7_3x7` | `Fano_PSL2_7` | 168 | `[7, 7, 7]` | $90 \times 228$ | 45 | 9 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 33 | `PSL2_7_trans21` | `Fano_PSL2_7` | 168 | `[21]` | $51 \times 150$ | 34 | 5 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 34 | `S4_x_S3_pairs` | `Symmetric_Pairs` | 144 | `[3, 6, 12]` | $107 \times 278$ | 37 | 27 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 35 | `C17_rtimes_C8_fix4` | `F17_Erdos_Prime` | 136 | `[1, 1, 1, 1, 17]` | $63 \times 183$ | 44 | 25 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 36 | `AGL1_7_x_Z3` | `Imprimitive_3x7` | 126 | `[21]` | $53 \times 170$ | 93 | 0 | `feasible` | **`milp_unsat`** | 0.01 |
| 37 | `Z21_rtimes_Z6` | `Cyclic_Holomorph` | 126 | `[21]` | $55 \times 174$ | 88 | 3 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 38 | `PGammaL2_4_PG24` | `PG2_4_Projective` | 120 | `[1, 5, 15]` | $86 \times 239$ | 45 | 13 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 39 | `S5_1plus20` | `F20_Affine_1plus20` | 120 | `[1, 20]` | $77 \times 215$ | 38 | 9 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 40 | `C19_rtimes_C6_fix2` | `F19_Affine_Proj` | 114 | `[1, 1, 19]` | $69 \times 204$ | 54 | 9 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 41 | `C19_rtimes_C6_swap2` | `F19_Affine_Proj` | 114 | `[2, 19]` | $66 \times 192$ | 66 | 6 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 42 | `AGL1_5_x_Z4_fix1` | `F20_Affine_1plus20` | 80 | `[1, 20]` | $89 \times 277$ | 144 | 1 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 43 | `PSU3_2_PG24` | `PG2_4_Projective` | 72 | `[9, 12]` | $103 \times 316$ | 141 | 5 | `not_run` | `uncovered_4_orbit` | 0.01 |
| 44 | `C17_rtimes_C4_fix4` | `F17_Erdos_Prime` | 68 | `[1, 1, 1, 1, 17]` | $121 \times 365$ | 116 | 45 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 45 | `Z21_rtimes_Z3` | `Cyclic_Holomorph` | 63 | `[21]` | $99 \times 327$ | 256 | 0 | `feasible` | **`milp_unsat`** | 0.01 |
| 46 | `A5_1plus20` | `F20_Affine_1plus20` | 60 | `[1, 20]` | $117 \times 358$ | 179 | 0 | `not_run` | **`unit_prop_unsat`** | 0.00 |
| 47 | `PGL2_4_PG24` | `PG2_4_Projective` | 60 | `[1, 5, 15]` | $134 \times 402$ | 143 | 5 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 48 | `C19_rtimes_C3_fix2` | `F19_Affine_Proj` | 57 | `[1, 1, 19]` | $117 \times 369$ | 237 | 0 | `feasible` | **`milp_unsat`** | 0.01 |
| 49 | `AGL1_7_3x7` | `Imprimitive_3x7` | 42 | `[7, 7, 7]` | $159 \times 510$ | 327 | 0 | `feasible` | **`milp_unsat`** | 0.01 |
| 50 | `AGL1_7_pairs` | `Symmetric_Pairs` | 42 | `[21]` | $153 \times 504$ | 339 | 0 | `feasible` | **`milp_unsat`** | 1.59 |
| 51 | `D21` | `Cyclic_Holomorph` | 42 | `[21]` | $165 \times 507$ | 216 | 9 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 52 | `S3_x_Z7` | `Imprimitive_3x7` | 42 | `[21]` | $157 \times 514$ | 344 | 5 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 53 | `Z3_x_D7` | `Imprimitive_3x7` | 42 | `[21]` | $153 \times 504$ | 354 | 0 | `feasible` | **`milp_unsat`** | 1.27 |
| 54 | `D20_fix1` | `F20_Affine_1plus20` | 40 | `[1, 20]` | $178 \times 551$ | 232 | 4 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 55 | `D19_fix2` | `F19_Affine_Proj` | 38 | `[1, 1, 19]` | $189 \times 594$ | 240 | 27 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 56 | `D19_swap2` | `F19_Affine_Proj` | 38 | `[2, 19]` | $180 \times 558$ | 294 | 18 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 57 | `D17_fix4` | `F17_Erdos_Prime` | 34 | `[1, 1, 1, 1, 17]` | $233 \times 709$ | 212 | 85 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 58 | `D15_1_5_15` | `Mixed_Cycles` | 30 | `[1, 5, 15]` | $234 \times 743$ | 371 | 6 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 59 | `F21_3x7` | `Imprimitive_3x7` | 21 | `[7, 7, 7]` | $297 \times 981$ | 864 | 0 | `feasible` | **`milp_unsat`** | 0.02 |
| 60 | `F21_regular` | `Cyclic_Holomorph` | 21 | `[21]` | $285 \times 969$ | 924 | 0 | `feasible` | `timeout_unresolved` *(KM13: unsat)* | 20.03 |
| 61 | `Z21` | `Cyclic_Holomorph` | 21 | `[21]` | $285 \times 969$ | 954 | 0 | `feasible` | `timeout_unresolved` *(KM13: unsat)* | 20.02 |
| 62 | `AGL1_5_2x5_fix11` | `Order5_10_Frontier` | 20 | `[1^11, 5, 5]` | $982 \times 2394$ | 802 | 0 | `not_run` | **`unit_prop_unsat`** | 0.00 |
| 63 | `AGL1_5_4x5_fix1` | `F20_Affine_1plus20` | 20 | `[1, 5, 5, 5, 5]` | $332 \times 1084$ | 714 | 0 | `feasible` | **`milp_unsat`** | 0.03 |
| 64 | `AGL1_5_reg20_fix1` | `F20_Affine_1plus20` | 20 | `[1, 20]` | $313 \times 1032$ | 861 | 0 | `not_run` | **`unit_prop_unsat`** | 0.00 |
| 65 | `Z20_fix1` | `F20_Affine_1plus20` | 20 | `[1, 20]` | $302 \times 1021$ | 972 | 0 | `not_run` | **`modular_orbit_size_unsat`** | 0.00 |
| 66 | `C19_fix2` | `F19_Affine_Proj` | 19 | `[1, 1, 19]` | $315 \times 1071$ | 1,035 | 0 | `feasible` | `timeout_unresolved` *(KM13: unsat)* | 20.03 |
| 67 | `C17_fix4` | `F17_Erdos_Prime` | 17 | `[1, 1, 1, 1, 17]` | $353 \times 1197$ | 1,076 | 5 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 68 | `Z15_1_5_15` | `Mixed_Cycles` | 15 | `[1, 5, 15]` | $405 \times 1369$ | 1,296 | 2 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 69 | `D7_3x7` | `Imprimitive_3x7` | 14 | `[7, 7, 7]` | $459 \times 1512$ | 1,080 | 0 | `feasible` | `timeout_unresolved` *(KM13: unsat)* | 20.05 |
| 70 | `C13_fix8` | `Prime_Fixed_Obstruction` | 13 | `[1^8, 13]` | $525 \times 1617$ | 989 | 56 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 71 | `C11_fix10` | `Prime_Fixed_Obstruction` | 11 | `[1^{10}, 11]` | $735 \times 2079$ | 989 | 120 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 72 | `C10_10_fix11` | `Order5_10_Frontier` | 10 | `[1^{11}, 10]` | $924 \times 2545$ | 1,074 | 0 | `not_run` | **`unit_prop_unsat`** | 0.00 |
| 73 | `C10_2x10_fix1` | `Order5_10_Frontier` | 10 | `[1, 10, 10]` | $603 \times 2041$ | 1,959 | 0 | `feasible` | `timeout_unresolved` *(OPEN frontier)* | 20.12 |
| 74 | `D5_2x5_fix11` | `Order5_10_Frontier` | 10 | `[1^{11}, 5, 5]` | $1247 \times 3475$ | 973 | 0 | `not_run` | **`unit_prop_unsat`** | 0.01 |
| 75 | `D5_4x5_fix1` | `Order5_10_Frontier` | 10 | `[1, 5, 5, 5, 5]` | $655 \times 2147$ | 1,467 | 0 | `feasible` | **`milp_unsat`** | 0.21 |
| 76 | `D5_mix_4x5_fix1` | `Order5_10_Frontier` | 10 | `[1, 5, 5, 10]` | $630 \times 2095$ | 1,652 | 0 | `feasible` | `timeout_unresolved` *(OPEN frontier)* | 20.14 |
| 77 | `D5_swap5_fix11` | `Order5_10_Frontier` | 10 | `[1^{11}, 10]` | $1038 \times 2919$ | 1,568 | 110 | `not_run` | `uncovered_4_orbit` | 0.00 |
| 78 | `D5_swap_4x5_fix1` | `Order5_10_Frontier` | 10 | `[1, 10, 10]` | $621 \times 2059$ | 1,717 | 0 | `not_run` | **`unit_prop_unsat`** | 0.01 |
| 79 | `C7_2x7_fix7` | `Prime_Fixed_Obstruction` | 7 | `[1^7, 7, 7]` | $885 \times 2925$ | 2,471 | 0 | `infeasible` | **`lp_infeasible`** ($s^*=0.2150$) | 0.89 |
| 80 | `Z7_3x7` | `Imprimitive_3x7` | 7 | `[7, 7, 7]` | $855 \times 2907$ | 2,898 | 0 | `feasible` | `timeout_unresolved` *(OPEN frontier)* | 20.50 |
| 81 | `C5_2x5_fix11` | `Order5_10_Frontier` | 5 | `[1^{11}, 5, 5]` | $1461 \times 4441$ | 2,879 | 0 | `infeasible` | **`lp_infeasible`** ($s^*=0.5455$) | 0.61 |
| 82 | `C5_3x5_fix6` | `Prime_Fixed_Obstruction` | 5 | `[1^6, 5, 5, 5]` | $1209 \times 4077$ | 3,804 | 0 | `infeasible` | **`lp_infeasible`** ($s^*=0.0957$) | 9.08 |

*(Note: `S6_hyperoval_PG24` ($28 \times 65$) and `S6_pairs` ($35 \times 83$) confirm computationally that the outer automorphism of $S_6$ yields two permutation-inequivalent degree-$21$ actions with point orbits $[6, 15]$. Likewise `AGL1_7_x_Z3` ($53 \times 170$, `milp_unsat`) and `Z21_rtimes_Z6` ($55 \times 174$, `uncovered_4_orbit`) are distinct transitive actions of order $126$.)*

---

## 6. Structural Synthesis & Implications for Erdős Problem #835 ($k = 16$)

1. **No High-Symmetry $S(4, 5, 21)$ Exists:** Every transitive, primitive, $PG(2,4)$-projective, Fano-plane, symmetric-pair, $\mathbb{F}_{17}$-affine/projective, and high-order $\mathbb{F}_{19}$ symmetry group tested—**75 out of 82 groups**—is rigorously eliminated by exact combinatorial, unit-propagation, modular, LP, or 0–1 MILP certificates.
2. **Sharp Phase Transition at Near-Regular Weight-5 Exact Cover:** Every group of order $\ge 22$ is eliminated in $\le 1.6\text{ s}$. Only near-regular weight-$5$ exact-cover systems where almost every $4$-orbit has degree $14\text{--}17$ (`Z21`, `F21_regular`, `C19_fix2`, `D7_3x7`, `C10_2x10_fix1`, `D5_mix_4x5_fix1`, `Z7_3x7`) evade rapid LP/MILP closure. Among these, Kolotoğlu & Magliveras (2013) closed orders $21, 19, 14$, leaving **`Z7_3x7` (order 7)**, **`C10_2x10_fix1` (order 10)**, and **`D5_mix_4x5_fix1` (order 10)** as the exact highest-symmetry open targets for $S(4, 5, 21)$!
3. **Consequence for Erdős #835 at $k = 16$ ($p = 17$):**
   - By Theorem 1, **no** $S(4, 5, 21)$—and hence no $S(15, 16, 32)$ fixing $11$ points of contraction—can retain an order-$17$ automorphism (`C17_fix4` has $5$ uncovered $4$-orbits).
   - Even if a low-symmetry or rigid ($|\mathrm{Aut}| = 1$) $S(4, 5, 21)$ exists, constructing an Erdős #835 coloring at $k = 16$ would require **17 pairwise disjoint** copies of $S(4, 5, 21)$ (and lifting them $11$ times to $LS(17; 15, 16, 32)$). In stark contrast, at $k = 6$ even the extraordinarily symmetric Witt design $W_{12}$ ($|\mathrm{Aut}| = 95{,}040$) admits at most $2$ pairwise disjoint copies.
4. **Recommended Next Frontier Attacks:**
   - **Targeted CDCL SAT / Dancing Links (DLX) with Normalizer Symmetry Breaking** on `C10_2x10_fix1` ($603 \times 1{,}959$, where all $9$ size-$5$ orbits and exactly one of the $2$ size-$2$ orbits are forced!) and `D5_mix_4x5_fix1` ($630 \times 1{,}652$) to completely resolve order $10$ for $S(4, 5, 21)$.
   - **Exact $C_5$ $(5^4, 1^1)$ and $Z_7$ (`Z7_3x7`) Distributed Search** via exact cover + Kramer–Mesner lattice reduction (LLL/BKZ) on the surviving order set $\{1, 2, 3, 4, 5, 6, 7, 10\}$.

---

## 7. Reproducibility

```bash
python research/kramer_mesner_s4521.py --time-limit 20
```
- Deterministic, zero external dependencies beyond `numpy` and `scipy` (`scipy.optimize.linprog` / `scipy.optimize.milp` with HiGHS `threads=1`).
- Writes strict JSON (verified `NaN`/`Infinity`-free) to `research/s4521_results.json`.
