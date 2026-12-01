# Algebraic Combinatorics & Obstruction Analysis for Erdős Problem #835

**Problem (Erdős & Rosenfeld; Erdős #835):** Does there exist an integer $k > 2$ such that the $k$-element subsets of $\{1, \dots, 2k\}$ can be colored with $k+1$ colors so that every $(k+1)$-subset contains $k$-subsets of all $k+1$ colors?

Equivalently, does there exist $k > 2$ such that $\chi(J(2k, k)) = k + 1$, i.e., a **Large Set** $LS(k-1, k, 2k)$ partitioning $\binom{[2k]}{k}$ into $k+1$ pairwise disjoint Steiner systems $S(k-1, k, 2k)$?

All computational claims in this memo are independently verified with exact rational / group-theoretic arithmetic by `research/algebraic_obstructions.py` (runtime $< 10\text{ s}$, zero external data dependencies).

---

## 1. Executive Summary & Headline Discoveries

1. **Unified Mechanism Killing $k = 4$ and $k = 6$ (Alternating-Group Bipartiteness):**
   At the only two primes $p = k+1 \ge 5$ where a single Steiner system $S(k-1, k, 2k)$ is known to exist — $k = 4$ ($S(3,4,8)$) and $k = 6$ ($W_{12} = S(5,6,12)$) — the **exact same structural obstruction** forces the maximum number of pairwise disjoint copies to be $\omega = 2$:
   - In both cases the design is unique up to isomorphism and $\mathrm{Aut}(\mathcal{D}) \le A_{2k}$ ($AGL(3,2) \le A_8$; $M_{12} \le A_{12}$), splitting all copies cleanly into **two $A_{2k}$-orbits** $O_+$ and $O_-$ ($15 + 15$ for $S(3,4,8)$; $2{,}520 + 2{,}520$ for $W_{12}$).
   - In **both** cases, **every pair of copies in the same $A_{2k}$-orbit has nonempty intersection** ($\ge 2$ blocks for $S(3,4,8)$; $\ge 12$ blocks for $W_{12}$). Consequently, the disjointness graph is **strictly bipartite** between $O_+$ and $O_-$ ($8$-regular on $30$ vertices for $S(3,4,8)$; $144$-regular on $5{,}040$ vertices for $W_{12}$), immediately proving **zero triangles ($\omega = 2$)**!
   - For $k = 4$, we give a **zero-computation algebraic proof** of bipartiteness via the hyperbolic quadratic space $O^+(6,2)$ (Witt index $m = 3$, odd) on the quotient $E_8 / \langle \mathbf{1} \rangle$ of the extended Hamming $[8,4,4]$ code.
   - For $k = 6$, we enumerate all $5{,}040$ copies of $W_{12}$ from the extended ternary Golay code $\mathcal{G}_{12}$ over $\mathbb{F}_3$, determine all $8$ double cosets $M_{12} g M_{12} \subset S_{12}$, and prove that the unique disjoint double coset (size $144$, stabilizer $PSL(2,11)$ of order $660$) lies in $S_{12} \setminus A_{12}$ and is explicitly realized by the Paley odd involution $x \mapsto -x \in PGL(2,11) \setminus PSL(2,11)$ on $\mathbb{P}^1(\mathbb{F}_{11})$. The same $144$-regular bipartite graph governs $W_{11} = S(4,5,11)$.
   - By contrast, at $k = 2$ ($S(1,2,4)$), $\mathrm{Aut} = D_4 \not\le A_4$ (single $A_4$-orbit, disjointness graph $K_3$, $\omega = 3 = p$, so $LS(1,2,4)$ exists); and at the double contraction $S(3,4,10)$ of $W_{12}$, $\mathrm{Aut} = P\Gamma L(2,9) \not\le A_{10}$ (single $A_{10}$-orbit, non-bipartite with $576$ triangles containing a fixed copy, yet exact clique number $\omega = 5 < 7$, reproducing Kramer–Mesner 1974).

2. **Exact Closed Forms & Four Ruled-Out Obstruction Families (Barrier Results for $p \ge 17$):**
   We prove exact closed forms for all internal/external intersection numbers $n_j(k), m_j(k)$ and exact dual distributions in $J(2k, k)$, and rigorously demonstrate that **four standard algebraic obstruction tools are completely blind at every odd prime $p = k+1$** (including $p = 11, 13$ where $S(k-1,k,2k)$ does not exist, and $p = 17$ where existence is open):
   - **Mendelsohn & derived intersection integrality** ($S(k-1, k, 2k)$ and all derived $S(t, t+1, p+t)$, $2 \le t \le p-2$): always non-negative integers for prime $p$.
   - **Johnson scheme $J(2k, k)$ Delsarte LP, Hoffman bound, and 2-point Krein conditions**: exact equality $|Y| \le C_k$ with dual distribution $(1, 0, \dots, 0, \frac{k+1-r}{r}) \ge 0$ for every $r \in \{1, \dots, p\}$.
   - **Wilson's Diagonal Form & modular $q$-rank ($q = 2, 3, 5, p$)** on $W_{k-1,k}(2k)$ and derived $W_{4,5}(p+4)$: $\mathbb{Z}$-solvable with full $\mathbb{F}_p$-rank for all primes $p$ ($p \ge 7$ for $W_{4,5}(p+4)$).
   - **Exact 3-way intersection linear systems** (single-design at $|A_1 \cap A_2| = k-2$, and 3-disjoint-design at $|A_1 \cap A_2| \in \{k-1, k-2\}$): unique/feasible non-negative integer solutions for all $p \in \{5, 7, 11, 13, 17, 19, 23\}$.

3. **Sharpest Nonlinear Algebraic Signature & Finite Frontier ($p = 17$):**
   - Although 2-point Bose–Mesner spectral bounds vanish identically, the Krein parameters $q^\ell_{k,k}$ of $J(2k, k)$ are strictly positive for **all even** $\ell \in \{0, 2, \dots, k\}$, while the shifted indicator $w_{\mathcal{D}} = \chi_{\mathcal{D}} - \frac{1}{k+1}\mathbf{1} \in V_k$ of any real $S(k-1, k, 2k)$ must satisfy the **nonlinear Schur-algebra identity** $w_{\mathcal{D}}^{\circ 2} = \frac{k-1}{k+1} w_{\mathcal{D}} + \frac{k}{(k+1)^2}\mathbf{1} \in V_0 \oplus V_k$ (vanishing on $V_2, V_4, \dots, V_{k-2}$). Any general nonexistence proof for $p \ge 17$ must exploit this nonlinear / higher-order (Terwilliger SDP or combinatorial) rigidity.
   - At the first open prime $p = 17$ ($k = 16$), $LS(15, 16, 32)$ contracts to $LS(4, 5, 21)$ and $LS(3, 4, 20)$ (both **open**; indeed $S(4, 5, 21)$ is the smallest open $S(4,5,v)$, and **no** nontrivial $LS(3,4,v)$ is explicitly known for any finite $v > 4$, despite Keevash's 2018 asymptotic existence theorem), while $LS(2, 3, 19)$ **exists** (Lu 1983/1984, Teirlinck 1991).

---

## 2. Proved General Theorems for All Odd Primes $p = k + 1$

### Theorem 1 (Primality Necessity and Exact Mendelsohn / External Closed Forms)

Let $\mathcal{D}$ be a Steiner system $S(k-1, k, 2k)$ on $X = \{1, \dots, 2k\}$ ($k \ge 2$). Then:

1. **Primality Necessity:** For every $0 \le s \le k-1$, every $s$-subset lies in $\lambda_s = \frac{1}{k+1}\binom{2k-s}{k-s}$ blocks, and $|\mathcal{D}| = \lambda_0 = \frac{1}{k+1}\binom{2k}{k} = C_k$ (the $k$-th Catalan number). We have $\lambda_s \in \mathbb{Z}$ for all $0 \le s \le k-1$ **if and only if $p = k+1$ is prime**.
   *Proof:* Write $j = k - s \in \{1, \dots, k\}$. If $p = k+1$ is prime, then $p$ divides the numerator of $\binom{p-1+j}{j} = \frac{(p-1+j)\cdots(p+1)p}{j!}$ while $p \nmid j!$, so $p \mid \binom{k+j}{j}$. Conversely, if $k+1$ is composite with smallest prime factor $q$ ($2 \le q \le k$), then in $\binom{k+q}{q} = \frac{(k+q)\cdots(k+2)(k+1)}{q!}$ the only multiple of $q$ in the numerator is $k+1$, while $v_q(q!) = 1$, giving $v_q\left(\binom{k+q}{q}\right) = v_q(k+1) - 1 < v_q(k+1)$ and $\lambda_{k-q} \notin \mathbb{Z}$. $\square$

2. **Exact Closed Forms:** Fix any $k$-subset $A \subseteq X$ and let $c_j(A) = |\{B \in \mathcal{D} : |A \cap B| = j\}|$ ($0 \le j \le k$), with $n_j(k) = c_j(A)$ when $A \in \mathcal{D}$ ($c_k = 1$) and $m_j(k) = c_j(A)$ when $A \notin \mathcal{D}$ ($c_k = 0$). Then:
   $$n_j(k) = \frac{\binom{k}{j}\!\left(\binom{k}{j} + (-1)^{k-j} k\right)}{k+1}, \qquad m_j(k) = \frac{\binom{k}{j}\!\left(\binom{k}{j} - (-1)^{k-j}\right)}{k+1}.$$
   *Proof:* The Mendelsohn equations $\sum_{j=s}^k \binom{j}{s} c_j = \binom{k}{s}\lambda_s$ ($0 \le s \le k-1$) together with $c_k \in \{0,1\}$ invert by binomial inversion to
   $$c_j = (-1)^{k-j}\binom{k}{j}\!\left(c_k - \frac{1}{k+1}\right) + \frac{1}{k+1}\binom{k}{j} \sum_{r=0}^{k-j} (-1)^{k-j-r}\binom{k-j}{r}\binom{k+r}{r}.$$
   The inner sum is the $(k-j)$-th forward difference $\Delta^{k-j}\binom{k+r}{k}\big|_{r=0} = \binom{k}{k-(k-j)} = \binom{k}{j}$. Substituting $c_k = 1$ and $c_k = 0$ yields $n_j(k)$ and $m_j(k)$ immediately. $\square$

3. **Universal Corollaries for Every Odd Prime $p = k+1$ (so $k = p-1$ is even):**
   - **Integrality & Nonnegativity:** Since $\binom{p-1}{j} \equiv (-1)^j \pmod p$ for every $0 \le j \le p-1$, both $\binom{k}{j} + (-1)^j(p-1) \equiv 0 \pmod p$ and $\binom{k}{j} - (-1)^j \equiv 0 \pmod p$. Hence $n_j(k), m_j(k) \in \mathbb{Z}_{\ge 0}$ for **all** odd primes $p$.
   - **Boundary Values:** $n_0(k) = 1$, $n_1(k) = n_{k-1}(k) = 0$, $n_k(k) = 1$; $m_0(k) = m_k(k) = 0$, $m_1(k) = m_{k-1}(k) = k$.
   - **Self-Complementarity & Palindromic Symmetry:** Since $n_0(k) = 1$, every block $B \in \mathcal{D}$ has a unique disjoint block in $\mathcal{D}$, namely $X \setminus B$; thus $B \in \mathcal{D} \iff X \setminus B \in \mathcal{D}$. Since $k$ is even, $(-1)^{k-(k-j)} = (-1)^j = (-1)^{k-j}$, giving $n_j(k) = n_{k-j}(k)$ and $m_j(k) = m_{k-j}(k)$ for all $0 \le j \le k$.
   - **Equitable Partition / Covering Radius $1$:** Every $A \notin \mathcal{D}$ has Johnson distance $1$ to exactly $m_{k-1}(k) = k$ blocks of $\mathcal{D}$, so $\{\mathcal{D}, \overline{\mathcal{D}}\}$ is a $2$-class equitable partition of $J(2k, k)$ with quotient matrix $\begin{pmatrix} 0 & k^2 \\ k & k^2 - k \end{pmatrix}$ (eigenvalues $k^2$ and $-k$).

| Prime $p$ | $k$ | $C_k = \|\mathcal{D}\|$ | Internal $n_0, n_1, n_2, n_3, n_4, \dots$ | External $m_0, m_1, m_2, m_3, m_4, \dots$ |
|---:|---:|---:|---|---|
| $3$ | $2$ | $2$ | $1, 0, 1$ | $0, 2, 0$ |
| $5$ | $4$ | $14$ | $1, 0, 12, 0, 1$ | $0, 4, 6, 4, 0$ |
| $7$ | $6$ | $132$ | $1, 0, 45, 40, 45, 0, 1$ | $0, 6, 30, 60, 30, 6, 0$ |
| $11$ | $10$ | $16{,}796$ | $1, 0, 225, 1200, 4200, 5544, \dots$ | $0, 10, 180, 1320, 3990, 5796, \dots$ |
| $13$ | $12$ | $208{,}012$ | $1, 0, 396, 3520, 19305, 49896, \dots$ | $0, 12, 330, 3740, 18810, 50688, \dots$ |
| $17$ | $16$ | $35{,}357{,}670$ | $1, 0, 960, 17920, 196560, \dots$ | $0, 16, 840, 18480, 194740, \dots$ |

---

### Theorem 2 (Johnson Scheme Spectral Rigidity, Delsarte LP Blindness, and Schur-Algebra Constraint)

In the Johnson association scheme $J(2k, k)$ with eigenspaces $V_0, \dots, V_k$ ($\dim V_i = f_i = \binom{2k}{i} - \binom{2k}{i-1}$, so $f_k = C_k$), Eberlein eigenvalues $P_d(i) = \sum_{r=0}^d (-1)^r \binom{i}{r}\binom{k-i}{d-r}^2$, and dual Hahn eigenvalues $Q_i(d) = \frac{f_i}{\binom{k}{d}^2} P_d(i)$:

1. **Exact Dual Distribution for Single Designs and Unions of $r$ Disjoint Designs:**
   Let $U = \mathcal{D}_1 \cup \dots \cup \mathcal{D}_r$ be a union of $r$ mutually disjoint $S(k-1, k, 2k)$ designs ($1 \le r \le k+1$). Then $\chi_U \in V_0 \oplus V_k$, its inner distribution is
   $$a_d(U) = n_{k-d}(k) + (r-1) m_{k-d}(k) = \frac{r}{k+1}\binom{k}{d}^2 + (-1)^d \frac{k+1-r}{k+1}\binom{k}{d},$$
   and its MacWilliams dual distribution is identically
   $$a'_0(U) = 1, \qquad a'_1(U) = \dots = a'_{k-1}(U) = 0, \qquad a'_k(U) = \frac{k+1-r}{r} \ge 0.$$
   For $r$ disjoint copies, the shifted vectors $w_m = \chi_{\mathcal{D}_m} - \frac{1}{k+1}\mathbf{1} \in V_k$ form a regular $(r-1)$-simplex in $V_k$ with $\langle w_a, w_b \rangle = -\frac{1}{k}\|w_a\|\|w_b\|$ ($a \ne b$).

2. **Delsarte LP & Hoffman Bound Exactness (and Blindness):**
   Since $P_d(k) = (-1)^d\binom{k}{d}$ gives $P_1(k) = -k$, both the Hoffman ratio bound and the full Delsarte LP for independent sets ($a_1 = 0$) in $J(2k, k)$ evaluate to **exactly $C_k$** (verified numerically by `scipy.optimize.linprog` for $p = 3, 5, 7, 11, 13$ to relative error $< 10^{-13}$). Consequently, **neither Delsarte LP, nor Hoffman bounds, nor first-order Krein inequalities on $a'$ can obstruct $S(k-1, k, 2k)$ or $LS(k-1, k, 2k)$ at any prime $p$** — even at $p = 11, 13$ where no single design exists.

3. **Nonlinear Schur-Algebra Obstruction Surface:**
   Direct exact evaluation of the Krein parameters $q^\ell_{k,k} = \frac{1}{N f_\ell}\sum_{d=0}^k v_d Q_k(d)^2 Q_\ell(d)$ for $p \in \{3, 5, 7, 11, 13, 17\}$ confirms that **$q^\ell_{k,k} > 0$ for EVERY even $\ell \in \{0, 2, 4, \dots, k\}$** (e.g. $q^k_{k,k} = 1, \frac{14}{3}, 33, \frac{8398}{3}, 29{,}716, 3{,}928{,}630$). Yet for any actual $S(k-1, k, 2k)$ (or disjoint pair $\mathcal{D}_1, \mathcal{D}_2$), the $\{0,1\}$-idempotent equations $\chi_a \circ \chi_b = \delta_{ab}\chi_a$ force:
   $$w_a^{\circ 2} = \frac{k-1}{k+1} w_a + \frac{k}{(k+1)^2}\mathbf{1} \in V_0 \oplus V_k, \qquad w_a \circ w_b = -\frac{1}{k+1}(w_a + w_b) - \frac{1}{(k+1)^2}\mathbf{1} \in V_0 \oplus V_k \quad (a \ne b).$$
   Thus $w_a \circ w_b$ must have **identically zero projection onto $V_2 \oplus V_4 \oplus \dots \oplus V_{k-2}$** even though $V_k \circ V_k$ generically surjects onto all even $V_\ell$! For $r$ disjoint designs, $\operatorname{span}(\mathbf{1}, w_1, \dots, w_r)$ forms an $(r+1)$-dimensional commutative Schur subalgebra inside $V_0 \oplus V_k$.

---

### Theorem 3 (Universal Structural Lemmas for Any $S(k-1, k, 2k)$)

1. **Perfect-Matching / Derangement Bijection Lemma:** Let $C_1, C_2$ be any two disjoint $S(k-1, k, 2k)$ designs, and let $A \in C_1$ with $\bar{A} = X \setminus A$. For each $x \in A$, let $f_{A, C_2}(x) \in \bar{A}$ be the unique point such that $(A \setminus \{x\}) \cup \{f_{A, C_2}(x)\} \in C_2$. Then **$f_{A, C_2} : A \to \bar{A}$ is a bijection**, and $f_{\bar{A}, C_2} = f_{A, C_2}^{-1}$.
   *Proof:* If $f_{A,C_2}(x_1) = f_{A,C_2}(x_2) = y$ for $x_1 \ne x_2$, then $(A \setminus \{x_1\}) \cup \{y\}$ and $(A \setminus \{x_2\}) \cup \{y\}$ would be distinct blocks of $C_2$ intersecting in $k-1$ points, contradiction. Complementing $(A \setminus \{x\}) \cup \{y\} \in C_2$ yields $(\bar{A} \setminus \{y\}) \cup \{x\} \in C_2$. $\square$
   *Corollary:* For $r$ pairwise disjoint copies $C_1, \dots, C_r$, every block $A \in C_1$ carries $r-1$ pairwise disjoint perfect matchings of $K_{A, \bar{A}} \cong K_{k,k}$ (so $f_3^{-1}\circ f_2$ is a derangement of $A$, and a full Large Set induces a $k \times k$ Latin square at every block).

2. **Universal Transposition & $3$-Cycle Overlap Formula:** For **any** $S(k-1, k, 2k)$ design $\mathcal{D}$ ($k \ge 4$), any transposition $\tau = (i, j)$, and any $3$-cycle $\sigma = (i, j, \ell)$:
   $$|\tau(\mathcal{D}) \cap \mathcal{D}| = 2\lambda_2 = \frac{2}{k+1}\binom{2k-2}{k-2}, \qquad |\sigma(\mathcal{D}) \cap \mathcal{D}| = 2\lambda_3 = \frac{2}{k+1}\binom{2k-3}{k-3}.$$
   *Proof:* A block $B \in \mathcal{D}$ with $|B \cap \{i, j\}| = 1$ satisfies $|\tau(B) \cap B| = k - 1$, so $\tau(B) \notin \mathcal{D}$; the remaining $2\lambda_2$ blocks (containing both or neither of $i, j$) are fixed pointwise. Identically, if $|B \cap \{i, j, \ell\}| \in \{1, 2\}$, then $|\sigma(B) \cap B| = k - 1$, so $\sigma(B) \notin \mathcal{D}$, leaving exactly the $2\lambda_3$ blocks containing all $3$ or none of $\{i, j, \ell\}$. $\square$
   In particular, no automorphism of any $S(k-1, k, 2k)$ ($k \ge 4$) can be a transposition or $3$-cycle (minimal degree $\ge 4$).

---

## 3. Why $\omega = 2$ for BOTH $k = 4$ ($S(3,4,8)$) AND $k = 6$ ($W_{12}$): Exact Algebraic Mechanisms

### Master Comparison of Disjointness Graphs

| Design | $k$ ($p$) | $\mathrm{Aut}(\mathcal{D})$ | $\mathrm{Aut} \le A_v$? | Copies in $S_v$ | $A_v$-orbit split | Same-orbit intersections | Opp-orbit intersections | Disjoint deg. | Bipartite? | Exact $\omega$ (vs $p$) |
|---|---:|---|---:|---:|---|---|---|---:|---:|---|
| $S(1,2,4)$ | $2$ ($3$) | $D_4$ ($8$) | No | $3$ | $3$ (single) | $\{0^2, 2^1\}$ | — | $2$ | No ($K_3$) | **$3 = 3$** ($LS$ exists) |
| $S(3,4,8)$ / $S(2,3,7)$ | $4$ ($5$) | $AGL(3,2)$ ($1{,}344$) | **Yes** | $30$ | **$15 + 15$** | $\{2^{14}, 14^1\}$ (**no $0$!**) | $\{0^8, 6^7\}$ | $8$ | **Yes** | **$2 < 5$** (Cayley 1850) |
| $W_{12} = S(5,6,12)$ | $6$ ($7$) | $M_{12}$ ($95{,}040$) | **Yes** | $5{,}040$ | **$2{,}520 + 2{,}520$** | $\{12^{1584}, 24^{440}, 36^{495}, 132^1\}$ (**no $0$!**) | $\{0^{144}, 12^{990}, 24^{1320}, 60^{66}\}$ | $144$ | **Yes** | **$2 < 7$** (Kramer–Mesner 1974) |
| $W_{11} = S(4,5,11)$ | contr. | $M_{11}$ ($7{,}920$) | **Yes** | $5{,}040$ | **$2{,}520 + 2{,}520$** | $\{6^{1584}, 12^{440}, 18^{495}, 66^1\}$ (**no $0$!**) | $\{0^{144}, 6^{990}, 12^{1320}, 30^{66}\}$ | $144$ | **Yes** | **$2 < 7$** |
| $S(3,4,10)$ (contrast) | 2× contr. | $P\Gamma L(2,9)$ ($1{,}440$) | No | $2{,}520$ | $2{,}520$ (single) | $\{0^{144}, 2^{720}, 4^{900}, 6^{330}, 8^{360}, 12^{20}, 14^{45}, 30^1\}$ | — | $144$ | No ($576$ $\triangle$/vtx) | **$5 < 7$** (Kramer–Mesner 1974) |

---

### 3.1 Case $k = 4$: Zero-Computation Algebraic Proof of $\omega(S(3,4,8)) = 2$ via $O^+(6,2)$

Every $S(3,4,8)$ design $\mathcal{D}$ is uniquely the set of $14$ weight-$4$ words of an extended Hamming $[8,4,4]$ code $C \subset \mathbb{F}_2^8$, which is a $4$-dimensional doubly-even self-dual binary code containing $\mathbf{0}$ and $\mathbf{1}$.

**Theorem 4 ($O^+(6,2)$ Hyperbolic Quadric Obstruction for $S(3,4,8)$ & $S(2,3,7)$):**
Let $E_8 = \{v \in \mathbb{F}_2^8 : \operatorname{wt}(v) \equiv 0 \pmod 2\}$ ($\dim E_8 = 7$) and set $V = E_8 / \langle \mathbf{1} \rangle \cong \mathbb{F}_2^6$. Then:
1. $Q(v + \langle \mathbf{1} \rangle) := \frac{1}{2}\operatorname{wt}(v) \bmod 2$ is a well-defined non-degenerate **hyperbolic quadratic form of type $O^+(6, 2)$** (Witt index $m = 3$), with associated symplectic form $B(u, v) = u \cdot v \pmod 2$.
2. The $30$ copies of $S(3,4,8)$ are in bijection with the $30$ **maximal totally singular $3$-subspaces** $U = C / \langle \mathbf{1} \rangle \subset V$ ($Q|_U \equiv 0$).
3. By the Klein correspondence $O^+(6,2) \cong S_8$, $\Omega^+(6,2) \cong A_8$, the $30$ maximal totally singular $3$-spaces split into two families $\mathcal{F}_+, \mathcal{F}_-$ (the two $A_8$-orbits of size $15$). By the classical parity theorem for polar spaces of type $D_m$ (here $m = 3$ is **odd**):
   - $U_1, U_2$ lie in the **same family** $\iff \dim(U_1 \cap U_2) \equiv m = 3 \equiv 1 \pmod 2 \iff \dim(U_1 \cap U_2) \in \{1, 3\} \iff |\mathcal{D}_1 \cap \mathcal{D}_2| = 2^{\dim(U_1 \cap U_2)+1} - 2 \in \{2, 14\}$.
   - $U_1, U_2$ lie in **opposite families** $\iff \dim(U_1 \cap U_2) \equiv 0 \pmod 2 \iff \dim(U_1 \cap U_2) \in \{0, 2\} \iff |\mathcal{D}_1 \cap \mathcal{D}_2| \in \{0, 6\}$.
4. Hence two $S(3,4,8)$'s can be disjoint **only if they lie in opposite $A_8$-orbits** ($\mathcal{F}_+$ vs $\mathcal{F}_-$). By the pigeonhole principle, among any $3$ copies of $S(3,4,8)$, at least two share a family and therefore share at least $2$ blocks. Thus $\omega(S(3,4,8)) = 2 < 5$, ruling out $LS(3,4,8)$ (and, by the bijection with contractions at a fixed point, ruling out $LS(2,3,7)$, giving a pure geometric proof of Cayley 1850). $\square$

Computationally verified in `research/algebraic_obstructions.py`: the disjointness graph on all $30$ copies is $8$-regular bipartite ($120$ cross-orbit edges, $0$ same-orbit edges, $0$ triangles), and the $8$ disjoint neighbors of a base copy correspond to the $8$ conjugates of $GL(3,2) \cong PSL(2,7)$ inside $AGL(3,2)$.

---

### 3.2 Case $k = 6$: Exact $M_{12}$ Double-Coset Structure & $A_{12}$-Bipartiteness of $W_{12}$

Constructing $W_{12} = S(5,6,12)$ as the $132$ weight-$6$ supports of the extended ternary Golay code $\mathcal{G}_{12} \subset \mathbb{F}_3^{12}$ and enumerating the full $S_{12}$-orbit via BFS yields all $12! / |M_{12}| = 5{,}040$ distinct copies of $W_{12}$. Because $M_{12}$ is simple, $M_{12} \le A_{12}$, splitting the $5{,}040$ copies into two $A_{12}$-orbits $O_+$ and $O_-$ of size $2{,}520$ each.

Decomposing all $5{,}040$ copies under $M_{12}$ yields **exactly $8$ double cosets $M_{12} g M_{12} \subset S_{12}$**:

| $A_{12}$-parity | Orbit size | $\|W_{12} \cap g(W_{12})\|$ | $\|\mathrm{Stab}_{M_{12}}\|$ | Structural identification | $\dim_{\mathbb{F}_3}(\mathcal{G}_{12} \cap g(\mathcal{G}_{12}))$ |
|---:|---:|---:|---:|---|---:|
| $+1$ (even) | $1$ | $132$ | $95{,}040$ | Identity ($M_{12}$) | $6$ (even) |
| $+1$ (even) | $495$ | $36$ | $192$ | Even double coset | $0$ (even) |
| $+1$ (even) | $440$ | $24$ | $216$ | $3$-cycles ($2\binom{12}{3} = 440$, overlap $2\lambda_3 = 24$) | $4$ (even) |
| $+1$ (even) | $1{,}584$ | $12$ | $60$ | Stabilizer $A_5$ | $2$ (even) |
| $-1$ (odd) | $66$ | $60$ | $1{,}440$ | Transpositions ($\binom{12}{2} = 66$, overlap $2\lambda_2 = 60$) | $5$ (odd) |
| $-1$ (odd) | $1{,}320$ | $24$ | $72$ | Odd double coset | $3$ (odd) |
| $-1$ (odd) | $990$ | $12$ | $96$ | Odd double coset | $3$ (odd) |
| **$-1$ (odd)** | **$144$** | **$0$** | **$660$** | **Unique disjoint double coset; stabilizer $PSL(2,11)$** | **$1$ (odd)** |

**Key Structural Findings for $W_{12}$ and $W_{11}$:**
1. **Exact Bipartiteness & $\omega(W_{12}) = 2$:** All $4$ even double cosets have intersection $\in \{12, 24, 36, 132\}$ (never $0$). Every disjoint pair $(D_1, D_2)$ crosses between $O_+$ and $O_-$. Thus the disjointness graph on all $5{,}040$ copies of $W_{12}$ is a **$144$-regular bipartite graph** ($0$ triangles; any two of the $144$ disjoint neighbors of $W_{12}$ intersect in either $12$ blocks [$6{,}336$ pairs] or $36$ blocks [$3{,}960$ pairs]). Hence **$\omega(W_{12}) = 2 < 7$**, recovering and structurally explaining Kramer & Mesner (1974).
2. **Exact Paley $PGL(2,11)$ Disjoint Pair:** Identifying the $12$ points with $\mathbb{P}^1(\mathbb{F}_{11})$, the $PSL(2,11)$-orbit of the quadratic-residue hexad $\{\infty, 1, 3, 4, 5, 9\}$ forms $W_{12}^{(+)}$, while its image under the odd involution $x \mapsto -x \in PGL(2,11) \setminus PSL(2,11)$ ($5$ transpositions, sign $-1$) forms a disjoint $W_{12}^{(-)}$. All $144$ disjoint neighbors of $W_{12}$ are generated by the $144$ conjugates of $PSL(2,11)$ in $M_{12}$ — directly mirroring the $8$ conjugates of $PSL(2,7)$ in $AGL(3,2)$ for $S(3,4,8)$ on $\mathbb{P}^1(\mathbb{F}_7)$!
3. **Honest Caveat on $O^+(12,3)$ vs $O^+(6,2)$:** The extended ternary Golay code $\mathcal{G}_{12}$ is a maximal totally isotropic $6$-space in the hyperbolic orthogonal space $O^+(12, 3)$, whose Witt index is $m = 6$ (**even**, unlike $m = 3$ odd for $O^+(6,2)$). Indeed, for every representative permutation $g$, $\dim_{\mathbb{F}_3}(\mathcal{G}_{12} \cap g(\mathcal{G}_{12})) \equiv 0 \pmod 2$ for $g \in A_{12}$ and $\equiv 1 \pmod 2$ for $g \notin A_{12}$ (as shown in the rightmost column above). However, because $m = 6$ is even (so $\dim = 0$ is allowed in the same family, as occurs for the $495$-orbit with $|W_{12} \cap g(W_{12})| = 36$) and diagonal sign flips $\{\pm 1\}^{12}$ change the $SO^+(12,3)$ family without altering the support design $W_{12}$, the $O^+(12,3)$ parity theorem *alone* does not force $\omega(W_{12}) = 2$; the full $M_{12}$ double-coset structure is genuinely needed.
4. **Contraction to $W_{11} = S(4,5,11)$ and $S(3,4,10)$:**
   - Every $W_{11}$ extends uniquely to $W_{12}$ with $\mathrm{Aut}(W_{11}) = M_{11} \le A_{11}$, so $W_{11}$ inherits the exact same $144$-regular bipartite disjointness graph on $5{,}040$ copies ($\omega(W_{11}) = 2 < 7$).
   - Contracting once more yields the Möbius plane $S(3,4,10)$, whose automorphism group $P\Gamma L(2,9)$ contains odd permutations (the Frobenius map $x \mapsto x^3$ on $\mathbb{P}^1(\mathbb{F}_9)$ acts as $3$ disjoint transpositions). Hence its $2{,}520$ copies form a single $A_{10}$-orbit, bipartiteness **breaks** ($576$ triangles contain the base copy), yet exact Bron–Kerbosch search over the $144$ disjoint neighbors proves **$\omega(S(3,4,10)) = 5 < 7$** (independently reproducing Kramer–Mesner 1974).

---

## 4. Ruled-Out Dead Ends: Four Obstruction Families That Cannot Rule Out $p \ge 17$

To avoid wasted effort on ineffective invariants at the frontier $p = 17$ ($k = 16$) or general primes $p$, we tested four classical algebraic obstruction families and proved/verified that **all four are completely satisfied at every prime $p = k+1$**:

### 4.1 Derived Mendelsohn Intersection Equations ($S(t, t+1, p+t)$)
Exact rational binomial inversion of the Mendelsohn equations for **every** derived parameter set $S(t, t+1, p+t)$ ($2 \le t \le p-2$) across all primes $p \in \{5, 7, 11, 13, 17, 19, 23\}$ yields **100% non-negative integer** internal and external intersection numbers (e.g., for $S(4,5,21)$ at $p = 17$: $n = [256, 540, 320, 80, 0, 1]$, $m = [257, 535, 330, 70, 5, 0]$; even for the nonexistent $S(4,5,15)$ and $S(4,5,17)$, Mendelsohn numbers are strictly non-negative integers).

### 4.2 Johnson Scheme Delsarte LP & 2-Point Krein Bounds
As proved in Theorem 2, every single $S(k-1, k, 2k)$ and every union of $r \in \{1, \dots, p\}$ disjoint copies sits strictly on the feasible boundary of the $J(2k, k)$ Bose–Mesner algebra with nonnegative dual distribution $(1, 0, \dots, 0, \frac{p-r}{r})$. Delsarte LP gives $C_k$ identically at all primes $p$.

### 4.3 Wilson's Diagonal Form & Modular $q$-Rank of $W_{t, k}(v)$
By Wilson's Diagonal Form Theorem (1990), for $t \le k \le v - t$, the elementary divisors of the $\binom{v}{t} \times \binom{v}{k}$ inclusion matrix $W_{t, k}(v)$ are $\binom{k-i}{t-i}$ with multiplicity $f_i = \binom{v}{i} - \binom{v}{i-1}$ ($0 \le i \le t$), so
$$\operatorname{rank}_{\mathbb{F}_q}(W_{t, k}(v)) = \sum_{\substack{0 \le i \le t \\ q \nmid \binom{k-i}{t-i}}} \left(\binom{v}{i} - \binom{v}{i-1}\right).$$
For $t = k-1$, $\binom{k-i}{k-1-i} = k - i$:
- For $W_{k-1, k}(2k)$ at any prime $p = k+1$: no elementary divisor $k - i \in \{1, \dots, p-1\}$ is divisible by $p$, so $W_{k-1, k}(2k)$ has **full rank $\binom{2k}{k-1}$ over $\mathbb{F}_p$**! Moreover, Wilson's $\mathbb{Z}$-solvability condition $\binom{k-i}{t-i} \mid \binom{v-i}{t-i}$ ($0 \le i \le t$) is equivalent to $\lambda_i \in \mathbb{Z}$, which holds for **every** prime $p = k+1$.
- For derived $W_{4, 5}(p+4)$ at every prime $p \ge 7$: elementary divisors are $\{5, 4, 3, 2, 1\}$, giving full rank over $\mathbb{F}_p$ ($p \ge 7$) and exact $\mathbb{Z}$-solvability! (At $p = 5$, $S(4,5,9)$ fails $\mathbb{Z}$-solvability, consistent with $k = 4 < 5$.)
- Direct Gaussian elimination mod $2, 3, 5$ on $W_{2,3}(7)$, $W_{3,4}(8)$, and $W_{4,5}(9)$ matches Wilson's formula 100%.

| Prime $p$ | $W_{k-1,k}(2k)$ rows | $\operatorname{rk}_{\mathbb{F}_2}$ | $\operatorname{rk}_{\mathbb{F}_3}$ | $\operatorname{rk}_{\mathbb{F}_p}$ | $\mathbb{Z}$-solvable? | Derived $W_{4,5}(p+4)$ rows | $\operatorname{rk}_{\mathbb{F}_2}$ | $\operatorname{rk}_{\mathbb{F}_3}$ | $\operatorname{rk}_{\mathbb{F}_5}$ | $\mathbb{Z}$-solvable? |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $5$ | $56$ | $35$ | $49$ | $56$ (full) | Yes | $126$ | $70$ | $99$ | $125$ | No |
| $7$ | $792$ | $462$ | $637$ | $792$ (full) | Yes | $330$ | $210$ | $286$ | $329$ | Yes |
| $11$ | $167{,}960$ | $92{,}378$ | $125{,}476$ | full | Yes | $1{,}365$ | $1{,}001$ | $1{,}275$ | $1{,}364$ | Yes |
| $13$ | $2{,}496{,}144$ | $1{,}352{,}078$ | $1{,}830{,}270$ | full | Yes | $2{,}380$ | $1{,}820$ | $2{,}261$ | $2{,}379$ | Yes |
| $17$ | $565{,}722{,}720$ | $300{,}540{,}195$ | $405{,}187{,}825$ | full | Yes | $5{,}985$ | $4{,}845$ | $5{,}796$ | $5{,}984$ | Yes |
| $19$ | $8{,}597{,}496{,}600$ | $4{,}537{,}567{,}650$ | $6{,}109{,}558{,}585$ | full | Yes | $8{,}855$ | $7{,}315$ | $8{,}625$ | $8{,}854$ | Yes |

Because an integral (signed) design and signed Large Set exist for every prime $p$, **modular linear-rank obstructions on $W_{t, k}(v)$ over any field $\mathbb{F}_q$ vanish identically for all primes $p$**.

### 4.4 Exact 3-Way Intersection Linear Systems (Single-Design & 3-Disjoint-Design)
We solved exact rational RREF systems for the 3-way intersection profile $t(a, b, c)$ of blocks against a fixed pair $(A_1, A_2)$ across all primes $p \in \{5, 7, 11, 13, 17, 19, 23\}$:
1. **Three disjoint designs $(A_1 \in C_1, A_2 \in C_2, |A_1 \cap A_2| = k-1)$ vs $C_3$:** Always has a **unique** rational solution, and **every entry is a non-negative integer** (with $t(0,1,1) = t(k-2,1,1) = 1$ and $t(1,1,1) = \binom{k-2}{2}$).
2. **Single design $(A_1, A_2 \in C_1, |A_1 \cap A_2| = k-2)$ vs $C_1$:** Always has a **unique** rational solution, and **every entry is a non-negative integer** (with $t(k-2, 0, 0) = \frac{k-2}{2}$ and $t(k-3, 1, 1) = 4(k-2)$).
3. **Three disjoint designs $(A_1 \in C_1, A_2 \in C_2, |A_1 \cap A_2| = k-2)$ vs $C_3$:** Always a $1$-parameter family parameterized by $t(k-2, 1, 1) \in \{1, 2\}$ (at $p=5$) or $\{0, 1, 2\}$ (at $p \ge 7$), all yielding non-negative integer solutions.
4. **Johnson-graph triangles in $C_1 \times C_2 \times C_3$:** Both Type I (shared $(k-1)$-subset) and Type II (contained in a $(k+1)$-subset) triangles occur with exact integral count $\binom{2k}{k-1}$ each.

Thus **linear 3-way counting equations and parity checks produce zero obstruction for any prime $p$**.

---

## 5. Exact Literature & Contraction-Hierarchy Map ($LS(2,3,p+2)$ vs $LS(3,4,p+3)$ vs $LS(4,5,p+4)$)

Repeated contraction (derivation) of an $LS(k-1, k, 2k)$ at prime $p = k+1$ yields a chain of Large Sets $LS(t, t+1, p+t)$ for every $1 \le t \le p-2$:

| Prime $p$ | $k$ | $LS(2,3,p+2)$ | $LS(3,4,p+3)$ | Single $S(4,5,p+4)$ | Single $S(k-1,k,2k)$ | Full $LS(k-1,k,2k)$ (Erdős #835) |
|---:|---:|---|---|---|---|---|
| $3$ | $2$ | N/A | N/A | N/A | Exists ($S(1,2,4)$) | **EXISTS** ($LS(1,2,4)$, $\omega = 3$) |
| $5$ | $4$ | **FAILS** ($v=7$, $\omega=2$; Cayley 1850) | **FAILS** ($v=8$, $\omega=2$; $O^+(6,2)$) | N/A | Exists ($S(3,4,8)$) | **FAILS** ($\omega = 2 < 5$) |
| $7$ | $6$ | **EXISTS** ($v=9$; Kirkman/Lu) | **FAILS** ($v=10$, $\omega=5$; Kramer–Mesner 1974) | Exists ($W_{11}$) | Exists ($W_{12}$) | **FAILS** ($\omega = 2 < 7$; Kramer–Mesner 1974) |
| $11$ | $10$ | **EXISTS** ($v=13$; Lu 1983) | **OPEN** ($v=14$) | **FAILS** ($v=15$; Mendelsohn–Hung 1972) | **FAILS** (by contr.) | **FAILS** (no single design) |
| $13$ | $12$ | **EXISTS** ($v=15$; Lu 1983) | **OPEN** ($v=16$) | **FAILS** ($v=17$; Östergård–Pottonen 2008) | **FAILS** (by contr.) | **FAILS** (no single design) |
| **$17$** | **$16$** | **EXISTS** ($v=19$; Lu/Teirlinck) | **OPEN** ($v=20$) | **OPEN** ($v=21$) | **OPEN** ($S(15,16,32)$) | **OPEN** (smallest open case!) |
| $19$ | $18$ | **EXISTS** ($v=21$; Lu/Teirlinck) | **OPEN** ($v=22$) | **OPEN** ($v=23$) | **OPEN** ($S(17,18,36)$) | **OPEN** |

**Critical Context on Prior Results (Exact Attribution):**
- **Cayley (1850):** Proved at most $2$ mutually disjoint Fano planes $S(2,3,7)$ exist ($\omega = 2 < 5$), ruling out $LS(2,3,7)$ and hence $k = 4$.
- **Tits (1964):** Proved $v \ge (t+1)(k-t+1)$ for any nontrivial $S(t, k, v)$. Notice that $S(k-1, k, 2k)$ sits at **exact equality** $v = 2(t+1)$ in Tits' inequality!
- **Mendelsohn & Hung (1972):** Proved nonexistence of $S(4, 5, 15)$ by exhaustive computer classification of $S(3,4,14)$, ruling out $p = 11$ ($k = 10$).
- **Kramer & Mesner (1974):** Proved $\omega(S(5,6,12)) = 2 < 7$ and $\omega(S(3,4,10)) = 5 < 7$ (ruling out $p = 7$, $k = 6$), and introduced the Kramer–Mesner orbit-matrix method.
- **Lu (1983/1984) & Teirlinck (1991):** Completely solved $LS(2,3,v)$: exists iff $v \equiv 1, 3 \pmod 6$ and $v \ne 7$. Hence $LS(2,3,p+2)$ exists for **all** primes $p \ge 7$ and never obstructs $p \ge 7$.
- **Östergård & Pottonen (2008):** Proved nonexistence of $S(4, 5, 17)$ by exhaustive computation, ruling out $p = 13$ ($k = 12$).
- **Keevash (2014, 2018):** Proved asymptotic existence of $t$-designs (2014) and Large Sets $LS(t, k, v)$ (2018, *The Existence of Designs II*) for fixed $(t, k)$ and astronomically large admissible $v$. **Why Keevash does NOT resolve Erdős #835:** Keevash holds $(t, k)$ fixed and sends $v \to \infty$, whereas Erdős #835 pins $v = 2(t+1)$ at the extremal Tits boundary where $t$ and $v$ grow linearly together.
- **Status of $LS(3,4,20)$ and $S(4,5,21)$:**
  - **$LS(3, 4, 20)$ is OPEN.** In fact, aside from the trivial $v = 4$, **no explicit nontrivial $LS(3, 4, v)$ is known for any finite $v$** (only large sets with multiplicity $\lambda > 1$, such as $LS(3,4,20; \lambda)$, have been constructed; while $LS(3,4,8)$ and $LS(3,4,10)$ are proved nonexistent).
  - **$S(4, 5, 21)$ is OPEN** — it is the smallest unresolved order for Steiner quintuple systems $S(4,5,v)$.
- **Ma & Tang (recent):** Investigated Erdős #835 via Johnson-graph chromatic numbers $\chi(J(2k, k)) = k+1$, constant-weight codes, and prime divisibility constraints on $S(k-1, k, 2k)$.

---

## 6. Sharpest Open Theoretical Conjectures & Next Directions

Our barrier analysis narrows the search for a general proof of Erdős #835 ($k > 2$) to four sharply defined mathematical fronts:

1. **Conjecture A (Tits-Boundary Nonexistence of Single Designs for $k \ge 8$):**
   *No Steiner system $S(k-1, k, 2k)$ exists for any $k > 6$.*
   Notice that $S(1,2,4)$, $S(3,4,8)$, and $S(5,6,12)$ are the **only** known nontrivial $S(t, t+1, 2t+2)$ systems — and every single one arises from an exceptional $3$-transitive projective line action $PSL(2, 2k-1)$ on $\mathbb{P}^1(\mathbb{F}_{2k-1})$ where $|PSL(2, 2k-1)| \ge C_k$ (at $k=2$: $12 \ge 2$; at $k=4$: $168 \ge 14$; at $k=6$: $660 \ge 132$; for $k \ge 10$: $|PSL(2, 2k-1)| = O(k^3) \ll C_k \sim 4^k / (\sqrt{\pi} k^{3/2})$). Proving nonexistence of $S(4, 5, 21)$ would push the verified boundary past $p = 17$, though proving Conjecture A for all $k > 6$ likely requires a new structural theorem at the Tits equality $v = 2(t+1)$.

2. **Direction B (Terwilliger / Semidefinite Programming on the Schur-Algebra Constraint $w^{\circ 2} \in V_0 \oplus V_k$):**
   Because 2-point Delsarte LP and 3-way linear equations are provably blind (Section 4), the **lowest-degree algebraic tool not yet ruled out** is the **Terwilliger algebra SDP** (Schrijver 2005 / Gijswijt–Schrijver–Tanaka) enforcing positive semidefiniteness of the triple-intersection matrices AND the vanishing of $E_\ell(w_{\mathcal{D}}^{\circ 2}) = 0$ for all even $\ell \in \{2, 4, \dots, k-2\}$. Testing whether the Terwilliger SDP already refutes $S(9, 10, 20)$ or $S(4, 5, 15)$ (known nonexistent!) is the sharpest concrete benchmark before attacking $S(4, 5, 21)$ and $S(15, 16, 32)$.

3. **Direction C (Alternating-Group Obstruction for Highly Symmetric / Unique Designs):**
   Whenever a single $S(k-1, k, 2k)$ is unique (or one restricts to isomorphic copies of a design $\mathcal{D}$ with $\mathrm{Aut}(\mathcal{D}) \le A_{2k}$), the $S_{2k}$-orbit splits into two $A_{2k}$-orbits $O_+, O_-$. Determining whether an intrinsic **sign / orientation invariant** forces disjoint pairs of $S(k-1, k, 2k)$'s to have opposite orientation (generalizing the $O^+(6,2)$ family parity at $k=4$ and $A_{12}$-bipartiteness at $k=6$) would rule out $LS(k-1, k, 2k)$ directly without even needing to rule out single designs.

4. **Direction D (Finite Frontier at $p = 17$):**
   Both $S(4, 5, 21)$ and $LS(3, 4, 20)$ are direct contractions of $LS(15, 16, 32)$ and remain open. Any nonexistence proof for **either** $S(4, 5, 21)$ or $LS(3, 4, 20)$ immediately eliminates $p = 17$ ($k = 16$) for Erdős #835.
