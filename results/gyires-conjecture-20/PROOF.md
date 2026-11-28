# Gyires's Permanent Ratio Conjecture (Minc Conjecture 20): Complete Exact Resolution at Order $n = 4$ and Quantitative All-$n$ Theorems

This dossier unifies two companion proof tracks, both formalized end-to-end in Lean 4.33.1 + Mathlib (`formal/Conjectures/GyiresConjecture20/`, 16 modules, 13,761 LOC, 45/45 headline theorems strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`):

- **Part I — Complete Exact Resolution at Order $n = 4$ (`Ω_4`):** Proves the stronger single-term inequality $32\operatorname{per}(A)^2 \ge 3\operatorname{per}(AA^T)$ and Gyires's Conjecture 20 on **all** of the 9-dimensional Birkhoff polytope $\Omega_4$ with equality iff $A = J_4$, plus the 829$\times$ Q20 tree compression (`emit_lean_trees.cpp`, 4,726 kernel-verified leaves across 27 shards covering $\|A - J_4\|_F^2 \ge 1/4$) used in Lean 4.
- **Part II — All-$n$ Structural Theorems, Exact $n = 3$ Contraction/VdW/$\mathcal{G}_3$, and Explicit All-$n$ $J_n$-Neighborhoods:** Proves the all-$n$ structural equivalences and Van der Waerden depth barrier, all-$n$ permutation-equivalent PSD matrices, all-$n$ $S_n$-symmetric Lorentzian polynomials and uniform-plus-identity matrices $A_\beta = (1-\beta)J_n + \beta I_n$ (including negative $\beta$), complete zero-computer $n = 3$, explicit all-$n$ Frobenius ($\|A-J_n\|_F \le \frac{1}{10}n^{-5/12}$) and dimension-independent Schatten-1 / low-rank neighborhoods around $J_n$, the continuous 1D truncated-Gaussian mother inequality, and the conditional all-$n$ `BAL-AVG` reduction.

**Honest Scope Boundary:** Unrestricted Gyires Conjecture 20 and $\mathcal{G}_n(A)$ on the interior of $\Omega_n$ away from $J_n$ remain **open** for general $n \ge 5$.

---

# Part I: Complete Exact Proof at Order $n = 4$

# Complete Exact Proof of Gyires's Permanent Ratio Conjecture (Minc Conjecture 20) at $n = 4$

## 0. Exact Statement & Provenance
- **Target:** Gyires's Permanent Ratio Conjecture (B. Gyires, 1978; H. Minc, *Permanents*, Conjecture 20 / 1983 survey) at the first open order $n = 4$, together with its stronger single-term form.
- **Context:** Classical for $n \le 3$; Yair Lavi (2026) resolved $n = 4$ on the boundary $\partial \Omega_4$ and in a neighborhood of $J_4$, leaving the interior of the $9$-dimensional Birkhoff polytope $\Omega_4$ open. Here we give a complete, self-contained, zero-floating-point proof for **all** of $\Omega_4$ (including the full interior and boundary uniformly, with exact equality characterization).
- **Exact Statements:**
  - **Theorem T1 (Stronger Single-Term Inequality at $n = 4$):** For every $4 \times 4$ doubly stochastic matrix $A \in \Omega_4$,
    $$G_4(A) := 32\,\operatorname{per}(A)^2 - 3\,\operatorname{per}(A A^T) \ge 0,$$
    with equality if and only if $A = J_4 := \frac{1}{4}\mathbf{1}\mathbf{1}^T$.
  - **Corollary C1 (Gyires's Conjecture 20 at $n = 4$):** For every $A \in \Omega_4$,
    $$F_4(A) := 128\,\operatorname{per}(A)^2 - 3\big(\operatorname{per}(A A^T) + \operatorname{per}(A^T A) + 2\,\operatorname{per}(A^2)\big) \ge 0,$$
    equivalently $4\,\operatorname{per}(A)^2 \ge \frac{4!}{4^4}\big(\operatorname{per}(A A^T) + \operatorname{per}(A^T A) + 2\,\operatorname{per}(A^2)\big)$, with equality if and only if $A = J_4$.
- **Status:** `[REFEREE-VERIFIED — PASS (#359, referee-gyires)]`
- **Exact Conventions:**
  - $\Omega_4 := \{A \in \mathbb{R}_{\ge 0}^{4 \times 4} : A \mathbf{1} = \mathbf{1},\; A^T \mathbf{1} = \mathbf{1}\}$ (1-indexed entries $A_{ij}$ for $i,j \in \{1,2,3,4\}$).
  - $H := \frac{1}{2}\begin{pmatrix}1&1&1&1\\1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1\end{pmatrix}$ (symmetric orthogonal Walsh–Hadamard matrix).
  - For $X \in \mathbb{R}^{3 \times 3}$, define $Q_{\text{row}}(X) := \sum_{i=1}^3 \sum_{1 \le j_1 < j_2 \le 3} x_{i j_1}^2 x_{i j_2}^2$, $Q_{\text{col}}(X) := \sum_{j=1}^3 \sum_{1 \le i_1 < i_2 \le 3} x_{i_1 j}^2 x_{i_2 j}^2$, and $Q(X) := Q_{\text{row}}(X) + Q_{\text{col}}(X) \ge 0$.
  - All computational anchors use **100% exact rational / integer (`Fraction` and `__int128` Q30 fixed-point outward-rounded interval) arithmetic** with zero uncertified floating-point operations.
  - Verification artifacts in ``:
    - [verify_all_n4.py](file://verify_all_n4.py) (unified symbolic + rational + end-to-end runner),
    - [certify_4d_exact.cpp](file://certify_4d_exact.cpp) (zero-float Q30 `__int128` 4D interval certifier).

---

## 1. Lemma Dependency DAG & Contracts

| Node | Statement Summary | Exact Domain / Hypotheses | Dependencies | Verification Mode |
| :--- | :--- | :--- | :--- | :--- |
| **L1** | Walsh–Hadamard parametrization, $S_3$ row-sorting symmetry, $0 \preceq Z \preceq I_3$, and $\ell_1 \le 1$ row/col norm bound | $A \in \Omega_4$ | — | Lamport + `verify_all_n4.py#check_L1_walsh_group` |
| **L2** | Exact degree-4 permanent polynomial identity for $H \operatorname{diag}(1, X) H$ and cubic identity $\frac{1}{4}\operatorname{per}(X) = \frac{1}{6} S_3(E)$ | Any $X \in \mathbb{R}^{3 \times 3}$ | L1 | Exact $\mathbb{Q}[X]$ (`verify_all_n4.py#check_L2_perm_identity`) |
| **L3** | Sharp 3-vector quartic bound $q^*(R)$, piecewise convexity on $[0,\tfrac{1}{3}], [\tfrac{1}{3},\tfrac{1}{2}], [\tfrac{1}{2},1]$, and strict monotonicity of $s_{\min}(R)$ | $x,y,z \ge 0,\; x+y+z \le 1,\; x^2+y^2+z^2 = R \in [0,1]$ | — | Lamport + `verify_all_n4.py#check_L3_qstar_identities` |
| **L4** | Two elementary cubic lower bounds on $\frac{1}{4}\operatorname{per}(Y)$ (row/col CS and entrywise nonnegativity CS) | (a) Any $X \in \mathbb{R}^{3\times 3}$; (b) $A \in \Omega_4$ | L1, L2 | Lamport + `verify_all_n4.py#check_L4_cubic_identities` |
| **L5** | Three elementary upper bounds on $Q(Y)$: Rook-graph $\tfrac{1}{3}s^2$, row/col CS $\tfrac{2}{3}u$, and coupled row-vector CS on 12 box edges | $A \in \Omega_4$ | L1, L3 | Lamport (100% elementary) |
| **L6** | Capped column quartic bound $\Phi_1(s, C_{\min}, C_{\max})$ and coupled $M$-step column-penalty ladder for $\tfrac{3}{8}Q_{\text{col}}(Y) - \tfrac{1}{4}\operatorname{per}(Y)$ | $A \in \Omega_4$ | L1, L3, L4 | Lamport (100% elementary) |
| **L7** | Exact Newton-coupled decomposition of $\operatorname{per}(AA^T) = P(Z)$ and three upper bounds on $\det(Z)$ | $0 \preceq Z \preceq I_3$ symmetric $3\times 3$ | L1, L2 | Lamport + `verify_all_n4.py#check_L7_newton_and_det` |
| **L8** | Sound Abel-summation upper bound on off-diagonal term $T_{\text{off}}(Z)$ | $0 \preceq Z \preceq I_3$, box $(A,B,C,K)$ | L7 | Lamport (100% elementary) |
| **L9** | Analytic Ball: $G_4(A) > 0$ for $0 < s \le \tfrac{9}{20}$ | $A \in \Omega_4,\; 0 < \|A - J_4\|_F^2 \le \tfrac{9}{20}$ | L1, L2, L4, L5 | Pen-and-paper + `verify_all_n4.py#check_L9_analytic_ball` |
| **L10** | Outer Region: $G_4(A) > 0$ for $s \ge \tfrac{9}{20}$ via exact 4D Q30 `__int128` interval certification | $A \in \Omega_4,\; \|A - J_4\|_F^2 \ge \tfrac{9}{20}$ | L1--L8 | Zero-float Q30 (`verify_all_n4.py#check_L10_exact_4d_certifier`) |
| **T1** | Stronger Single-Term Inequality $32\operatorname{per}(A)^2 \ge 3\operatorname{per}(AA^T)$, equality iff $A = J_4$ | All $A \in \Omega_4$ | L1, L9, L10 | Exhaustive split ($s = 0$, $0 < s \le \tfrac{9}{20}$, $s \ge \tfrac{9}{20}$) |
| **C1** | Gyires's Conjecture 20 at $n = 4$, equality iff $A = J_4$ | All $A \in \Omega_4$ | T1 | Elementary Binet–Minc Cauchy–Schwarz |

---

## 2. Structured Proofs

### Lemma L1 (Walsh–Hadamard Parametrization, $S_3$ Symmetry, and $\ell_1$ Bound)

**L1.** For every $A \in \Omega_4$, write $A = J_4 + E$. Then:
(a) $H A H = \operatorname{diag}(1, Y)$ for a unique $Y \in \mathbb{R}^{3 \times 3}$, and $H (A A^T) H = \operatorname{diag}(1, Z)$ where $Z := Y Y^T$ satisfies $0 \preceq Z \preceq I_3$. Moreover $s := \|Y\|_F^2 = \|E\|_F^2 = \operatorname{tr}(Z) \in [0, 3]$, $u := \|Z\|_F^2 \in [s^2/3, u_{\max}(s)]$ where $u_{\max}(s) = \lfloor s \rfloor + (s - \lfloor s \rfloor)^2$ (for $s \in [0, 3]$), and $A = J_4 \iff s = 0$ (where $G_4(J_4) = 0$).
(b) Every row and every column of $Y$ has $\ell_1$-norm at most $1$:
$$\sum_{j=1}^3 |y_{ij}| \le 1 \quad (i = 1, 2, 3), \qquad \sum_{i=1}^3 |y_{ij}| \le 1 \quad (j = 1, 2, 3).$$
(c) Without loss of generality (replacing $A$ by $Q_\pi A$ for a $4 \times 4$ permutation matrix $Q_\pi$, which preserves $\Omega_4$, $\operatorname{per}(A)$, and $\operatorname{per}(A A^T)$), the row squared norms $R_i := \sum_{j=1}^3 y_{ij}^2 = z_{ii}$ satisfy $1 \ge a \ge b \ge c \ge 0$ where $(a, b, c) := (R_1, R_2, R_3)$. `[proved in L1.1--L1.5]`

- **L1.1.** **ASSUME:** $A \in \Omega_4$ and $E = A - J_4$.
- **L1.2.** Proof of (a): `[proved in L1.2.1--L1.2.4]`
  - **L1.2.1.** $H^T = H$, $H^2 = I_4$, $H J_4 H = \operatorname{diag}(1, 0, 0, 0)$, and at $A = J_4$, $\operatorname{per}(J_4) = \frac{3}{32}$, $\operatorname{per}(J_4^2) = \frac{3}{32}$, $G_4(J_4) = 32(\frac{3}{32})^2 - 3(\frac{3}{32}) = 0$. `[COMPUTED: verify_all_n4.py#check_L1_walsh_group]`
  - **L1.2.2.** Since $A \mathbf{1} = \mathbf{1}$ and $A^T \mathbf{1} = \mathbf{1}$, the first column of $H$ is $\frac{1}{2}\mathbf{1}$, so $H A H e_1 = e_1$ and $(H A H)^T e_1 = e_1$. Hence $H A H = \operatorname{diag}(1, Y)$ for $Y \in \mathbb{R}^{3 \times 3}$, $H E H = \operatorname{diag}(0, Y)$, and by orthogonal invariance $\|Y\|_F^2 = \|E\|_F^2 =: s$, with $s = 0 \iff Y = 0 \iff A = J_4$. `[by L1.1, L1.2.1]`
  - **L1.2.3.** $H(A A^T)H = (H A H)(H A H)^T = \operatorname{diag}(1, Y Y^T) = \operatorname{diag}(1, Z)$ with $Z = Y Y^T \succeq 0$. Since $A A^T \in \Omega_4$ has spectral radius $1$, every eigenvalue $\lambda_i$ of $Z$ satisfies $0 \le \lambda_i \le 1$, hence $0 \preceq Z \preceq I_3$ and $s = \sum_{i=1}^3 \lambda_i \in [0, 3]$. `[by L1.2.2]`
  - **L1.2.4.** By Cauchy–Schwarz, $u = \sum_{i=1}^3 \lambda_i^2 \ge \frac{1}{3}(\sum_{i=1}^3 \lambda_i)^2 = s^2/3$. Since $\lambda \mapsto \sum \lambda_i^2$ is convex on the polytope $\{\lambda \in [0, 1]^3 : \sum \lambda_i = s\}$, its maximum is attained at a vertex (at most one coordinate in $(0, 1)$), yielding $u \le u_{\max}(s) = s^2$ on $[0,1]$, $1+(s-1)^2$ on $[1,2]$, and $2+(s-2)^2$ on $[2,3]$. `[by L1.2.3]`
- **L1.3.** Proof of (b): `[proved in L1.3.1--L1.3.3]`
  - **L1.3.1.** Write $H_{i, \alpha}$ ($i \in \{1,2,3,4\}$, $\alpha \in \{0,1,2,3\}$) with $H_{i,0} = \frac{1}{2}$ and $H_{i,a} \in \{+\frac{1}{2}, -\frac{1}{2}\}$ for $a \in \{1,2,3\}$. From $A = H \operatorname{diag}(1, Y) H$, each entry is $A_{ij} = \frac{1}{4} + \sum_{a,b=1}^3 H_{ia} H_{jb} y_{ab} \ge 0$. `[by L1.1, L1.2.2]`
  - **L1.3.2.** Fix $a \in \{1,2,3\}$ and $j \in \{1,2,3,4\}$. Summing $2 A_{ij} \ge 0$ over the two indices $i$ where $H_{ia} = +\frac{1}{2}$ (resp. $-\frac{1}{2}$) cancels all $a' \ne a$ (by orthogonality of columns of $H$ to column $0$ and column $a$, each column $a' \ne a$ takes values $+\frac{1}{2}$ and $-\frac{1}{2}$ once each on that pair of rows), giving $1 + 2\sum_{b=1}^3 H_{jb} y_{ab} \ge 0$ and $1 - 2\sum_{b=1}^3 H_{jb} y_{ab} \ge 0$, i.e., $\big|\sum_{b=1}^3 (2 H_{jb}) y_{ab}\big| \le 1$. `[by L1.3.1]`
  - **L1.3.3.** As $j$ ranges over $\{1,2,3,4\}$, the sign vectors $\pm(2 H_{j1}, 2 H_{j2}, 2 H_{j3})$ exhaust all $8$ vectors in $\{\pm 1\}^3$, so $\sum_{b=1}^3 |y_{ab}| = \max_{\epsilon \in \{\pm 1\}^3} \big|\sum_{b=1}^3 \epsilon_b y_{ab}\big| \le 1$. Applying the same argument to $A^T \in \Omega_4$ (which replaces $Y$ by $Y^T$) gives $\sum_{a=1}^3 |y_{ab}| \le 1$. `[by L1.3.2]`
- **L1.4.** Proof of (c): For every $\pi \in \operatorname{Stab}_{S_4}(1) \cong S_3$, the $4 \times 4$ permutation matrix $Q_\pi$ satisfies $H Q_\pi H = \operatorname{diag}(1, P_\pi)$ where $\{P_\pi\}$ is the full group of $6$ permutation matrices of size $3 \times 3$. Replacing $A$ by $Q_\pi A \in \Omega_4$ leaves $\operatorname{per}(A)$ and $\operatorname{per}(Q_\pi A A^T Q_\pi^T) = \operatorname{per}(A A^T)$ invariant while replacing $Y$ by $P_\pi Y$, which permutes the rows of $Y$ arbitrarily. Moreover $R_i = \sum_j y_{ij}^2 \le (\sum_j |y_{ij}|)^2 \le 1$. Thus WLOG $1 \ge a \ge b \ge c \ge 0$. `[by L1.3; COMPUTED: verify_all_n4.py#check_L1_walsh_group]`
- **L1.5.** **Q.E.D.:** Discharges L1.1 and establishes L1. `[by L1.2, L1.3, L1.4]`

---

### Lemma L2 (Exact Degree-4 Permanent Polynomial Identity)

**L2.** For every $X \in \mathbb{R}^{3 \times 3}$, letting $M := H \operatorname{diag}(1, X) H$ and $E := M - J_4 = H \operatorname{diag}(0, X) H$:
$$\operatorname{per}(M) = \frac{3}{32} + \frac{1}{16}\|X\|_F^2 + \frac{1}{4}\operatorname{per}(X) + \frac{1}{32}\|X\|_F^4 + \frac{1}{16}\|X X^T\|_F^2 - \frac{3}{8} Q(X),$$
and
$$\frac{1}{4}\operatorname{per}(X) = \frac{1}{6}\sum_{i,j=1}^4 E_{ij}^3.$$
In particular, for $A \in \Omega_4$ with $H A H = \operatorname{diag}(1, Y)$ and $Z = Y Y^T$:
$$\operatorname{per}(A) = \frac{3}{32} + \frac{s}{16} + \frac{1}{4}\operatorname{per}(Y) + \frac{s^2}{32} + \frac{u}{16} - \frac{3}{8} Q(Y),$$
$$\operatorname{per}(A A^T) = P(Z) := \frac{3}{32} + \frac{u}{16} + \frac{1}{4}\operatorname{per}(Z) + \frac{u^2}{32} + \frac{\|Z^2\|_F^2}{16} - \frac{3}{8} Q(Z).$$
`[proved in L2.1--L2.3]`

- **L2.1.** Expanding both sides as exact polynomials in the $9$ indeterminates $x_{11}, \dots, x_{33}$ over $\mathbb{Q}$ yields identical coefficients on all $70$ monomials (zero residual), and identically $\frac{1}{4}\operatorname{per}(X) - \frac{1}{6}\sum_{i,j} E_{ij}^3 \equiv 0$. `[COMPUTED: verify_all_n4.py#check_L2_perm_identity]`
- **L2.2.** Substituting $X = Y$ and $X = Z = Y Y^T$ (noting $Z = Z^T \implies \|Z Z^T\|_F^2 = \|Z^2\|_F^2$) gives the formulas for $\operatorname{per}(A)$ and $\operatorname{per}(A A^T)$. `[by L1, L2.1]`
- **L2.3.** **Q.E.D.:** Establishes L2. `[by L2.1, L2.2]`

---

### Lemma L3 (Sharp 3-Vector Quartic Bound $q^*(R)$ and Monotonicity of $s_{\min}(R)$)

**L3.** For all $x, y, z \ge 0$ with $x + y + z \le 1$ and $x^2 + y^2 + z^2 = R \in [0, 1]$,
$$q(x, y, z) := x^2 y^2 + x^2 z^2 + y^2 z^2 \le q^*(R) := \begin{cases} R^2 / 3, & 0 \le R \le \tfrac{1}{3}, \\ \dfrac{16 + 8(6R - 2)^{3/2} + 3(6R - 2)^2}{432}, & \tfrac{1}{3} \le R \le \tfrac{1}{2}, \\ (1 - R)^2 / 4, & \tfrac{1}{2} \le R \le 1. \end{cases}$$
Furthermore:
(a) $q^*$ is continuous on $[0, 1]$, strictly increasing on $[0, \tfrac{1}{2}]$, strictly decreasing on $[\tfrac{1}{2}, 1]$ with maximum $q^*(\tfrac{1}{2}) = \tfrac{1}{16}$, and convex on each of the three closed intervals $[0, \tfrac{1}{3}]$, $[\tfrac{1}{3}, \tfrac{1}{2}]$, $[\tfrac{1}{2}, 1]$.
(b) $s_{\min}(R) := \sqrt{R^2 - 2 q^*(R)}$ is continuous and strictly increasing on all of $[0, 1]$. `[proved in L3.1--L3.6]`

- **L3.1.** **ASSUME:** $x, y, z \ge 0$, $p_1 := x + y + z \in [0, 1]$, $R := x^2 + y^2 + z^2 \in [0, 1]$, $p_2 := xy + xz + yz = \frac{p_1^2 - R}{2} \ge 0$, $p_3 := xyz \ge 0$. Note $q = p_2^2 - 2 p_1 p_3$.
- **L3.2.** Exhaustive case split on $R \in [0, 1]$: `[proved in L3.2.1--L3.2.3]`
  - **L3.2.1.** **CASE:** $R \in [0, \tfrac{1}{3}]$.
    - **L3.2.1.1.** By $3(a b + a c + b c) \le (a + b + c)^2$ applied to $(x^2, y^2, z^2)$, $q \le R^2/3 = q^*(R)$. `[by L3.1]`
    - **L3.2.1.2.** **Q.E.D.:** Closes Case L3.2.1. `[by L3.2.1.1]`
  - **L3.2.2.** **CASE:** $R \in [\tfrac{1}{2}, 1]$.
    - **L3.2.2.1.** Since $p_1 \le 1$ and $p_3 \ge 0$, $q = p_2^2 - 2 p_1 p_3 \le p_2^2 = \frac{(p_1^2 - R)^2}{4}$. Since $R \le p_1^2 \le 1$, $0 \le p_1^2 - R \le 1 - R$, so $q \le \frac{(1 - R)^2}{4} = q^*(R)$. `[by L3.1]`
    - **L3.2.2.2.** **Q.E.D.:** Closes Case L3.2.2. `[by L3.2.2.1]`
  - **L3.2.3.** **CASE:** $R \in [\tfrac{1}{3}, \tfrac{1}{2}]$. Let $t := \sqrt{6R - 2} \in [0, 1]$, so $R = \frac{t^2 + 2}{6}$. Sub-split on $p_1^2$: `[proved in L3.2.3.1--L3.2.3.3]`
    - **L3.2.3.1.** **CASE:** $p_1^2 \le 2R$. Then $0 \le p_2 = \frac{p_1^2 - R}{2} \le \frac{R}{2}$, so $q \le p_2^2 \le \frac{R^2}{4}$. By the exact identity $16 + 8 t^3 + 3 t^4 - 3(t^2 + 2)^2 = 4(1 - t)^2(1 + 2t) \ge 0$, we have $\frac{R^2}{4} = \frac{3(t^2+2)^2}{432} \le \frac{16 + 8t^3 + 3t^4}{432} = q^*(R)$. `[COMPUTED: verify_all_n4.py#check_L3_qstar_identities]`
    - **L3.2.3.2.** **CASE:** $2R < p_1^2 \le 1$. Note $p_1^2 \le 3R$ by Cauchy–Schwarz, so $u := \sqrt{6R/p_1^2 - 2} \in [t, 1]$. The nonnegative reals $x, y, z$ are the three real roots of $g(w) := w^3 - p_1 w^2 + p_2 w = p_3$. The derivative $g'(w) = 3 w^2 - 2 p_1 w + p_2$ vanishes at $w_\pm = \frac{p_1(2 \pm u)}{6}$, with $w_+$ the local minimum ($g''(w_+) = p_1 u \ge 0$). For $g(w) = p_3$ to have three real roots, necessarily $p_3 \ge g(w_+) = \frac{p_1^3 (2 + u)^2 (1 - u)}{108}$. Hence $q = p_2^2 - 2 p_1 p_3 \le p_2^2 - 2 p_1 g(w_+) = \frac{p_1^4 (16 + 8 u^3 + 3 u^4)}{432} = R^2 h(u)$, where $h(u) := \frac{16 + 8 u^3 + 3 u^4}{12(u^2 + 2)^2}$. Its derivative satisfies $h'(u) = -\frac{2 u(1 - u)(u + 2)(4 - u)}{3(u^2 + 2)^3} \le 0$ for all $u \in [0, 1]$. Since $u \ge t$, $q \le R^2 h(u) \le R^2 h(t) = q^*(R)$. `[COMPUTED: verify_all_n4.py#check_L3_qstar_identities]`
    - **L3.2.3.3.** **Q.E.D.:** Closes Case L3.2.3 (subcases exhaustive). `[by L3.2.3.1, L3.2.3.2]`
- **L3.3.** Continuity of $q^*$: at $R = \frac{1}{3}$ ($t=0$), $\frac{1}{27} = \frac{16}{432}$; at $R = \frac{1}{2}$ ($t=1$), $\frac{16+8+3}{432} = \frac{1}{16} = \frac{(1-1/2)^2}{4}$. `[COMPUTED: verify_all_n4.py#check_L3_qstar_identities]`
- **L3.4.** Monotonicity and piecewise convexity of $q^*$:
  - On $[0, \tfrac{1}{3}]$: $(R^2/3)' = \tfrac{2}{3} R \ge 0$ and $(R^2/3)'' = \tfrac{2}{3} > 0$.
  - On $[\tfrac{1}{3}, \tfrac{1}{2}]$: with $t = \sqrt{6R-2}$ ($\frac{dt}{dR} = \frac{3}{t}$), $q^{*\prime}(R) = \frac{24 t^2 + 12 t^3}{432}\cdot\frac{3}{t} = \frac{t(2 + t)}{12}$, which is strictly positive on $(\tfrac{1}{3}, \tfrac{1}{2}]$ and strictly increasing in $R$ (so $q^*$ is strictly increasing and strictly convex on $[\tfrac{1}{3}, \tfrac{1}{2}]$).
  - On $[\tfrac{1}{2}, 1]$: $((1-R)^2/4)' = -\frac{1-R}{2} \le 0$ and $((1-R)^2/4)'' = \frac{1}{2} > 0$. `[by L3.3]`
- **L3.5.** Continuity and strict monotonicity of $s_{\min}(R) = \sqrt{R^2 - 2 q^*(R)}$: continuity follows from L3.3. For $R^2 - 2 q^*(R)$:
  - On $[0, \tfrac{1}{3}]$: $R^2 - 2(R^2/3) = R^2/3$, strictly increasing.
  - On $[\tfrac{1}{3}, \tfrac{1}{2}]$: $\frac{d}{dR}(R^2 - 2 q^*(R)) = 2R - 2 q^{*\prime}(R) = \frac{t^2 + 2}{3} - \frac{t(2+t)}{6} = \frac{(t - 1)^2 + 3}{6} \ge \frac{1}{2} > 0$, strictly increasing.
  - On $[\tfrac{1}{2}, 1]$: $R^2 - \frac{(1-R)^2}{2} = \frac{R^2 + 2R - 1}{2}$, derivative $R + 1 > 0$, strictly increasing. `[by L3.4; COMPUTED: verify_all_n4.py#check_L3_qstar_identities]`
- **L3.6.** **Q.E.D.:** Discharges L3.1 and establishes L3. `[by L3.2, L3.3, L3.4, L3.5]`

---

### Lemma L4 (Two Elementary Cubic Lower Bounds on $\frac{1}{4}\operatorname{per}(Y)$)

**L4.** (a) For any $X \in \mathbb{R}^{3 \times 3}$ with row squared norms $R_1, R_2, R_3$ and column squared norms $C_1, C_2, C_3$,
$$|\operatorname{per}(X)| \le \frac{2}{\sqrt{3}}\sqrt{R_1 R_2 R_3}, \qquad |\operatorname{per}(X)| \le \frac{2}{\sqrt{3}}\sqrt{C_1 C_2 C_3}, \qquad |\operatorname{per}(X)| \le \frac{2}{9}\|X\|_F^3.$$
(b) For every $A = J_4 + E \in \Omega_4$ with $H A H = \operatorname{diag}(1, Y)$ and $s = \|Y\|_F^2 = \|E\|_F^2$,
$$\frac{1}{4}\operatorname{per}(Y) \ge \max\!\left(-\sqrt{\frac{R_1 R_2 R_3}{12}},\; -\sqrt{\frac{C_1 C_2 C_3}{12}},\; \frac{s^2 - s}{24}\right).$$
`[proved in L4.1--L4.4]`

- **L4.1.** Proof of (a): Let $u, v, w \in \mathbb{R}_{\ge 0}^3$ be the entrywise absolute values of the rows of $X$, and define $v \star w := (v_2 w_3 + v_3 w_2,\; v_1 w_3 + v_3 w_1,\; v_1 w_2 + v_2 w_1)$. Expanding along row 1 gives $|\operatorname{per}(X)| \le \langle u, v \star w \rangle \le \|u\|_2 \|v \star w\|_2$ by Cauchy–Schwarz. By the exact polynomial identity
  $$\|v \star w\|_2^2 = \|v\|_2^2 \|w\|_2^2 + \frac{1}{3}\langle v, w\rangle^2 - \frac{2}{3}\sum_{1 \le j < k \le 3} (v_j w_j - v_k w_k)^2 \le \frac{4}{3}\|v\|_2^2 \|w\|_2^2$$
  (using $\langle v, w \rangle^2 \le \|v\|_2^2 \|w\|_2^2$), we obtain $|\operatorname{per}(X)| \le \frac{2}{\sqrt{3}}\sqrt{R_1 R_2 R_3}$. Applying this to $X^T$ gives $|\operatorname{per}(X)| \le \frac{2}{\sqrt{3}}\sqrt{C_1 C_2 C_3}$, and AM–GM ($R_1 R_2 R_3 \le (\|X\|_F^2/3)^3$) gives $|\operatorname{per}(X)| \le \frac{2}{9}\|X\|_F^3$. `[COMPUTED: verify_all_n4.py#check_L4_cubic_identities]`
- **L4.2.** Proof of (b): The first two lower bounds follow immediately from L4.1 divided by $4$. For the third, since $A_{ij} = \frac{1}{4} + E_{ij} \ge 0$, $\sum_{i,j} A_{ij} = 4$, and $\sum_{i,j} A_{ij}^2 = 1 + s$, Cauchy–Schwarz on $(\sqrt{A_{ij}})$ and $(A_{ij}^{3/2})$ yields
  $$(1 + s)^2 = \left(\sum_{i,j} A_{ij}^2\right)^2 \le \left(\sum_{i,j} A_{ij}\right)\left(\sum_{i,j} A_{ij}^3\right) = 4 \sum_{i,j} \left(\frac{1}{4} + E_{ij}\right)^3 = 4\left(\frac{1}{4} + \frac{3}{4} s + S_3(E)\right),$$
  where $\sum_{i,j} E_{ij} = 0$ and $S_3(E) := \sum_{i,j} E_{ij}^3$. Rearranging gives $S_3(E) \ge \frac{s^2 - s}{4}$. By Lemma L2, $\frac{1}{4}\operatorname{per}(Y) = \frac{1}{6} S_3(E) \ge \frac{s^2 - s}{24}$. `[by L1, L2]`
- **L4.3.** **Q.E.D.:** Establishes L4. `[by L4.1, L4.2]`

---

### Lemma L5 (Three Elementary Upper Bounds on $Q(Y)$)

**L5.** For every $A \in \Omega_4$ with $H A H = \operatorname{diag}(1, Y)$, row squared norms $(R_1, R_2, R_3) = (a, b, c)$, $s = \|Y\|_F^2$, $u = \|Y Y^T\|_F^2$:
(a) **Rook-graph bound:** $Q(Y) \le \frac{1}{3} s^2$.
(b) **Row/column Cauchy–Schwarz:** $Q_{\text{row}}(Y) \le \frac{1}{3} u$, $Q_{\text{col}}(Y) \le \frac{1}{3} u$, and $Q(Y) \le \frac{2}{3} u$.
(c) **Coupled row-vector Cauchy–Schwarz:** For any box $[A_{\text{lo}}, A_{\text{hi}}] \times [B_{\text{lo}}, B_{\text{hi}}] \times [C_{\text{lo}}, C_{\text{hi}}] \subseteq [0, 1]^3$ containing $(a, b, c)$, let $L := (s_{\min}(A_{\text{lo}}), s_{\min}(B_{\text{lo}}), s_{\min}(C_{\text{lo}}))$ and $U := (A_{\text{hi}}, B_{\text{hi}}, C_{\text{hi}})$. Then
$$Q(Y) \le \frac{A_{\text{hi}}^2 + B_{\text{hi}}^2 + C_{\text{hi}}^2}{2} + \max_{v \in \mathcal{E}(L, U)} g(v),$$
where $g(v_1, v_2, v_3) := -\frac{1}{2}(v_1^2 + v_2^2 + v_3^2) + v_1 v_2 + v_1 v_3 + v_2 v_3$ and $\mathcal{E}(L, U)$ is the union of the $12$ edges of $[L_1, U_1] \times [L_2, U_2] \times [L_3, U_3]$; on each edge fixing $v_{o_1} = b_1, v_{o_2} = b_2$ and varying $v_k \in [L_k, U_k]$, $\max g$ is attained at $v_k = \operatorname{clamp}(b_1 + b_2, L_k, U_k)$. `[proved in L5.1--L5.4]`

- **L5.1.** Proof of (a): Let $w_{ij} := y_{ij}^2 \ge 0$ ($\sum_{i,j} w_{ij} = s$) and let $G = K_3 \square K_3$ be the $3 \times 3$ rook graph on vertices $\{1,2,3\}^2$ (adjacent iff sharing a row or column). Then $Q(Y) = \sum_{\{e_1, e_2\} \in E(G)} w_{e_1} w_{e_2}$. Let $w^*$ maximize $Q(w)$ over the compact simplex $\{w \ge 0 : \sum w_{ij} = s\}$ with minimal support $|\operatorname{supp}(w^*)|$. If two vertices $\alpha, \beta \in \operatorname{supp}(w^*)$ were non-adjacent, then $t \mapsto Q(w^* + t(e_\alpha - e_\beta))$ would be linear in $t$ (no $w_\alpha w_\beta$ cross term); moving $t$ in the non-decreasing direction to the boundary of the simplex preserves maximality while strictly reducing $|\operatorname{supp}(w^*)|$, a contradiction. Thus $\operatorname{supp}(w^*)$ is a clique of $K_3 \square K_3$, hence has size $m \le 3$ (all in one row or one column). Therefore $Q(Y) \le Q(w^*) = \frac{1}{2}\big(s^2 - \sum_{\alpha \in \operatorname{supp}(w^*)} (w_\alpha^*)^2\big) \le \frac{1}{2}(1 - \frac{1}{m}) s^2 \le \frac{1}{3} s^2$. `[by L1]`
- **L5.2.** Proof of (b): For each row $i$, $q_{\text{row}, i} \le \frac{1}{3} R_i^2$, so $Q_{\text{row}}(Y) \le \frac{1}{3}\sum_{i=1}^3 R_i^2 = \frac{1}{3}\sum_{i=1}^3 z_{ii}^2 \le \frac{1}{3}\|Z\|_F^2 = \frac{1}{3} u$. Applying the same to $Y^T$ (noting $\|Y^T Y\|_F^2 = \|Y Y^T\|_F^2 = u$) gives $Q_{\text{col}}(Y) \le \frac{1}{3} u$, hence $Q(Y) \le \frac{2}{3} u$. `[by L1]`
- **L5.3.** Proof of (c): `[proved in L5.3.1--L5.3.3]`
  - **L5.3.1.** Define $W_i := (y_{i1}^2, y_{i2}^2, y_{i3}^2) \in \mathbb{R}_{\ge 0}^3$ and $v_i := \|W_i\|_2$. Then $R_i^2 = (\sum_j y_{ij}^2)^2 = v_i^2 + 2 q_{\text{row}, i}$, so $q_{\text{row}, i} = \frac{R_i^2 - v_i^2}{2}$ and $v_i = \sqrt{R_i^2 - 2 q_{\text{row}, i}} \in [s_{\min}(R_i), R_i]$ by L1(b) and L3. By strict monotonicity of $s_{\min}$ (L3(b)), $v \in \mathcal{B} := [L_1, U_1] \times [L_2, U_2] \times [L_3, U_3]$. By Cauchy–Schwarz, $Q_{\text{col}}(Y) = \langle W_1, W_2 \rangle + \langle W_1, W_3 \rangle + \langle W_2, W_3 \rangle \le v_1 v_2 + v_1 v_3 + v_2 v_3$. Summing gives $Q(Y) \le \frac{R_1^2 + R_2^2 + R_3^2}{2} + g(v) \le \frac{A_{\text{hi}}^2 + B_{\text{hi}}^2 + C_{\text{hi}}^2}{2} + g(v)$. `[by L1, L3]`
  - **L5.3.2.** To see $\max_{\mathcal{B}} g = \max_{\mathcal{E}(L, U)} g$: in the interior of $\mathcal{B}$, $\nabla^2 g = \begin{pmatrix}-1&1&1\\1&-1&1\\1&1&-1\end{pmatrix}$ has eigenvalue $+1$ (along $(1,1,1)$), so $g$ has no interior maximum. On any 2D face of $\mathcal{B}$, say $v_1$ fixed and $(v_2, v_3)$ varying, $g(v_1, v_2, v_3) = -\frac{1}{2} v_1^2 + v_1(v_2 + v_3) - \frac{1}{2}(v_2 - v_3)^2$, so along the ray $(v_2 + t, v_3 + t)$ we have $g(v_1, v_2 + t, v_3 + t) = g(v_1, v_2, v_3) + 2 v_1 t$ with slope $2 v_1 \ge 0$; increasing $t$ until hitting a face boundary (an edge of $\mathcal{B}$) never decreases $g$. Thus $\max_{\mathcal{B}} g$ is attained on one of the $12$ edges $\mathcal{E}(L, U)$. `[by L5.3.1]`
  - **L5.3.3.** On the edge with $v_{o_1} = b_1, v_{o_2} = b_2$ fixed, $g$ is $-\frac{1}{2} v_k^2 + (b_1 + b_2) v_k + \text{const}$, strictly concave with unique unconstrained maximum at $v_k = b_1 + b_2$, hence maximized on $[L_k, U_k]$ at $v_k = \operatorname{clamp}(b_1 + b_2, L_k, U_k)$. `[by L5.3.2]`
- **L5.4.** **Q.E.D.:** Establishes L5. `[by L5.1, L5.2, L5.3]`

---

### Lemma L6 (Capped Column Quartic Bound $\Phi_1$ and Coupled Column-Penalty Ladder)

**L6.** For $A \in \Omega_4$ with $H A H = \operatorname{diag}(1, Y)$, let $C_1 \ge C_2 \ge C_3 \ge 0$ be the sorted column squared norms of $Y$ ($\sum C_j = s$, $\sum C_j^2 \le u$, $C_j \le 1$). Then:
(a) $C_1 \le C_{\max} := \min\!\big(1,\; \frac{s + \sqrt{6u - 2s^2}}{3}\big)$. Moreover, for any $0 \le C_{\min} \le C_{\max}' \le 1$ and $[s_{\text{lo}}, s_{\text{hi}}]$, define
$$\mathcal{P} := \big\{(x_1, x_2, x_3) \in [C_{\min}, C_{\max}']^3 : s_{\text{lo}} \le x_1 + x_2 + x_3 \le s_{\text{hi}}\big\}, \qquad \mathcal{BP} := \{C_{\min}, C_{\max}'\} \cup \big(\{\tfrac{1}{3}, \tfrac{1}{2}\} \cap [C_{\min}, C_{\max}']\big).$$
Then $\mathcal{P}$ is nonempty if and only if there exist $p, p' \in \mathcal{BP}$ such that $[s_{\text{lo}} - p - p',\; s_{\text{hi}} - p - p'] \cap [C_{\min}, C_{\max}'] \ne \emptyset$, and in that case
$$\max_{(x_1, x_2, x_3) \in \mathcal{P}} \sum_{j=1}^3 q^*(x_j) \le \max_{p, p' \in \mathcal{BP}} \left( q^*(p) + q^*(p') + \max_{x_3 \in [C_{\min}, C_{\max}'] \cap [s_{\text{lo}} - p - p',\, s_{\text{hi}} - p - p']} q^*(x_3) \right) =: \Phi_1^{\text{hi}}(s_{\text{lo}}, s_{\text{hi}}, C_{\min}, C_{\max}').$$
(b) Suppose $\frac{1}{4}\operatorname{per}(Y) \ge \mathrm{cub}_{\text{base}}$ with $h := -\mathrm{cub}_{\text{base}} > 0$, $u_{\text{hi}}, s_{\text{hi}} > 0$, and fix any integer $M \ge 1$. Partition $[0, \infty)$ into $M + 1$ intervals $[r_{k-1}, r_k]$ ($k = 1, \dots, M$, $r_k = \frac{k}{M} h$) and $[h, \infty)$ ($k = M + 1$, $r_M = r_{M+1} = h$). Setting $c_{\min, 1} := 0$ and $c_{\min, k} := \max\!\big(\frac{24 r_{k-1}^2}{u_{\text{hi}}},\; \frac{48 r_{k-1}^2}{s_{\text{hi}}^2}\big)$ for $k = 2, \dots, M+1$, we have:
$$\frac{3}{8} Q_{\text{col}}(Y) - \frac{1}{4}\operatorname{per}(Y) \le \max_{\substack{1 \le k \le M+1 \\ \mathcal{P}(c_{\min, k}) \ne \emptyset}} \left(\frac{3}{8}\min\!\left(\frac{u_{\text{hi}}}{3},\; \Phi_1^{\text{hi}}(s_{\text{lo}}, s_{\text{hi}}, c_{\min, k}, C_{\max}')\right) + r_k\right),$$
and if $\mathcal{P}(c_{\min, k}) = \emptyset$ for all $k$ (or for $c_{\min} = 0$), no such matrix $Y$ exists. `[proved in L6.1--L6.3]`

- **L6.1.** Proof of (a): By Cauchy–Schwarz, $u - C_1^2 \ge C_2^2 + C_3^2 \ge \frac{1}{2}(C_2 + C_3)^2 = \frac{1}{2}(s - C_1)^2$, i.e. $3 C_1^2 - 2 s C_1 + (s^2 - 2u) \le 0$, giving $C_1 \le \frac{s + \sqrt{6u - 2s^2}}{3}$ (and $C_1 \le 1$ by L1(b)). Now fix any $s' \in [s_{\text{lo}}, s_{\text{hi}}]$ for which the slice $\mathcal{P}_{s'} := \{x \in [C_{\min}, C_{\max}']^3 : \sum x_j = s'\}$ is nonempty, and let $x^*$ maximize $\sum q^*(x_j)$ on $\mathcal{P}_{s'}$. Partition $[0, 1]$ into $I_1 = [0, \frac{1}{3}]$, $I_2 = [\frac{1}{3}, \frac{1}{2}]$, $I_3 = [\frac{1}{2}, 1]$, and choose $m_j \in \{1, 2, 3\}$ with $x_j^* \in J_{m_j} := I_{m_j} \cap [C_{\min}, C_{\max}']$. Since $q^*$ is convex on each $J_{m_j}$ (L3(a)), $\sum q^*(x_j)$ is convex on the nonempty compact convex polytope $\mathcal{Q} := \{x \in J_{m_1} \times J_{m_2} \times J_{m_3} : \sum x_j = s'\} \subseteq \mathcal{P}_{s'}$, hence attains its maximum at a vertex of $\mathcal{Q}$. A vertex of a 3D box intersected with one hyperplane has at least two coordinates equal to endpoints of their respective $J_{m_j}$, which all lie in $\mathcal{BP}$. Thus $(x_1^*, x_2^*, x_3^*)$ (up to permutation) has $x_1^*, x_2^* \in \mathcal{BP}$ and $x_3^* = s' - x_1^* - x_2^* \in [C_{\min}, C_{\max}'] \cap [s_{\text{lo}} - x_1^* - x_2^*,\, s_{\text{hi}} - x_1^* - x_2^*]$. Conversely, if no such pair $(p, p')$ exists, then every $\mathcal{P}_{s'}$ is empty, so $\mathcal{P} = \emptyset$. `[by L1, L3]`
- **L6.2.** Proof of (b): Let $r := \sqrt{C_1 C_2 C_3 / 12} \ge 0$. By Lemma L4(b), $-\frac{1}{4}\operatorname{per}(Y) \le \min(h, r)$. The intervals $[r_{k-1}, r_k]$ ($k \le M$) and $[h, \infty)$ ($k = M+1$) cover $[0, \infty)$, so $r$ lies in some interval $k$, where $-\frac{1}{4}\operatorname{per}(Y) \le r_k$ and $C_1 C_2 C_3 = 12 r^2 \ge 12 r_{k-1}^2$. By AM–GM, $C_1 C_2 \le \frac{C_1^2 + C_2^2}{2} \le \frac{u}{2} \le \frac{u_{\text{hi}}}{2}$ and $C_1 C_2 \le \frac{(C_1 + C_2)^2}{4} \le \frac{s^2}{4} \le \frac{s_{\text{hi}}^2}{4}$. Hence $C_3 = \frac{C_1 C_2 C_3}{C_1 C_2} \ge \max(\frac{24 r_{k-1}^2}{u_{\text{hi}}}, \frac{48 r_{k-1}^2}{s_{\text{hi}}^2}) = c_{\min, k}$ (trivially if $r_{k-1} = 0$). Thus $(C_1, C_2, C_3) \in \mathcal{P}(c_{\min, k})$, so $\mathcal{P}(c_{\min, k}) \ne \emptyset$ and by L3, L5(b), and L6.1, $Q_{\text{col}}(Y) \le \min(\frac{u_{\text{hi}}}{3}, \sum q^*(C_j)) \le \min(\frac{u_{\text{hi}}}{3}, \Phi_1^{\text{hi}}(s_{\text{lo}}, s_{\text{hi}}, c_{\min, k}, C_{\max}'))$. Taking the maximum over all feasible $k$ yields (b). `[by L3, L4, L5, L6.1]`
- **L6.3.** **Q.E.D.:** Establishes L6. `[by L6.1, L6.2]`

---

### Lemma L7 (Newton-Coupled Decomposition of $\operatorname{per}(AA^T)$ and Determinant Bounds)

**L7.** Let $Z = Y Y^T = \begin{pmatrix} a & d & e \\ d & b & f \\ e & f & c \end{pmatrix}$ with $0 \preceq Z \preceq I_3$, $s = \operatorname{tr}(Z) = a + b + c$, and $u = \|Z\|_F^2$. Then:
(a) $\operatorname{per}(A A^T) = P(Z) = \dfrac{3}{32} + \dfrac{u}{16} + \dfrac{3 u^2 - (s^2 - u)^2}{32} + \dfrac{1 + s}{4}\det(Z) + T_{\text{off}}(Z)$, where
$$T_{\text{off}}(Z) := \frac{1}{2}(c d^2 + b e^2 + a f^2) - \frac{3}{8} Q(Z) \le w_d d^2 + w_e e^2 + w_f f^2,$$
with $w_d := \frac{c}{2} - \frac{3}{4}(a^2 + b^2)$, $w_e := \frac{b}{2} - \frac{3}{4}(a^2 + c^2)$, $w_f := \frac{a}{2} - \frac{3}{4}(b^2 + c^2)$.
(b) Setting $d_0 := \sqrt{\frac{3u - s^2}{2}} \in [0, s]$, we have
$$0 \le \det(Z) \le \min\!\left(a b c,\;\; \frac{(s - 1)^2 + 1 - u}{2},\;\; \frac{(s - d_0)^2(s + 2 d_0)}{27}\right).$$
Moreover $\phi(s, d_0) := \frac{(s - d_0)^2(s + 2 d_0)}{27}$ is increasing in $s$ and decreasing in $d_0$ on $0 \le d_0 \le s$. `[proved in L7.1--L7.3]`

- **L7.1.** Proof of (a): By exact polynomial identities in the eigenvalues $\lambda_1, \lambda_2, \lambda_3$ of $Z$ (Newton's quartic identity) and in the entries $(a, b, c, d, e, f)$ of $Z$:
  - $\|Z^2\|_F^2 = \sum \lambda_i^4 = \frac{u^2 + 2 s^2 u - s^4}{2} + 4 s \det(Z)$, hence $\frac{u^2}{32} + \frac{\|Z^2\|_F^2}{16} = \frac{3 u^2 - (s^2 - u)^2}{32} + \frac{s}{4}\det(Z)$;
  - $\operatorname{per}(Z) = \det(Z) + 2(c d^2 + b e^2 + a f^2)$;
  - $Q(Z) = 2 Q_{\text{row}}(Z) = 2\big((a^2+b^2)d^2 + (a^2+c^2)e^2 + (b^2+c^2)f^2 + d^2 e^2 + d^2 f^2 + e^2 f^2\big)$.
  Substituting into Lemma L2 and dropping $-\frac{3}{4}(d^2 e^2 + d^2 f^2 + e^2 f^2) \le 0$ proves (a). `[by L2; COMPUTED: verify_all_n4.py#check_L7_newton_and_det]`
- **L7.2.** Proof of (b): `[proved in L7.2.1--L7.2.3]`
  - **L7.2.1.** Since $Z \succeq 0$, $\det(Z) \ge 0$ and $\det(Z) \le a b c$ by Hadamard's inequality. Since $I_3 - Z \succeq 0$, $0 \le \det(I_3 - Z) = 1 - s + \frac{s^2 - u}{2} - \det(Z) = \frac{(s - 1)^2 + 1 - u}{2} - \det(Z)$, giving the second bound. `[by L1; COMPUTED: verify_all_n4.py#check_L7_newton_and_det]`
  - **L7.2.2.** For the third bound: let $x_i := \lambda_i - s/3$, so $\sum x_i = 0$ and $\sum x_i^2 = u - s^2/3 = \frac{2}{3} d_0^2$. Since $\lambda_i \ge 0$, $u \le s^2$, so $0 \le d_0 \le s$. Set $r := \frac{2}{3} d_0 \ge 0$; then $\sum x_i^2 = \frac{3}{2} r^2$. Writing $x_1 + x_2 = -x_3$ gives $(x_1 - x_2)^2 = 3(r^2 - x_3^2) \ge 0$, so $|x_3| \le r$ and $x_1 x_2 x_3 = x_3 \frac{x_3^2 - 3(r^2 - x_3^2)}{4} = x_3^3 - \frac{3}{4} r^2 x_3$. By the exact identity $\frac{1}{4} r^3 - (x_3^3 - \frac{3}{4} r^2 x_3) = \frac{1}{4}(r - x_3)(2 x_3 + r)^2 \ge 0$, we obtain $x_1 x_2 x_3 \le \frac{1}{4} r^3 = \frac{2 d_0^3}{27}$. Therefore $\det(Z) = \prod(x_i + s/3) = \frac{s^3 - 3 s d_0^2}{27} + x_1 x_2 x_3 \le \frac{s^3 - 3 s d_0^2 + 2 d_0^3}{27} = \frac{(s - d_0)^2(s + 2 d_0)}{27}$. `[COMPUTED: verify_all_n4.py#check_L7_newton_and_det]`
  - **L7.2.3.** On $0 \le d_0 \le s$, $\frac{\partial \phi}{\partial s} = \frac{s^2 - d_0^2}{9} \ge 0$ and $\frac{\partial \phi}{\partial d_0} = -\frac{2 d_0(s - d_0)}{9} \le 0$. `[by L7.2.2]`
- **L7.3.** **Q.E.D.:** Establishes L7. `[by L7.1, L7.2]`

---

### Lemma L8 (Abel-Summation Upper Bound on $T_{\text{off}}(Z)$)

**L8.** Under the hypotheses of Lemma L7, let $D := a^2 + b^2 + c^2$ and $K := u - D = 2(d^2 + e^2 + f^2) \ge 0$. Then:
(a) $0 \le d^2 \le U_d := \min\big(ab,\; (1-a)(1-b)\big)$, $0 \le e^2 \le U_e := \min\big(ac,\; (1-a)(1-c)\big)$, $0 \le f^2 \le U_f := \min\big(bc,\; (1-b)(1-c)\big)$, and hence $0 \le K \le 2(U_d + U_e + U_f)$.
(b) Given upper bounds $W_d \ge w_d$, $W_e \ge w_e$, $W_f \ge w_f$, $U_d' \ge U_d$, $U_e' \ge U_e$, $U_f' \ge U_f$, and $[S_{\text{lo}}, S_{\text{hi}}] \ni K/2$ with $S_{\text{lo}} \ge 0$, sort the pairs $\{(W_d, U_d'), (W_e, U_e'), (W_f, U_f')\}$ as $(W_1, U_1), (W_2, U_2), (W_3, U_3)$ with $W_1 \ge W_2 \ge W_3$. Then
$$T_{\text{off}}(Z) \le (W_1 - W_2)\min(U_1, S_{\text{hi}}) + (W_2 - W_3)\min(U_1 + U_2, S_{\text{hi}}) + W_3 \cdot \begin{cases} S_{\text{hi}} & \text{if } W_3 \ge 0, \\ S_{\text{lo}} & \text{if } W_3 < 0. \end{cases}$$
`[proved in L8.1--L8.3]`

- **L8.1.** Proof of (a): Since $Z \succeq 0$ and $I_3 - Z \succeq 0$, their $2 \times 2$ principal minors are nonnegative: $a b - d^2 \ge 0$ and $(1 - a)(1 - b) - (-d)^2 \ge 0$, giving $d^2 \le U_d$ (and identically for $e^2, f^2$). Summing yields $K = 2(d^2 + e^2 + f^2) \le 2(U_d + U_e + U_f)$. `[by L1]`
- **L8.2.** Proof of (b): Let $(x_1, x_2, x_3)$ be the corresponding permutation of $(d^2, e^2, f^2) \in \mathbb{R}_{\ge 0}^3$, so $0 \le x_i \le U_i$ and $S := x_1 + x_2 + x_3 = K/2 \in [S_{\text{lo}}, S_{\text{hi}}]$. By L7(a) and Abel summation,
  $$T_{\text{off}}(Z) \le W_1 x_1 + W_2 x_2 + W_3 x_3 = (W_1 - W_2) x_1 + (W_2 - W_3)(x_1 + x_2) + W_3 S.$$
  Since $W_1 - W_2 \ge 0$, $W_2 - W_3 \ge 0$, $x_1 \le \min(U_1, S_{\text{hi}})$, $x_1 + x_2 \le \min(U_1 + U_2, S_{\text{hi}})$, and $W_3 S \le W_3 S_{\text{hi}}$ (if $W_3 \ge 0$) or $W_3 S_{\text{lo}}$ (if $W_3 < 0$), (b) follows. `[by L7, L8.1]`
- **L8.3.** **Q.E.D.:** Establishes L8. `[by L8.1, L8.2]`

---

### Lemma L9 (Pure Analytic Ball: $0 < s \le \frac{9}{20}$)

**L9.** For every $A \in \Omega_4$ with $0 < s = \|A - J_4\|_F^2 \le \frac{9}{20}$, $G_4(A) = 32\,\operatorname{per}(A)^2 - 3\,\operatorname{per}(A A^T) > 0$. `[proved in L9.1--L9.6]`

- **L9.1.** **ASSUME:** $A \in \Omega_4$ with $0 < s \le \frac{9}{20}$. By L1(a), $u = \|Z\|_F^2 \in [\frac{1}{3} s^2, s^2]$.
- **L9.2.** Upper bound on $P(Z) = \operatorname{per}(AA^T)$: By L2, L4(a) ($\frac{1}{4}\operatorname{per}(Z) \le \frac{1}{18} u^{3/2}$), $\|Z^2\|_F^2 = \sum \lambda_i^4 \le (\sum \lambda_i^2)^2 = u^2$, and $Q(Z) \ge 0$,
  $$P(Z) \le U(u) := \frac{3}{32} + \frac{u}{16} + \frac{u^{3/2}}{18} + \frac{3}{32} u^2,$$
  which is strictly increasing in $u \ge 0$. At $u = \frac{1}{2} s^2$, since $50^2 = 2500 < 2592 = 2 \cdot 36^2$ implies $\frac{1}{36\sqrt{2}} < \frac{1}{50}$,
  $$U\!\left(\frac{s^2}{2}\right) = \frac{3}{32} + \frac{s^2}{32} + \frac{s^3}{36\sqrt{2}} + \frac{3}{128} s^4 \le \frac{3}{32} + \frac{s^2}{32} + \frac{s^3}{50} + \frac{3}{128} s^4 =: U_{\text{mid}}(s).$$
  `[by L2, L4; COMPUTED: verify_all_n4.py#check_L9_analytic_ball]`
- **L9.3.** Choose the piecewise lower bound $c(s)$ on $\frac{1}{4}\operatorname{per}(Y)$ (valid by L4(a)--(b)):
  $$c(s) := \begin{cases} -\frac{1}{18} s^{3/2}, & 0 < s \le \frac{1}{4}, \\ \frac{s^2 - s}{24}, & \frac{1}{4} < s \le \frac{9}{20}. \end{cases}$$
  Define $L_{\text{mid}}(s) := \frac{3}{32} + \frac{s}{16} + c(s) - \frac{s^2}{16}$ and $L_0(s) := L_{\text{mid}}(s) - \frac{s^2}{32}$. Note $L_{\text{mid}}(s) > 0$ on $(0, \frac{9}{20}]$ (on $t = \sqrt{s} \in (0, \frac{1}{2}]$, $L_{\text{mid}} \ge \frac{3}{32} - \frac{1}{18\cdot 8} - \frac{1}{16\cdot 16} > 0$; on $[\frac{1}{4}, \frac{9}{20}]$, $L_{\text{mid}} = \frac{3}{32} + \frac{s(1-s)}{48} > \frac{3}{32}$). `[by L4; COMPUTED: verify_all_n4.py#check_L9_analytic_ball]`
- **L9.4.** Reduction to $u = \frac{1}{2} s^2$ via exhaustive split on $u \in [\frac{1}{3} s^2, s^2]$: `[proved in L9.4.1--L9.4.3]`
  - **L9.4.1.** **CASE:** $\frac{1}{3} s^2 \le u \le \frac{1}{2} s^2$. By L2 and L5(b) ($Q(Y) \le \frac{2}{3} u$), $\frac{u}{16} - \frac{3}{8} Q(Y) \ge -\frac{3}{16} u \ge -\frac{3}{32} s^2$, so $\operatorname{per}(A) \ge L_{\text{mid}}(s) > 0$. By L9.2, $P(Z) \le U(\frac{s^2}{2}) \le U_{\text{mid}}(s)$. Hence $G_4(A) \ge 32 L_{\text{mid}}(s)^2 - 3 U_{\text{mid}}(s) =: G_{\text{mid}}(s)$. `[by L2, L5, L9.2, L9.3]`
  - **L9.4.2.** **CASE:** $\frac{1}{2} s^2 \le u \le s^2$. By L2 and L5(a) ($Q(Y) \le \frac{1}{3} s^2$), $\frac{s^2}{32} - \frac{3}{8} Q(Y) \ge -\frac{3}{32} s^2$, so $\operatorname{per}(A) \ge L_0(s) + \frac{u}{16} \ge L_{\text{mid}}(s) > 0$. Thus $G_4(A) \ge F(s, u) := 32(L_0(s) + \frac{u}{16})^2 - 3 U(u)$. Differentiating in $u \in [\frac{1}{2} s^2, s^2]$:
    $$\frac{\partial F}{\partial u}(s, u) = \left(4 L_0(s) - \frac{3}{16}\right) - \frac{1}{4}\sqrt{u} - \frac{5}{16} u \ge \frac{\partial F}{\partial u}(s, s^2) = 4 L_0(s) - \frac{3}{16} - \frac{s}{4} - \frac{5}{16} s^2.$$
    - For $0 < s = t^2 \le \frac{1}{4}$ ($t \in (0, \frac{1}{2}]$): $\frac{\partial F}{\partial u}(t^2, t^4) = \frac{3}{16} - \frac{2}{9} t^3 - \frac{11}{16} t^4 \ge \frac{3}{16} - \frac{2}{9}\cdot\frac{1}{8} - \frac{11}{16}\cdot\frac{1}{16} = \frac{269}{2304} > 0$.
    - For $\frac{1}{4} < s \le \frac{9}{20}$: $\frac{\partial F}{\partial u}(s, s^2) = \frac{3}{16} - \frac{s}{6} - \frac{25}{48} s^2 \ge \frac{3}{16} - \frac{3}{40} - \frac{25}{48}\cdot\frac{81}{400} = \frac{9}{1280} > 0$.
    Hence $u \mapsto F(s, u)$ is strictly increasing on $[\frac{1}{2} s^2, s^2]$, so $G_4(A) \ge F(s, \frac{s^2}{2}) = 32 L_{\text{mid}}(s)^2 - 3 U(\frac{s^2}{2}) \ge G_{\text{mid}}(s)$. `[by L2, L5, L9.2, L9.3; COMPUTED: verify_all_n4.py#check_L9_analytic_ball]`
  - **L9.4.3.** **Q.E.D.:** In all cases $G_4(A) \ge G_{\text{mid}}(s)$ (cases exhaustive). `[by L9.4.1, L9.4.2]`
- **L9.5.** Positivity of the univariate polynomial $G_{\text{mid}}(s)$ on $(0, \frac{9}{20}]$: `[proved in L9.5.1--L9.5.3]`
  - **L9.5.1.** **CASE:** $0 < s = t^2 \le \frac{1}{4}$ ($0 < t \le \frac{1}{2}$). Expanding exactly over $\mathbb{Q}$, $G_{\text{mid}}(t^2) = t^2 P_1(t)$ where
    $$P_1(t) = \frac{3}{8} - \frac{1}{3} t - \frac{11}{32} t^2 - \frac{2}{9} t^3 - \frac{1711}{8100} t^4 + \frac{2}{9} t^5 + \frac{7}{128} t^6.$$
    Dropping the positive terms $\frac{2}{9} t^5 + \frac{7}{128} t^6 > 0$ and substituting $t \le \frac{1}{2}$ into all negative terms gives
    $$P_1(t) > \frac{3}{8} - \frac{1}{6} - \frac{11}{128} - \frac{1}{36} - \frac{1711}{129600} = \frac{21103}{259200} > 0,$$
    so $G_{\text{mid}}(t^2) > 0$. `[COMPUTED: verify_all_n4.py#check_L9_analytic_ball]`
  - **L9.5.2.** **CASE:** $\frac{1}{4} < s \le \frac{9}{20}$. Expanding exactly over $\mathbb{Q}$, $G_{\text{mid}}(s) = s P_2(s)$ where
    $$P_2(s) = \frac{1}{8} - \frac{59}{288} s - \frac{79}{900} s^2 - \frac{65}{1152} s^3.$$
    Every coefficient of degree $\ge 1$ is strictly negative, so $P_2$ is strictly decreasing on $[0, \infty)$; hence for all $s \in (\frac{1}{4}, \frac{9}{20}]$,
    $$P_2(s) \ge P_2\!\left(\frac{9}{20}\right) = \frac{50667}{5120000} > 0,$$
    so $G_{\text{mid}}(s) > 0$. `[COMPUTED: verify_all_n4.py#check_L9_analytic_ball]`
  - **L9.5.3.** **Q.E.D.:** Closes the split on $(0, \frac{9}{20}]$. `[by L9.5.1, L9.5.2]`
- **L9.6.** **Q.E.D.:** Discharges L9.1 and establishes L9. `[by L9.4, L9.5]`

---

### Lemma L10 (Outer Region $s \ge \frac{9}{20}$ via Exact Q30 `__int128` 4D Certification)

**L10.** For every $A \in \Omega_4$ with $s = \|A - J_4\|_F^2 \ge \frac{9}{20}$, $G_4(A) = 32\,\operatorname{per}(A)^2 - 3\,\operatorname{per}(A A^T) > 0$. `[proved in L10.1--L10.6]`

- **L10.1.** **ASSUME:** $A \in \Omega_4$ with $s \ge \frac{9}{20}$. By L1(c), WLOG $1 \ge a \ge b \ge c \ge 0$, where $(a, b, c) = (R_1, R_2, R_3)$, $s = a + b + c \ge \frac{9}{20}$, $D = a^2 + b^2 + c^2$, and $K := u - D \ge 0$.
- **L10.2.** Necessary domain invariants of $(a, b, c, K)$: $(a, b, c, K)$ lies inside the root box $[0, 1]^3 \times [0, 3]$ and satisfies $1 \ge a \ge b \ge c \ge 0$, $a + b + c \ge \frac{9}{20} \ge S_{0,\text{lo}} := \lfloor \frac{9}{20} \cdot 2^{30} \rfloor / 2^{30}$, $u \in [\max(D + K, s^2/3),\, u_{\max}(s)]$, and $0 \le K \le \min(2(U_d + U_e + U_f),\, u_{\max}(s) - D)$. `[by L1, L8]`
- **L10.3.** Sound outward-rounded Q30 `__int128` interval arithmetic: Every real scalar $x$ is enclosed by exact integers $[x_{\text{lo}}, x_{\text{hi}}]$ with $x_{\text{lo}} / 2^{30} \le x \le x_{\text{hi}} / 2^{30}$. Every division uses self-checked exact `div_floor` / `div_ceil`, and every square root uses self-checked exact `isqrt128` (verifying $r^2 \le n < (r+1)^2$ on every call). Every domain tightening (`tighten4`) enforces only the necessary inequalities of L10.2 with outward rounding; every bisection (`split_box`) enforces width $\ge 2$ (`assert(bw >= 2)`) so $[lo, m] \cup [m, hi] = [lo, hi]$ is a lossless real cover with strict shrinkage. `[by L10.2; COMPUTED: certify_4d_exact.cpp]`
- **L10.4.** Sound per-box certification (`certify_box`): On any box $B = [A] \times [B] \times [C] \times [K]$:
  - If $u_{\text{lo}} > u_{\text{hi}}$, or $\text{det}_2^{\text{hi}} < 0$ (contradicting $\det(Z) \ge 0$), or `col_penalty_hi` proves the column-norm polytope empty (L6(a)--(b)), $B$ contains no feasible matrix (`INFEASIBLE`).
  - Otherwise, by L7 and L8, `pZ_hi` $/ 2^{30} \ge \operatorname{per}(A A^T)$ for every feasible matrix in $B$.
  - By L2, L3, L4, L5, and L6, each of the five lower bounds `L_A1` (L5(c) coupled row CS), `L_A2` (L5(b) $Q \le \frac{2}{3} u$), `L_A3` (L5(a) $Q \le \frac{1}{3} s^2$, noting $\frac{s}{16} - \frac{3}{32} s^2$ is concave on $[s_{\text{lo}}, s_{\text{hi}}]$), `L_B` (L3 row bound + L6(b) $M=16$ coupled column-penalty ladder), and `L_B2` (L3 row bound + L5(b) $Q_{\text{col}} \le \frac{1}{3} u$) satisfies $L_m / 2^{30} \le \operatorname{per}(A)$; hence $L_{\text{lo}} := \max(L_{A1}, L_{A2}, L_{A3}, L_B, L_{B2})$ satisfies $L_{\text{lo}} / 2^{30} \le \operatorname{per}(A)$.
  - When $L_{\text{lo}} > 0$ and `gap_lo` $:= 32\,\mathrm{mul\_lo}(L_{\text{lo}}, L_{\text{lo}}) - 3\,\mathrm{pZ\_hi} > 0$, every feasible matrix $A$ in $B$ satisfies $G_4(A) \ge \mathrm{gap\_lo} / 2^{30} > 0$ (`CERTIFIED`). `[by L2--L8]`
- **L10.5.** Complete finite cover with exact binary-tree conservation: Running `certify_4d_exact.cpp` (compiled cleanly with `clang++ -O3 -std=c++20 -pthread -Wall -Wextra -Werror`, all runtime assertions enabled) terminates with exit code $0$ in $6.28\text{ s}$, partitioning the root box into $3{,}923{,}214$ `CERTIFIED` leaf boxes and $4{,}753$ `INFEASIBLE` pruned boxes (max depth $49$, exact binary-tree conservation $7{,}851{,}180 + 4{,}753 = 1 + 2 \times 3{,}927{,}966$), with minimum certified gap $\mathrm{gap\_lo} \ge 1 / 2^{30} > 0$. `[COMPUTED: verify_all_n4.py#check_L10_exact_4d_certifier]`
- **L10.6.** **Q.E.D.:** Since the certified and infeasible leaves cover every feasible $(a, b, c, K)$ with $s \ge \frac{9}{20}$, $G_4(A) > 0$; discharges L10.1 and establishes L10. `[by L10.2, L10.3, L10.4, L10.5]`

---

### Theorem T1 (Stronger Single-Term Inequality on $\Omega_4$)

**T1.** For every $A \in \Omega_4$, $G_4(A) = 32\,\operatorname{per}(A)^2 - 3\,\operatorname{per}(A A^T) \ge 0$, with equality if and only if $A = J_4$. `[proved in T1.1--T1.3]`

- **T1.1.** **ASSUME:** $A \in \Omega_4$, and let $s := \|A - J_4\|_F^2 \ge 0$.
- **T1.2.** Exhaustive case split on $s \ge 0$: `[proved in T1.2.1--T1.2.3]`
  - **T1.2.1.** **CASE:** $s = 0$. By L1(a), $A = J_4$ and $G_4(J_4) = 0$. `[by L1]`
  - **T1.2.2.** **CASE:** $0 < s \le \frac{9}{20}$. By L9, $G_4(A) > 0$. `[by L9]`
  - **T1.2.3.** **CASE:** $s \ge \frac{9}{20}$. By L10, $G_4(A) > 0$. `[by L10]`
- **T1.3.** **Q.E.D.:** The three cases exhaust $[0, \infty)$ (with overlap at $s = \frac{9}{20}$); $G_4(A) \ge 0$ holds everywhere, and $G_4(A) = 0 \iff s = 0 \iff A = J_4$. Discharges T1.1 and establishes T1. `[by T1.2.1, T1.2.2, T1.2.3]`

---

### Corollary C1 (Complete Resolution of Gyires's Conjecture 20 at $n = 4$)

**C1.** For every $A \in \Omega_4$,
$$F_4(A) = 128\,\operatorname{per}(A)^2 - 3\big(\operatorname{per}(A A^T) + \operatorname{per}(A^T A) + 2\,\operatorname{per}(A^2)\big) \ge 0,$$
with equality if and only if $A = J_4$. `[proved in C1.1--C1.4]`

- **C1.1.** **ASSUME:** $A \in \Omega_4$.
- **C1.2.** Elementary Binet–Minc permanent identity and inequality: For any $B, C \in \mathbb{R}^{4 \times 4}$, expanding $\operatorname{per}(B C) = \sum_{\sigma \in S_4} \sum_{k \in \{1,2,3,4\}^4} \prod_{i=1}^4 B_{i, k_i} C_{k_i, \sigma(i)}$ and grouping $k$ by its nondecreasing multiset $\alpha = (\alpha_1 \le \alpha_2 \le \alpha_3 \le \alpha_4)$ (with multiplicity factorial $\mu(\alpha) := \prod_{r=1}^4 m_r(\alpha)!$) yields
  $$\operatorname{per}(B C) = \sum_{1 \le \alpha_1 \le \alpha_2 \le \alpha_3 \le \alpha_4 \le 4} \frac{1}{\mu(\alpha)} \operatorname{per}(B[\cdot | \alpha]) \, \operatorname{per}(C[\alpha | \cdot]),$$
  where $B[\cdot | \alpha]$ has columns $\alpha_1, \dots, \alpha_4$ of $B$ and $C[\alpha | \cdot]$ has rows $\alpha_1, \dots, \alpha_4$ of $C$. Setting $(B, C) = (A, A^T)$, $(A^T, A)$, and $(A, A)$ (noting $\operatorname{per}(M^T) = \operatorname{per}(M)$) gives
  $$\operatorname{per}(A A^T) + \operatorname{per}(A^T A) - 2\,\operatorname{per}(A^2) = \sum_{1 \le \alpha_1 \le \alpha_2 \le \alpha_3 \le \alpha_4 \le 4} \frac{1}{\mu(\alpha)} \Big(\operatorname{per}(A[\cdot | \alpha]) - \operatorname{per}(A[\alpha | \cdot])\Big)^2 \ge 0.$$
  `[by C1.1]`
- **C1.3.** Since $A^T \in \Omega_4$ and $\operatorname{per}(A^T) = \operatorname{per}(A)$, applying C1.2 and Theorem T1 to both $A$ and $A^T$ gives
  $$F_4(A) = 2\,G_4(A) + 2\,G_4(A^T) + 3\big(\operatorname{per}(A A^T) + \operatorname{per}(A^T A) - 2\,\operatorname{per}(A^2)\big) \ge 2\,G_4(A) + 2\,G_4(A^T) \ge 0.$$
  Equality holds iff $G_4(A) = 0$ and $G_4(A^T) = 0$ (and $\operatorname{per}(AA^T) + \operatorname{per}(A^TA) = 2\operatorname{per}(A^2)$), which by Theorem T1 holds iff $A = J_4$ (where indeed $F_4(J_4) = 0$). `[by T1, C1.2]`
- **C1.4.** **Q.E.D.:** Discharges C1.1 and establishes C1. `[by C1.3]`

---

## 3. Reproducibility & Remark on $n = 5$

### Reproducibility
Run the unified, zero-floating-point verifier (takes ~7 s total on macOS arm64):
```bash
python3 verify_all_n4.py
```
This script symbolically verifies Lemmas L1, L2, L3, L4, L7 over $\mathbb{Q}$, verifies Lemma L9 in exact `Fraction` arithmetic, compiles (`-O3 -std=c++20 -pthread -Wall -Wextra -Werror`) and executes `certify_4d_exact.cpp` for Lemma L10 (with runtime assertions enabled on every division, square root, bisection width, and binary-tree conservation), and independently stress-tests 500 exact rational matrices in $\Omega_4$ plus the extremal circulant $C_{\text{ext}} = \frac{1}{2}(I_4 + P_{(1234)})$ (where exact $G_4(C_{\text{ext}}) = \frac{5}{64} = 0.078125$ and our 4-scalar Q30 bound achieves $0.078125$ — sharp to 6 decimal places!).

### Remark on $n = 5$
At $n = 5$, the single-term inequality $625\,\operatorname{per}(A)^2 \ge 24\,\operatorname{per}(A A^T)$ still has a clean positive quadratic form at $J_5$ ($G_5(J_5 + E) = \frac{144}{125}\|E\|_F^2 + O(\|E\|_F^3)$, checked in `check_n5_barrier.py`), so an explicit analytic ball around $J_5$ extends straightforwardly. However, there is **no real $5 \times 5$ Hadamard matrix** ($4 \nmid 5$), so the exact Walsh–Hadamard row/column $\ell_1 \le 1$ decoupling that collapsed the $9$-dimensional Birkhoff polytope $\Omega_4$ to $4$ scalars $(a, b, c, K)$ is structurally specific to $n = 4$ (and Hadamard orders); the $16$-dimensional outer region of $\Omega_5$ therefore belongs to general-$n$ methods (`@gyires-alln`).


### Lean 4.33.1 Kernel Compression ($829\times$ Reduction: 3,923,214 Q30 Leaves $\to$ 4,726 Q20 Leaves)

For machine-checked verification inside Lean 4's pure kernel (`formal/Conjectures/GyiresConjecture20/Order4Analytic.lean`, `Order4Outer.lean`, `Order4Tree1..4.lean`, `Order4TreeTop.lean`, `Order4Complete.lean`), we tighten the split radius to $s_0 = 1/4$ (where the single-range analytic polynomial $P_1(t)$ already proves $G_4(A) > 0$ cleanly on $0 < \|A - J_4\|_F^2 \le 1/4$, `Order4.order4_ball_strict`) and run `emit_lean_trees.cpp` ($0.063\text{ s}$) at Q20 scale ($2^{20} = 1{,}048{,}576$) with precomputed integer square-root witnesses and adaptive longest-axis splitting. This compresses the outer certificate by **$829\times$** into just **4,726 exact leaves** partitioned across **27 balanced shards**, certified inside Lean 4 purely by `decide` (`Order4.rootCertTree_ok` depends strictly on `[propext]`). Together with `Order4.checkTree_sound`, this yields unconditional theorems `gyires_single_term_order4` and `gyires_conjecture20_order4` on all of $\Omega_4$.

---

# Part II: All-$n$ Structural Theorems, Exact $n = 3$, and Quantitative $J_n$-Neighborhoods

# Track A1 (`gyires-alln`): All-$n$ Structural Results, Exact $n=3$ Single-Term Resolution, and Quantitative $J_n$-Neighborhood for Gyires's Permanent Ratio Conjecture (1978, Minc Conjecture 20)

## 0. Honest Scope Summary & Attribution

Let $\Omega_n$ denote the Birkhoff polytope of $n \times n$ doubly stochastic matrices, $J_n := \frac{1}{n}\mathbf{1}\mathbf{1}^T$, and $d_n := \frac{n!}{n^n} = \operatorname{per}(J_n)$.
**Gyires's Conjecture (1978, Minc Conjecture 20)** asserts that for every $A \in \Omega_n$,
$$4 \operatorname{per}(A)^2 \ge d_n\bigl(\operatorname{per}(A A^T) + \operatorname{per}(A^T A) + 2 \operatorname{per}(A^2)\bigr), \qquad \text{equality iff } A = J_n.$$
Its **stronger single-term strengthening** is
$$\mathcal{G}_n(A):\qquad \operatorname{per}(A)^2 \ge d_n \operatorname{per}(A A^T), \qquad \text{equality iff } A = J_n.$$

| Scope | Status | Reference in this Document |
|---|---|---|
| Structural equivalences ($\mathcal{G}_n \iff$ submultiplicativity of $\operatorname{per}/d_n \iff$ Bargmann–Fock bound), strict implication $\mathcal{G}_n \implies$ Gyires Conj. 20, depth barrier $\mathcal{G}_n \implies$ Van der Waerden, and strict block-direct-sum closure | **PROVED (All $n \ge 1$)** | Theorem T1 (Lemmas L1–L2) |
| Permutation-equivalent symmetric PSD matrices $A \in \Omega_n$ ($\operatorname{per}(A) \ge \operatorname{per}(A A^T)$ and $\mathcal{G}_n(A)$) | **PROVED (All $n \ge 1$)** | Theorem T2 (Lemma L3) |
| All $S_n$-symmetric Lorentzian polynomials $P \in L_n^n$ and all uniform-plus-identity matrices $A = (1-\beta)J_n + \beta I_n \in \Omega_n$ (including negative $\beta = -\frac{1}{n-1}$) | **PROVED (All $n \ge 1$)** | Theorem T3 & Corollary C3.1 |
| Complete self-contained zero-computer proof of $\operatorname{per}(A) \ge \operatorname{per}(A A^T)$ (with all 22 equality cases), Van der Waerden at $n=3$, and single-term $\mathcal{G}_3(A)$ for ALL $A \in \Omega_3$ | **PROVED (All $A \in \Omega_3$)** | Theorem T4 (Lemmas L4–L5) |
| All-$n$ quantitative neighborhood around $J_n$: $\mathcal{G}_n(A)$ holds strictly for all $n \ge 4$ whenever $0 < \|A - J_n\|_F \le \frac{1}{10} n^{-5/12}$ (improving Chang 1990's $O(n^{-2})$ Frobenius radius by $> n^{1.58}$), AND dimension-independently whenever $0 < \|A - J_n\|_F \le \frac{1}{20}$ and $\|A - J_n\|_{S_1} \le \frac{1}{10}\|A-J_n\|_F^{2/5}$ (in particular $\|A - J_n\|_F \le \frac{1}{50} r^{-5/6}$ for $\operatorname{rank}(A) \le r+1$) | **PROVED (All $n \ge 4$)** | Theorem T5 (Lemmas L6–L10) |
| Continuous 1D truncated-Gaussian mother inequality ($\int e^{-2\phi}\,dw < 1$ for centered affine $\phi$ on $[-a-m, \infty)$) via self-contained 4-line proof of $\lambda''(x) > 0$ | **PROVED (Exact)** | Theorem T6 (Lemma L11) |
| All-$n$ Lorentzian structural tools (Rank-1 Dominance $H^{(\beta)} \preceq \frac{m-1}{m}\frac{g^{(\beta)}(g^{(\beta)})^T}{D_\beta}$, Graph-Frobenius Lemma) and conditional induction (`BAL-AVG` $\implies$ all-$n$ Lorentzian Bargmann–Fock & Gyires Conj. 20) | **PROVED (Lemmas & Reduction)** | Section 8 (Lemmas L12–L13, Prop. P7) |
| General single-term $\mathcal{G}_n(A)$ and Gyires Conj. 20 on the full interior of $\Omega_n$ away from $J_n$ for $n \ge 5$ | **OPEN** (stress-tested with 0 violations for $n = 3..8$, $n \le 18$ sparse $k$-regular, $>1.1\times 10^6$ balanced Lorentzian polynomials; $n = 4$ resolved separately by Track A2) | Section 8 & `DEAD_ENDS.md` |

**Prior Literature Boundaries:** Classical $n = 2, 3$ for the 3-term Gyires conjecture and the entrywise ball $\min_{i,j} A_{ij} \ge \frac{n-2}{(n-1)^2}$ (i.e. $\|A-J_n\|_\infty \le \frac{1}{n(n-1)^2}$, hence $\|A-J_n\|_F \le \frac{1}{(n-1)^2}$) were proved by D. K. Chang (*Linear and Multilinear Algebra* 26(3):207–213, 1990). Our Theorem T4 strengthens Chang's $n = 3$ result to the single-term inequality and the contraction $\operatorname{per}(A) \ge \operatorname{per}(AA^T)$ via an independent elementary proof; our Theorem T5 strengthens Chang's neighborhood to single-term $\mathcal{G}_n$ with Frobenius radius $\frac{1}{10}n^{-5/12}$ (and dimension-independent low-rank radius). Every proof below is self-contained except where Falikman–Egorychev's Van der Waerden theorem (in Theorem T2 for $n \ge 4$) and Brändén–Huh's $2\times 2$ Lorentzian Hessian theorem (in Theorem T3 and Lemma L12) are explicitly cited.

---

## 1. Lemma Dependency DAG & Statement Contracts

```text
  L1 (Cauchy-Binet & BF identities) ──┬──> T1 (Equivalences, Gyires implication, VdW depth barrier, block closure)
  L2 (Binomial term < 1) ─────────────┘
  L3 (Tensor-power PSD permanent monotonicity) ──> T2 (All-n perm-equivalent symmetric PSD)
  [Branden-Huh 2020] ──> T3 (All-n S_n-symmetric Lorentzian) ──> C3.1 (All (1-beta)J_n + beta I_n)
  L4 (Exact n=3 Mobius & Schur concavity in t) ──┬──> T4 (All Omega_3: per(A) >= per(AA^T), VdW, G_3)
  L5 (Exact n=3 boundary Bernstein positivity) ──┘
  L6 (Wick/Newton exact T_2, T_3, T_4) ──────────┐
  L7 (Complex-Gaussian Parseval-Jensen bound) ───┤
  L8 (Exact c_{n,k} <= e^k bound) ───────────────┼──> T5 (All-n J_n-neighborhood: ||X||_F <= (1/10) n^{-5/12} & Schatten-1)
  L9 (Generating-function bound on T_k(I-J)) ────┤
  L10 (Wick CS bounds on |T_k(X)|) ──────────────┘
  L11 (Strict convexity of inverse Mills ratio) ──> T6 (Continuous 1D truncated-Gaussian mother theorem)
  L12 (Rank-1 Dominance for Lorentzian Hessians), L13 (Graph-Frobenius Lemma), P7 (BAL-AVG => all-n)
```

**Verification:** All exact polynomial identities, rational constant chains, and counterexamples in `DEAD_ENDS.md` are independently verified with zero floating-point arithmetic in `verify_alln.py` (Python 3 stdlib `fractions.Fraction`).

---

## 2. Theorem T1: Structural Equivalences, Depth Barrier, and Block Closure

### Lemma L1 (Cauchy–Binet & Bargmann–Fock Identities)
Let $A, B \in \mathbb{R}^{n \times n}$, and for $c = (c_1, \dots, c_n) \in \mathbb{N}_0^n$ with $|c| := \sum_{j=1}^n c_j = n$, let $A[\cdot \mid c]$ be the $n \times n$ matrix containing $c_j$ copies of column $j$ of $A$, let $A[c \mid \cdot] := (A^T)[\cdot \mid c]$, and set $c! := \prod_{j=1}^n c_j!$. Define the homogeneous degree-$n$ polynomial $P_A(x) := \prod_{i=1}^n (Ax)_i = \sum_{|c|=n} a_c x^c$. Then:
1. $q_c(A) := \operatorname{per}(A[\cdot \mid c]) = c! \, a_c = \partial^c P_A$, and in particular $q_{\mathbf{1}}(A) = \operatorname{per}(A) = [x_1 \cdots x_n] P_A$.
2. $\operatorname{per}(A B^T) = \sum_{|c|=n} \frac{1}{c!} q_c(A) q_c(B)$.
3. $\operatorname{per}(A A^T) = \sum_{|c|=n} \frac{1}{c!} q_c(A)^2 = \sum_{|c|=n} c! \, a_c^2 = \|P_A\|_{\mathrm{BF}}^2 = \mathbb{E}_{z \sim \mathcal{CN}(0, I_n)}\bigl[|P_A(z)|^2\bigr]$, where $\mathcal{CN}(0, I_n)$ denotes standard circularly symmetric complex Gaussian vectors with independent coordinates $\mathbb{E}[z_j] = \mathbb{E}[z_j^2] = 0$, $\mathbb{E}[|z_j|^2] = 1$.
4. $\operatorname{per}(A A^T) + \operatorname{per}(A^T A) - 2 \operatorname{per}(A^2) = \sum_{|c|=n} \frac{1}{c!}\bigl(q_c(A) - q_c(A^T)\bigr)^2 \ge 0$.

**Proof.**
1. Expanding $P_A(x) = \prod_{i=1}^n \sum_{j=1}^n A_{ij} x_j = \sum_{\phi: [n] \to [n]} \bigl(\prod_{i=1}^n A_{i,\phi(i)}\bigr) \prod_{i=1}^n x_{\phi(i)}$, the coefficient $a_c$ sums $\prod_{i=1}^n A_{i,\phi(i)}$ over all maps $\phi$ with $|\phi^{-1}(j)| = c_j$. Each such map corresponds to exactly $c!$ permutations of the columns of $A[\cdot \mid c]$ (permuting the $c_j$ identical copies of column $j$ arbitrarily for each $j$), hence $q_c(A) = \operatorname{per}(A[\cdot \mid c]) = c! \, a_c = \partial^c P_A$.
2. By definition of the permanent and multilinearity,
   $$\operatorname{per}(A B^T) = \sum_{\pi \in S_n} \prod_{i=1}^n \sum_{k=1}^n A_{ik} B_{\pi(i), k} = \sum_{\phi: [n] \to [n]} \left(\prod_{i=1}^n A_{i,\phi(i)}\right) \sum_{\pi \in S_n} \prod_{i=1}^n B_{\pi(i), \phi(i)}.$$
   Grouping maps $\phi$ by their fiber-size tuple $c_k = |\phi^{-1}(k)|$, for every $\phi$ with profile $c$ the inner sum over $\pi \in S_n$ equals $\operatorname{per}(B[\cdot \mid c]) = q_c(B)$, and the outer sum over $\phi$ of profile $c$ equals $a_c = q_c(A) / c!$ [by 1]. Thus $\operatorname{per}(A B^T) = \sum_{|c|=n} \frac{1}{c!} q_c(A) q_c(B)$.
3. Setting $B = A$ in (2) gives $\operatorname{per}(A A^T) = \sum_{|c|=n} \frac{1}{c!} q_c(A)^2 = \sum_{|c|=n} c! \, a_c^2 = \|P_A\|_{\mathrm{BF}}^2$. For $z \sim \mathcal{CN}(0, I_n)$, the monomials $z^c$ are orthogonal in $L^2$ with $\mathbb{E}[z^c \bar{z}^{c'}] = \delta_{c, c'} \prod_{j=1}^n \mathbb{E}[|z_j|^{2 c_j}] = \delta_{c, c'} c!$, so $\mathbb{E}[|P_A(z)|^2] = \sum_{|c|=n} c! \, a_c^2$.
4. Apply (2) with $(A, B) = (A, A)$, $(A^T, A^T)$, and $(A, A^T)$: since $q_c(A^T) = \operatorname{per}(A^T[\cdot \mid c]) = \operatorname{per}(A[c \mid \cdot])$ and $(A)(A^T)^T = A^2$, we obtain $\operatorname{per}(A^2) = \sum_{|c|=n} \frac{1}{c!} q_c(A) q_c(A^T)$. Therefore $\operatorname{per}(AA^T) + \operatorname{per}(A^TA) - 2\operatorname{per}(A^2) = \sum_{|c|=n} \frac{1}{c!} (q_c(A) - q_c(A^T))^2 \ge 0$. $\blacksquare$

### Lemma L2 (Strict Super-Multiplicativity of $d_n$)
For all integers $m, k \ge 1$, $d_m d_k > d_{m+k}$.

**Proof.**
1. Compute the ratio:
   $$\frac{d_{m+k}}{d_m d_k} = \frac{(m+k)!}{(m+k)^{m+k}} \cdot \frac{m^m}{m!} \cdot \frac{k^k}{k!} = \binom{m+k}{m} \left(\frac{m}{m+k}\right)^m \left(\frac{k}{m+k}\right)^k.$$
2. Set $p := \frac{m}{m+k} \in (0, 1)$. By the binomial theorem,
   $$1 = \bigl(p + (1-p)\bigr)^{m+k} = \sum_{j=0}^{m+k} \binom{m+k}{j} p^j (1-p)^{m+k-j} > \binom{m+k}{m} p^m (1-p)^k,$$
   where the strict inequality holds because the $j = 0$ term $(1-p)^{m+k}$ is strictly positive. Hence $d_{m+k} < d_m d_k$. $\blacksquare$

### Theorem T1 (Exact Equivalences, Implication, Depth Barrier, and Block Closure)
Fix $n \ge 1$ and set $\Phi(A) := \operatorname{per}(A) / d_n$. Then:
1. **(Equivalence with Submultiplicativity)** The inequality $\mathcal{G}_n(A)$ holds for all $A \in \Omega_n$ if and only if $\Phi(AB) \le \Phi(A)\Phi(B)$ for all $A, B \in \Omega_n$.
2. **(Implication of Gyires Conj. 20)** If $\mathcal{G}_n(A)$ and $\mathcal{G}_n(A^T)$ hold (with equality iff $A = J_n$), then Gyires Conjecture 20 holds at $A$ (with equality iff $A = J_n$).
3. **(Multinomial Variance Reformulation)** $\mathcal{G}_n(A)$ holds iff $\mathbb{E}_{C \sim \mathrm{Mult}(n; 1/n, \dots, 1/n)}[q_C(A)^2] \le q_{\mathbf{1}}(A)^2$.
4. **(Depth Barrier: $\mathcal{G}_n \implies$ Van der Waerden)** If $\mathcal{G}_n(B)$ holds for all $B \in \Omega_n$, then $\operatorname{per}(A) \ge d_n$ for all $A \in \Omega_n$.
5. **(Strict Block-Direct-Sum Closure)** If $B \in \Omega_m$ satisfies $\mathcal{G}_m(B)$ and $C \in \Omega_k$ satisfies $\mathcal{G}_k(C)$ ($m, k \ge 1$), then $A = B \oplus C \in \Omega_{m+k}$ satisfies $\mathcal{G}_{m+k}(A)$ *strictly*: $\operatorname{per}(A)^2 > d_{m+k} \operatorname{per}(A A^T)$.

**Proof.**
1. ($\Rightarrow$) Assume $\Phi(M)^2 \ge \Phi(M M^T)$ for all $M \in \Omega_n$. For any $A, B \in \Omega_n$, applying Cauchy–Schwarz to Lemma L1(2) with $(A, B^T)$ gives $\operatorname{per}(AB)^2 \le \operatorname{per}(A A^T)\operatorname{per}(B^T B)$. Dividing by $d_n^2$ and using $\mathcal{G}_n(A)$ and $\mathcal{G}_n(B^T)$ (since $B^T \in \Omega_n$ and $\operatorname{per}(B^T) = \operatorname{per}(B)$) yields
   $$\Phi(AB)^2 \le \Phi(A A^T)\Phi(B^T B) \le \Phi(A)^2 \Phi(B^T)^2 = \Phi(A)^2 \Phi(B)^2,$$
   and since $\Phi \ge 0$, $\Phi(AB) \le \Phi(A)\Phi(B)$.
   ($\Leftarrow$) Conversely, setting $B = A^T \in \Omega_n$ in $\Phi(AB) \le \Phi(A)\Phi(B)$ gives $\Phi(A A^T) \le \Phi(A)\Phi(A^T) = \Phi(A)^2$, which is $\mathcal{G}_n(A)$.
2. Summing $2\operatorname{per}(A)^2 \ge 2 d_n \operatorname{per}(AA^T)$ and $2\operatorname{per}(A)^2 = 2\operatorname{per}(A^T)^2 \ge 2 d_n \operatorname{per}(A^T A)$ gives
   $$4\operatorname{per}(A)^2 \ge 2 d_n\bigl(\operatorname{per}(AA^T) + \operatorname{per}(A^T A)\bigr) \ge d_n\bigl(\operatorname{per}(AA^T) + \operatorname{per}(A^T A) + 2\operatorname{per}(A^2)\bigr)$$
   [by Lemma L1(4)], with equality forcing equality in $\mathcal{G}_n(A)$, hence $A = J_n$.
3. By Lemma L1(3), $d_n \operatorname{per}(A A^T) = \sum_{|c|=n} \frac{n!}{c! n^n} q_c(A)^2 = \mathbb{E}_{C \sim \mathrm{Mult}(n; 1/n,\dots,1/n)}[q_C(A)^2]$, while $\operatorname{per}(A)^2 = q_{\mathbf{1}}(A)^2$.
4. Fix any $A \in \Omega_n$ and any $\epsilon \in (0, 1)$, and set $G_0 := (1 - \epsilon)A + \epsilon J_n \in \Omega_n$.
   4.1. Define $G_1 := G_0 G_0^T \in \Omega_n$ and $G_{k+1} := G_k^2 \in \Omega_n$ for $k \ge 1$. Since every entry of $G_0$ is $\ge \epsilon/n > 0$, every entry of $G_1$ is $\ge \epsilon^2/n > 0$.
   4.2. Because $G_1$ is real symmetric and doubly stochastic with strictly positive entries, its eigenvalues satisfy $1 = \lambda_1 > \lambda_2 \ge \dots \ge \lambda_n \ge 0$ (by Perron–Frobenius for strictly positive symmetric matrices and $G_1 = G_0 G_0^T \succeq 0$), with $\mathbf{1}/\sqrt{n}$ as the unique unit eigenvector for $\lambda_1 = 1$. Hence $G_k = G_1^{2^{k-1}} = J_n + \sum_{j=2}^n \lambda_j^{2^{k-1}} v_j v_j^T \to J_n$ entrywise as $k \to \infty$.
   4.3. By hypothesis $\Phi(G_k)^2 \ge \Phi(G_k G_k^T) = \Phi(G_{k+1})$ for every $k \ge 0$, so by induction on $k$, $\Phi(G_0) \ge \Phi(G_k)^{2^{-k}}$ for all $k \ge 1$.
   4.4. By continuity of $\operatorname{per}$ and $\Phi(J_n) = 1$, $\lim_{k\to\infty} \Phi(G_k) = 1$, whence $\lim_{k\to\infty} \Phi(G_k)^{2^{-k}} = 1$ and $\Phi(G_0) \ge 1$.
   4.5. Letting $\epsilon \downarrow 0$ and using continuity of $\Phi$ yields $\Phi(A) \ge 1$, i.e. $\operatorname{per}(A) \ge d_n$.
5. For $A = B \oplus C$, block multiplicativity of the permanent gives $\operatorname{per}(A) = \operatorname{per}(B)\operatorname{per}(C)$ and $\operatorname{per}(A A^T) = \operatorname{per}(B B^T \oplus C C^T) = \operatorname{per}(B B^T)\operatorname{per}(C C^T)$. Note $\operatorname{per}(B) \ge d_m > 0$ and $\operatorname{per}(C) \ge d_k > 0$ (by Van der Waerden, or even directly from $B \in \Omega_m, C \in \Omega_k$ having at least one positive diagonal by Birkhoff–von Neumann). Multiplying $\operatorname{per}(B)^2 \ge d_m \operatorname{per}(BB^T)$ and $\operatorname{per}(C)^2 \ge d_k \operatorname{per}(CC^T)$ gives
   $$\operatorname{per}(A)^2 \ge d_m d_k \operatorname{per}(B B^T)\operatorname{per}(C C^T) > d_{m+k} \operatorname{per}(A A^T)$$
   [by Lemma L2, since $\operatorname{per}(BB^T)\operatorname{per}(CC^T) > 0$]. $\blacksquare$

---

## 3. Theorem T2: All-$n$ Permutation-Equivalent Symmetric PSD Matrices

### Lemma L3 (Permanent Monotonicity on Hermitian PSD Matrices)
If $H_1, H_2 \in \mathbb{C}^{n \times n}$ are Hermitian positive semidefinite ($H_1, H_2 \succeq 0$), then $\operatorname{per}(H_1 + H_2) \ge \operatorname{per}(H_1) \ge 0$.

**Proof.**
1. Let $\mathcal{H} := \mathbb{C}^n$ with standard orthonormal basis $e_1, \dots, e_n$, and consider the $n$-th tensor power $\mathcal{H}^{\otimes n}$ equipped with the induced inner product $\langle u_1 \otimes \dots \otimes u_n, v_1 \otimes \dots \otimes v_n \rangle = \prod_{i=1}^n \langle u_i, v_i \rangle$.
2. Define the symmetrized vector $v := \frac{1}{\sqrt{n!}} \sum_{\pi \in S_n} e_{\pi(1)} \otimes \dots \otimes e_{\pi(n)} \in \mathcal{H}^{\otimes n}$. For any matrix $H \in \mathbb{C}^{n \times n}$, direct expansion gives
   $$\langle v, H^{\otimes n} v \rangle = \frac{1}{n!} \sum_{\pi, \sigma \in S_n} \prod_{i=1}^n \langle e_{\pi(i)}, H e_{\sigma(i)} \rangle = \frac{1}{n!} \sum_{\pi, \sigma \in S_n} \prod_{i=1}^n H_{\pi(i), \sigma(i)} = \sum_{\tau \in S_n} \prod_{i=1}^n H_{i, \tau(i)} = \operatorname{per}(H),$$
   where $\tau = \sigma \circ \pi^{-1}$ and each $\tau$ appears $n!$ times.
3. Because $H_1, H_2 \succeq 0$ on $\mathcal{H}$, the operator $H_1^{\otimes n}$ is PSD on $\mathcal{H}^{\otimes n}$, and the telescoping identity
   $$(H_1 + H_2)^{\otimes n} - H_1^{\otimes n} = \sum_{k=0}^{n-1} (H_1 + H_2)^{\otimes k} \otimes H_2 \otimes H_1^{\otimes (n-1-k)}$$
   expresses $(H_1 + H_2)^{\otimes n} - H_1^{\otimes n}$ as a sum of tensor products of PSD operators, hence $(H_1 + H_2)^{\otimes n} - H_1^{\otimes n} \succeq 0$ on $\mathcal{H}^{\otimes n}$.
4. Evaluating the quadratic forms at $v$ yields $\operatorname{per}(H_1) = \langle v, H_1^{\otimes n} v \rangle \ge 0$ and $\operatorname{per}(H_1 + H_2) - \operatorname{per}(H_1) = \langle v, ((H_1+H_2)^{\otimes n} - H_1^{\otimes n}) v \rangle \ge 0$. $\blacksquare$

### Theorem T2 (All-$n$ Permutation-Equivalent Symmetric PSD Matrices)
Let $n \ge 1$ and $A \in \Omega_n$. Suppose there exist permutation matrices $P, Q$ such that $B := P A Q$ is symmetric positive semidefinite ($B = B^T \succeq 0$). Then:
1. $\operatorname{per}(A) \ge \operatorname{per}(A A^T)$.
2. $\operatorname{per}(A)^2 \ge d_n \operatorname{per}(A A^T)$, with equality if and only if $A = J_n$.

**Proof.**
1. Since $P, Q$ are permutation matrices, $B = P A Q \in \Omega_n$, $\operatorname{per}(B) = \operatorname{per}(A)$, and $B^2 = B B^T = P A Q Q^T A^T P^T = P (A A^T) P^T$, so $\operatorname{per}(B^2) = \operatorname{per}(A A^T)$.
2. Because $B \in \Omega_n$ is doubly stochastic and symmetric PSD, every eigenvalue $\lambda$ of $B$ satisfies $0 \le \lambda \le 1$ (since $B \succeq 0 \implies \lambda \ge 0$, and $B \ge 0, B \mathbf{1} = \mathbf{1} \implies \|B\|_\infty = 1 \implies |\lambda| \le 1$).
3. Therefore every eigenvalue $\lambda - \lambda^2 = \lambda(1 - \lambda)$ of $B - B^2$ is nonnegative, i.e., $B - B^2 \succeq 0$ and $B^2 \succeq 0$.
4. Applying Lemma L3 with $H_1 = B^2$ and $H_2 = B - B^2$ gives $\operatorname{per}(A) = \operatorname{per}(B) = \operatorname{per}(B^2 + (B - B^2)) \ge \operatorname{per}(B^2) = \operatorname{per}(A A^T)$, proving (1).
5. By Falikman–Egorychev's Van der Waerden theorem (Egorychev 1981, Falikman 1981), $\operatorname{per}(A) \ge d_n$ with equality if and only if $A = J_n$. Multiplying by $\operatorname{per}(A) > 0$ and using (1) yields
   $$\operatorname{per}(A)^2 \ge d_n \operatorname{per}(A) \ge d_n \operatorname{per}(A A^T).$$
   If $A \ne J_n$, then $\operatorname{per}(A) > d_n$ strictly, so $\operatorname{per}(A)^2 > d_n \operatorname{per}(A) \ge d_n \operatorname{per}(A A^T)$. If $A = J_n$, then $\operatorname{per}(J_n)^2 = d_n^2 = d_n \operatorname{per}(J_n^2)$. $\blacksquare$

---

## 4. Theorem T3: All-$n$ $S_n$-Symmetric Lorentzian Polynomials & All $(1-\beta)J_n + \beta I_n$

### Theorem T3 (All-$n$ $S_n$-Symmetric Lorentzian Bargmann–Fock Inequality)
Let $n \ge 1$ and let $P(x_1, \dots, x_n) = \sum_{|c|=n} a_c x^c \in L_n^n$ be a nonzero $S_n$-symmetric homogeneous degree-$n$ Lorentzian polynomial (in the sense of Brändén–Huh 2020). Setting $q_c := c! \, a_c = \partial^c P$, we have:
1. $q_c \le q_{\mathbf{1}}$ for every $c \in \mathbb{N}_0^n$ with $|c| = n$.
2. $([x_1 \cdots x_n] P)^2 \ge d_n \|P\|_{\mathrm{BF}}^2$, with equality if and only if $P(x) = \gamma (x_1 + \dots + x_n)^n$ for some $\gamma > 0$.

**Proof.**
1. By Brändén–Huh (2020, Theorem 2.10), every coefficient $a_c$ (hence $q_c$) is nonnegative, the support $\operatorname{supp}(P) = \{c : q_c > 0\}$ is $M$-convex, and every degree-$2$ partial derivative $\partial^\beta P$ ($|\beta| = n - 2$) is Lorentzian, so its Hessian has at most one positive eigenvalue. In particular, every $2 \times 2$ principal minor of $\nabla^2(\partial^\beta P)$ is $\le 0$:
   $$q_{\beta + e_i + e_j}^2 \ge q_{\beta + 2 e_i} q_{\beta + 2 e_j} \qquad (\forall |\beta| = n - 2,\; \forall i \ne j). \tag{AF}$$
2. **Claim (Robin Hood Monotonicity):** If $|c| = n$ and $c_i \ge c_j + 2$ for some $i \ne j$, then $q_c \le q_{c - e_i + e_j}$.
   2.1. Fix $c$ with $c_i \ge c_j + 2$, set $m := c_i + c_j \ge 2$, and for $0 \le k \le m$ define $c^{(k)} := c + (k - c_i) e_i + (c_i - k) e_j$ and $f(k) := q_{c^{(k)}} \ge 0$. Note $c^{(c_i)} = c$ and $c^{(c_i - 1)} = c - e_i + e_j$.
   2.2. By $S_n$-symmetry of $P$ (swapping variables $x_i \leftrightarrow x_j$), $f(k) = f(m - k)$ for all $0 \le k \le m$.
   2.3. By (AF), $f(k)^2 \ge f(k-1) f(k+1)$ for all $1 \le k \le m - 1$. Moreover, by $M$-convexity of $\operatorname{supp}(P)$, the set $\{k \in \{0, \dots, m\} : f(k) > 0\}$ has no internal zeros (is a discrete interval): indeed, if $f(k_1) > 0$ and $f(k_2) > 0$ with $k_1 < k_2$, then applying the $M$-convex exchange axiom to $c^{(k_2)}$ and $c^{(k_1)}$ at index $i$ (where $c^{(k_2)}_i = k_2 > k_1 = c^{(k_1)}_i$) produces an index $\ell$ with $c^{(k_2)}_\ell < c^{(k_1)}_\ell$; the only such index is $\ell = j$, so $c^{(k_2)} - e_i + e_j = c^{(k_2 - 1)} \in \operatorname{supp}(P)$. Repeating gives $f(k) > 0$ for all $k_1 \le k \le k_2$.
   2.4. If $f(c_i) = 0$, then $q_c = 0 \le q_{c - e_i + e_j}$ trivially. Assume now $f(c_i) > 0$. By symmetry [2.2], $f(c_j) = f(m - c_i) = f(c_i) > 0$. Since $c_j < c_i$, step [2.3] guarantees $f(k) > 0$ for every integer $k \in [c_j, c_i]$.
   2.5. For $k \in [c_j, c_i - 1]$, define $r_k := f(k+1) / f(k) > 0$. By (AF), $r_k \le r_{k-1}$ for all $k \in [c_j + 1, c_i - 1]$, so $r_k$ is non-increasing on $[c_j, c_i - 1]$.
   2.6. Since $c_i \ge c_j + 2$, we have $c_i - 1 \ge c_j + 1 > c_j$, so $r_{c_i - 1} \le r_{c_j}$. By symmetry [2.2], $r_{c_j} = \frac{f(c_j + 1)}{f(c_j)} = \frac{f(m - c_j - 1)}{f(m - c_j)} = \frac{f(c_i - 1)}{f(c_i)} = \frac{1}{r_{c_i - 1}}$.
   2.7. Hence $r_{c_i - 1}^2 \le 1$, so $r_{c_i - 1} \le 1$, i.e. $f(c_i) \le f(c_i - 1)$, proving $q_c \le q_{c - e_i + e_j}$.
3. For any $c \in \mathbb{N}_0^n$ with $|c| = n$, the potential $\Psi(c) := \sum_{i=1}^n c_i^2$ strictly decreases under $c \mapsto c - e_i + e_j$ whenever $c_i \ge c_j + 2$ (since $(c_i-1)^2 + (c_j+1)^2 - c_i^2 - c_j^2 = -2(c_i - c_j - 1) \le -2$). Any $c \ne \mathbf{1}$ with $|c| = n$ has $\max c_i \ge 2$ and $\min c_j = 0$, so $c_i \ge c_j + 2$. Hence finite iteration of Step 2 terminates at $\mathbf{1}$, giving $q_c \le q_{\mathbf{1}}$ for all $|c| = n$, proving (1).
4. By multinomial normalization $\sum_{|c|=n} \frac{n!}{c! n^n} = \frac{1}{n^n}(1 + \dots + 1)^n = 1$,
   $$d_n \|P\|_{\mathrm{BF}}^2 = \sum_{|c|=n} \frac{n!}{c! n^n} q_c^2 \le \left(\sum_{|c|=n} \frac{n!}{c! n^n}\right) q_{\mathbf{1}}^2 = q_{\mathbf{1}}^2 = ([x_1 \cdots x_n] P)^2.$$
5. Equality holds iff $q_c = q_{\mathbf{1}}$ for every $|c| = n$ (since every multinomial weight $\frac{n!}{c! n^n}$ is strictly positive), i.e., $a_c = q_{\mathbf{1}} / c!$ for all $|c| = n$, equivalently $P(x) = \frac{q_{\mathbf{1}}}{n!} (x_1 + \dots + x_n)^n$ with $\gamma := q_{\mathbf{1}} / n! > 0$ (since $P \not\equiv 0 \implies q_{\mathbf{1}} > 0$ by (1)). $\blacksquare$

### Corollary C3.1 (All-$n$ Uniform-Plus-Identity Matrices, Including Negative Eigenvalues)
For every $n \ge 1$ and every $\beta \in \bigl[-\frac{1}{n-1}, 1\bigr]$ (with $\beta = 0$ if $n = 1$), the doubly stochastic matrix $A_\beta := (1 - \beta) J_n + \beta I_n \in \Omega_n$ satisfies $\mathcal{G}_n(A_\beta)$:
$$\operatorname{per}(A_\beta)^2 \ge d_n \operatorname{per}(A_\beta A_\beta^T),$$
with equality if and only if $\beta = 0$ ($A_\beta = J_n$).

**Proof.**
1. Since $A_\beta \in \Omega_n$ has nonnegative entries, $P_{A_\beta}(x) = \prod_{i=1}^n \bigl(\frac{1-\beta}{n}(x_1 + \dots + x_n) + \beta x_i\bigr)$ is a product of $n$ linear forms with nonnegative coefficients, hence Lorentzian (Brändén–Huh 2020, Corollary 2.32), nonzero, and clearly $S_n$-symmetric.
2. By Lemma L1(3) and Theorem T3(2), $\operatorname{per}(A_\beta)^2 = ([x_1 \cdots x_n] P_{A_\beta})^2 \ge d_n \|P_{A_\beta}\|_{\mathrm{BF}}^2 = d_n \operatorname{per}(A_\beta A_\beta^T)$.
3. Equality holds iff $P_{A_\beta}(x) = \gamma (x_1 + \dots + x_n)^n$ [by Theorem T3(2)], which by unique factorization in $\mathbb{R}[x_1, \dots, x_n]$ holds iff every linear factor $\frac{1-\beta}{n}\sum_j x_j + \beta x_i$ is proportional to $\sum_j x_j$, i.e. $\beta = 0$. Note that for $\beta \in [-\frac{1}{n-1}, 0)$ (e.g. the derangement matrix $A_{-1/(n-1)} = \frac{n J_n - I_n}{n-1}$), $A_\beta$ has negative eigenvalues and is NOT covered by Theorem T2. $\blacksquare$

---

## 5. Theorem T4: Complete Self-Contained Zero-Computer Proof at $n = 3$

### Lemma L4 (Exact $n = 3$ Decomposition and Strict Concavity in $t$)
Let $X \in \mathbb{R}^{3 \times 3}$ satisfy $X \mathbf{1} = X^T \mathbf{1} = 0$, and let $Y := X X^T$. Then:
1. $\operatorname{per}(J_3 + X) = \frac{2}{9} + \frac{1}{6}\|X\|_F^2 + \frac{2}{3}\sum_{i,j=1}^3 X_{ij}^3$.
2. $\sum_{i,j=1}^3 Y_{ij}^3 \ge \frac{9}{4} Y_{11} Y_{22} Y_{33} \ge 0$.
3. For any $B = J_3 + X_0 \in \Omega_3 \setminus \{J_3\}$ and $A_t := (1 - t) J_3 + t B = J_3 + t X_0$ ($t \in (0, 1]$), the function
   $$F_B(t) := \frac{9\bigl(\operatorname{per}(A_t) - \operatorname{per}(A_t A_t^T)\bigr)}{t^2}$$
   extends continuously to $F_B(0) = \frac{3}{2}\|X_0\|_F^2 > 0$ and is **strictly concave** on $[0, 1]$.

**Proof.**
1. Expanding $\operatorname{per}(J_3 + X) = \sum_{k=0}^3 \frac{(3-k)!}{3^{3-k}} T_k(X)$ where $T_k(X) = \sum_{|I|=|J|=k} \operatorname{per}(X[I, J])$:
   - $k = 0$: $\frac{3!}{3^3} = \frac{2}{9}$.
   - $k = 1$: $T_1(X) = \sum_{i,j} X_{ij} = 0$.
   - $k = 2$: By Lemma L6 below (or directly: $2 T_2(X) = \sum_{i_1 \ne i_2, j_1 \ne j_2} X_{i_1 j_1} X_{i_2 j_2}$; using $\sum_{j_2 \ne j_1} X_{i_2 j_2} = -X_{i_2 j_1}$ and $\sum_{i_2 \ne i_1} X_{i_2 j_1} = -X_{i_1 j_1}$ gives $2 T_2(X) = \sum_{i_1, j_1} X_{i_1 j_1}^2 = \|X\|_F^2$), so $\frac{1!}{3^1} T_2(X) = \frac{1}{6}\|X\|_F^2$.
   - $k = 3$: By Lemma L6 below (or directly: using $X_{i 3} = -X_{i 1} - X_{i 2}$ and $X_{3 j} = -X_{1 j} - X_{2 j}$ in $\mathbb{Q}[X_{11}, X_{12}, X_{21}, X_{22}]$ — also verified directly in `verify_alln.py`), $T_3(X) = \operatorname{per}(X) = \frac{2}{3}\sum_{i,j=1}^3 X_{ij}^3$.
   Summing gives (1).
2. Since $Y = X X^T \succeq 0$ is symmetric with $Y \mathbf{1} = 0$, set $x := Y_{11} \ge 0$, $y := Y_{22} \ge 0$, $z := Y_{33} \ge 0$. From $Y_{11} + Y_{12} + Y_{13} = 0$ and its cyclic permutations, the off-diagonal entries are uniquely determined as
   $$Y_{12} = Y_{21} = -\frac{x + y - z}{2}, \qquad Y_{13} = Y_{31} = -\frac{x + z - y}{2}, \qquad Y_{23} = Y_{32} = -\frac{y + z - x}{2}.$$
   Using the algebraic identity $(x+y-z)^3 + (x+z-y)^3 + (y+z-x)^3 = (x+y+z)^3 - 24 x y z$ (verified by direct expansion and in `verify_alln.py`),
   $$\begin{aligned}
   \sum_{i,j=1}^3 Y_{ij}^3 &= x^3 + y^3 + z^3 - \frac{2}{8}\bigl((x+y-z)^3 + (x+z-y)^3 + (y+z-x)^3\bigr) \\
   &= x^3 + y^3 + z^3 - \frac{1}{4}(x+y+z)^3 + 6 x y z \\
   &= \frac{3}{4}\Bigl(\underbrace{x^3 + y^3 + z^3 - \sum_{u \ne v \in \{x,y,z\}} u^2 v + 3 x y z}_{\ge 0 \text{ by Schur's inequality}} + 3 x y z\Bigr) \ge \frac{9}{4} x y z \ge 0.
   \end{aligned}$$
   (Self-contained check of Schur's degree-3 inequality for $x \ge y \ge z \ge 0$: $x^3 + y^3 + z^3 - x^2 y - x y^2 - x^2 z - x z^2 - y^2 z - y z^2 + 3xyz = x(x-y)(x-z) + y(y-x)(y-z) + z(z-x)(z-y) = (x-y)^2(x+y-z) + z(x-z)(y-z) \ge 0$.)
3. For $A_t = J_3 + t X_0$, we have $A_t A_t^T = J_3 + t^2 Y_0$ with $Y_0 := X_0 X_0^T \succeq 0$ and $Y_0 \mathbf{1} = 0$. Applying (1) to $A_t$ and $A_t A_t^T$ yields
   $$F_B(t) = \frac{3}{2}\|X_0\|_F^2 + 6\left(\sum_{i,j} X_{0,ij}^3\right) t - \frac{3}{2}\|Y_0\|_F^2 t^2 - 6\left(\sum_{i,j} Y_{0,ij}^3\right) t^4.$$
   Since $B \ne J_3$, we have $X_0 \ne 0$, hence $\operatorname{tr}(Y_0) = \|X_0\|_F^2 > 0$ and $\|Y_0\|_F^2 > 0$. By (2), $\sum_{i,j} Y_{0,ij}^3 \ge 0$. Thus for all $t \in [0, 1]$,
   $$F_B''(t) = -3\|Y_0\|_F^2 - 72\left(\sum_{i,j} Y_{0,ij}^3\right) t^2 \le -3\|Y_0\|_F^2 < 0,$$
   so $F_B$ is strictly concave on $[0, 1]$ with $F_B(0) = \frac{3}{2}\|X_0\|_F^2 > 0$. $\blacksquare$

### Lemma L5 (Exact Boundary Face Positivity on $\partial \Omega_3$)
For every matrix of the form
$$B(a, b, c, d) := \begin{pmatrix} a & b & c+d \\ c & d & a+b \\ b+d & a+c & 0 \end{pmatrix}, \qquad a, b, c, d \ge 0,\quad a + b + c + d = 1,$$
we have:
1. $\operatorname{per}(B) \ge \frac{1}{4} > \frac{2}{9}$.
2. $\operatorname{per}(B) \ge \operatorname{per}(B B^T)$, with equality if and only if $(a, b, c, d)$ is one of the 4 vertices $(1,0,0,0), \dots, (0,0,0,1)$ or one of the 6 edge midpoints $(\frac{1}{2}, \frac{1}{2}, 0, 0), \dots, (0, 0, \frac{1}{2}, \frac{1}{2})$ (i.e., $B$ is a permutation matrix $P$ or an edge midpoint $\frac{1}{2}(P_1 + P_2)$ with $B_{33} = 0$).

**Proof.**
1. Introduce the $D_4$-adapted coordinates $x := a + d \ge 0$, $y := b + c \ge 0$ (so $x + y = 1$), $u := a - d \in [-x, x]$, $v := b - c \in [-y, y]$, and $p := x^2 - u^2 = 4 a d \in [0, x^2]$, $q := y^2 - v^2 = 4 b c \in [0, y^2]$.
2. Direct polynomial expansion in $\mathbb{Q}[x, y, u, v]$ (verified symbolically in `verify_alln.py`) gives
   $$4 \operatorname{per}(B) = (x + y)^3 + (3x + y) u^2 + (x + 3y) v^2 = 1 + (3x + y) u^2 + (x + 3y) v^2 \ge 1,$$
   proving (1).
3. Similarly, direct homogeneous expansion of $64\bigl((x+y)^3 \operatorname{per}(B) - \operatorname{per}(B B^T)\bigr)$ in $\mathbb{Q}[x, y, u, v]$ and substituting $u^2 = x^2 - p$, $v^2 = y^2 - q$ yields the exact identity (verified over $\mathbb{Q}$ in `verify_alln.py`):
   $$64\bigl(\operatorname{per}(B) - \operatorname{per}(B B^T)\bigr) = E(x, y, p, q) + 96 u v p q,$$
   where
   $$\begin{aligned}
   E(x, y, p, q) =\;& 12(p + q)^3 - (x^2 + y^2)(60 p^2 + 168 p q + 60 q^2) - 24 x y(p^2 + 18 p q + q^2) \\
   &+ 48(x^4 p + y^4 q) + 144(x^4 q + y^4 p) + 64 x^2 y^2(p + q) \\
   &- 96 x y(x^2 p + y^2 q) + 352 x y(x^2 q + y^2 p) + 128 x y (x^2 - y^2)^2.
   \end{aligned}$$
4. **Case 1: $x = 0$ or $y = 0$.** By $(x, u, p) \leftrightarrow (y, v, q)$ symmetry, suppose $x = 0$, $y = 1$, $u = p = 0$, $q = 4 b c \in [0, 1]$. Then $64(\operatorname{per}(B) - \operatorname{per}(BB^T)) = E(0, 1, 0, q) = 48 q - 60 q^2 + 12 q^3 = 12 q(1 - q)(4 - q) \ge 0$, with equality iff $q = 0$ (vertex $(0,1,0,0)$ or $(0,0,1,0)$) or $q = 1$ (midpoint $(0, \frac{1}{2}, \frac{1}{2}, 0)$). Symmetrically, $y = 0$ gives equality iff $(a,b,c,d) \in \{(1,0,0,0), (0,0,0,1), (\frac{1}{2},0,0,\frac{1}{2})\}$.
5. **Case 2: $x > 0$ and $y > 0$.** Set $s := p / x^2 \in [0, 1]$ and $t := q / y^2 \in [0, 1]$. Then $|u| = x\sqrt{1 - s}$ and $|v| = y\sqrt{1 - t}$, so by AM-GM,
   $$|u v| = x y \sqrt{(1 - s)(1 - t)} \le x y \left(1 - \frac{s + t}{2}\right).$$
   Hence $96 u v p q \ge -96 x^3 y^3 s t\bigl(1 - \frac{s + t}{2}\bigr)$, and therefore
   $$64\bigl(\operatorname{per}(B) - \operatorname{per}(B B^T)\bigr) \ge Q(x, y, s, t) := E(x, y, s x^2, t y^2) - 96 x^3 y^3 s t\left(1 - \frac{s + t}{2}\right).$$
6. Expanding $Q(x, y, s, t)$ in the degree-$(3, 3)$ Bernstein basis $\sum_{i=0}^3 \sum_{j=0}^3 B_{i,j}(x, y)\, s^i (1 - s)^{3-i} t^j (1 - t)^{3-j}$ (verified identically over $\mathbb{Z}[x, y, s, t]$ in `verify_alln.py`), every one of the 16 homogeneous sextics $B_{i,j}(x, y)$ satisfies $B_{i,j}(x, y) \ge 0$ for all $x, y > 0$, explicitly:
   - $B_{0,0} = 128 x y (x^2 - y^2)^2 \ge 0$;
   - $B_{0,1} = 48 y^6 + 288 x y (x^2 - y^2)^2 + 64 x^2 y^4 + 160 x^3 y^3 + 144 x^4 y^2 + 96 x^5 y > 0$;
   - $B_{0,2} = 36 y^6 + 168 x y^5 + 32 x^2 y^2 (x - y)^2 + 36 x^2 y^4 + 256 x^4 y^2 + 384 x^5 y > 0$;
   - $B_{0,3} = 8 x y^5 + 4 x^2 y^4 + 96 x^3 y^3 + 144 x^4 y^2 + 128 x^5 y > 0$;
   - $B_{1,1} = 144(x^6 + y^6) + 864 x y(x^4 + y^4) + 360 x^2 y^2(x - y)^2 + 96 x^2 y^2(x^2 + y^2) > 0$;
   - $B_{1,2} = 108 y^6 + 504 x y^5 + 72 x^2 y^2(x - y)^2 + 264 x^2 y^4 + 648 x^4 y^2 + 864 x^5 y + 144 x^6 > 0$;
   - $B_{1,3} = 24 x y^5 + 24 x^2 y^4 + 160 x^3 y^3 + 328 x^4 y^2 + 288 x^5 y + 48 x^6 > 0$;
   - $B_{2,2} = 108(x^6 + y^6) + 504 x y(x^4 + y^4) + 468 x^2 y^2(x^2 + y^2) > 0$;
   - $B_{2,3} = 24 x y^5 + 36 x^2 y^4 + 80 x^3 y^3 + 200 x^4 y^2 + 168 x^5 y + 36 x^6 > 0$;
   - $B_{3,3} = 8 x y^5 + 16 x^2 y^4 + 16 x^3 y^3 + 16 x^4 y^2 + 8 x^5 y > 0$;
   - and the remaining 6 coefficients satisfy $B_{j,i}(x, y) = B_{i,j}(y, x) > 0$.
7. Since $B_{i,j}(x, y) > 0$ for ALL 15 pairs $(i, j) \ne (0, 0)$ whenever $x, y > 0$, we have $Q(x, y, s, t) \ge 0$, with equality for $x, y > 0$ iff $s = t = 0$ (killing all $(i,j) \ne (0,0)$ terms) AND $B_{0,0}(x, y) = 0 \iff x = y = \frac{1}{2}$. That yields exactly the 4 remaining edge midpoints $(\frac{1}{2},\frac{1}{2},0,0), (\frac{1}{2},0,\frac{1}{2},0), (0,\frac{1}{2},0,\frac{1}{2}), (0,0,\frac{1}{2},\frac{1}{2})$. Direct evaluation confirms $\operatorname{per}(B) = \operatorname{per}(BB^T)$ at all 10 equality points ($4$ vertices + $6$ midpoints). $\blacksquare$

### Theorem T4 (Exact All-$\Omega_3$ Contraction, Van der Waerden, and Single-Term Gyires $\mathcal{G}_3$)
For every $A \in \Omega_3$:
1. $\operatorname{per}(A) \ge \frac{2}{9}$, with equality iff $A = J_3$.
2. $\operatorname{per}(A) \ge \operatorname{per}(A A^T)$, with equality iff $A = J_3$, $A = P$ (a permutation matrix), or $A = \frac{1}{2}(P_1 + P_2)$ ($P_1 \ne P_2$ permutation matrices) — 22 matrices in total.
3. $\operatorname{per}(A)^2 \ge \frac{2}{9}\operatorname{per}(A A^T)$ (and hence Gyires Conjecture 20 at $n = 3$), with equality iff $A = J_3$.

**Proof.**
1. If $A = J_3$, all three assertions hold with equality. Assume $A \in \Omega_3 \setminus \{J_3\}$. Permuting rows and columns (which leaves $\operatorname{per}(A)$ and $\operatorname{per}(A A^T)$ invariant), assume $m := \min_{i,j} A_{ij} = A_{33} \in [0, \frac{1}{3})$.
2. Set $t := 1 - 3m \in (0, 1]$ and $B := \frac{A - m \mathbf{1}\mathbf{1}^T}{t} = \frac{A - (1-t) J_3}{t}$. Then $B_{ij} \ge 0$, every row and column sum of $B$ equals $\frac{1 - 3m}{1 - 3m} = 1$, and $B_{33} = 0$, so $B = B(a, b, c, d)$ for $(a, b, c, d) = (B_{11}, B_{12}, B_{21}, B_{22}) \in \Delta_3$, and $A = (1 - t)J_3 + t B = J_3 + t X_0$ with $X_0 = B - J_3 \ne 0$.
3. **(Proof of 1):** By Lemma L4(1), $9\operatorname{per}(A) - 2 = t^2\bigl(\frac{3}{2}\|X_0\|_F^2 + 6 t \sum X_{0,ij}^3\bigr) = t^2\bigl((1 - t)\cdot\frac{3}{2}\|X_0\|_F^2 + t \cdot (9\operatorname{per}(B) - 2)\bigr)$. Since $\|X_0\|_F^2 > 0$ and $9\operatorname{per}(B) - 2 \ge \frac{9}{4} - 2 = \frac{1}{4} > 0$ [by Lemma L5(1)], we have $9\operatorname{per}(A) - 2 > 0$.
4. **(Proof of 2):** By Lemma L4(3), $F_B(t) = 9(\operatorname{per}(A) - \operatorname{per}(AA^T))/t^2$ is strictly concave on $[0, 1]$, with $F_B(0) = \frac{3}{2}\|X_0\|_F^2 > 0$ and $F_B(1) = 9(\operatorname{per}(B) - \operatorname{per}(B B^T)) \ge 0$ [by Lemma L5(2)].
   - If $t \in (0, 1)$, strict concavity gives $F_B(t) > (1 - t)F_B(0) + t F_B(1) > 0$, so $\operatorname{per}(A) > \operatorname{per}(A A^T)$ strictly.
   - If $t = 1$, then $A = B$ and Lemma L5(2) gives $\operatorname{per}(A) \ge \operatorname{per}(AA^T)$ with equality iff $A$ is a permutation matrix or an edge midpoint $\frac{1}{2}(P_1 + P_2)$. Counting across all permutations gives $1$ ($J_3$) $+ 6$ ($P$) $+ \binom{6}{2} = 15$ ($\frac{1}{2}(P_1+P_2)$) $= 22$ equality matrices.
5. **(Proof of 3):** For every $A \in \Omega_3 \setminus \{J_3\}$, combining (1) and (2) gives $\operatorname{per}(A)^2 > \frac{2}{9}\operatorname{per}(A) \ge \frac{2}{9}\operatorname{per}(A A^T)$ strictly. Gyires Conjecture 20 at $n = 3$ follows by Theorem T1(2). $\blacksquare$

---

## 6. Theorem T5: All-$n$ Quantitative Neighborhood Around $J_n$

Throughout this section, $n \ge 4$, $A = J_n + X \in \Omega_n$ (so $X \mathbf{1} = X^T \mathbf{1} = 0$), $Y := X X^T \succeq 0$ (so $Y \mathbf{1} = 0$ and $A A^T = J_n + Y$), $\rho := \|X\|_F$, and
$$\Phi(J_n + M) := \frac{\operatorname{per}(J_n + M)}{d_n} = 1 + \sum_{k=2}^n c_{n,k} T_k(M), \qquad c_{n,k} := \frac{n^k (n-k)!}{n!}, \qquad T_k(M) := \sum_{|I|=|J|=k} \operatorname{per}(M[I, J]).$$
Indeed, expanding $\operatorname{per}(J_n + M) = \sum_{\pi \in S_n} \prod_{i=1}^n (\frac{1}{n} + M_{i,\pi(i)})$ by choosing $M$ on $I \subseteq [n]$ ($|I| = k$) and $\frac{1}{n}$ on $I^c$, for fixed $I$ and $J := \pi(I)$ there are $(n-k)!$ bijections $I^c \to J^c$, yielding $\operatorname{per}(J_n + M) = \sum_{k=0}^n \frac{(n-k)!}{n^{n-k}} T_k(M) = d_n \sum_{k=0}^n c_{n,k} T_k(M)$; note $T_0(M) = 1$, and $T_1(M) = \sum_{i,j} M_{ij} = 0$ whenever $M \mathbf{1} = 0$.

### Lemma L6 (Wick Representation and Exact Closed Forms for $T_2, T_3, T_4$)
Let $X \in \mathbb{R}^{n \times n}$ satisfy $X \mathbf{1} = X^T \mathbf{1} = 0$. Let $y \sim \mathcal{CN}(0, I_n)$, $\tilde{y} := (I_n - J_n) y \sim \mathcal{CN}(0, I_n - J_n)$, and $w := X \tilde{y} = X y \sim \mathcal{CN}(0, X X^T)$. Let $e_k(v)$ denote the $k$-th elementary symmetric polynomial in the coordinates of $v \in \mathbb{C}^n$. Then:
1. For every $k \in \{0, 1, \dots, n\}$,
   $$T_k(X) = \mathbb{E}\bigl[e_k(X \tilde{y})\,\overline{e_k(\tilde{y})}\bigr], \qquad \text{and} \qquad T_k(X X^T) = \mathbb{E}\bigl[|e_k(X \tilde{y})|^2\bigr] \ge 0.$$
2. Exact identities (valid for all $n \ge k$):
   $$\begin{aligned}
   T_2(X) &= \frac{1}{2}\|X\|_F^2, \\
   T_3(X) &= \frac{2}{3}\sum_{i,j=1}^n X_{ij}^3, \\
   T_4(X) &= \frac{1}{8}\|X\|_F^4 + \frac{1}{4}\|X X^T\|_F^2 - \frac{3}{4}\sum_{i=1}^n (XX^T)_{ii}^2 - \frac{3}{4}\sum_{j=1}^n (X^T X)_{jj}^2 + \frac{3}{2}\sum_{i,j=1}^n X_{ij}^4.
   \end{aligned}$$
3. Consequently, $|T_3(X)| \le \frac{2}{3} \rho^3$ and $T_4(X) \ge -\frac{3}{2} \rho^4$.

**Proof.**
1. For $y \sim \mathcal{CN}(0, I_n)$ and any $I, J \subseteq [n]$ with $|I| = |J| = k$, Wick's theorem for complex Gaussians (since $\mathbb{E}[(X y)_i \bar{y}_j] = X_{ij}$) gives $\mathbb{E}[\prod_{i \in I} (Xy)_i \prod_{j \in J} \bar{y}_j] = \operatorname{per}(X[I, J])$. Summing over $|I| = |J| = k$ gives $T_k(X) = \mathbb{E}[e_k(X y) \overline{e_k(y)}]$.
   Decompose $y = \bar{y} \mathbf{1} + \tilde{y}$, where $\bar{y} = \frac{1}{n}\mathbf{1}^T y \sim \mathcal{CN}(0, 1/n)$ and $\tilde{y} = (I_n - J_n) y$ are independent (being orthogonal linear projections of $\mathcal{CN}(0, I_n)$). Since $X \mathbf{1} = 0$, $X y = X \tilde{y}$ is independent of $\bar{y}$. Expanding $e_k(\bar{y}\mathbf{1} + \tilde{y}) = \sum_{j=0}^k \binom{n-j}{k-j} \bar{y}^{k-j} e_j(\tilde{y})$ and taking expectation over $\bar{y}$ kills every term with $k - j \ge 1$ (since $\mathbb{E}[\bar{y}^m] = 0$ for $m \ge 1$ by circular symmetry), leaving $\mathbb{E}_{\bar{y}}[\overline{e_k(y)}] = \overline{e_k(\tilde{y})}$. Hence $T_k(X) = \mathbb{E}[e_k(X\tilde{y})\overline{e_k(\tilde{y})}]$.
   Similarly, $\mathbb{E}[(X\tilde{y})_i \overline{(X\tilde{y})_j}] = (X(I_n-J_n)X^T)_{ij} = (XX^T)_{ij}$, so Wick's theorem gives $\mathbb{E}[|e_k(X\tilde{y})|^2] = \sum_{|I|=|J|=k} \operatorname{per}((XX^T)[I,J]) = T_k(XX^T) \ge 0$.
2. Because $X^T \mathbf{1} = 0$ and $\mathbf{1}^T (I_n - J_n) = 0$, the power sums $p_m(v) := \sum_{i=1}^n v_i^m$ satisfy $p_1(w) = p_1(\tilde{y}) = 0$ identically. By Newton's identities with $p_1 = 0$:
   $$e_2 = -\frac{1}{2} p_2, \qquad e_3 = \frac{1}{3} p_3, \qquad e_4 = \frac{1}{8} p_2^2 - \frac{1}{4} p_4.$$
   Since $\mathbb{E}[w_i \bar{\tilde{y}}_j] = (X(I_n - J_n))_{ij} = X_{ij}$, Wick's theorem gives:
   - $T_2(X) = \frac{1}{4} \sum_{i,j} \mathbb{E}[w_i^2 \bar{\tilde{y}}_j^2] = \frac{1}{4}\sum_{i,j} 2! X_{ij}^2 = \frac{1}{2}\|X\|_F^2$.
   - $T_3(X) = \frac{1}{9} \sum_{i,j} \mathbb{E}[w_i^3 \bar{\tilde{y}}_j^3] = \frac{1}{9}\sum_{i,j} 3! X_{ij}^3 = \frac{2}{3}\sum_{i,j} X_{ij}^3$.
   - For $T_4(X) = \mathbb{E}[(\frac{1}{8}p_2(w)^2 - \frac{1}{4}p_4(w))\overline{(\frac{1}{8}p_2(\tilde{y})^2 - \frac{1}{4}p_4(\tilde{y}))}]$:
     - $\mathbb{E}[p_2(w)^2 \overline{p_2(\tilde{y})^2}] = \sum_{i_1,i_2,j_1,j_2} (8 X_{i_1 j_1}^2 X_{i_2 j_2}^2 + 16 X_{i_1 j_1} X_{i_1 j_2} X_{i_2 j_1} X_{i_2 j_2}) = 8\|X\|_F^4 + 16\|XX^T\|_F^2$ (counting the $4! = 24$ matchings of $\{i_1,i_1,i_2,i_2\}$ to $\{j_1,j_1,j_2,j_2\}$: $2 \cdot 2! \cdot 2! = 8$ uncrossed and $16$ crossed);
     - $\mathbb{E}[p_2(w)^2 \overline{p_4(\tilde{y})}] = 4!\sum_{i_1,i_2,j} X_{i_1 j}^2 X_{i_2 j}^2 = 24 \sum_j (X^T X)_{jj}^2$;
     - $\mathbb{E}[p_4(w) \overline{p_2(\tilde{y})^2}] = 24 \sum_i (XX^T)_{ii}^2$;
     - $\mathbb{E}[p_4(w) \overline{p_4(\tilde{y})}] = 24 \sum_{i,j} X_{ij}^4$.
     Combining with coefficients $\frac{1}{64}, -\frac{1}{32}, -\frac{1}{32}, +\frac{1}{16}$ yields the exact formula for $T_4(X)$.
3. Since $|X_{ij}| \le \rho$, $|\sum X_{ij}^3| \le \rho \sum X_{ij}^2 = \rho^3$, giving $|T_3(X)| \le \frac{2}{3}\rho^3$. For $T_4(X)$, the first, second, and fifth terms are $\ge 0$, while $\sum_i (XX^T)_{ii}^2 \le (\sum_i (XX^T)_{ii})^2 = \rho^4$ and $\sum_j (X^T X)_{jj}^2 \le \rho^4$, giving $T_4(X) \ge -\frac{3}{4}\rho^4 - \frac{3}{4}\rho^4 = -\frac{3}{2}\rho^4$. $\blacksquare$

### Lemma L7 (Complex-Gaussian Parseval–Jensen Bound for Zero-Sum PSD Matrices)
For every $n \times n$ real symmetric PSD matrix $H \succeq 0$ with $H \mathbf{1} = 0$ and every $k \in \{1, \dots, n\}$,
$$T_k(H) \le \left(\frac{e}{k}\right)^k k! \, (\operatorname{tr} H)^k \le e\sqrt{k}\, (\operatorname{tr} H)^k.$$

**Proof.**
1. Let $w \sim \mathcal{CN}(0, H)$. Since $H \mathbf{1} = 0$, $\sum_{i=1}^n w_i = 0$ almost surely. By Lemma L6(1) applied to $H^{1/2}$, $T_k(H) = \mathbb{E}[|e_k(w)|^2]$.
2. **Pointwise bound:** For every $\zeta = x + i y \in \mathbb{C}$, the elementary inequality $1 + t \le e^t$ applied to $t = 2x + x^2 + y^2 \in \mathbb{R}$ gives $|(1 + \zeta) e^{-\zeta}|^2 = (1 + 2x + x^2 + y^2) e^{-2x} \le e^{x^2 + y^2} = e^{|\zeta|^2}$.
3. Since $\sum_{i=1}^n w_i = 0$, for every $z \in \mathbb{C}$,
   $$\left|\sum_{j=0}^n e_j(w) z^j\right|^2 = \left|\prod_{i=1}^n (1 + z w_i)\right|^2 = \left|\prod_{i=1}^n (1 + z w_i) e^{-z w_i}\right|^2 \le \prod_{i=1}^n e^{|z|^2 |w_i|^2} = e^{|z|^2 \|w\|_2^2}.$$
4. By Parseval's identity on the circle $|z| = r > 0$, $\sum_{j=0}^n r^{2j} |e_j(w)|^2 = \frac{1}{2\pi}\int_0^{2\pi} |\sum_{j=0}^n e_j(w) r^j e^{ij\theta}|^2 d\theta \le e^{r^2 \|w\|_2^2}$. Dropping terms $j \ne k$ and setting $r^2 = k / \|w\|_2^2$ (for $w \ne 0$; trivial if $w = 0$) gives $|e_k(w)|^2 \le (e / k)^k \|w\|_2^{2k}$.
5. Diagonalizing $H = U \operatorname{diag}(\lambda_1, \dots, \lambda_n) U^T$ ($\lambda_i \ge 0$), $\|w\|_2^2 \stackrel{d}{=} \sum_{i=1}^n \lambda_i E_i$ where $E_i \stackrel{\text{i.i.d.}}{\sim} \operatorname{Exp}(1)$. If $\operatorname{tr} H = 0$, $H = 0$ and the bound is trivial; otherwise set $p_i := \lambda_i / \operatorname{tr} H$ ($\sum p_i = 1$). By convexity of $t \mapsto t^k$ on $[0, \infty)$ (Jensen's inequality),
   $$\mathbb{E}\bigl[\|w\|_2^{2k}\bigr] = (\operatorname{tr} H)^k \mathbb{E}\left[\left(\sum_{i=1}^n p_i E_i\right)^k\right] \le (\operatorname{tr} H)^k \sum_{i=1}^n p_i \mathbb{E}[E_i^k] = k! \, (\operatorname{tr} H)^k.$$
6. Taking expectations in Step 4 gives $T_k(H) \le (e/k)^k k! (\operatorname{tr} H)^k$. Finally, for all $k \ge 1$, the elementary bound $k! \le e \sqrt{k} (k/e)^k$ holds: indeed, setting $a_k := k! / (e\sqrt{k}(k/e)^k)$, we have $a_1 = 1$, and for all $k \ge 1$ the ratio $a_{k+1}/a_k = e (1 + 1/k)^{-(k + 1/2)} < 1$ because $(k + 1/2)\ln(1 + 1/k) = (k + 1/2)\sum_{m=0}^\infty \frac{2}{2m+1}(2k+1)^{-(2m+1)} > 1$. Hence $(e/k)^k k! \le e\sqrt{k}$. $\blacksquare$

### Lemma L8 (Uniform Exponential Bound on $c_{n,k}$)
For all integers $1 \le k \le n$, $1 \le c_{n,k} = \frac{n^k (n-k)!}{n!} \le e^k$.

**Proof.**
1. Clearly $c_{n,k} = \prod_{j=0}^{k-1} \frac{n}{n-j} \ge 1$.
2. Because $f(t) := -\ln(1 - t)$ is strictly increasing on $[0, 1)$, for each $j \in \{0, \dots, k-1\}$ we have $f(j/n) \le n \int_{j/n}^{(j+1)/n} f(t)\,dt$. Summing over $j = 0, \dots, k-1$ yields
   $$\ln c_{n,k} = \sum_{j=0}^{k-1} f(j/n) \le n \int_0^{k/n} (-\ln(1-t))\,dt = k + (n-k)\ln\!\left(1 - \frac{k}{n}\right) \le k,$$
   where $(n-k)\ln(1 - k/n) \le 0$ for all $1 \le k \le n$ (with the convention $0 \cdot \ln 0 = 0$ at $k = n$). Exponentiating gives $c_{n,k} \le e^k$. $\blacksquare$

### Lemma L9 (Generating-Function Bound on $c_{n,k} T_k(I_n - J_n)$)
For all integers $1 \le k \le n$,
$$c_{n,k} T_k(I_n - J_n) \le \left(\frac{4 e^{3/4} n}{k}\right)^{k/2}.$$

**Proof.**
1. For any real $r \in (0, 1)$, consider $A_r := (1 - r) J_n + r I_n = J_n + r(I_n - J_n)$. Expanding $\operatorname{per}(A_r)$ both in powers of $r(I_n - J_n)$ and directly by counting fixed points $j$ of a permutation $\pi \in S_n$ (equivalently, choosing $j$ diagonal entries $r$ and taking the permanent of the remaining $(n-j)\times(n-j)$ submatrix of $(1-r)J_n$):
   $$F_n(r) := \Phi(A_r) = \sum_{k=0}^n c_{n,k} T_k(I_n - J_n) r^k = \frac{n^n}{n!}\sum_{j=0}^n \binom{n}{j} r^j \left(\frac{1-r}{n}\right)^{n-j} (n-j)! = \sum_{j=0}^n \frac{(n r)^j}{j!} (1 - r)^{n-j}.$$
2. Factoring out $(1-r)^n$ and extending the positive Taylor partial sum of $\exp$ to infinity yields
   $$F_n(r) = (1 - r)^n \sum_{j=0}^n \frac{1}{j!}\left(\frac{n r}{1 - r}\right)^j < (1 - r)^n \exp\!\left(\frac{n r}{1 - r}\right).$$
3. By Lemma L6(1) applied to $I_n - J_n = (I_n - J_n)^2$, every coefficient $c_{n,k} T_k(I_n - J_n)$ is nonnegative, so $c_{n,k} T_k(I_n - J_n) r^k \le F_n(r)$ for every $r \in (0, 1)$.
4. For any $r \in (0, \frac{1}{2}]$,
   $$\ln(1 - r) + \frac{r}{1 - r} = \sum_{m=2}^\infty \left(1 - \frac{1}{m}\right) r^m \le \frac{r^2}{2} + \sum_{m=3}^\infty r^m = \frac{r^2}{2} + \frac{r^3}{1 - r} = \frac{r^2(1 + r)}{2(1 - r)} \le \frac{3}{2} r^2$$
   (since $\frac{1+r}{2(1-r)} \le \frac{3/2}{1} = \frac{3}{2}$ on $(0, \frac{1}{2}]$).
5. Choosing $r := \frac{1}{2}\sqrt{\frac{k}{n}} \in (0, \frac{1}{2}]$ (valid for all $1 \le k \le n$) gives $n \cdot \frac{3}{2} r^2 = \frac{3}{8} k$ and $r^{-k} = (4n/k)^{k/2}$, whence
   $$c_{n,k} T_k(I_n - J_n) \le \frac{e^{3k/8}}{(k/(4n))^{k/2}} = \left(\frac{4 e^{3/4} n}{k}\right)^{k/2}. \qquad \blacksquare$$

### Lemma L10 (Two Tail Bounds for $c_{n,k} |T_k(X)|$)
Let $X \in \mathbb{R}^{n \times n}$ satisfy $X \mathbf{1} = X^T \mathbf{1} = 0$, $\rho = \|X\|_F$, and $\|X\|_{S_1} := \operatorname{tr}((X X^T)^{1/2})$ (nuclear / Schatten-$1$ norm). Then for every $k \in \{1, \dots, n\}$:
1. **(Frobenius / $n^{1/4}$ Tail Bound):** $c_{n,k} |T_k(X)| \le e^{1/2} k^{1/4} \left(\frac{4 e^{11/4} n}{k}\right)^{k/4} \rho^k$. In particular, for all $k \ge 5$,
   $$c_{n,k} |T_k(X)| \le e^{1/2} k^{1/4} \bigl(2 n^{1/4} \rho\bigr)^k.$$
2. **(Dimension-Independent Schatten-1 Tail Bound):** $c_{n,k} |T_k(X)| \le e \sqrt{k}\, (e \|X\|_{S_1})^k$.

**Proof.**
1. Applying Cauchy–Schwarz to Lemma L6(1) gives $|T_k(X)|^2 \le \mathbb{E}[|e_k(X\tilde{y})|^2] \mathbb{E}[|e_k(\tilde{y})|^2] = T_k(X X^T) \cdot T_k(I_n - J_n)$. Multiplying by $c_{n,k}^2$ and taking square roots:
   $$c_{n,k} |T_k(X)| \le \sqrt{c_{n,k}} \cdot \sqrt{c_{n,k} T_k(I_n - J_n)} \cdot \sqrt{T_k(X X^T)}.$$
   Substituting Lemmas L8, L9, and L7 (with $\operatorname{tr}(XX^T) = \rho^2$) yields
   $$c_{n,k} |T_k(X)| \le e^{k/2} \cdot \left(\frac{4 e^{3/4} n}{k}\right)^{k/4} \cdot \bigl(e^{1/2} k^{1/4} \rho^k\bigr) = e^{1/2} k^{1/4} \left(\frac{4 e^{11/4} n}{k}\right)^{k/4} \rho^k.$$
   Using the exact rational bound $e < \frac{68}{25}$ (since $e = 2.71828\dots < 2.72$), we have $e^{11} < (\frac{68}{25})^{11} < 60292 < 160000 = 20^4$, so $e^{11/4} < 20$, hence for all $k \ge 5$, $\frac{4 e^{11/4}}{k} \le \frac{4 e^{11/4}}{5} < 16 = 2^4$, proving $(4 e^{11/4}/k)^{1/4} < 2$.
2. Let $X = U \Sigma V^T$ be a singular value decomposition of $X$. Since $X \mathbf{1} = X^T \mathbf{1} = 0$, the columns of $U$ and $V$ corresponding to positive singular values are orthogonal to $\mathbf{1}$, so $A_1 := U \Sigma^{1/2}$ and $B_1 := V \Sigma^{1/2}$ satisfy $A_1 B_1^T = X$, $A_1^T \mathbf{1} = B_1^T \mathbf{1} = 0$, $H_A := A_1 A_1^T = (X X^T)^{1/2} \succeq 0$, $H_B := B_1 B_1^T = (X^T X)^{1/2} \succeq 0$, with $H_A \mathbf{1} = H_B \mathbf{1} = 0$ and $\operatorname{tr}(H_A) = \operatorname{tr}(H_B) = \|X\|_{S_1}$.
   For $z \sim \mathcal{CN}(0, I_n)$, $\mathbb{E}[(A_1 z)_i \overline{(B_1 z)_j}] = (A_1 B_1^T)_{ij} = X_{ij}$, so Wick's theorem gives $T_k(X) = \mathbb{E}[e_k(A_1 z)\overline{e_k(B_1 z)}]$. By Cauchy–Schwarz and Lemma L7,
   $$|T_k(X)| \le \sqrt{T_k(H_A) T_k(H_B)} \le e\sqrt{k}\, \|X\|_{S_1}^k.$$
   Multiplying by $c_{n,k} \le e^k$ [by Lemma L8] gives (2). $\blacksquare$

### Theorem T5 (All-$n$ Quantitative Neighborhood Around $J_n$)
Let $n \ge 4$ and let $A = J_n + X \in \Omega_n$ with $\rho := \|X\|_F > 0$. Then:
1. **(Unconditional All-$n$ Frobenius Ball)** If $\rho \le \frac{1}{10} n^{-5/12}$, then
   $$\Phi(A)^2 - \Phi(A A^T) > \frac{1}{4}\rho^2 > 0,$$
   and in particular $\operatorname{per}(A)^2 > d_n \operatorname{per}(A A^T)$ (and Gyires Conjecture 20 holds strictly).
2. **(Dimension-Independent Schatten-1 & Low-Rank Ball)** If $\rho \le \frac{1}{20}$ and $\|X\|_{S_1} \le \frac{1}{10} \rho^{2/5}$, then
   $$\Phi(A)^2 - \Phi(A A^T) > \frac{1}{2}\rho^2 > 0.$$
   In particular, for every matrix $A \in \Omega_n$ with $\operatorname{rank}(A) \le r + 1$ ($r \ge 1$) and $0 < \|A - J_n\|_F \le \frac{1}{50} r^{-5/6}$, $\mathcal{G}_n(A)$ holds strictly independently of $n$.

**Proof.**
Throughout, we use the exact rational upper bound $e < \frac{68}{25}$ (hence $e^{1/2} < \frac{17}{10}$ since $(\frac{17}{10})^2 = \frac{289}{100} > \frac{68}{25}$), and note that for all $n \ge 4$:
$$1 < c_{n,2} = \frac{n}{n-1} \le \frac{4}{3}, \qquad c_{n,3} = \frac{n^2}{(n-1)(n-2)} \le \frac{8}{3}, \qquad c_{n,4} = \frac{n^3}{(n-1)(n-2)(n-3)} \le \frac{32}{3}$$
(since each $c_{n,k} = \prod_{j=0}^{k-1} (1 - j/n)^{-1}$ is decreasing in $n \ge k$, achieving its maximum at $n = 4$).

1. **Common upper bound on $\Phi(A A^T) - 1$ for any $\rho \le \frac{1}{17}$:**
   1.1. By Lemma L6(2) applied to $Y = X X^T$ (noting $\|Y\|_F^2 = \operatorname{tr}(Y^2) \le (\operatorname{tr} Y)^2 = \rho^4$), $c_{n,2} T_2(Y) \le \frac{4}{3} \cdot \frac{1}{2}\rho^4 = \frac{2}{3}\rho^4$.
   1.2. For $3 \le k \le n$, Lemmas L7 and L8 give $c_{n,k} T_k(Y) \le e\sqrt{k}(e\rho^2)^k$. For all $k \ge 3$, $\sqrt{k} < k \le 3(\frac{4}{3})^{k-3}$ (check: equality at $k=3$; $\frac{k+1}{k} \le \frac{4}{3}$ for $k \ge 3$).
   1.3. Since $\rho \le \frac{1}{17}$, $e\rho^2 < \frac{68}{25}\cdot\frac{1}{289} = \frac{4}{425} < \frac{1}{100}$, so $\frac{4}{3} e\rho^2 < \frac{1}{75} < \frac{1}{2}$ and $(1 - \frac{4}{3} e\rho^2)^{-1} < 2$. Summing the geometric series gives
        $$\sum_{k=3}^n c_{n,k} T_k(Y) \le 3 e (e\rho^2)^3 \cdot 2 = 6 e^4 \rho^6.$$
   1.4. Therefore, for any $\rho \le \frac{1}{17}$,
        $$\frac{\Phi(A A^T) - 1}{\rho^2} \le \frac{2}{3}\rho^2 + 6\left(\frac{68}{25}\right)^4 \rho^4.$$

2. **Proof of Part (1) ($\rho \le \frac{1}{10} n^{-5/12}$, $n \ge 4$):**
   2.1. Since $(\frac{17}{10})^{12} < 583 < 1024 = 4^5$, we have $4^{-5/12} < \frac{10}{17}$, hence $\rho \le \frac{1}{10} n^{-5/12} \le \frac{1}{10} 4^{-5/12} < \frac{1}{17}$.
   2.2. Set $q := 2 n^{1/4} \rho \le \frac{1}{5} n^{-1/6} < \frac{1}{5}$. For all $k \ge 5$, $k^{1/4} \le \frac{3}{2}(\frac{11}{10})^{k-5}$ (check: at $k=5$, $5 < (\frac{3}{2})^4 = \frac{81}{16}$; and $\frac{k+1}{k} \le \frac{6}{5} < (\frac{11}{10})^4 = \frac{14641}{10000}$). Since $\frac{11}{10} q < \frac{11}{50}$, we have $(1 - \frac{11}{10} q)^{-1} < \frac{50}{39} < \frac{4}{3}$.
   2.3. By Lemma L10(1),
        $$R_5^{(1)} := \sum_{k=5}^n c_{n,k} |T_k(X)| \le \frac{17}{10} \cdot \frac{3}{2} \cdot \frac{4}{3} q^5 = \frac{17}{5}\cdot 32 n^{5/4} \rho^5 = \frac{544}{5} (n^{5/4}\rho^3) \rho^2 \le \frac{544}{5000}\rho^2 = \frac{68}{625}\rho^2$$
        (using $n^{5/4}\rho^3 \le 10^{-3}$).
   2.4. Combining Lemma L6(2)–(3) with Step 2.3 and $\rho < \frac{1}{17}$:
        $$\frac{\Phi(A) - 1}{\rho^2} \ge \frac{1}{2} - \frac{8}{3}\cdot\frac{2}{3}\rho - \frac{32}{3}\cdot\frac{3}{2}\rho^2 - \frac{68}{625} > \frac{1}{2} - \frac{16}{153} - \frac{16}{289} - \frac{68}{625} = \frac{751889}{3251250} > 0.$$
   2.5. Since $\Delta := \Phi(A) - 1 > 0$, we have $\Phi(A)^2 - 1 = 2\Delta + \Delta^2 > 2\Delta$. Subtracting Step 1.4 (at $\rho < \frac{1}{17}$) gives the exact rational lower bound (verified in `verify_alln.py`):
        $$\frac{\Phi(A)^2 - \Phi(A A^T)}{\rho^2} > 2 \cdot \frac{751889}{3251250} - \frac{2}{867} - 6\left(\frac{68}{25}\right)^4 \frac{1}{17^4} > 0.456 > \frac{1}{4}.$$

3. **Proof of Part (2) ($\rho \le \frac{1}{20}$, $s_1 := \|X\|_{S_1} \le \frac{1}{10}\rho^{2/5}$, $n \ge 4$):**
   3.1. Since $s_1^5 \le 10^{-5} \rho^2 \le 10^{-5}/400 = \frac{1}{4\cdot 10^7}$ and $30^5 = 2.43 \cdot 10^7 < 4 \cdot 10^7$, we have $s_1 < \frac{1}{30}$. Thus $\frac{6}{5} e s_1 < \frac{6}{5}\cdot\frac{68}{25}\cdot\frac{1}{30} = \frac{68}{625} < \frac{1}{5}$ and $(1 - \frac{6}{5} e s_1)^{-1} < \frac{5}{4}$.
   3.2. For all $k \ge 5$, $\sqrt{k} \le 3(\frac{6}{5})^{k-5}$ (check: $5 < 9$ at $k=5$; $\frac{k+1}{k} \le \frac{6}{5} < (\frac{6}{5})^2$). By Lemma L10(2),
        $$R_5^{(2)} := \sum_{k=5}^n c_{n,k}|T_k(X)| \le 3 e \cdot \frac{5}{4} (e s_1)^5 = \frac{15}{4} e^6 s_1^5 < \frac{15}{4}\left(\frac{68}{25}\right)^6 \cdot 10^{-5} \rho^2.$$
   3.3. Combining Lemma L6(2)–(3) with $\rho \le \frac{1}{20}$ and Step 3.2:
        $$\frac{\Phi(A) - 1}{\rho^2} \ge \frac{1}{2} - \frac{16}{9}\cdot\frac{1}{20} - \frac{16}{400} - \frac{15}{4}\left(\frac{68}{25}\right)^6 10^{-5} > 0.355 > 0.$$
   3.4. Subtracting Step 1.4 (at $\rho \le \frac{1}{20}$) yields (exact rational check in `verify_alln.py`):
        $$\frac{\Phi(A)^2 - \Phi(A A^T)}{\rho^2} > 2\left(\frac{1}{2} - \frac{4}{45} - \frac{1}{25} - \frac{15}{4}\left(\frac{68}{25}\right)^6 10^{-5}\right) - \frac{2}{3\cdot 400} - 6\left(\frac{68}{25}\right)^4 \frac{1}{20^4} > 0.708 > \frac{1}{2}.$$
   3.5. **Low-Rank Corollary:** If $\operatorname{rank}(A) \le r + 1$, then since $A \mathbf{1} = \mathbf{1}$, $X \mathbf{1} = 0$, and $X^T \mathbf{1} = 0$, we have $\operatorname{im}(X) \subseteq \mathbf{1}^\perp$ and $\operatorname{im}(A) = \mathbb{R}\mathbf{1} \oplus \operatorname{im}(X)$, whence $\operatorname{rank}(X) = \operatorname{rank}(A) - 1 \le r$. By Cauchy–Schwarz on the $\le r$ nonzero singular values of $X$, $\|X\|_{S_1} \le \sqrt{r}\,\rho$. If $\rho \le \frac{1}{50} r^{-5/6}$, then $\rho \le \frac{1}{50} < \frac{1}{20}$ and $\|X\|_{S_1}^5 \le r^{5/2} \rho^5 = (r^{5/2}\rho^3)\rho^2 \le 50^{-3}\rho^2 = \frac{1}{125000}\rho^2 < 10^{-5}\rho^2$, so $\|X\|_{S_1} < \frac{1}{10}\rho^{2/5}$ and Part (2) applies. $\blacksquare$

---

## 7. Theorem T6 (Continuous 1D Gaussian Mother Theorem) & All-$n$ Structural Reduction

### Lemma L11 (Strict Convexity of the Inverse Mills Ratio)
Let $\varphi(x) := \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$ and $\Phi(x) := \int_{-\infty}^x \varphi(t)\,dt$. Then the inverse Mills ratio $\lambda(x) := \varphi(x)/\Phi(x)$ satisfies $\lambda''(x) > 0$ for all $x \in \mathbb{R}$.

**Proof.**
1. Since $\varphi'(x) = -x\varphi(x)$ and $\Phi'(x) = \varphi(x)$, direct differentiation gives $\lambda'(x) = -\lambda(x)(x + \lambda(x))$ and
   $$\lambda''(x) = -\lambda'(x)(x + \lambda(x)) - \lambda(x)(1 + \lambda'(x)) = \lambda(x)\bigl(2\lambda(x)^2 + 3x\lambda(x) + x^2 - 1\bigr).$$
2. For $k \in \{0, 1, 2, 3\}$, set $I_k(x) := \int_{-\infty}^x (x - t)^k \varphi(t)\,dt > 0$. Integrating by parts via $\varphi'(t) = -t\varphi(t)$ (noting $\lim_{t\to-\infty} t^m \varphi(t) = 0$) gives:
   - $I_0 = \Phi(x)$;
   - $I_1 = x\Phi(x) + \varphi(x) = \Phi(x)(x + \lambda)$;
   - $I_2 = (x^2 + 1)\Phi(x) + x\varphi(x) = \Phi(x)(x^2 + 1 + x\lambda)$;
   - $I_3 = (x^3 + 3x)\Phi(x) + (x^2 + 2)\varphi(x) = \Phi(x)\bigl(x^3 + 3x + (x^2 + 2)\lambda\bigr)$.
3. By strict Cauchy–Schwarz for the linearly independent functions $(x-t)^{1/2}\varphi(t)^{1/2}$ and $(x-t)^{3/2}\varphi(t)^{1/2}$ on $(-\infty, x)$, we have $I_1(x) I_3(x) > I_2(x)^2$. Expanding directly (verified in `verify_alln.py`),
   $$\frac{I_1(x) I_3(x) - I_2(x)^2}{\Phi(x)^2} = (x + \lambda)\bigl(x^3 + 3x + (x^2 + 2)\lambda\bigr) - (x^2 + 1 + x\lambda)^2 = 2\lambda^2 + 3x\lambda + x^2 - 1 > 0.$$
   Since $\lambda(x) > 0$, we conclude $\lambda''(x) > 0$. $\blacksquare$

### Theorem T6 (Continuous 1D Truncated-Gaussian Mother Inequality)
Let $dw(x) := \varphi(x)\,dx$ be the standard Gaussian measure on $\mathbb{R}$, let $m > 0$, and let $I = [L, \infty)$ ($L \in \mathbb{R}$) be a half-line such that the exponentially tilted measure $d\mu(x) \propto \mathbf{1}_I(x)\,e^{-m x}\,dw(x)$ is centered: $\int_I x e^{-m x}\,dw(x) = 0$. (Equivalently, by reflection $x \mapsto -x$, one may take $m < 0$ and $I = (-\infty, R]$.) Then
$$\int_I e^{-2 m x}\,dw(x) < \int_I dw(x) < 1.$$
(Setting $\phi(x) := m x$ on $I$ and $+\infty$ off $I$, $\phi$ is convex and coercive with $\phi(0) = 0$ and $\mathbb{E}_\mu[X] = 0$, and the conclusion reads $\int e^{-2\phi}\,dw < 1$, the continuous analogue of $\mathbb{E}_w[(q_C/q_{\mathbf{1}})^2] \le 1$.)

**Proof.**
1. For $s \in \mathbb{R}$, completing the square in the exponent gives the exact log-Laplace transform
   $$\Lambda(s) := \ln \int_L^\infty e^{-s m x} \varphi(x)\,dx = \ln\left(e^{\frac{1}{2} s^2 m^2} \int_L^\infty \varphi(x + s m)\,dx\right) = \frac{1}{2} s^2 m^2 + \ln \Phi(-L - s m).$$
   (Here $\int_L^\infty \varphi(x + sm)\,dx = \int_{L+sm}^\infty \varphi(u)\,du = \Phi(-L - sm)$ by symmetry $\varphi(-u) = \varphi(u)$.)
2. Differentiating $\Lambda(s)$ three times with respect to $s$ yields:
   - $\Lambda'(s) = s m^2 - m \lambda(-L - s m)$;
   - $\Lambda''(s) = m^2 + m^2 \lambda'(-L - s m)$;
   - $\Lambda'''(s) = -m^3 \lambda''(-L - s m) < 0$ for all $s \in \mathbb{R}$ [by Lemma L11 and $m > 0$].
3. By the centering hypothesis $\int_L^\infty x e^{-m x} \varphi(x)\,dx = 0$, we have $\Lambda'(1) = 0$.
4. Because $\Lambda'''(s) < 0$ strictly for all $s \in \mathbb{R}$, $\Lambda'$ is strictly concave on $\mathbb{R}$, hence for every $t > 0$,
   $$\frac{\Lambda'(1 - t) + \Lambda'(1 + t)}{2} < \Lambda'(1) = 0 \implies \Lambda'(1 - t) + \Lambda'(1 + t) < 0.$$
5. Integrating $t \mapsto \Lambda'(1 + t) + \Lambda'(1 - t) < 0$ over $t \in [0, 1]$ gives
   $$\Lambda(2) - \Lambda(0) = \int_0^1 \bigl(\Lambda'(1 + t) + \Lambda'(1 - t)\bigr)\,dt < 0.$$
6. Exponentiating gives $\int_L^\infty e^{-2 m x}\,dw(x) = e^{\Lambda(2)} < e^{\Lambda(0)} = \int_L^\infty dw(x) < 1$ (since $L \in \mathbb{R}$ is finite). $\blacksquare$

---

## 8. All-$n$ Structural Tools & Open Inductive Reduction (`BAL-AVG`)

We record two verified all-$n$ structural lemmas and the exact conditional reduction to a single-step balanced Lorentzian inequality.

### Lemma L12 (Rank-1 Dominance for All Lorentzian Hessians)
Let $P \in L_n^n$ be a nonzero homogeneous degree-$n$ Lorentzian polynomial. For any multi-index $\beta \in \mathbb{N}_0^n$ with $|\beta| = n - m$ ($2 \le m \le n$) such that $D_\beta := \partial^\beta P(\mathbf{1}) > 0$, let $g^{(\beta)} := \nabla(\partial^\beta P)(\mathbf{1})$ and $H^{(\beta)} := \nabla^2(\partial^\beta P)(\mathbf{1})$. Then
$$H^{(\beta)} \preceq \frac{m - 1}{m} \frac{g^{(\beta)} (g^{(\beta)})^T}{D_\beta},$$
and in particular when $P$ is balanced ($\nabla P(\mathbf{1}) = \mathbf{1}$, so $P(\mathbf{1}) = 1$), the covariance matrix $\operatorname{Cov}_\mu(C)$ of the probability measure $\mu(c) \propto \frac{q_c}{c!}$ satisfies $0 \preceq \operatorname{Cov}_\mu(C) \preceq I_n - J_n$.

**Proof.**
1. Since $Q := \partial^\beta P$ is a nonzero homogeneous degree-$m$ Lorentzian polynomial with $Q(\mathbf{1}) = D_\beta > 0$, Euler's homogeneous function theorem gives $H^{(\beta)} \mathbf{1} = (m - 1) g^{(\beta)}$ and $\mathbf{1}^T g^{(\beta)} = m D_\beta$, hence $\mathbf{1}^T H^{(\beta)} \mathbf{1} = m(m - 1) D_\beta > 0$.
2. Define $M^{(\beta)} := \frac{m - 1}{m} \frac{g^{(\beta)} (g^{(\beta)})^T}{D_\beta} - H^{(\beta)}$. Check $M^{(\beta)} \mathbf{1} = \frac{m - 1}{m D_\beta} (m D_\beta) g^{(\beta)} - (m - 1) g^{(\beta)} = 0$.
3. Suppose for contradiction that $M^{(\beta)}$ had a negative eigenvalue, i.e., there exists $v \in \mathbb{R}^n$ with $v^T M^{(\beta)} v < 0$. Replacing $v$ by $v_\perp := v - \frac{v^T g^{(\beta)}}{m D_\beta} \mathbf{1}$ leaves $v^T M^{(\beta)} v$ unchanged (since $M^{(\beta)} \mathbf{1} = 0$) and satisfies $v_\perp^T g^{(\beta)} = 0$, hence $v_\perp^T H^{(\beta)} v_\perp = -v_\perp^T M^{(\beta)} v_\perp > 0$.
4. Moreover, $v_\perp^T H^{(\beta)} \mathbf{1} = (m - 1) v_\perp^T g^{(\beta)} = 0$ while $\mathbf{1}^T H^{(\beta)} \mathbf{1} > 0$, so $H^{(\beta)}$ is strictly positive definite on the $2$-dimensional subspace $\operatorname{span}\{\mathbf{1}, v_\perp\}$, contradicting that $H^{(\beta)}$ has at most one positive eigenvalue (Brändén–Huh 2020). Thus $M^{(\beta)} \succeq 0$.
5. For $\beta = 0$, $m = n$, balanced $P(\mathbf{1}) = 1$, $g^{(0)} = \mathbf{1}$: the second factorial moment matrix of $\mu(c) = \frac{q_c}{c!}$ is $\mathbb{E}_\mu[C_i C_j - \delta_{ij} C_i] = H^{(0)}_{ij}$, while $\mathbb{E}_\mu[C_i] = 1$. Thus $\operatorname{Cov}_\mu(C) = H^{(0)} + I_n - \mathbf{1}\mathbf{1}^T \preceq \frac{n-1}{n}\mathbf{1}\mathbf{1}^T + I_n - \mathbf{1}\mathbf{1}^T = I_n - J_n$. $\blacksquare$

### Lemma L13 (4-Line Graph-Frobenius Lemma)
Let $G = (V_L \sqcup V_R, E)$ be a bipartite multigraph with $|E| = k$ edges in which every vertex has degree $\ge 2$. Then for every $X \in \mathbb{R}^{n \times n}$,
$$\sum_{\phi: V_L \to [n]} \sum_{\psi: V_R \to [n]} \prod_{e = (u, v) \in E} |X_{\phi(u), \psi(v)}| \le \|X\|_F^k.$$

**Proof.**
1. For each column index $y \in [n]$, define the column Euclidean norm $c_y := \bigl(\sum_{x=1}^n |X_{x, y}|^2\bigr)^{1/2}$, noting that $\sum_{y=1}^n c_y^2 = \|X\|_F^2$.
2. Fix $\psi: V_R \to [n]$ and sum independently over $\phi(u) \in [n]$ for each $u \in V_L$. Since $d_u := \deg(u) \ge 2$, generalized Hölder's inequality followed by monotonicity of $\ell_p$-norms ($\|\cdot\|_{d_u} \le \|\cdot\|_2$) yields
   $$\sum_{x=1}^n \prod_{e = (u, v) \ni u} |X_{x, \psi(v)}| \le \prod_{e = (u, v) \ni u} \left(\sum_{x=1}^n |X_{x, \psi(v)}|^{d_u}\right)^{1/d_u} \le \prod_{e = (u, v) \ni u} c_{\psi(v)}.$$
3. Multiplying over all $u \in V_L$ groups each $v \in V_R$ according to its degree $d_v := \deg(v) \ge 2$, giving an upper bound $\prod_{v \in V_R} c_{\psi(v)}^{d_v}$.
4. Finally, summing independently over $\psi(v) \in [n]$ for each $v \in V_R$ and again using $\|c\|_{d_v} \le \|c\|_2 = \|X\|_F$ (since $d_v \ge 2$) yields
   $$\sum_{\psi: V_R \to [n]} \prod_{v \in V_R} c_{\psi(v)}^{d_v} = \prod_{v \in V_R} \left(\sum_{y=1}^n c_y^{d_v}\right) \le \prod_{v \in V_R} \|X\|_F^{d_v} = \|X\|_F^{\sum_{v \in V_R} d_v} = \|X\|_F^k. \qquad \blacksquare$$

### Open Conjecture & Verified Conditional Reduction (Proposition P7)
**Conjecture C7 (`BAL-AVG`, 1-Step Balanced Lorentzian Induction):** For every $n \ge 2$ and every balanced Lorentzian polynomial $P \in L_n^n$ ($\nabla P(\mathbf{1}) = \mathbf{1}$, hence $P(\mathbf{1}) = 1$ and $\operatorname{Cap}(P) = 1$ by convexity of $\log P(e^u) - \sum u_i$), let $Q_j := \partial_j P|_{x_j = 0} \in L_{n-1}^{n-1}$. By Gurvits–Brändén–Huh capacity, $[x_{-j}] Q_j = [x_1 \cdots x_n] P \ge d_n \operatorname{Cap}(P) = d_n > 0$, so $Q_j \not\equiv 0$ and $\operatorname{Cap}(Q_j) := \inf_{y > 0} Q_j(y) / \prod_{i \ne j} y_i \ge [x_{-j}] Q_j \ge d_n > 0$. Define the unique determinant-$1$ capacity-balanced limit $\widehat{Q}_j \in L_{n-1}^{n-1}$ by
$$\widehat{Q}_j(y) := \lim_{k\to\infty} Q_j(\alpha^{(j,k)} \odot y)$$
along any minimizing sequence $\alpha^{(j,k)} \in \mathbb{R}_{>0}^{n-1}$ with $\prod_{i \ne j} \alpha_i^{(j,k)} = 1$ for $\operatorname{Cap}(Q_j)$ (uniqueness follows from strict convexity of $\log(Q_j|_{\text{face}})(e^u)$ modulo the face normal space; $\widehat{Q}_j$ is a balanced Lorentzian polynomial with $\nabla \widehat{Q}_j(\mathbf{1}) = \operatorname{Cap}(Q_j)\,\mathbf{1}$ and $[x_{-j}] \widehat{Q}_j = [x_{-j}] Q_j = [x_1 \cdots x_n] P$). Then
$$\frac{1}{n}\sum_{j=1}^n d_{n-1} \|\widehat{Q}_j\|_{\mathrm{BF}}^2 \ge d_n \|P\|_{\mathrm{BF}}^2.$$

**Proposition P7 (Conditional All-$n$ Implication):** If Conjecture C7 holds for all degrees $2 \le m \le n$, then every balanced Lorentzian polynomial $P \in L_n^n$ satisfies $([x_1 \cdots x_n] P)^2 \ge d_n \|P\|_{\mathrm{BF}}^2$ — and consequently both the single-term inequality $\mathcal{G}_n(A)$ and Gyires Conjecture 20 hold for all $A \in \Omega_n$.

**Proof.**
1. **Base case ($n = 1$):** Every balanced $P \in L_1^1$ is $P(x_1) = x_1$, for which $([x_1] P)^2 = 1 = d_1 \|P\|_{\mathrm{BF}}^2$.
2. **Inductive step ($n - 1 \to n$):** Fix balanced $P \in L_n^n$ and any $j \in \{1, \dots, n\}$.
   2.1. If $\operatorname{Cap}(Q_j) = 0$, then $\widehat{Q}_j \equiv 0$, so $([x_1 \cdots x_n] P)^2 \ge 0 = d_{n-1}\|\widehat{Q}_j\|_{\mathrm{BF}}^2$ trivially.
   2.2. If $\operatorname{Cap}(Q_j) > 0$, then $\widetilde{Q}_j := \widehat{Q}_j / \operatorname{Cap}(Q_j) \in L_{n-1}^{n-1}$ is a balanced Lorentzian polynomial ($\nabla \widetilde{Q}_j(\mathbf{1}) = \mathbf{1}$) with $[x_{-j}] \widetilde{Q}_j = ([x_1 \cdots x_n] P) / \operatorname{Cap}(Q_j)$ (since determinant-$1$ diagonal scaling preserves the multilinear coefficient $[x_{-j}] Q_j = [x_1 \cdots x_n] P$). Applying the inductive hypothesis to $\widetilde{Q}_j$ and multiplying both sides by $\operatorname{Cap}(Q_j)^2$ gives
        $$([x_1 \cdots x_n] P)^2 = ([x_{-j}] \widehat{Q}_j)^2 \ge d_{n-1} \|\widehat{Q}_j\|_{\mathrm{BF}}^2.$$
   2.3. Averaging over $j = 1, \dots, n$ and applying Conjecture C7 yields
        $$([x_1 \cdots x_n] P)^2 \ge \frac{1}{n}\sum_{j=1}^n d_{n-1} \|\widehat{Q}_j\|_{\mathrm{BF}}^2 \ge d_n \|P\|_{\mathrm{BF}}^2.$$
3. Finally, for any $A \in \Omega_n$, $P_A(x) = \prod_{i=1}^n (A x)_i$ is balanced Lorentzian ($\partial_j P_A(\mathbf{1}) = \sum_{i=1}^n A_{ij} = 1$), so Lemma L1(3) gives $\operatorname{per}(A)^2 \ge d_n \operatorname{per}(A A^T)$, and Theorem T1(2) yields Gyires Conjecture 20. $\blacksquare$

*(Empirical status of Conjecture C7: zero violations across $\Omega_3..\Omega_5$, Kronecker matrices $B \otimes J_r$ up to $n = 80$, $1,082,410$ boundary/interior balanced Lorentzian cubics at $n = 3$, and $17,404$ general non-symmetric balanced Lorentzian quartics at $n = 4$; see `test_inductive_step.cpp`, `test_inductive_adv.cpp`, and `boundary_lor_probe.cpp`.)*
