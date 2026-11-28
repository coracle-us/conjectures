# Lieb's General Subgroup Permanental Dominance Conjecture in Order 6 ($S_6$): Subdirect-Product Reductions, Elementary Transitive Proofs, and Complete Resolution of All Non-Walled-Brauer Characters

---

## 0. Exact Theorem Statement, Provenance, and Prior-Priority Attribution

**Theorem (Order-6 Hard-Class & Non-WB Permanental Dominance).**
Let $A \in \mathbb{C}^{6 \times 6}$ be any complex Hermitian positive semidefinite matrix ($A \succeq 0$). For every subgroup $H \le S_6$ and every irreducible complex character $\chi \in \operatorname{Irr}(H)$, define the normalized generalized matrix function
$$d_\chi^H(A) \;:=\; \frac{1}{\chi(1)} \sum_{\sigma \in H} \chi(\sigma) \prod_{i=0}^{5} A_{i,\sigma(i)}.$$
Then $d_\chi^H(A) \in \mathbb{R}$ and
$$d_\chi^H(A) \;\le\; \operatorname{per}(A)$$
holds for:
1. **All 40 intransitive subgroup conjugacy classes of $S_6$ (207 of 317 irreducible characters)** — including all **11 non-direct subdirect-product classes** (8 in $S_4 \times S_2$ [34 irreps] and 3 in $S_3 \times S_3$ [12 irreps]), proved entirely from Lieb's block permanent inequalities, Schur's product theorem, and Order $\le 4$ / Order $\le 5$ dominance (Section 2–3);
2. **Transitive elementary classes $S_3$ (`#41`, 3/3), $C_6$ (`#42`, 6/6 incl. $\zeta_6^k$), $A_4$ (`#43`, 4/4 incl. $\omega, \bar\omega$), $D_6$ (`#44`, 5/6), and the entire $S_3 \wr C_2$ wreath tower (`#53`, `#49` incl. $\pm i$, `#50`, `#45 ch3`)** via closed-form elementary proofs (Section 4–5);
3. **ALL 7 character orbits (10 degree-1 irreps) certified OUTSIDE the homogeneous degree-6 Walled-Brauer SOS cone** (`#45 ch2`, `#45 ch3`, `#48 ch2`, `#51 ch0`, `#52 ch0`, `#54 ch0`, `#54 ch1`), collapsing to 4 CORE targets:
   - **CORE #1 (`#45 ch2`: $C_3 \wr C_2$, $\omega, \epsilon = +1$):** New completely elementary, zero-floating-point exact rational proof via the $2 \times 2$ PSD Gram matrix $Q_\omega(A) \succeq 0$, a 2-term exact rational SOS, and zero-elevation exact Bernstein certificates over $\mathbb{Q}$ (Section 6);
   - **CORE #2 (`#51 ch0`: $C_2 \wr S_3$, trivial = Marcus block-permanent inequality for $m=3, k=2$) and `#48 ch2` ($C_2 \wr A_3$, $\omega \boxtimes \mathbf{1}$):** `#48 ch2` reduces in 2 lines via the $3\times 3$ permanent compound matrix $P(A) \succeq 0$ to `#51 ch0`; `#51 ch0` is **already proved and Lean-verified by Daniel Tubbenhauer** (`arXiv:2611.22058`, Nov 2026) for all $m \le 4$ blocks of arbitrary size $k \ge 1$ (Section 7, where we also record an exact $r \times r$ symmetric-matrix trace reduction $\operatorname{per}(A) - \operatorname{per}(P(A)) = S_{\mathrm{II}}(X_0, X_1, X_2) + S_{\mathrm{III}}(X_0, X_1, X_2)$);
   - **CORE #3 (`#54 ch0`: $\operatorname{PGL}(2,5)$, trivial), CORE #4 (`#54 ch1`: $\operatorname{PGL}(2,5)$, sign), and `#52 ch0` ($\operatorname{PSL}(2,5)$, trivial):** New completely zero-floating-point exact rational proofs over $\mathbb{Q}$ via our **Multilinear Mixed-Degree Walled-Brauer Schur-Complement Cone** on $K_{5,5}$ (`core3_exact_cert.json` [$D = 1000$], `core4_exact_cert.json` [$D = 50000$]), certified strictly positive definite over $\mathbb{Z}$ via exact integer Gershgorin congruence ($> 93\%$ diagonal dominance margin) and exact 1,546/1,546 matching polynomial verification over $\mathbb{Q}$ (Section 8).

Combined with our 23 exact zero-floating-point degree-6 Walled-Brauer vector-norm SOS masters and 5 elementary analytic masters (covering all 100 remaining transitive irreps and formalized in `formal/Conjectures/LiebOrder6/CertsS6.lean`, `CertsS6_01..18.lean`, and `CertsS6E.lean`), this resolves **Lieb's General Subgroup Permanental Dominance Conjecture for ALL 56 conjugacy classes (1,455 subgroups, 317 irreducible characters: 207 intransitive + 110 transitive) of $S_6$**, verified end-to-end in Lean 4.33.1 + Mathlib (`Conjectures.LiebOrder6.lieb_order6_all_subgroups`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

### Prior-Priority & Literature Attribution
- **Schur (1918):** $d_\chi^H(A) \ge \det(A)$ and Schur product theorem ($A, B \succeq 0 \implies A \circ B \succeq 0$).
- **Lieb (1966):** Block permanent inequality $\operatorname{per}(A) \ge \operatorname{per}(A_{11})\operatorname{per}(A_{22})$ (re-proved self-contained in Lemma 2.1 for $(1,5), (2,4), (3,3)$) and permanental dominance conjecture.
- **Pate (1999), Li (`arXiv:2609.13412`), Lavi (2026):** Ordinary $S_n$ immanants $d_\chi^{S_n}(A) \le \operatorname{per}(A)$ known through $n \le 17$ (Track B1 also re-proves all 9 non-trivial $S_6$ immanants self-contained in WB-SOS).
- **Tabata (2015), Zeng (`arXiv:2608.21749`):** Order $\le 4$ general subgroup dominance (with Zeng resolving the sole non-WB Order-4 case $A_4(\omega, \bar\omega)$ via Gram-cone Schur complements); Order 5 resolved in our prior work (`lieb-permanental-dominance-order-5/PROOF.md`).
- **Tubbenhauer (`arXiv:2611.22058`, Nov 2026, *Positivity in symmetric webs and block permanents*, `github.com/dtubbenhauer/permanents`):** Proves and Lean-verifies Marcus's block-permanent conjecture $\operatorname{per}(A) \ge \operatorname{per}(G)$ for all $m \le 4$ blocks of arbitrary size $k \ge 1$ (and $m = 5, k \ge 3$, and asymptotic $k \ge 2 \log_2 m$), which **prior-settles CORE #2 (`#51 ch0`: $C_2 \wr S_3$ trivial, $m = 3, k = 2$)** and `#53 ch0` ($S_3 \wr C_2$ trivial, $m = 2, k = 3$). No novelty is claimed for CORE #2; full priority belongs to Tubbenhauer.

### Machine-Checked Zero-Floating-Point Verifier & Certificates
All algebraic, lattice, Bernstein, integer Gershgorin congruence, and 720-permutation / 1,546-matching identities in this proof are verified with **zero floating-point arithmetic** (pure Python 3 standard library `fractions.Fraction`, exact integers, and exact cyclotomic field $\mathbb{Q}(i, \omega)$) by:
- Verifier: `verify_lieb6_hard.py` (8/8 checks passing, exit code 0)
- Exact rational certificates: `core3_exact_cert.json`, `core4_exact_cert.json`

---

## 1. Lemma Dependency DAG & Contract Table

```mermaid
flowchart TD
    L21["Lemma 2.1: Lieb (1,5)/(2,4)/(3,3) & Slice Positivity"]
    L22["Lemma 2.2: Exact 3x3 Chollet Inequality"]
    L23["Lemma 2.3: Sharp 3x3 Cycle-Modulus Bound"]
    L31["Prop 3.1: All 8 S_4 x S_2 Subdirect Classes"]
    L32["Prop 3.2: All 3 S_3 x S_3 Subdirect Classes"]
    L41["Prop 4.1: Elementary Transitive S_3, C_6, A_4, D_6 (5/6)"]
    L51["Prop 5.1: S_3 wr C_2 Tower (#53, #49, #50, #45 ch3)"]
    L61["Lemma 6.1: CORE #1 Auxiliary SOS (x^{2/3}+x^{4/3}+x^2/3 >= 111/50 x)"]
    L62["Lemma 6.2: CORE #1 Sharp 3x3 Bound (per(B) >= 1 + 11/5 u + 1/5 u^2)"]
    L63["Lemma 6.3: CORE #1 2D Bernstein Closure on [0, 1/3]^2"]
    T6["Theorem 6.4: CORE #1 (#45 ch2: C_3 wr C_2, omega, +1)"]
    L71["Prop 7.1: Compound Reduction #48 ch2 <= #51 ch0 & X_I-Trace Identity"]
    T7["Theorem 7.2: CORE #2 (#51 ch0) via Tubbenhauer arXiv:2611.22058"]
    L81["Lemma 8.1: Dense Schur-Complement + 1,546-Matching Identity"]
    L82["Lemma 8.2: Multilinear Mixed-Degree WB-Schur Gram Positivity"]
    L83["Lemma 8.3: Exact Integer Gershgorin PD Criterion"]
    T8["Theorem 8.4: CORES #3 & #4 (#54 ch0, #54 ch1) & #52 ch0"]

    L21 --> L31
    L21 --> L32
    L22 --> L32
    L21 --> L41
    L23 --> L41
    L21 --> L51
    L21 --> T6
    L61 --> T6
    L62 --> T6
    L63 --> T6
    L71 --> T7
    L81 --> T8
    L82 --> T8
    L83 --> T8
```

| ID | Statement / Contract | Verifier Tag |
|---|---|---|
| Lemma 2.1 | Self-contained Lieb $(n_1, n_2)$ slice positivity $\operatorname{per}(A) = \sum_{s=0}^{n_1} L_s \ge L_0 = \operatorname{per}(A_{11})\operatorname{per}(A_{22})$, plus $L_0 + L_3 = \operatorname{per}(A_1)\operatorname{per}(A_2) + |\operatorname{per}(C)|^2 \le \operatorname{per}(A)$ at $(3,3)$ | Analytic + `check_4_s3wrC2_tower` |
| Lemma 2.2 | For $3 \times 3$ PSD $A_1, A_2$ with unit diagonals, $\operatorname{per}(A_1 \circ A_2) \le \operatorname{per}(A_1)\operatorname{per}(A_2)$ | `check_2_subdirect` |
| Lemma 2.3 | For $3 \times 3$ PSD $B$ with unit diagonals, $\operatorname{per}(B) \ge 1 + 4|B_{01}B_{12}B_{20}|$; hence $\operatorname{per}(A_{T_1})\operatorname{per}(A_{T_2}) \ge 1 + 24|z_1||z_2|$ | `check_3_elementary_transitive` |
| Prop 3.1–3.2 | All 40 intransitive classes (207 irreps), incl. all 11 subdirect classes (8 in $S_4\times S_2$ + 3 in $S_3\times S_3$) | `check_1_lattice`, `check_2_subdirect` |
| Prop 4.1 | Elementary dominance for transitive $S_3$, $C_6$ ($\zeta_6^k$), $A_4$ ($\omega,\bar\omega$), $D_6$ (5/6) | `check_3_elementary_transitive` |
| Prop 5.1 | Complete $S_3 \wr C_2$ wreath tower (`#53`, `#49` $\pm i$, `#50`, `#45 ch3`) | `check_4_s3wrC2_tower` |
| Thm 6.4 | **CORE #1 (`#45 ch2`)**: $d_{\chi_{1,+1}}^{C_3\wr C_2}(A) \le \operatorname{per}(A)$ for all $A \succeq 0$ | `check_6_core1_c3wrC2_omega` |
| Prop 7.1 & Thm 7.2 | `#48 ch2` $\le$ **CORE #2 (`#51 ch0`)**; `#51 ch0` proved & Lean-verified by Tubbenhauer (`arXiv:2611.22058`) | `check_5_c2wrS3_compounds` |
| Thm 8.4 | **CORE #3 (`#54 ch0`)**, **CORE #4 (`#54 ch1`)**, and `#52 ch0` via exact rational WB-Schur certificates | `check_7_core3_pgl25_triv`, `check_8_core4_pgl25_sign` |

---

## 2. Preliminaries: Diagonal Normalization, Lieb Block Inequalities, and $3\times 3$ Bounds

**Remark 2.0 (Reduction to Unit Diagonals & Reality).**
For any $A \succeq 0$, if $A_{ii} = 0$ for some $i$, then row $i$ and column $i$ of $A$ vanish identically, so $d_\chi^H(A) = 0 = \operatorname{per}(A)$. Otherwise $A_{ii} > 0$ for all $i$; replacing $A$ by $D^{-1} A D^{-1}$ with $D = \operatorname{diag}(\sqrt{A_{00}}, \dots, \sqrt{A_{55}})$ multiplies both $d_\chi^H(A)$ and $\operatorname{per}(A)$ by $\prod_{i=0}^5 A_{ii}^{-1} > 0$ and preserves $A \succeq 0$. Moreover, since $A^* = A$, sending $\sigma \mapsto \sigma^{-1}$ conjugates $\prod_i A_{i,\sigma(i)}$ and $\chi(\sigma^{-1}) = \overline{\chi(\sigma)}$, so $d_\chi^H(A) \in \mathbb{R}$. Hence we may assume $A_{ii} = 1$ for all $i$ whenever convenient.

**Lemma 2.1 (Self-Contained Lieb Block Permanent Inequality & Slice Positivity).**
Let $A = \begin{pmatrix} B & C \\ C^* & D \end{pmatrix} \in \mathbb{C}^{n \times n}$ be Hermitian PSD with $B \in \mathbb{C}^{n_1 \times n_1}$ and $D \in \mathbb{C}^{n_2 \times n_2}$ ($n_1 + n_2 = n$, $n_1 \le n_2$). For $s \in \{0, \dots, n_1\}$, define the $s$-crossing permanent slice
$$L_s(A) \;:=\; \sum_{\substack{\sigma \in S_n \\ |\sigma(\{0,\dots,n_1-1\}) \cap \{n_1,\dots,n-1\}| = s}} \prod_{i=0}^{n-1} A_{i,\sigma(i)}.$$
Then $\operatorname{per}(A) = \sum_{s=0}^{n_1} L_s(A)$, and $L_s(A) \ge 0$ for every $s \in \{0, \dots, n_1\}$. In particular:
1. $\operatorname{per}(A) \ge L_0(A) = \operatorname{per}(B)\operatorname{per}(D)$ (for $(n_1,n_2) \in \{(1,5), (2,4), (3,3)\}$);
2. For $n_1 = n_2 = 3$, $\operatorname{per}(A) \ge L_0(A) + L_3(A) = \operatorname{per}(B)\operatorname{per}(D) + |\operatorname{per}(C)|^2$.

*Proof.*
1. Fix $s \in \{0, \dots, n_1\}$, and set $I_1 = \{0,\dots,n_1-1\}$, $I_2 = \{n_1,\dots,n-1\}$. Every permutation $\sigma \in S_n$ with $|\sigma(I_1) \cap I_2| = s$ is uniquely determined by:
   - the $s$-subset $S \subseteq I_1$ mapped into $I_2$ and its image $T = \sigma(S) \subseteq I_2$,
   - the $s$-subset $T' \subseteq I_2$ mapped into $I_1$ and its image $S' = \sigma(T') \subseteq I_1$,
   - four bijections $I_1 \setminus S \to I_1 \setminus S'$, $S \to T$, $T' \to S'$, and $I_2 \setminus T' \to I_2 \setminus T$.
2. Summing $\prod_{i=0}^{n-1} A_{i,\sigma(i)}$ over the four bijections gives
   $$L_s(A) = \sum_{\substack{S, S' \subseteq I_1,\; |S|=|S'|=s \\ T, T' \subseteq I_2,\; |T|=|T'|=s}} \operatorname{per}(B_{I_1 \setminus S,\; I_1 \setminus S'})\,\operatorname{per}(D_{I_2 \setminus T',\; I_2 \setminus T})\,\operatorname{per}(C_{S, T})\,\overline{\operatorname{per}(C_{S', T'})},$$
   where we used $\operatorname{per}(C^*_{T', S'}) = \overline{\operatorname{per}(C_{S', T'})}$.
3. For any $k \ge 0$ and any Hermitian PSD matrix $M = V^* V \succeq 0$, the $k$-th permanent compound matrix $(P_k(M))_{X, Y} := \operatorname{per}(M_{X, Y})$ (indexed by $k$-subsets $X, Y$) is the Gram matrix of the symmetrized tensors $\frac{1}{\sqrt{k!}}\sum_{\pi \in S_k} v_{x_{\pi(1)}} \otimes \cdots \otimes v_{x_{\pi(k)}} \in \operatorname{Sym}^k(\mathbb{C}^r)$, hence $P_k(M) \succeq 0$.
4. Relabeling $S \mapsto I_1 \setminus S$ and $T \mapsto I_2 \setminus T$, the $\binom{n_1}{s}\binom{n_2}{s} \times \binom{n_1}{s}\binom{n_2}{s}$ matrix
   $$M^{(s)}_{(S, T), (S', T')} \;:=\; \operatorname{per}(B_{I_1 \setminus S,\; I_1 \setminus S'})\,\operatorname{per}(D_{I_2 \setminus T',\; I_2 \setminus T})$$
   is the Kronecker product $P_{n_1 - s}(B) \otimes (P_{n_2 - s}(D))^T$ of two Hermitian PSD matrices, hence $M^{(s)} \succeq 0$.
5. Setting $v_{(S, T)} := \overline{\operatorname{per}(C_{S, T})}$, Step 2 rewrites identically as the quadratic form
   $$L_s(A) \;=\; v^* M^{(s)} v \;\ge\; 0.$$
6. For $s = 0$, $L_0(A) = \operatorname{per}(B)\operatorname{per}(D)$. For $n_1 = n_2 = 3$ and $s = 3$, $S = S' = I_1$ and $T = T' = I_2$, giving $L_3(A) = |\operatorname{per}(C)|^2$.
7. Q.E.D. [by Steps 1–6]

**Lemma 2.2 (Elementary $3 \times 3$ Chollet Inequality).**
Let $A_1, A_2 \in \mathbb{C}^{3 \times 3}$ be Hermitian PSD with unit diagonals ($A_{1,ii} = A_{2,ii} = 1$). Then
$$\operatorname{per}(A_1 \circ A_2) \;\le\; \operatorname{per}(A_1)\operatorname{per}(A_2).$$

*Proof.*
1. Write $x_1 = |A_{1,01}|^2$, $x_2 = |A_{1,12}|^2$, $x_3 = |A_{1,20}|^2 \in [0, 1]$, $z_1 = A_{1,01}A_{1,12}A_{1,20}$, and $s_1 = x_1 + x_2 + x_3$; similarly $y_1, y_2, y_3, z_2, s_2$ for $A_2$.
2. Note $|z_1| = \sqrt{x_1 x_2 x_3} \le (s_1 / 3)^{3/2}$ by AM–GM. Moreover, since $A_1 \succeq 0$,
   $$0 \le \det(A_1) = 1 - s_1 + 2\operatorname{Re}(z_1) \implies 2\operatorname{Re}(z_1) \ge s_1 - 1.$$
   Also $2\operatorname{Re}(z_1) \ge -2|z_1| \ge -2(s_1/3)^{3/2}$.
3. Claim: $\operatorname{per}(A_1) = 1 + s_1 + 2\operatorname{Re}(z_1) \ge 1 + \frac{2}{3} s_1$.
   - CASE 1: $s_1 \in [0, 3/4]$. Then $2(s_1/3)^{3/2} = \frac{2}{3}\sqrt{s_1/3}\, s_1 \le \frac{2}{3} \cdot \frac{1}{2} s_1 = \frac{1}{3} s_1$, so $\operatorname{per}(A_1) \ge 1 + s_1 - \frac{1}{3} s_1 = 1 + \frac{2}{3} s_1$.
   - CASE 2: $s_1 \in [3/4, 3]$. By $\det(A_1) \ge 0$, $\operatorname{per}(A_1) = 1 + s_1 + 2\operatorname{Re}(z_1) \ge 2 s_1 \ge 1 + \frac{2}{3} s_1 \iff \frac{4}{3} s_1 \ge 1 \iff s_1 \ge \frac{3}{4}$.
4. By Step 3 for both $A_1$ and $A_2$:
   $$\operatorname{per}(A_1)\operatorname{per}(A_2) \;\ge\; \Bigl(1 + \frac{2}{3} s_1\Bigr)\Bigl(1 + \frac{2}{3} s_2\Bigr) = 1 + \frac{2}{3}(s_1 + s_2) + \frac{4}{9} s_1 s_2.$$
5. On the other hand, since $x_i, y_i \in [0, 1]$, we have $x_i y_i \le \frac{1}{2}(x_i + y_i)$ for each $i$, so $\sum_{i=1}^3 x_i y_i \le \frac{1}{2}(s_1 + s_2)$. Also $2|z_1||z_2| \le 2(s_1/3)^{3/2}(s_2/3)^{3/2} \le \frac{2}{9} s_1 s_2$ since $s_1 s_2 \le 9 \implies \sqrt{s_1 s_2}/3 \le 1$.
6. Therefore
   $$\operatorname{per}(A_1 \circ A_2) = 1 + \sum_{i=1}^3 x_i y_i + 2\operatorname{Re}(z_1 z_2) \le 1 + \frac{1}{2}(s_1 + s_2) + \frac{2}{9} s_1 s_2 \le 1 + \frac{2}{3}(s_1 + s_2) + \frac{4}{9} s_1 s_2 \le \operatorname{per}(A_1)\operatorname{per}(A_2).$$
7. Q.E.D. [by Steps 1–6; `check_2_subdirect`]

**Lemma 2.3 (Sharp $3 \times 3$ Cycle-Modulus Bound).**
For every $3 \times 3$ Hermitian PSD matrix $B$ with unit diagonals ($B_{ii} = 1$), letting $z = B_{01}B_{12}B_{20}$,
$$\operatorname{per}(B) \;\ge\; 1 + 4|z|.$$
Consequently, for any $6 \times 6$ PSD $A$ with unit diagonals and any $(3,3)$-partition $T_1 \sqcup T_2 = \{0,\dots,5\}$ with cycle products $z_1, z_2$,
$$\operatorname{per}(A) \;\ge\; \operatorname{per}(A_{T_1})\operatorname{per}(A_{T_2}) \;\ge\; (1 + 4|z_1|)(1 + 4|z_2|) \;\ge\; 1 + 24|z_1||z_2|.$$

*Proof.*
1. Set $t := |z|^{1/3} \in [0, 1]$. By AM–GM on $s = |B_{01}|^2 + |B_{12}|^2 + |B_{20}|^2$, we have $s \ge 3 t^2$.
2. CASE 1: $t \in [0, 1/2]$. Then $\operatorname{per}(B) = 1 + s + 2\operatorname{Re}(z) \ge 1 + 3t^2 - 2t^3 = (1 + 4t^3) + 3t^2(1 - 2t) \ge 1 + 4t^3 = 1 + 4|z|$.
3. CASE 2: $t \in [1/2, 1]$. By $\det(B) \ge 0$, $\operatorname{per}(B) \ge 2s \ge 6t^2$, and the exact identity
   $$6t^2 - (1 + 4t^3) \;=\; (2t - 1)\bigl(1 + 2t(1 - t)\bigr) \;\ge\; 0 \quad \text{on } [1/2, 1]$$
   yields $\operatorname{per}(B) \ge 1 + 4t^3 = 1 + 4|z|$. [COMPUTED: `verify_lieb6_hard.py#check_3_elementary_transitive`]
4. For $T_1 \sqcup T_2$: by Lemma 2.1 and Step 3, $\operatorname{per}(A) \ge \operatorname{per}(A_{T_1})\operatorname{per}(A_{T_2}) \ge (1 + 4|z_1|)(1 + 4|z_2|) = 1 + 4(|z_1|+|z_2|) + 16|z_1||z_2| \ge 1 + 8\sqrt{|z_1||z_2|} + 16|z_1||z_2| \ge 1 + 24|z_1||z_2|$ (since $|z_1|, |z_2| \le 1 \implies \sqrt{|z_1||z_2|} \ge |z_1||z_2|$).
5. Q.E.D. [by Steps 1–4]

---

## 3. All 40 Intransitive Classes (207 Irreps), Including All 11 Subdirect-Product Classes

By direct enumeration from scratch [COMPUTED: `verify_lieb6_hard.py#check_1_lattice`], $S_6$ has exactly **1,455 subgroups** in **56 conjugacy classes** carrying **317 irreducible characters**:
- **19 fixed-point classes** ($H \le S_5 \times S_1$, 78 irreps): immediate from Lemma 2.1 (Lieb $(1,5)$) and Order $\le 5$ dominance (`lieb-permanental-dominance-order-5/PROOF.md`).
- **7 direct-product classes in $S_4 \times S_2$** (56 irreps, including 2 of orbit type $(2,2,2)$): immediate from Lemma 2.1 (Lieb $(2,4)$) and Order $\le 4$ dominance.
- **3 direct-product classes in $S_3 \times S_3$** (27 irreps): immediate from Lemma 2.1 (Lieb $(3,3)$) and Order $\le 3$ dominance.
- **8 non-direct subdirect classes in $S_4 \times S_2$** (34 irreps: 2 of orbit type $(2,2,2)$ and 6 of orbit type $(4,2)$): proved in Proposition 3.1.
- **3 non-direct subdirect classes in $S_3 \times S_3$** (12 irreps: orders 3, 6, 18): proved in Proposition 3.2.

**Proposition 3.1 (All 8 Non-Direct Subdirect-Product Classes in $S_4 \times S_2$).**
Let $H \le S_4 \times S_2$ be any of the 8 non-direct subdirect-product classes of $S_6$ (acting on $O_1 \sqcup O_2$ with $|O_1| = 4$, $|O_2| = 2$). Then $d_\chi^H(A) \le \operatorname{per}(A)$ for every $\chi \in \operatorname{Irr}(H)$ and all $A \succeq 0$, using **only elementary Order-4 groups** (and **never** invoking $A_4(\omega)$).

*Proof.*
1. By Goursat's Lemma and direct lattice verification [COMPUTED: `verify_lieb6_hard.py#check_2_subdirect`], every one of the 8 classes has $(e, \tau) \notin H$ (where $\tau$ is the transposition on $O_2$), surjective projection $\pi_2 : H \to S_2$, and isomorphism $\pi_1 : H \xrightarrow{\sim} H_1 \le S_4$.
2. Moreover, $|H| \neq 12$ for all 8 classes (indeed $A_4$ has no index-2 subgroup, so $H_1$ is never $A_4$; $H_1$ is always one of $C_2, V_4, C_4, D_4, S_4$).
3. Let $\epsilon : H_1 \to \{+1, -1\}$ be the unique homomorphism such that $H = \{(\sigma, r) \in H_1 \times S_2 : \operatorname{sgn}(r) = \epsilon(\sigma)\}$. Then on $H_1 \times S_2$, the exact indicator identity
   $$\mathbf{1}_H(\sigma, r) \;=\; \frac{1}{2}\bigl(1 + \epsilon(\sigma)\operatorname{sgn}(r)\bigr)$$
   holds identically [COMPUTED: `verify_lieb6_hard.py#check_2_subdirect`].
4. For any $\chi \in \operatorname{Irr}(H)$, let $\tilde\chi := \chi \circ \pi_1^{-1} \in \operatorname{Irr}(H_1)$. Since $\epsilon$ is a 1-dimensional character of $H_1$, $\tilde\chi \cdot \epsilon \in \operatorname{Irr}(H_1)$ with the same degree $\chi(1)$. Writing $A_1 = A_{O_1}$ and $A_2 = A_{O_2}$:
   $$d_\chi^H(A) = \frac{1}{2}\, d_{\tilde\chi}^{H_1}(A_1)\operatorname{per}(A_2) + \frac{1}{2}\, d_{\tilde\chi \cdot \epsilon}^{H_1}(A_1)\det(A_2).$$
5. Since $A_1, A_2 \succeq 0$, we have $\operatorname{per}(A_2) \ge 0$, $\det(A_2) \ge 0$, and by Order-4 permanental dominance for $H_1 \in \{C_2, V_4, C_4, D_4, S_4\}$, both $d_{\tilde\chi}^{H_1}(A_1) \le \operatorname{per}(A_1)$ and $d_{\tilde\chi \cdot \epsilon}^{H_1}(A_1) \le \operatorname{per}(A_1)$.
6. Therefore, using $\frac{1}{2}(\operatorname{per}(A_2) + \det(A_2)) = A_{O_2[0],O_2[0]} A_{O_2[1],O_2[1]} \le \operatorname{per}(A_2)$ and Lemma 2.1 (Lieb $(4,2)$):
   $$d_\chi^H(A) \;\le\; \operatorname{per}(A_1) \cdot \frac{\operatorname{per}(A_2) + \det(A_2)}{2} \;\le\; \operatorname{per}(A_1)\operatorname{per}(A_2) \;\le\; \operatorname{per}(A).$$
7. Q.E.D. [by Steps 1–6]

**Proposition 3.2 (All 3 Non-Direct Subdirect-Product Classes in $S_3 \times S_3$).**
Let $H \le S_3 \times S_3$ be any of the 3 non-direct subdirect-product classes of $S_6$ acting on $\{0,1,2\} \sqcup \{3,4,5\}$: namely $C_3^{\mathrm{diag}}$ (order 3, 3 irreps), $S_3^{\mathrm{diag}}$ (order 6, 3 irreps), and $(S_3 \times S_3)^+ = \ker(\operatorname{sgn} \boxtimes \operatorname{sgn})$ (order 18, 6 irreps). Then $d_\chi^H(A) \le \operatorname{per}(A)$ for every $\chi \in \operatorname{Irr}(H)$ and all $A \succeq 0$.

*Proof.* Let $A_1 = A_{\{0,1,2\}}$, $A_2 = A_{\{3,4,5\}}$, normalized to unit diagonals.
1. CASE 1 ($H = C_3^{\mathrm{diag}}$, order 3): Every $\chi \in \operatorname{Irr}(C_3^{\mathrm{diag}})$ has the form $\chi(\sigma, \sigma) = \omega^k(\sigma)$ ($k \in \{0, 1, 2\}$). Using the exact indicator $\mathbf{1}_{C_3^{\mathrm{diag}}}(\sigma_1, \sigma_2) = \frac{1}{3}(1 + \omega(\sigma_1)\bar\omega(\sigma_2) + \bar\omega(\sigma_1)\omega(\sigma_2))$ on $C_3 \times C_3$ [COMPUTED: `verify_lieb6_hard.py#check_2_subdirect`],
   $$d_\chi^H(A) = \frac{1}{3}\sum_{j=0}^{2} d_{\omega^{k+j}}^{C_3}(A_1)\, d_{\omega^{-j}}^{C_3}(A_2) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A)$$
   by Schur's theorem ($d_\psi^{C_3}(B) \ge 0$), Order-3 dominance ($d_\psi^{C_3}(B) \le \operatorname{per}(B)$), and Lemma 2.1.
2. CASE 2 ($H = S_3^{\mathrm{diag}} = \{(\sigma, \sigma) : \sigma \in S_3\}$, order 6): For every $\sigma \in S_3$,
   $$\prod_{i=0}^{2} A_{1, i, \sigma(i)} \prod_{j=0}^{2} A_{2, j, \sigma(j)} = \prod_{i=0}^{2} (A_1 \circ A_2)_{i, \sigma(i)},$$
   so $d_\chi^{S_3^{\mathrm{diag}}}(A) = d_\chi^{S_3}(A_1 \circ A_2)$. By Schur's product theorem $A_1 \circ A_2 \succeq 0$; by Order-3 dominance, Lemma 2.2 (Chollet), and Lemma 2.1:
   $$d_\chi^{S_3^{\mathrm{diag}}}(A) = d_\chi^{S_3}(A_1 \circ A_2) \le \operatorname{per}(A_1 \circ A_2) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A).$$
3. CASE 3 ($H = (S_3 \times S_3)^+$, order 18, 6 irreps): By character orthogonality [COMPUTED: `verify_lieb6_hard.py#check_2_subdirect`], $\operatorname{Irr}(H)$ consists of 4 restrictions of irreps $\psi_1 \boxtimes \psi_2$ of $S_3 \times S_3$ ($\mathbf{1}$, $\operatorname{sgn}$, $\rho \boxtimes \mathbf{1}$, $\mathbf{1} \boxtimes \rho$) plus 2 split 2-dimensional irreps $\psi_\pm$ supported on $C_3 \times C_3$.
   - Subcase 3a (4 restricted irreps): By the exact indicator $\mathbf{1}_H(\sigma_1, \sigma_2) = \frac{1}{2}(1 + \operatorname{sgn}(\sigma_1)\operatorname{sgn}(\sigma_2))$,
     $$d_{\psi_1 \boxtimes \psi_2}^H(A) = \frac{1}{2} d_{\psi_1}^{S_3}(A_1) d_{\psi_2}^{S_3}(A_2) + \frac{1}{2} d_{\psi_1 \cdot \operatorname{sgn}}^{S_3}(A_1) d_{\psi_2 \cdot \operatorname{sgn}}^{S_3}(A_2) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A).$$
   - Subcase 3b (2 split 2D irreps $\psi_\pm$): On $C_3 \times C_3$, $\frac{1}{2}\psi_\pm(\sigma_1, \sigma_2) = \frac{1}{2}(\omega(\sigma_1)\omega^{\pm 1}(\sigma_2) + \bar\omega(\sigma_1)\bar\omega^{\pm 1}(\sigma_2))$, so
     $$d_{\psi_\pm}^H(A) = \frac{1}{2}\Bigl(d_\omega^{C_3}(A_1) d_{\omega^{\pm 1}}^{C_3}(A_2) + d_{\bar\omega}^{C_3}(A_1) d_{\bar\omega^{\pm 1}}^{C_3}(A_2)\Bigr) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A).$$
4. Q.E.D. [by Steps 1–3]

---

## 4. Elementary Transitive Proofs: $S_3$, $C_6$ ($\zeta_6^k$), $A_4$ ($\omega, \bar\omega$), and $D_6$ (5/6)

For unit-diagonal $A \succeq 0$, note that for any matching (3 disjoint pairs) $M = \{e_0, e_1, e_2\}$, Lemma 2.1 iterated twice gives the $(2,2,2)$ block bound
$$\operatorname{per}(A) \;\ge\; (1 + x_0)(1 + x_1)(1 + x_2) \qquad (x_r := |A_{e_r}|^2 \in [0, 1]).$$
Since $x_r \in [0, 1]$ implies $x_0 x_1 x_2 \le \frac{1}{7}\big((1+x_0)(1+x_1)(1+x_2) - 1\big)$ (at the unique tight vertex $x_0=x_1=x_2=1$, $8 - 1 = 7$), we always have
$$(1 + x_0)(1 + x_1)(1 + x_2) \;\ge\; 1 + 7\, x_0 x_1 x_2.$$
Moreover, checking all 8 vertices of $[0, 1]^3$ for the multilinear function $(1+d_0)(1+d_1)(1+d_2) - \bigl(1 + \frac{7}{3}(d_0 d_1 + d_1 d_2 + d_2 d_0)\bigr)$ [COMPUTED: `verify_lieb6_hard.py#check_3_elementary_transitive`] gives
$$(1 + d_0)(1 + d_1)(1 + d_2) \;\ge\; 1 + \frac{7}{3}(d_0 d_1 + d_1 d_2 + d_2 d_0) \qquad \forall d_0, d_1, d_2 \in [0, 1].$$

**Proposition 4.1 (Elementary Dominance for Transitive $S_3$, $C_6$, $A_4$, and 5/6 of $D_6$).**
Let $A \succeq 0$ have unit diagonals. Then $d_\chi^H(A) \le \operatorname{per}(A)$ holds elementarily for:
1. **Transitive $S_3$ (`#41`, order 6, all 3 irreps):** Consists of $e$, two $(3,3)$-cycles $c, c^{-1}$ on $T_1 \sqcup T_2$, and three fixed-point-free involutions $m_0, m_1, m_2$. For any $\chi \in \operatorname{Irr}(S_3)$, $|d_\chi^{S_3}(A)| \le 1 + 2|z_1||z_2| + \sum_{r=0}^2 P_{m_r}$ (with $P_{m_r} = \prod_{e \in m_r}|A_e|^2 \ge 0$). Averaging $\frac{1}{4}$ of Lemma 2.3 on $T_1 \sqcup T_2$ and $\frac{1}{4}$ of each $(2,2,2)$ matching $m_r$ yields $\operatorname{per}(A) \ge 1 + 6|z_1||z_2| + \frac{7}{4}\sum_{r=0}^2 P_{m_r} \ge d_\chi^{S_3}(A)$.
2. **Transitive $C_6$ (`#42`, order 6, all 6 irreps $\zeta_6^k$):** Generated by $g = (0,1,2,3,4,5)$; consists of $e$, $g^2, g^4$ (on $T_1=\{0,2,4\}$, $T_2=\{1,3,5\}$), $g^3 = (0,3)(1,4)(2,5)$ (matching $M_{\mathrm{diag}}$), and $g, g^5$ (6-cycles with modulus $|z_6| = \sqrt{P_{M_1} P_{M_2}}$ where $M_1 = (0,1)(2,3)(4,5)$ and $M_2 = (1,2)(3,4)(5,0)$). For every $\chi = \zeta_6^k$, $d_\chi^{C_6}(A) \le 1 + 2|z_1||z_2| + P_{M_{\mathrm{diag}}} + 2|z_6|$. Averaging $\frac{1}{4}$ of Lemma 2.3 on $T_1 \sqcup T_2$, $\frac{1}{4}$ on $M_{\mathrm{diag}}$, and $\frac{1}{4}$ each on $M_1, M_2$ gives
   $$\operatorname{per}(A) \ge 1 + 6|z_1||z_2| + \frac{7}{4} P_{M_{\mathrm{diag}}} + \frac{7}{4}(P_{M_1} + P_{M_2}) \ge 1 + 2|z_1||z_2| + P_{M_{\mathrm{diag}}} + \frac{7}{2}|z_6| \ge d_\chi^{C_6}(A).$$
3. **Transitive $A_4$ (`#43`, order 12, all 4 irreps incl. $\omega, \bar\omega$):** Acting on the 3 blocks $\{0,1\}, \{2,3\}, \{4,5\}$, $A_4$ consists of $e$, three double-transpositions $(2,3)(4,5)$, $(0,1)(4,5)$, $(0,1)(2,3)$ (contributing $d_1 d_2 + d_0 d_2 + d_0 d_1$ where $d_r = |A_{2r, 2r+1}|^2$), and 8 elements of cycle type $(3,3)$ forming 4 inverse pairs supported on 4 distinct $(3,3)$-partitions [COMPUTED: `verify_lieb6_hard.py#check_3_elementary_transitive`]. For EVERY $\chi \in \operatorname{Irr}(A_4)$ (including the complex characters $\omega, \bar\omega$ and the 3D irrep),
   $$d_\chi^{A_4}(A) \;\le\; 1 + (d_0 d_1 + d_1 d_2 + d_2 d_0) + 2\sum_{k=1}^{4} |z_{k,1}||z_{k,2}|.$$
   Taking weight $\frac{1}{12}$ on each of the four $(3,3)$-partitions (Lemma 2.3: $\frac{1}{12} \cdot 24 = 2$) and weight $\frac{3}{7}$ on $\{0,1\} \sqcup \{2,3\} \sqcup \{4,5\}$ ($\frac{3}{7} \cdot \frac{7}{3} = 1$) uses total convex weight $\frac{4}{12} + \frac{3}{7} = \frac{16}{21} < 1$, proving $\operatorname{per}(A) \ge d_\chi^{A_4}(A)$!
4. **Transitive $D_6$ (`#44`, order 12, 5 of 6 irreps elementary; `D_6(1)` is strictly inside deg-6 WB-SOS):**
   - Both 2D irreps are averages of conjugate $C_6$ characters $\zeta_6^k$, settled by Part 2.
   - Sign on reflections (`char#0`: $r \mapsto +1, s \mapsto -1$): every reflection in $D_6$ is an involution ($P_\tau \ge 0$), so $d_{\text{ch0}}^{D_6}(A) \le d_{\mathbf{1}}^{C_6}(A) \le \operatorname{per}(A)$.
   - Alternating reflection chars (`char#1` and `char#2`): bounded by convex combinations of $(3,3)$ and $(2,2,2)$ partitions with exact total weights $\frac{1}{12} + \frac{3}{7} + \frac{2}{7} = \frac{67}{84} < 1$ and $\frac{9}{16} + \frac{1}{12} + \frac{2}{7} = \frac{313}{336} < 1$ [COMPUTED: `verify_lieb6_hard.py#check_3_elementary_transitive`]. For `char#2`, the $\frac{9}{16}$ term uses Lemma 2.2 Step 3 on $T_1 \sqcup T_2$: writing $a_i, b_i \in [0,1]$ for the squared edge moduli of $T_1, T_2$ with sums $s_1, s_2$, we have $a_i b_i \le \frac{1}{2}(a_i + b_i)$ and $\sum_{i=1}^3 a_i b_i \le s_1 s_2$, so $\operatorname{per}(A_{T_1})\operatorname{per}(A_{T_2}) \ge 1 + \frac{2}{3}(s_1 + s_2) + \frac{4}{9} s_1 s_2 \ge 1 + \bigl(\frac{4}{3} + \frac{4}{9}\bigr)\sum_{i=1}^3 a_i b_i = 1 + \frac{16}{9}\sum_{i=1}^3 a_i b_i$, whence weight $\frac{9}{16}$ covers $\sum_{i=1}^3 a_i b_i$. (Track B1 also certifies all 6 irreps of $D_6$ independently via WB-SOS.)
   - Q.E.D.

---

## 5. The Complete $S_3 \wr C_2$ Wreath Tower (`#53`, `#49` incl. $\pm i$, `#50`, and OUTSIDE `#45 ch3`)

Write $A = \begin{pmatrix} A_1 & C \\ C^* & A_2 \end{pmatrix}$ with $3 \times 3$ blocks $A_1, A_2 \succeq 0$ and $C \in \mathbb{C}^{3 \times 3}$.

**Proposition 5.1 (Exact Block Identities & Dominance for the $S_3 \wr C_2$ Tower).**
1. **`#53` ($S_3 \wr C_2$, order 72, all 4 linear irreps $(\chi_0, \epsilon) \in \{\mathbf{1}, \operatorname{sgn}\} \times \{\pm 1\}$):**
   Exact symbolic identities in $\mathbb{Q}[S_6]$ [COMPUTED: `verify_lieb6_hard.py#check_4_s3wrC2_tower`]:
   $$d_{\mathbf{1}, \epsilon}^{S_3\wr C_2}(A) = \operatorname{per}(A_1)\operatorname{per}(A_2) + \epsilon\,|\operatorname{per}(C)|^2, \qquad d_{\operatorname{sgn}, \epsilon}^{S_3\wr C_2}(A) = \det(A_1)\det(A_2) + \epsilon\,|\det(C)|^2.$$
   - For $(\mathbf{1}, \pm 1)$: by Lemma 2.1(2), $\operatorname{per}(A_1)\operatorname{per}(A_2) \pm |\operatorname{per}(C)|^2 \le L_0(A) + L_3(A) \le \operatorname{per}(A)$.
   - For $(\operatorname{sgn}, -1)$: $\det(A_1)\det(A_2) - |\det(C)|^2 \le \det(A_1)\det(A_2) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A)$.
   - For $(\operatorname{sgn}, +1)$ (normalized to unit diagonals $A_{ii} = 1$, assuming $A \succ 0$ by continuity):
     1. By Hadamard's inequality, $\det(A_1)\det(A_2) \le 1$.
     2. By the block Schur complement $A_2 \succeq C^* A_1^{-1} C$, taking determinants gives $|\det(C)|^2 \le \det(A_1)\det(A_2) \le 1$.
     3. Hence $t := |\det(C)|^{2/3} \in [0, 1]$, so $|\det(C)|^2 = t^3 \le t = (\det(C^* C))^{1/3} \le \frac{1}{3}\operatorname{tr}(C^* C)$ by AM–GM on the eigenvalues of $C^* C \succeq 0$.
     4. For each of the 6 permutations $\pi \in S_3$, the $(2,2,2)$-matching $\{(i, 3+\pi(i)) : i=0,1,2\}$ gives $\operatorname{per}(A) \ge \prod_{i=0}^2 (1 + |C_{i,\pi(i)}|^2) \ge 1 + \sum_{i=0}^2 |C_{i,\pi(i)}|^2$ by Lemma 2.1. Averaging over all $6$ permutations $\pi \in S_3$ yields $\operatorname{per}(A) \ge 1 + \frac{1}{3}\operatorname{tr}(C^* C)$.
     5. Combining Steps 1–4 gives $\det(A_1)\det(A_2) + |\det(C)|^2 \le 1 + |\det(C)|^{2/3} \le 1 + \frac{1}{3}\operatorname{tr}(C^* C) \le \operatorname{per}(A)$.
2. **`#49` ($(C_3^2) \rtimes C_4$, order 36, complex $\pm i$ character) & `#50` ($S_3 \times S_3$ transitive, order 36, all 4 linear chars):**
   Let $U := \sum_{\sigma \in A_3} \prod_i C_{i,\sigma(i)}$ and $W := \sum_{\sigma \in S_3 \setminus A_3} \prod_i C_{i,\sigma(i)}$, so $\operatorname{per}(C) = U + W$, $\det(C) = U - W$, and $|U|^2 + |W|^2 = \frac{1}{2}(|\operatorname{per}(C)|^2 + |\det(C)|^2)$.
   By exact symbolic expansion in $\mathbb{Q}(i)[S_6]$ [COMPUTED: `verify_lieb6_hard.py#check_4_s3wrC2_tower`]:
   - For `#49` ($\pm i$):
     $$d_{\pm i}^{\#49}(A) = \frac{1}{2}\bigl(\operatorname{per}(A_1)\det(A_2) + \det(A_1)\operatorname{per}(A_2)\bigr) \mp 2\operatorname{Im}(U \overline{W}).$$
     Since $\operatorname{per}(A_j) \ge \det(A_j) \ge 0$, we have $\operatorname{per}(A_1)\det(A_2) + \det(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A_1)\operatorname{per}(A_2) + \det(A_1)\det(A_2)$, and $\mp 2\operatorname{Im}(U\overline{W}) \le 2|U||W| \le |U|^2 + |W|^2 = \frac{1}{2}(|\operatorname{per}(C)|^2 + |\det(C)|^2)$. Hence
     $$d_{\pm i}^{\#49}(A) \;\le\; \frac{1}{2}\Bigl(d_{\mathbf{1},+1}^{S_3\wr C_2}(A) + d_{\operatorname{sgn},+1}^{S_3\wr C_2}(A)\Bigr) \;\le\; \operatorname{per}(A).$$
   - For `#50` (all 4 linear chars $(a, b) \in \{\pm 1\}^2$): similarly majorized term-by-term by $\frac{1}{2}(d_{\mathbf{1},+1}^{S_3\wr C_2}(A) + d_{\operatorname{sgn},+1}^{S_3\wr C_2}(A)) \le \operatorname{per}(A)$!
3. **OUTSIDE `#45 ch3` ($C_3 \wr C_2$, order 18, $\chi_{1,-1}$: $\omega$ on $C_3^2$ and $-1$ on swap):**
   By exact symbolic identity in $\mathbb{Q}(\omega)[S_6]$ [COMPUTED: `verify_lieb6_hard.py#check_4_s3wrC2_tower`],
   $$d_{\chi_{1,-1}}^{C_3\wr C_2}(A) \;=\; d_\omega^{C_3}(A_1)\, d_\omega^{C_3}(A_2) \;-\; \bigl|d_\omega^{C_3}(C)\bigr|^2 \;\le\; d_\omega^{C_3}(A_1)\, d_\omega^{C_3}(A_2) \;\le\; \operatorname{per}(A_1)\operatorname{per}(A_2) \;\le\; \operatorname{per}(A).$$
4. Q.E.D. [by Steps 1–3]

---

## 6. CORE #1 (`#45 ch2`: $C_3 \wr C_2$, $\omega, \epsilon = +1$) — Complete Elementary Exact Rational Proof

Let $A = \begin{pmatrix} A_1 & C \\ C^* & A_2 \end{pmatrix} \succeq 0$ have unit diagonals ($A_{ii} = 1$). By exact symbolic expansion in $\mathbb{Q}(\omega)[S_6]$ [COMPUTED: `verify_lieb6_hard.py#check_4_s3wrC2_tower`], the OUTSIDE character `#45 ch2` ($\chi_{1,+1}$, sending $(\sigma_1, \sigma_2) \mapsto \omega(\sigma_1)\omega(\sigma_2)$ and swap $\mapsto +1$) satisfies
$$d_{\chi_{1,+1}}^{C_3\wr C_2}(A) \;=\; d_\omega^{C_3}(A_1)\, d_\omega^{C_3}(A_2) \;+\; \bigl|d_\omega^{C_3}(C)\bigr|^2,$$
where for any $3 \times 3$ matrix $M$, $d_\omega^{C_3}(M) = u_0(M) + \omega u_1(M) + \omega^2 u_2(M)$ with $u_r(M) := \prod_{i=0}^{2} M_{i, (i+r)\bmod 3}$.

**Key PSD Gram Matrix Observation.** Write $A = V^* V$ with columns $v_0, \dots, v_5 \in \mathbb{C}^r$, and define the two vectors in $(\mathbb{C}^r)^{\otimes 3}$:
$$\xi_1 := v_0 \otimes v_1 \otimes v_2 + \omega\, v_1 \otimes v_2 \otimes v_0 + \omega^2\, v_2 \otimes v_0 \otimes v_1, \qquad \xi_2 := v_3 \otimes v_4 \otimes v_5 + \omega\, v_4 \otimes v_5 \otimes v_3 + \omega^2\, v_5 \otimes v_3 \otimes v_4.$$
Direct inner-product computation yields the $2 \times 2$ Hermitian PSD Gram matrix
$$Q_\omega(A) \;:=\; \frac{1}{3}\begin{pmatrix} \langle \xi_1, \xi_1 \rangle & \langle \xi_1, \xi_2 \rangle \\ \langle \xi_2, \xi_1 \rangle & \langle \xi_2, \xi_2 \rangle \end{pmatrix} \;=\; \begin{pmatrix} d_\omega^{C_3}(A_1) & d_\omega^{C_3}(C) \\ \overline{d_\omega^{C_3}(C)} & d_\omega^{C_3}(A_2) \end{pmatrix} \;\succeq\; 0.$$
Therefore, setting $D_1 := d_\omega^{C_3}(A_1) \ge 0$, $D_2 := d_\omega^{C_3}(A_2) \ge 0$, $D := D_1 D_2$, $x_r := |u_r(C)| \in [0, 1]$ ($r \in \{0, 1, 2\}$), and $S := x_0 + x_1 + x_2$, we obtain the **joint upper bound**
$$d_{\chi_{1,+1}}^{C_3\wr C_2}(A) \;=\; D + |d_\omega^{C_3}(C)|^2 \;\le\; D + \min(D, S^2). \tag{6.1}$$
*(Proof of (6.1): $\det(Q_\omega(A)) \ge 0 \implies |d_\omega^{C_3}(C)|^2 \le D_1 D_2 = D$, and the triangle inequality gives $|d_\omega^{C_3}(C)| = |u_0(C)+\omega u_1(C)+\omega^2 u_2(C)| \le x_0 + x_1 + x_2 = S$.)*

For the lower bound on $\operatorname{per}(A)$, combine Lemma 2.1 on $\{0,1,2\}\sqcup\{3,4,5\}$ with weight $\frac{5}{11}$ and the average of the three $(2,2,2)$-matchings $M_r = \{(i, 3+(i+r)\bmod 3) : i=0,1,2\}$ ($r = 0, 1, 2$) with weight $\frac{6}{11}$:
$$\operatorname{per}(A) \;\ge\; \frac{5}{11}\operatorname{per}(A_1)\operatorname{per}(A_2) + \frac{6}{11} \cdot \frac{1}{3}\sum_{r=0}^{2} \prod_{i=0}^{2}\bigl(1 + |C_{i,(i+r)\bmod 3}|^2\bigr). \tag{6.2}$$

**Lemma 6.1 (Exact 2-Term Rational SOS for Matching Averages).**
For all $x \in [0, 1]$,
$$x^{2/3} + x^{4/3} + \frac{1}{3} x^2 \;\ge\; \frac{111}{50}\, x.$$
Consequently, $\frac{1}{3}\sum_{r=0}^2 \prod_{i=0}^2(1 + |C_{i,(i+r)\bmod 3}|^2) \ge 1 + \frac{111}{50}(x_0 + x_1 + x_2) = 1 + \frac{111}{50} S$.

*Proof.*
1. For each $r \in \{0,1,2\}$, let $a_i := |C_{i,(i+r)\bmod 3}|^2 \ge 0$, so $a_0 a_1 a_2 = x_r^2$. By AM–GM, $\sum a_i \ge 3 x_r^{2/3}$ and $\sum_{i<j} a_i a_j \ge 3 x_r^{4/3}$, hence $\prod_{i=0}^2 (1 + a_i) \ge 1 + 3 x_r^{2/3} + 3 x_r^{4/3} + x_r^2$.
2. Averaging over $r = 0, 1, 2$ gives $1 + \sum_{r=0}^2 (x_r^{2/3} + x_r^{4/3} + \frac{1}{3} x_r^2)$.
3. Substitute $x = u^3$ ($u \ge 0$). Then
   $$\Bigl(u^2 + u^4 + \frac{1}{3}u^6\Bigr) - \frac{111}{50} u^3 \;=\; \frac{u^2}{150}\bigl(50 u^4 + 150 u^2 - 333 u + 150\bigr),$$
   and we have the **exact rational 2-term sum-of-squares identity** [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`]:
   $$50 u^4 + 150 u^2 - 333 u + 150 \;\equiv\; 50\Bigl(u^2 - \frac{5}{8}\Bigr)^2 + \frac{425}{2}\Bigl(u - \frac{333}{425}\Bigr)^2 + \frac{151}{13600} \;>\; 0.$$
4. Q.E.D. [by Steps 1–3]

**Lemma 6.2 (Sharp $3 \times 3$ Bound Relating $\operatorname{per}(B)$ and $d_\omega^{C_3}(B)$).**
Let $B \in \mathbb{C}^{3 \times 3}$ be Hermitian PSD with unit diagonals, and set $u := d_\omega^{C_3}(B) - 1$. Then:
1. $u \le \frac{1}{3}$ (i.e. $d_\omega^{C_3}(B) \le \frac{4}{3}$);
2. Whenever $u \in [0, \frac{1}{3}]$,
   $$\operatorname{per}(B) \;\ge\; 1 + \frac{11}{5}\, u + \frac{1}{5}\, u^2.$$

*Proof.*
Write $z = B_{01}B_{12}B_{20} = x + i y$ ($x, y \in \mathbb{R}$) and $s = |B_{01}|^2 + |B_{12}|^2 + |B_{20}|^2$. Then $\operatorname{per}(B) = 1 + s + 2x$, $\det(B) = 1 - s + 2x \ge 0$, and $d_\omega^{C_3}(B) = 1 + 2\operatorname{Re}(\omega z) = 1 - x - \sqrt{3}\, y$, so $u = -x - \sqrt{3}\, y$, i.e. $\sqrt{3}\, y = -(x + u)$. Hence
$$|z|^2 = x^2 + y^2 = \frac{4x^2 + 2 u x + u^2}{3}.$$
By AM–GM, $(s/3)^3 \ge |z|^2$, i.e. $s^3 \ge 27 |z|^2 = 9(4x^2 + 2ux + u^2)$. Also $\det(B) \ge 0 \implies s \le 1 + 2x$, so $x \ge -\frac{1}{2}$ and
$$(1 + 2x)^3 \;\ge\; s^3 \;\ge\; 9(4x^2 + 2ux + u^2). \tag{6.3}$$
1. **Proof of Part 1 ($u \le \frac{1}{3}$):** Suppose for contradiction $u > \frac{1}{3}$. Notice $4x^2 + 2ux + u^2 = (u + x)^2 + 3x^2$, and on $x \in [-\frac{1}{2}, 1]$ we have the exact cubic identity [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`]:
   $$(1 + 2x)^3 - 9\Bigl(4x^2 + \frac{2}{3}x + \frac{1}{9}\Bigr) \;\equiv\; 8 x^2 (x - 3) \;\le\; 0.$$
   - Subcase 1a ($x \ge -\frac{1}{3}$): Since $u > \frac{1}{3} \ge -x$, $(u + x)^2 > (\frac{1}{3} + x)^2$, so $9(4x^2 + 2ux + u^2) > 9(4x^2 + \frac{2}{3}x + \frac{1}{9}) \ge (1 + 2x)^3$, contradicting (6.3).
   - Subcase 1b ($x \in [-\frac{1}{2}, -\frac{1}{3})$): Then $1 + 2x < \frac{1}{3}$, so $(1 + 2x)^3 < \frac{1}{27}$, while $9(4x^2 + 2ux + u^2) \ge 27 x^2 > 3 > \frac{1}{27} > (1 + 2x)^3$, again contradicting (6.3).
   Hence $u \le \frac{1}{3}$.
2. **Proof of Part 2 ($\operatorname{per}(B) \ge 1 + T(u)$ where $T(u) := \frac{11}{5}u + \frac{1}{5}u^2$ on $u \in [0, \frac{1}{3}]$):**
   We must show $s + 2x \ge T(u)$, i.e. $s \ge T(u) - 2x$. If $2x \ge T(u)$, then $s \ge 0 \ge T(u) - 2x$ trivially. Thus assume $x \in [-\frac{1}{2}, \frac{T(u)}{2}]$. Define $y_{\mathrm{end}}(u) := \frac{1 + T(u)}{2}$ and note $y_{\mathrm{end}}(u) \le y_{\mathrm{end}}(\frac{1}{3}) = \frac{79}{90} < \frac{9}{10}$.
   - **CASE A:** $x \in [-\frac{1}{2}, \frac{T(u)-1}{4}]$. Set $y := 1 + 2x \in [0, y_{\mathrm{end}}(u)]$. We show (6.3) is impossible by proving $f_A(u, y) := 9\bigl((y-1)^2 + u(y-1) + u^2\bigr) - y^3 > 0$ on $y \in [0, y_{\mathrm{end}}(u)]$:
     - For all $u \in [0, \frac{1}{3}]$ and $y \in [0, \frac{9}{10}]$, $\frac{\partial f_A}{\partial y} = -3(y - 3)^2 + 9 + 9u \le -3(\frac{21}{10})^2 + 12 = -\frac{123}{100} < 0$.
     - Hence $f_A(u, y) \ge f_A(u, y_{\mathrm{end}}(u)) =: g_A(u)$.
     - The degree-6 rational polynomial $g_A(u)$ has ALL Bernstein coefficients (ZERO degree elevation) strictly positive on each of the three subintervals $[0, \frac{1}{4}]$, $[\frac{1}{4}, \frac{7}{24}]$, $[\frac{7}{24}, \frac{1}{3}]$ [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`]. Thus Case A cannot occur!
   - **CASE B:** $x \in [\frac{T(u)-1}{4}, \frac{T(u)}{2}]$. Set $w := T(u) - 2x \in [0, y_{\mathrm{end}}(u)]$. Since $s^3 \ge 9(4x^2 + 2ux + u^2)$, proving $s \ge w$ is equivalent to proving
     $$f_B(u, w) := 9\bigl((T(u) - w)^2 + u(T(u) - w) + u^2\bigr) - w^3 \;\ge\; 0.$$
     - **Subcase B1 ($u \in [0, \frac{1}{4}]$):** Since $0 \le w \le y_{\mathrm{end}}(u)$, we have $w^3 \le y_{\mathrm{end}}(u) w^2$, so
       $$f_B(u, w) \;\ge\; (9 - y_{\mathrm{end}}(u)) w^2 - 9(2T(u) + u) w + 9(T(u)^2 + u T(u) + u^2).$$
       Since $9 - y_{\mathrm{end}}(u) > 0$, this quadratic is $\ge 0$ for all $w \in \mathbb{R}$ because its negative discriminant $D_B(u) = 36(9 - y_{\mathrm{end}}(u))(T(u)^2 + uT(u) + u^2) - 81(2T(u)+u)^2 = u^2 h_B(u)$ satisfies $h_B(u) > 0$ on $[0, \frac{1}{4}]$ (all degree-4 Bernstein coefficients of $h_B$ on $[0, \frac{1}{4}]$ are $\ge \frac{1179}{128} > 0$, ZERO elevation) [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`].
     - **Subcase B2 ($u \in [\frac{1}{4}, \frac{1}{3}]$):** Since $\frac{\partial^2 f_B}{\partial w^2} = 18 - 6w > 0$ on $[0, 1]$, we have $\frac{\partial f_B}{\partial w}(u, w) \le \frac{\partial f_B}{\partial w}(u, y_{\mathrm{end}}(u)) =: d_B(u)$ on $[0, y_{\mathrm{end}}(u)]$. All degree-4 Bernstein coefficients of $-d_B(u)$ on $[\frac{1}{4}, \frac{1}{3}]$ are $\ge \frac{147}{1024} > 0$ (ZERO elevation) [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`]. Hence $f_B(u, w)$ is strictly decreasing in $w$ on $[0, y_{\mathrm{end}}(u)]$, so $f_B(u, w) \ge f_B(u, y_{\mathrm{end}}(u)) \equiv g_A(u) > 0$!
3. Q.E.D. [by Steps 1–2]

**Lemma 6.3 (Exact 2D Polynomial & Bernstein Closure on $[0, \frac{1}{3}]^2$).**
For $u_1, u_2 \in [0, \frac{1}{3}]$, set $D_j = 1 + u_j$, $D = D_1 D_2 \in [1, \frac{16}{9}]$, $P_j = 1 + \frac{11}{5} u_j + \frac{1}{5} u_j^2$, and $R(u_1, u_2) := \frac{5}{11} P_1 P_2 + \frac{6}{11}$. Then for all $S \ge 0$,
$$D + \min(D, S^2) - \frac{333}{275} S \;\le\; R(u_1, u_2).$$

*Proof.*
1. For fixed $D$, let $\Psi(D, S) := D + \min(D, S^2) - \frac{333}{275} S$.
   - On $S \in [0, \sqrt{D}]$, $\Psi(D, S) = D + S^2 - \frac{333}{275} S$ is convex in $S$, so its maximum occurs at $S = 0$ (giving $D$) or $S = \sqrt{D}$ (giving $2D - \frac{333}{275}\sqrt{D}$).
   - On $S \in [\sqrt{D}, \infty)$, $\Psi(D, S) = 2D - \frac{333}{275} S$ is strictly decreasing in $S$, so its maximum occurs at $S = \sqrt{D}$ (giving $2D - \frac{333}{275}\sqrt{D}$).
   Hence $\max_{S \ge 0} \Psi(D, S) = \max\bigl(D,\; 2D - \frac{333}{275}\sqrt{D}\bigr)$.
2. **Bound for $D$ (Part i):** Every power-basis coefficient of $R(u_1, u_2) - D_1 D_2$ in $(u_1, u_2)$ is nonnegative [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`], so $D \le R(u_1, u_2)$ on all of $[0, \frac{1}{3}]^2$.
3. **Bound for $2D - \frac{333}{275}\sqrt{D}$ (Part ii):** If $D \le (\frac{333}{275})^2$, then $2D - \frac{333}{275}\sqrt{D} \le D \le R(u_1, u_2)$ by Step 2. Otherwise $D \in [(\frac{333}{275})^2, \frac{16}{9}] \subset [\frac{36}{25}, \frac{16}{9}]$ (since $(\frac{333}{275})^2 = \frac{110889}{75625} > \frac{36}{25}$). Setting $s = \sqrt{D} \in [\frac{6}{5}, \frac{4}{3}]$, the exact factorization
   $$s - \Bigl(\frac{15}{38} s^2 + \frac{12}{19}\Bigr) \;=\; \frac{15}{38}\Bigl(\frac{4}{3} - s\Bigr)\Bigl(s - \frac{6}{5}\Bigr) \;\ge\; 0$$
   gives $\sqrt{D} \ge \frac{15}{38} D + \frac{12}{19}$. Every degree-$(2,2)$ Bernstein coefficient of $R(u_1, u_2) - \bigl(2D - \frac{333}{275}(\frac{15}{38} D + \frac{12}{19})\bigr)$ on $[0, \frac{1}{3}]^2$ is $\ge \frac{119}{22275} > 0$ [COMPUTED: `verify_lieb6_hard.py#check_6_core1_c3wrC2_omega`].
4. Q.E.D. [by Steps 1–3]

**Theorem 6.4 (CORE #1: `#45 ch2`, $C_3 \wr C_2, \omega, +1$).**
For all $A \succeq 0$, $d_{\chi_{1,+1}}^{C_3\wr C_2}(A) \le \operatorname{per}(A)$.

*Proof.*
Normalize $A$ to unit diagonals and let $D_j = d_\omega^{C_3}(A_j) \in [0, \frac{4}{3}]$ (Lemma 6.2(1)).
1. CASE 1: $D_1 \le 1$ and $D_2 \le 1$. Then $D = D_1 D_2 \le 1$, so by (6.1) we have $d_{\chi_{1,+1}}(A) \le 1 + \min(1, S^2) \le 1 + \frac{333}{275} S$ (since $S^2 \le S < \frac{333}{275}S$ on $[0, 1]$, and $1 < \frac{333}{275}S$ on $[1, \infty)$). By (6.2), Lemma 6.1, and $\operatorname{per}(A_j) \ge 1$:
   $$\operatorname{per}(A) \;\ge\; \frac{5}{11} \cdot 1 + \frac{6}{11}\Bigl(1 + \frac{111}{50} S\Bigr) = 1 + \frac{333}{275} S \;\ge\; d_{\chi_{1,+1}}(A).$$
2. CASE 2: $D_1 \le 1 < D_2$ (or symmetrically $D_2 \le 1 < D_1$). Replace $D_1$ by $1$ (which only increases $D = D_1 D_2$ and hence increases $D + \min(D, S^2)$!), and note $\operatorname{per}(A_1) \ge 1 = P_1(0)$ and $\operatorname{per}(A_2) \ge P_2(D_2 - 1)$ by Lemma 6.2(2). Applying Lemma 6.3 at $(u_1, u_2) = (0, D_2 - 1) \in [0, \frac{1}{3}]^2$ gives
   $$d_{\chi_{1,+1}}(A) \le D_2 + \min(D_2, S^2) \le \frac{5}{11} \cdot 1 \cdot P_2(D_2 - 1) + \frac{6}{11} + \frac{333}{275} S \le \operatorname{per}(A).$$
3. CASE 3: $D_1 > 1$ and $D_2 > 1$. Set $u_j := D_j - 1 \in (0, \frac{1}{3}]$. By (6.1), Lemma 6.3, Lemma 6.2(2), Lemma 6.1, and (6.2):
   $$d_{\chi_{1,+1}}(A) \le D + \min(D, S^2) \le \frac{5}{11} P_1(u_1) P_2(u_2) + \frac{6}{11} + \frac{333}{275} S \le \frac{5}{11}\operatorname{per}(A_1)\operatorname{per}(A_2) + \frac{6}{11}\Bigl(1 + \frac{111}{50} S\Bigr) \le \operatorname{per}(A).$$
4. Q.E.D. [by Steps 1–3]

---

## 7. CORE #2 (`#51 ch0`: $C_2 \wr S_3$ Trivial) and `#48 ch2` ($C_2 \wr A_3, \omega$)

Partition $\{0,1,2,3,4,5\}$ into three $2 \times 2$ blocks $B_0 = \{0,1\}, B_1 = \{2,3\}, B_2 = \{4,5\}$, and form the $3 \times 3$ permanent compound matrix $P(A)_{IJ} := \operatorname{per}(A_{B_I, B_J})$.

**Proposition 7.1 (Compound-Matrix Reduction for OUTSIDE `#48 ch2` and Symmetric-Matrix Trace Form of `#51 ch0`).**
1. $P(A)$ is $3 \times 3$ Hermitian PSD ($P(A) \succeq 0$): writing $A = V^* V$ with block column pairs $V_I = [u_I, w_I] \in \mathbb{C}^{r \times 2}$ and defining the three $r \times r$ complex symmetric matrices $X_I := u_I w_I^T + w_I u_I^T \in \operatorname{Sym}_r(\mathbb{C})$, we have $P(A)_{IJ} = \frac{1}{2}\operatorname{tr}(X_I^* X_J) = \frac{1}{2}\langle X_I, X_J \rangle_F$, a Gram matrix.
2. By exact symbolic expansion on all 720 permutations of $S_6$ [COMPUTED: `verify_lieb6_hard.py#check_5_c2wrS3_compounds`]:
   $$d_{\mathbf{1}}^{C_2\wr S_3}(A) = \operatorname{per}(P(A)), \qquad d_{\omega \boxtimes \mathbf{1}}^{C_2\wr A_3}(A) = d_\omega^{C_3}(P(A)).$$
3. By Order-3 permanental dominance applied to $P(A) \succeq 0$,
   $$d_{\omega \boxtimes \mathbf{1}}^{C_2\wr A_3}(A) \;=\; d_\omega^{C_3}(P(A)) \;\le\; \operatorname{per}(P(A)) \;=\; d_{\mathbf{1}}^{C_2\wr S_3}(A),$$
   reducing OUTSIDE `#48 ch2` directly to CORE #2 (`#51 ch0`).
4. Grouping the remaining $720 - 48 = 672$ permutations of $S_6 \setminus (C_2 \wr S_3)$ by their $3\times 3$ block-count magic squares gives the exact identity
   $$\operatorname{per}(A) - \operatorname{per}(P(A)) = \frac{1}{2}\sum_{I, J = 0}^{2} \operatorname{tr}(X_I^* X_J)\operatorname{tr}(X_a^* X_c X_b^* X_d) + \sum_{\pi \in S_3} \operatorname{tr}\!\bigl(X_{r_0}^* X_{c_0} X_{r_1}^* X_{c_1} X_{r_2}^* X_{c_2}\bigr)$$
   (where $I^c = \{a,b\}$, $J^c = \{c,d\}$, and $(r_0, c_0, r_1, c_1, r_2, c_2)$ is the unique 6-cycle of $K_{3,3} \setminus \pi$).

**Theorem 7.2 (CORE #2: `#51 ch0`, Marcus Block-Permanent Inequality for $m=3, k=2$).**
For every $6 \times 6$ Hermitian PSD matrix $A \succeq 0$ partitioned into $m = 3$ blocks of size $k = 2$,
$$d_{\mathbf{1}}^{C_2\wr S_3}(A) \;=\; \operatorname{per}(P(A)) \;\le\; \operatorname{per}(A),$$
and consequently $d_{\omega\boxtimes\mathbf{1}}^{C_2\wr A_3}(A) \le \operatorname{per}(A)$ (`#48 ch2`).

*Proof.*
1. Apply **Tubbenhauer (`arXiv:2611.22058`, Nov 2026, *Positivity in symmetric webs and block permanents*, Lean-verified)**, which proves Marcus's block-permanent inequality $\operatorname{per}(A) \ge \operatorname{per}(G)$ for all $m \le 4$ blocks of arbitrary positive block size $k$ (specializing to $m = 3, k = 2$).
2. Combine with Proposition 7.1(3) for `#48 ch2`.
3. Q.E.D. [by Steps 1–2]

---

## 8. CORES #3 & #4 (`#54 ch0`, `#54 ch1`: $\operatorname{PGL}(2,5)$) and `#52 ch0` ($\operatorname{PSL}(2,5)$) — Exact Rational Multilinear Mixed-Degree WB-Schur Certificates

Fix the sharply 3-transitive representation of $H = \operatorname{PGL}(2,5) \cong S_5$ of order $120$ inside $S_6$ generated by $(1,2,3,4,0,5)$, $(0,2,4,1,3,5)$, $(5,4,2,3,1,0)$, with point stabilizer $F_{20} := \operatorname{Stab}_H(0) \le S_{\{1,2,3,4,5\}} \cong S_5$ of order 20 (acting on $\{0,1,2,3,4\}$ via the shift $x \mapsto x - 1$; note that $\operatorname{Stab}_H(0)$ is conjugate to, rather than equal to, the standard $\operatorname{AGL}(1,5) = \operatorname{Stab}_H(5)$, so exact averaging is taken over $\operatorname{Stab}_H(0)$ directly). Let $\chi \in \{\mathbf{1}, \operatorname{sgn}\}$ be either the trivial character (CORE #3, `#54 ch0`) or the sign character (CORE #4, `#54 ch1`) of $\operatorname{PGL}(2,5)$.

**Lemma 8.1 (Dense Schur-Complement Reduction to the 1,546 Matchings of $K_{5,5}$).**
Let $\mathcal{U} := \{A \in \mathcal{H}_6 : A \succ 0 \text{ and } A_{i,0} \neq 0 \text{ for all } i = 0, \dots, 5\}$.
1. $\mathcal{U}$ is dense in the cone $\mathrm{PSD}_6$ of all $6 \times 6$ Hermitian PSD matrices.
2. For every $A \in \mathcal{U}$, setting $v_i := A_{i,0}/\sqrt{A_{0,0}} \in \mathbb{C}\setminus\{0\}$ ($i=0,\dots,5$) and defining the rescaled $5 \times 5$ Schur complement
   $$\widetilde S_{a, b} \;:=\; \frac{A_{a+1, b+1} - v_{a+1}\overline{v_{b+1}}}{v_{a+1}\overline{v_{b+1}}} \qquad (a, b \in \{0, 1, 2, 3, 4\}),$$
   we have $\widetilde S \succ 0$ ($5 \times 5$ Hermitian PD) and the exact identity
   $$\frac{\operatorname{per}(A) - d_\chi^H(A)}{\prod_{i=0}^{5} |v_i|^2} \;=\; \operatorname{per}\bigl(J_6 + (0 \oplus \widetilde S)\bigr) - d_\chi^H\bigl(J_6 + (0 \oplus \widetilde S)\bigr) \;=\; \sum_{M \in \mathcal{M}(K_{5,5})} c_\chi(M) \prod_{(a,b) \in M} \widetilde S_{a,b},$$
   where $\mathcal{M}(K_{5,5})$ is the set of all $\sum_{m=0}^{5} \binom{5}{m}^2 m! = 1{,}546$ matchings of $K_{5,5}$, and $c_\chi(M) \in \mathbb{Z}$.

*Proof.*
1. Given any $A \succeq 0$ and $\varepsilon > 0$, set $A_1 := A + \varepsilon I_6 \succ 0$ and $A_2 := A_1 + \delta J_6 \succ 0$ with $\delta \in (0, \varepsilon)$ avoiding the at most 5 values $\{-(A_1)_{i,0} : 1 \le i \le 5\}$. Then $A_2 \in \mathcal{U}$ and $A_2 \to A$ as $\varepsilon \to 0^+$.
2. Since $A \succ 0$ and $A_{0,0} > 0$, the Schur complement $S_{a,b} = A_{a+1,b+1} - v_{a+1}\overline{v_{b+1}}$ is strictly PD ($S \succ 0$). Conjugating by the invertible diagonal matrix $\widetilde D^{-1} = \operatorname{diag}(v_1^{-1}, \dots, v_5^{-1})$ preserves strict PD, so $\widetilde S = \widetilde D^{-1} S (\widetilde D^*)^{-1} \succ 0$.
3. Since $A = D_v (J_6 + (0 \oplus \widetilde S)) D_v^*$ with $D_v = \operatorname{diag}(v_0, \dots, v_5)$, every permutation monomial scales by $\prod_{i=0}^5 (v_i \overline{v_{\sigma(i)}}) = \prod_{i=0}^5 |v_i|^2 > 0$. Expanding $\prod_{i \ge 1, \sigma(i) \ge 1} (1 + \widetilde S_{i-1, \sigma(i)-1})$ produces a sum over subsets $M \subseteq \{(i-1, \sigma(i)-1)\}$, each having distinct rows and distinct columns in $\{0,\dots,4\}$, i.e. $M \in \mathcal{M}(K_{5,5})$.
4. Q.E.D. [by Steps 1–3]

**Lemma 8.2 (Multilinear Mixed-Degree Walled-Brauer Schur-Complement Gram Positivity).**
Let $\widetilde S \in \mathbb{C}^{5 \times 5}$ be Hermitian PSD, written $\widetilde S = W^* W$ with columns $w_0, \dots, w_4 \in \mathbb{C}^5$ so $\widetilde S_{a,b} = \langle w_a, w_b \rangle$ (conjugate-linear in the first slot). Fix any subset $J \subseteq \{0, 1, 2, 3, 4\}$ with $J^c = \{0,1,2,3,4\}\setminus J$, and integers $0 \le p \le |J^c|$, $0 \le q \le |J|$. Let $\mathcal{B}(J, p, q)$ be the finite index set of all triples $\alpha = (\text{pairs}_\alpha, P_\alpha, Q_\alpha)$ where:
- $P_\alpha = (c_1, \dots, c_p)$ is an ordered $p$-tuple of distinct indices in $J^c$,
- $Q_\alpha = (d_1, \dots, d_q)$ is an ordered $q$-tuple of distinct indices in $J$,
- $\text{pairs}_\alpha = ((j_1, x_1), \dots, (j_t, x_t))$ with $0 \le t \le \min(|J|-q, |J^c|-p)$, distinct $j_1 < \dots < j_t \in J \setminus Q_\alpha$, and distinct $x_1, \dots, x_t \in J^c \setminus P_\alpha$.

For each $\alpha \in \mathcal{B}(J, p, q)$, define the Hilbert-space vector $\psi_\alpha(\widetilde S) \in \mathcal{H}_{p,q} := (\mathbb{C}^5)^{\otimes p} \otimes (\overline{\mathbb{C}^5})^{\otimes q}$ by
$$\psi_\alpha(\widetilde S) \;:=\; \Bigl(\prod_{r=1}^{t} \widetilde S_{j_r, x_r}\Bigr) \Bigl(\bigotimes_{k=1}^{p} w_{c_k}\Bigr) \otimes \Bigl(\bigotimes_{\ell=1}^{q} \overline{w_{d_\ell}}\Bigr).$$
Then for every $\alpha, \beta \in \mathcal{B}(J, p, q)$:
1. The inner product $\langle \psi_\alpha(\widetilde S), \psi_\beta(\widetilde S) \rangle_{\mathcal{H}_{p,q}} = \prod_{(a,b) \in M(\alpha, \beta)} \widetilde S_{a,b}$ is a **valid multilinear matching monomial** $M(\alpha, \beta) \in \mathcal{M}(K_{5,5})$, explicitly
   $$M(\alpha, \beta) = \{(x_r, j_r) : (j_r, x_r) \in \text{pairs}_\alpha\} \cup \text{pairs}_\beta \cup \{(c_k, c'_k)\}_{k=1}^p \cup \{(d'_\ell, d_\ell)\}_{\ell=1}^q.$$
2. For any real symmetric PSD matrix $X \in \mathbb{R}^{|\mathcal{B}| \times |\mathcal{B}|}$ ($X \succeq 0$),
   $$\sum_{\alpha, \beta \in \mathcal{B}(J, p, q)} X_{\alpha, \beta} \prod_{(a,b) \in M(\alpha, \beta)} \widetilde S_{a,b} \;\ge\; 0.$$
3. For any permutation $g \in S_5$ and transpose orientation $\tau \in \{\mathrm{id}, T\}$, replacing $M(\alpha, \beta)$ by $(g, \tau) \cdot M(\alpha, \beta)$ preserves nonnegativity for all $\widetilde S \succeq 0$.

*Proof.*
1. Conjugate-linearity of the first slot conjugates $\prod_{r=1}^t \widetilde S_{j_r, x_r}$ to $\prod_{r=1}^t \overline{\widetilde S_{j_r, x_r}} = \prod_{r=1}^t \widetilde S_{x_r, j_r}$ and maps $\langle \overline{w_{d_\ell}}, \overline{w_{d'_\ell}} \rangle = \overline{\langle w_{d_\ell}, w_{d'_\ell} \rangle} = \widetilde S_{d'_\ell, d_\ell}$.
2. **Row disjointness:** The rows in $M(\alpha, \beta)$ are $\{x_r\} \subseteq J^c \setminus P_\alpha$, $P_\alpha \subseteq J^c$, $\{j'_r\} \subseteq J \setminus Q_\beta$, and $Q_\beta \subseteq J$. Since $J \cap J^c = \emptyset$, all four sets are pairwise disjoint with distinct internal elements.
3. **Column disjointness:** The columns in $M(\alpha, \beta)$ are $\{j_r\} \subseteq J \setminus Q_\alpha$, $Q_\alpha \subseteq J$, $\{x'_r\} \subseteq J^c \setminus P_\beta$, and $P_\beta \subseteq J^c$. Again all four sets are pairwise disjoint with distinct internal elements. Hence $M(\alpha, \beta) \in \mathcal{M}(K_{5,5})$.
4. Since $X \succeq 0$ is real symmetric, write $X = \sum_s \lambda_s u^{(s)} (u^{(s)})^T$ ($\lambda_s \ge 0$, $u^{(s)} \in \mathbb{R}^{|\mathcal{B}|}$). Then
   $$\sum_{\alpha, \beta} X_{\alpha, \beta} \langle \psi_\alpha(\widetilde S), \psi_\beta(\widetilde S) \rangle = \sum_s \lambda_s \Bigl\| \sum_{\alpha} u^{(s)}_\alpha \psi_\alpha(\widetilde S) \Bigr\|_{\mathcal{H}_{p,q}}^2 \;\ge\; 0.$$
5. Applying $(g, \tau)$ replaces $\widetilde S$ by $P_g \widetilde S P_g^T \succeq 0$ (for $\tau = \mathrm{id}$) or $P_g \widetilde S^T P_g^T = P_g \overline{\widetilde S} P_g^T \succeq 0$ (for $\tau = T$), both Hermitian PSD.
6. Q.E.D. [by Steps 1–5]

**Lemma 8.3 (Exact Integer Gershgorin Strict Positive-Definiteness Criterion).**
Let $X \in \mathbb{Z}^{n \times n}$ be symmetric and $U \in \mathbb{Z}^{n \times n}$ be lower-triangular with $U_{ii} > 0$ for all $i$. If the integer symmetric matrix $M := U X U^T \in \mathbb{Z}^{n \times n}$ is strictly diagonally dominant ($M_{ii} > \sum_{j \neq i} |M_{ij}|$ for all $i = 0, \dots, n-1$), then $X \succ 0$ (strictly positive definite).

*Proof.*
1. Since $U$ is lower-triangular with $U_{ii} > 0$, $\det(U) = \prod_{i=0}^{n-1} U_{ii} > 0$, so $U$ is invertible.
2. For any nonzero $z \in \mathbb{C}^n$, set $y := U^{-T} z \neq 0$. Then
   $$z^* X z = y^* M y = \sum_{i=0}^{n-1} \Bigl(M_{ii} - \sum_{j \neq i} |M_{ij}|\Bigr)|y_i|^2 + \sum_{0 \le i < j < n} |M_{ij}|\,\Bigl|y_i + \operatorname{sgn}(M_{ij})\, y_j\Bigr|^2 \;>\; 0.$$
3. Q.E.D. [by Steps 1–2]

**Theorem 8.4 (CORES #3 & #4: $\operatorname{PGL}(2,5)$ Trivial & Sign, and `#52 ch0`: $\operatorname{PSL}(2,5)$ Trivial).**
For every $6 \times 6$ Hermitian PSD matrix $A \succeq 0$,
$$d_{\mathbf{1}}^{\operatorname{PGL}(2,5)}(A) \;\le\; \operatorname{per}(A), \qquad d_{\operatorname{sgn}}^{\operatorname{PGL}(2,5)}(A) \;\le\; \operatorname{per}(A), \qquad d_{\mathbf{1}}^{\operatorname{PSL}(2,5)}(A) \;\le\; \operatorname{per}(A).$$

*Proof.*
1. For each $\chi \in \{\mathbf{1}, \operatorname{sgn}\}$, we provide an explicit finite collection of 23 blocks $(J_b, p_b, q_b)$ (with $|J_b| \le 2$, $p_b + q_b \le 4$), exact rational symmetric matrices $X^{(b)} = \frac{1}{\mathrm{den}_b} X^{(b)}_{\mathbb{Z}} \in \mathbb{Q}^{n_b \times n_b}$ ($\mathrm{den}_b \in \mathbb{Z}_{>0}$), and exact lower-triangular integer congruence witnesses $U^{(b)} \in \mathbb{Z}^{n_b \times n_b}$ stored in `core3_exact_cert.json` ($\chi = \mathbf{1}$, rounding denominator $D = 1{,}000$, min diagonal-dominance margin $93.17\%$) and `core4_exact_cert.json` ($\chi = \operatorname{sgn}$, rounding denominator $D = 50{,}000$, min diagonal-dominance margin $93.87\%$).
2. **Exact Strict PD Verification:** For every block $b \in \{1, \dots, 23\}$ of both certificates, exact integer arithmetic verifies symmetry of $X^{(b)}_{\mathbb{Z}}$, lower-triangularity with $U^{(b)}_{ii} > 0$, and strict diagonal dominance of $M^{(b)} = U^{(b)} X^{(b)}_{\mathbb{Z}} (U^{(b)})^T$ [COMPUTED: `verify_lieb6_hard.py#check_7_core3_pgl25_triv`, `verify_lieb6_hard.py#check_8_core4_pgl25_sign`]. By Lemma 8.3, every $X^{(b)} \succ 0$.
3. **Exact 1,546/1,546 Matching Polynomial Identity:** Expanding the $(F_{20} \times \{\mathrm{id}, T\})$-average
   $$\frac{1}{40} \sum_{g \in F_{20}} \sum_{\tau \in \{\mathrm{id}, T\}} \sum_{b=1}^{23} \sum_{\alpha, \beta \in \mathcal{B}_b} X^{(b)}_{\alpha, \beta} \prod_{(u,v) \in (g, \tau) \cdot M(\alpha, \beta)} \widetilde S_{u,v}$$
   directly over $\mathbb{Q}$ (with zero orbit shortcut and zero floating-point arithmetic) equals $\sum_{M \in \mathcal{M}(K_{5,5})} c_\chi(M) \prod_{(u,v) \in M} \widetilde S_{u,v}$ identically on **all 1,546 matchings** of $K_{5,5}$ [COMPUTED: `verify_lieb6_hard.py#check_7_core3_pgl25_triv`, `verify_lieb6_hard.py#check_8_core4_pgl25_sign`].
4. By Lemma 8.2, $\operatorname{per}(J_6 + (0 \oplus \widetilde S)) - d_\chi^{\operatorname{PGL}(2,5)}(J_6 + (0 \oplus \widetilde S)) \ge 0$ for all $\widetilde S \succ 0$. By Lemma 8.1(2), $d_\chi^{\operatorname{PGL}(2,5)}(A) \le \operatorname{per}(A)$ for all $A \in \mathcal{U}$. By continuity and Lemma 8.1(1) (density of $\mathcal{U}$ in $\mathrm{PSD}_6$), $d_\chi^{\operatorname{PGL}(2,5)}(A) \le \operatorname{per}(A)$ holds for ALL $A \succeq 0$.
5. Finally, since $\operatorname{PSL}(2,5) = \ker(\operatorname{sgn}) \triangleleft \operatorname{PGL}(2,5)$ has index 2, the exact indicator identity $\mathbf{1}_{\operatorname{PSL}(2,5)} = \frac{1}{2}(1 + \operatorname{sgn})$ on $\operatorname{PGL}(2,5)$ [COMPUTED: `verify_lieb6_hard.py#check_5_c2wrS3_compounds`] gives
   $$d_{\mathbf{1}}^{\operatorname{PSL}(2,5)}(A) \;=\; \frac{1}{2}\Bigl(d_{\mathbf{1}}^{\operatorname{PGL}(2,5)}(A) + d_{\operatorname{sgn}}^{\operatorname{PGL}(2,5)}(A)\Bigr) \;\le\; \operatorname{per}(A).$$
6. Q.E.D. [by Steps 1–5]

---

## 9. Complete Audit Summary of All 7 Non-WB-SOS Character Orbits (10 Irreps)

| Class | Group | Char (Deg, Field) | Status | Resolution & Zero-FP Verification |
|---:|---|---|---|---|
| `#45` | $C_3 \wr C_2$ (ord 18) | `ch2` (1D, $\mathbb{Q}(\omega)$, $\times 2$) | **CORE #1 — PROVED** | Theorem 6.4 (elementary $Q_\omega \succeq 0$ + Lemmas 6.1–6.3, exact rational SOS & zero-elevation Bernstein) [`check_6_core1_c3wrC2_omega`] |
| `#45` | $C_3 \wr C_2$ (ord 18) | `ch3` (1D, $\mathbb{Q}(\omega)$, $\times 2$) | **PROVED (2-line)** | Prop 5.1(3): $d_\omega(A_1)d_\omega(A_2) - |d_\omega(C)|^2 \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A)$ [`check_4_s3wrC2_tower`] |
| `#48` | $C_2 \wr A_3$ (ord 24) | `ch2` (1D, $\mathbb{Q}(\omega)$, $\times 2$) | **PROVED ($\le$ CORE #2)** | Prop 7.1(3): $d_\omega^{C_3}(P(A)) \le \operatorname{per}(P(A)) =$ `#51 ch0` [`check_5_c2wrS3_compounds`] |
| `#51` | $C_2 \wr S_3$ (ord 48) | `ch0` (1D, $\mathbb{Q}$, $\times 1$) | **CORE #2 — PRIOR-PROVED** | Theorem 7.2: Marcus block-permanent ($m=3, k=2$), proved & Lean-verified by **Daniel Tubbenhauer (`arXiv:2611.22058`, Nov 2026)** |
| `#52` | $\operatorname{PSL}(2,5)$ (ord 60) | `ch0` (1D, $\mathbb{Q}$, $\times 1$) | **PROVED ($\le$ CORES #3–#4)** | Theorem 8.4(5): $\frac{1}{2}(d_{\mathbf{1}}^{\operatorname{PGL}(2,5)} + d_{\operatorname{sgn}}^{\operatorname{PGL}(2,5)}) \le \operatorname{per}(A)$ [`check_5_c2wrS3_compounds`] |
| `#54` | $\operatorname{PGL}(2,5)$ (ord 120) | `ch0` (1D, $\mathbb{Q}$, $\times 1$) | **CORE #3 — PROVED** | Theorem 8.4: 23-block exact rational Mixed-Degree WB-Schur cert (`core3_exact_cert.json`, $D=1000$, $>93.1\%$ Gershgorin PD, 1,546/1,546 exact) [`check_7_core3_pgl25_triv`] |
| `#54` | $\operatorname{PGL}(2,5)$ (ord 120) | `ch1` (1D, $\mathbb{Q}$, $\times 1$) | **CORE #4 — PROVED** | Theorem 8.4: 23-block exact rational Mixed-Degree WB-Schur cert (`core4_exact_cert.json`, $D=50000$, $>93.8\%$ Gershgorin PD, 1,546/1,546 exact) [`check_8_core4_pgl25_sign`] |


---

## 10. Complete Integration: Degree-6 WB-SOS Masters, Independent CORE #2 Certificate, and End-to-End Lean 4.33.1 Formalization

### 10.1 All 16 Transitive Subgroup Conjugacy Classes of $S_6$ (279 Subgroups, 110 Irreducible Characters)

Direct enumeration of $S_6$ (`verify_lieb6_hard.py#check_1_lattice`, formalized in `TransitiveClassify.lean`) partitions the 1,455 subgroups into 40 intransitive conjugacy classes (1,176 subgroups, 207 irreducible characters) and 16 transitive conjugacy classes (279 subgroups, 110 irreducible characters):

| Class | Group | $|H|$ | Conj. | $|\operatorname{Irr}(H)|$ | $\le A_6$? | Resolution Architecture |
|---:|:---|---:|---:|---:|:---:|:---|
| `#41` | $S_3$ (transitive) | 6 | 20 | 3 | No | Elementary (Prop 4.1(1)) & `Order6Base.lean` |
| `#42` | $C_6$ (transitive) | 6 | 60 | 6 | No | Elementary unit-modulus bound (Prop 4.1(2)) & `CertsS6E.lean` |
| `#43` | $A_4$ (transitive) | 12 | 15 | 4 | Yes | Elementary incl. $\omega, \bar\omega$ (Prop 4.1(3)) & `Order6Base.lean` |
| `#44` | $D_6$ (transitive) | 12 | 60 | 6 | No | 5/6 elementary (Prop 4.1(4), `CertsS6E.lean`) + `D6_++` WB-SOS master ($K=67$) |
| `#45` | $C_3 \wr C_2$ | 18 | 20 | 9 | No | 5 INSIDE via DAG + `#45 ch3` (2-line Prop 5.1(3)) + **CORE #1 (`#45 ch2`, Thm 6.4, `Core1.lean`)** |
| `#46` | $S_4$ (`24a`, $\le A_6$) | 24 | 15 | 5 | Yes | Exact DAG from $S_6 / A_6 / C_2\wr S_3$ masters |
| `#47` | $S_4$ (`24b`, $\not\le A_6$) | 24 | 15 | 5 | No | Exact DAG from $S_6 / C_2\wr S_3$ masters |
| `#48` | $C_2 \wr A_3$ | 24 | 15 | 8 | No | `C2wrA3_triv` master ($K=10$) + DAG + `#48 ch2` $\le$ CORE #2 (Prop 7.1(3)) |
| `#49` | $C_3^2 \rtimes C_4$ | 36 | 10 | 6 | Yes | `C32C4_i` master ($K=30$, $\mathbb{Q}(i)$) + Prop 5.1(2) + DAG |
| `#50` | $(S_3 \times S_3)^+$ (tr.) | 36 | 10 | 9 | No | `S3xS3_d1` master ($K=36$) + Prop 5.1(2) + DAG |
| `#51` | $C_2 \wr S_3$ | 48 | 15 | 10 | No | `C2wrS3_perBdet` ($K=33$), `C2wrS3_2a` ($K=5$) + **CORE #2 (`#51 ch0`)**: prior-proved by Tubbenhauer (`arXiv:2611.22058`), plus independent 51-term WB-Schur cert (`Core2.lean`) |
| `#52` | $\operatorname{PSL}(2,5)$ | 60 | 6 | 5 | Yes | `PSL25_phi+` ($K=22$, $\mathbb{Q}(\sqrt{5})$) + `#52 ch0` $\le$ CORES #3–#4 (Thm 8.4(5)) |
| `#53` | $S_3 \wr C_2$ | 72 | 10 | 9 | No | `S3wrC2_triv` ($K=2$), `S3wrC2_perMdet` ($K=25$) + Prop 5.1(1) + DAG |
| `#54` | $\operatorname{PGL}(2,5)$ | 120 | 6 | 7 | No | 4 WB-SOS masters (`PGL25_4a/4b/5a/5b`) + **CORES #3 & #4 (`#54 ch0, ch1`, Thm 8.4, `Cores34.lean`)** |
| `#55` | $A_6$ | 360 | 1 | 7 | Yes | `A6_phi+` ($K=11$, $\mathbb{Q}(\sqrt{5})$) + $S_6$ averages |
| `#56` | $S_6$ | 720 | 1 | 11 | No | 9 rational degree-6 WB-SOS masters ($K \in \{1..10\}$, re-proving Pate 1999 / Li 2026) |

### 10.2 Independent Self-Contained WB-Schur Certificate for CORE #2 (`#51 ch0`)

While full prior priority for CORE #2 (`#51 ch0`: Marcus's block-permanent inequality for $m=3, k=2$) belongs to Daniel Tubbenhauer (`arXiv:2611.22058`, Nov 2026), we also extract a 51-term sparse rank-1 exact rational vector-norm certificate (`core2_exact_cert.json`, 1,046 sparse entries across the Multilinear Mixed-Degree WB-Schur cone on $K_{5,5}$, verified identically over $\mathbb{Q}$ under the full 16-element $(D_4 \times \{\mathrm{id}, T\})$-average and independently cross-checked in Hilbert space across ranks $1\text{--}6$ by `verify_core2_exact.py`). This certificate is formalized directly in `formal/Conjectures/LiebOrder6/Core2.lean` so that the entire order-6 theorem compiles with zero external axioms.

### 10.3 Complete Lean 4.33.1 + Mathlib Formalization (`Conjectures.LiebOrder6`)

All 36 modules (`35,344` LOC) in `formal/Conjectures/LiebOrder6/` verify unconditionally with zero `sorry`, zero `admit`, zero `native_decide`, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`:
- **23 WB-SOS masters** (`S6_det`, `S6_51`, `S6_33`, `S6_222`, `S6_21111`, `S6_42`, `S6_2211`, `S6_411`, `S6_3111`, `A6_phi+`, `PGL25_4a/4b/5a/5b`, `PSL25_phi+`, `S3wrC2_triv`, `S3wrC2_perMdet`, `C2wrS3_perBdet`, `C2wrS3_2a`, `S3xS3_d1`, `C32C4_i`, `C2wrA3_triv`, `D6_++`) deduplicated into 333 unique terms across 18 LPT-balanced shards (`CertsS6_01..18`) and verified via pure C++ kernel `decide +kernel`.
- **5 elementary analytic masters** (`CertsS6E.lean`), complete 16-class transitive classification (`TransitiveClassify.lean`), complete character tables (`CharTableEngine/Small/Big.lean`), all 40 intransitive classes (`Intransitive.lean`), and all 4 CORES (`Core1.lean`, `Core2.lean`, `Cores34.lean`), unified in `LiebOrder6.lieb_order6_all_subgroups` (`Main.lean`).
