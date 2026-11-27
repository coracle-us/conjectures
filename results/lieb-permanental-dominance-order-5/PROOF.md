# Complete Proof of Lieb's Permanental Dominance Conjecture in Order Five

**Theorem (Order-5 General Subgroup Permanental Dominance Conjecture).**
*For every subgroup $H \le S_5$ (all $156$ subgroups in $19$ conjugacy classes), every irreducible complex character $\chi \in \operatorname{Irr}(H)$ ($78$ irreducible characters across the $19$ subgroup conjugacy classes, comprising $617$ labelled subgroup--character pairs in $65$ simultaneous $S_5$-conjugacy orbits), and every $5 \times 5$ complex Hermitian positive semidefinite (PSD) matrix $A \succeq 0$,*
$$d_\chi^H(A) := \frac{1}{\chi(1)} \sum_{\sigma \in H} \chi(\sigma) \prod_{i=0}^{4} A_{i, \sigma(i)} \;\le\; \operatorname{per}(A) := \sum_{\sigma \in S_5} \prod_{i=0}^{4} A_{i, \sigma(i)}.$$

---

## Literature Context & New vs. Known Classes

Formulated by E. H. Lieb (1966) alongside his block permanental inequality $\operatorname{per}(A) \ge \operatorname{per}(B)\operatorname{per}(D)$ (and extending the classical nonnegativity theorem $d_\chi^H(A) \ge 0$ of I. Schur, 1918), the permanental dominance conjecture splits sharply into two frontiers:

- **Ordinary immanants ($H = S_n$):** Progress by R. Merris & W. Watkins (1985), R. Merris (1987), P. Heyfron (1988), G. W. Soules (1994), W. Barrett, H. T. Hall, & R. Loewy (1999), and T. H. Pate (1991, 1998, 1999) established $d_\lambda^{S_n}(A) \le \operatorname{per}(A)$ for all partitions of $n \le 13$, and Y. Li (`arXiv:2609.13412`, Sep 2026) recently extended ordinary $S_n$ immanants through $n \le 15$ (explicitly noting that proper subgroups $H < S_n$ are not covered). Y. Lavi (`hexagon:2611.00429v1`, Nov 13, 2026) also studied a quadratic permanental dominance conjecture for ordinary $S_n$ characters (proved for $n \le 5$), which does not subsume the general-subgroup conjecture for proper subgroups $H < S_5$. For broader immanant/weight-space identities and matrix-class criteria see also the surveys of G.-S. Cheon & I. M. Wanless (2005), F. Zhang (2016), and I. M. Wanless (2022, `arXiv:2202.01867`), as well as K. Rodtes (2024, `arXiv:2303.00316`) and N. Jing, Y. Liu, & J. Zhang (`arXiv:2508.20382`, Aug 2025).
- **General subgroups ($H \le S_n$):** For arbitrary subgroups $H \le S_n$, the conjecture was previously proved through order $n \le 3$ by R. Tabata (2015; cf. Wanless 2022) and resolved for order $n = 4$ (all $11$ subgroup classes / $37$ subgroup characters) by S. Zeng (`arXiv:2608.21749`, Aug 2026, Lean-4 verified). For degree-1 characters (Minc's Problem 2), Y. Lavi's public status tracker (`https://yair-lavi.com/mincs-list/problem-2/index.html`) reports 38 of 45 order-5 symmetry cases without a dated complete proof of those 38; outside ordinary $S_n$ immanants (which also settle $A_5(\mathbf{1},\chi_4,\chi_5)$ as $S_5$ averages), Lieb-induced intransitive reductions ($S_4 \times S_1$, $S_3 \times S_2$), and direct Lieb + AM–GM bounds (for $D_5(\rho_1,\rho_2)$ and $F_{20}(\theta_4)$), the remaining $11$ transitive degree-1 characters ($C_5$, $D_5(\mathbf{1},\operatorname{sgn})$, $F_{20}$) and the 3D Galois-conjugate pair $A_5(\phi_+,\phi_-)$ had no published proof. Order $n = 5$ is the first open general-subgroup frontier.

Note two further immediate reductions beyond direct products in $S_4 \times S_1$ and $S_3 \times S_2$: Class #11 ($S_3^{\mathrm{diag}} = \ker(\operatorname{sgn}\otimes\operatorname{sgn}) \le S_3 \times S_2$, $3$ characters) follows from prior order-$\le 3$ results and Lieb's $(3,2)$ block inequality via its indicator $\frac{1}{2}(1 + \operatorname{sgn}\otimes\operatorname{sgn})$ (see §5.2); and among the $16$ transitive proper-subgroup characters outside prior $S_n$ immanants, $F_{20}(\theta_4)$ (dim 4) and $D_5(\rho_1, \rho_2)$ (dim 2) are supported only on $C_5$ with $\sum_{\sigma \neq e} |\chi(\sigma)|/\chi(1) \in \{1, \sqrt{5}\} < 3$, so they follow directly from averaging Lieb's $(2,1,1,1)$ / $(2,2,1)$ block inequalities over 5-cycles + AM–GM. Across all $19$ subgroup conjugacy classes ($78$ irreducible subgroup characters; note $S_5$ itself has $7$ irreducible characters), the exact status is:

| Literature Status | Conjugacy Classes of $S_5$ | # Classes | # Chars | Attribution / Contribution |
|---|---|---:|---:|---|
| **Already known ($S_n$ ordinary immanants)** | #19 $S_5$ (7 chars); plus 3 of 5 chars of #18 $A_5$ ($\mathbf{1}, \chi_4, \chi_5$, convex averages of $S_5$) | 1 full + 1 partial | 10 | Known via Merris–Watkins (1985), Heyfron (1988), Pate (1991/1998/1999, $n \le 13$), and Y. Li (`arXiv:2609.13412`, $n \le 15$). *(Here re-proved with 1–6 term explicit vector-norm SOS certificates.)* |
| **Immediate from Lieb (1966) + order $\le 3$** | #1 $\{e\}$ (1), #2 $C_2^{\mathrm{t}}$ (2), #3 $C_2^{\mathrm{d}}$ (2), #4 $C_3$ (3), #6 $C_2^2$ (4), #9 $S_3$ (3), #10 $C_3 \times C_2$ (6), #11 $S_3^{\mathrm{diag}}$ (3), #15 $S_3 \times C_2$ (6) | 9 | 30 | Immediate from Lieb's block inequality (1966) + Schur (1918) + order $\le 3$ (Tabata 2015); #11 via indicator $\frac{1}{2}(1 + \operatorname{sgn}\otimes\operatorname{sgn})$ (also self-contained via Lemma 5.2). |
| **Immediate from Lieb (1966) + Zeng (Aug 2026)** | #5 $V_4$ (4), #7 $C_4$ (4), #12 $D_4$ (5), #14 $A_4$ (4, incl. $A_4(\omega,\bar\omega)$), #17 $S_4$ (5) — all inside $S_4 \times S_1$ | 5 | 22 | Follow from $\operatorname{per}(A) \ge A_{00}\operatorname{per}(A_{\{0\}^c})$ + S. Zeng (`arXiv:2608.21749`, Aug 2026) ($S_4$ also classical via Barrett–Hall–Loewy 1999 / Pate 1999; $V_4, C_4, D_4$ elementary; here 20 of 22 chars are also re-proved via exact rational Walled-Brauer SOS). |
| **Elementary (Lieb 1966 + AM–GM)** | #13 $D_5(\rho_1, \rho_2)$ (2 chars), #16 $F_{20}(\theta_4)$ (1 char) | partial | 3 | Direct 5-cycle Lieb $(2,2,1)$ / $(2,1,1,1)$ + AM–GM ($\sum_{\sigma\neq e}|\chi(\sigma)|/\chi(1) \in \{1, \sqrt{5}\} < 3$); also certified by our SOS / $C_5$-average framework. |
| **Non-trivial transitive (this work)** | **#8 $C_5$ (5 deg-1), #13 $D_5(\mathbf{1}, \operatorname{sgn})$ (2 deg-1), #16 $F_{20}$ deg-1 (4 chars), #18 $A_5(\phi_+, \phi_-)$ (2 real-valued 3D chars over $\mathbb{Q}(\sqrt{5})$)** | **1 full + 3 completed** | **13** | **First complete proof of all $13$ remaining transitive proper-subgroup characters**, closing the Order-5 General Subgroup Conjecture via degree-5 Walled-Brauer SOS and elementary $C_5, A_5(\phi_+)$ proofs. |
| **Total** | **All $156$ subgroups of $S_5$** | **19** | **78** | **$76/78$ subgroup chars proved with zero external theorems; $2/78$ ($A_4(\omega, \bar\omega) \times S_1$) reduced in 1 line to Zeng (`arXiv:2608.21749`).** |

---

## 1. Complete Classification of Subgroups of $S_5$

Direct enumeration of the subgroup lattice of $S_5$ (verified from scratch in `verify_order5_lieb.py`) yields **$156$ subgroups** partitioned into **$19$ conjugacy classes**, supporting **$78$ irreducible subgroup characters** (representing $617$ labelled subgroup--character pairs in $65$ simultaneous $S_5$-conjugacy orbits):

| # | Order | # Conj | $|\operatorname{Irr}(H)|$ | Orbit partition | Structure | Prior Status | Proof Route |
|---:|---:|---:|---:|---|---|---|---|
| 1 | 1 | 1 | 1 | $(1,1,1,1,1)$ | $\{e\} \le S_4 \times S_1$ | Lieb + $n \le 3$ | Intransitive ($S_4 \times S_1$) |
| 2 | 2 | 10 | 2 | $(1,1,1,2)$ | $C_2 \le S_4 \times S_1$ | Lieb + $n \le 3$ | Intransitive ($S_4 \times S_1$) |
| 3 | 2 | 15 | 2 | $(1,2,2)$ | $C_2 \le S_4 \times S_1$ | Lieb + $n \le 3$ | Intransitive ($S_4 \times S_1$) |
| 4 | 3 | 10 | 3 | $(1,1,3)$ | $C_3 \le S_4 \times S_1$ | Lieb + Tabata 2015 | Intransitive ($S_4 \times S_1$) |
| 5 | 4 | 5 | 4 | $(1,4)$ | $V_4 \le S_4 \times S_1$ | Lieb + Zeng 2026 | Intransitive ($S_4 \times S_1$) |
| 6 | 4 | 15 | 4 | $(1,2,2)$ | $C_2^2 \le S_4 \times S_1$ | Lieb + $n \le 3$ | Intransitive ($S_4 \times S_1$) |
| 7 | 4 | 15 | 4 | $(1,4)$ | $C_4 \le S_4 \times S_1$ | Lieb + Zeng 2026 | Intransitive ($S_4 \times S_1$) |
| 9 | 6 | 10 | 3 | $(1,1,3)$ | $S_3 \le S_4 \times S_1$ | Lieb + Tabata 2015 | Intransitive ($S_4 \times S_1$) |
| 12 | 8 | 15 | 5 | $(1,4)$ | $D_4 \le S_4 \times S_1$ | Lieb + Zeng 2026 | Intransitive ($S_4 \times S_1$) |
| 14 | 12 | 5 | 4 | $(1,4)$ | $A_4 \le S_4 \times S_1$ | Lieb + Zeng 2026 | Intransitive ($S_4 \times S_1$) |
| 17 | 24 | 5 | 5 | $(1,4)$ | $S_4 \le S_4 \times S_1$ | Lieb + Pate / Zeng | Intransitive ($S_4 \times S_1$) |
| 10 | 6 | 10 | 6 | $(2,3)$ | $C_3 \times C_2 \le S_3 \times S_2$ | Lieb + Tabata 2015 | Direct product in $S_3 \times S_2$ |
| 11 | 6 | 10 | 3 | $(2,3)$ | $S_3^{\mathrm{diag}} \le S_3 \times S_2$ | Lieb + Tabata (indicator) | Subdirect-product Lemma (§5.2) |
| 15 | 12 | 10 | 6 | $(2,3)$ | $S_3 \times C_2 \le S_3 \times S_2$ | Lieb + Tabata 2015 | Direct product in $S_3 \times S_2$ |
| **8** | **5** | **6** | **5** | **$(5)$** | **$C_5$** | **NEW (5 deg-1)** | **Transitive: Walled-Brauer SOS + 5-line elementary** |
| **13** | **10** | **6** | **4** | **$(5)$** | **$D_5$** | **2 Lieb+AM–GM + 2 NEW** | **Transitive: convex avg of $F_{20}$ & $C_5$** |
| **16** | **20** | **6** | **5** | **$(5)$** | **$F_{20} = \operatorname{AGL}(1,5)$** | **1 Lieb+AM–GM + 4 NEW** | **Transitive: Exact Walled-Brauer SOS ($\mathbb{Q}, \mathbb{Q}(i)$)** |
| **18** | **60** | **1** | **5** | **$(5)$** | **$A_5$** | **3 known + 2 NEW ($\phi_\pm$)** | **Transitive: Exact Walled-Brauer SOS ($\mathbb{Q}(\sqrt{5})$) + 10-line elementary** |
| 19 | 120 | 1 | 7 | $(5)$ | $S_5$ | Known (Pate 1999 / Li 2026) | Transitive: Exact Walled-Brauer SOS ($\mathbb{Q}$) |

Observe that for any $P_\pi$ permutation matrix, $\operatorname{per}(P_\pi A P_\pi^T) = \operatorname{per}(A)$ and $d_\chi^H(P_\pi A P_\pi^T) = d_{\chi \circ \operatorname{Ad}_{\pi^{-1}}}^{\pi H \pi^{-1}}(A)$, and for Hermitian $A$, $d_{\bar\chi}^H(A) = d_\chi^H(A^T) = d_\chi^H(\bar A)$. Thus it suffices to verify one representative subgroup per conjugacy class and one character per $N_{S_5}(H)$-orbit / complex-conjugate pair.

---

## 2. The Walled-Brauer Partial-Transpose Vector-Norm SOS Method

Let $A \succeq 0$ be any $n \times n$ complex Hermitian PSD matrix. Write $A = U^* U$ for $U = [u_0, \dots, u_{n-1}] \in \mathbb{C}^{r \times n}$ ($r \ge 1$), so that
$$A_{ij} = \langle u_i, u_j \rangle := \sum_{k=1}^r \overline{U_{ki}} U_{kj}, \qquad P_\sigma(A) := \prod_{i=0}^{n-1} A_{i, \sigma(i)}.$$
In $(\mathbb{C}^r)^{\otimes n}$, the product $P_\sigma(A)$ is $\operatorname{tr}(P_\sigma (u_0 u_0^* \otimes \dots \otimes u_{n-1} u_{n-1}^*))$. Because each rank-1 factor $u_j u_j^*$ remains PSD under transposition, taking partial transposes on a subset $J \subset \{0,\dots,n-1\}$ yields contraction tensors in the walled Brauer algebra $B_{n-|J|, |J|}$ whose Gram matrices expand **purely** into linear combinations of permutation products $P_\sigma(A)$ — with **zero dependence on the ambient rank $r$** and **zero constant term** (the identity permutation never appears in any positive-contraction sector!).

### Explicit Contraction Tensor Families for $n = 5$

1. **Sector $B_{3,2}^{(2)}(j_0, j_1)$ (6 vectors in $\mathbb{C}^r$):** Fix $J = \{j_0, j_1\}$ and $J^c = \{0,1,2,3,4\} \setminus J$. For each of the $6$ permutations $(i, j, k)$ of $J^c$, define
   $$v_{i,j,k}(U) := A_{j_0, i} A_{j_1, j} \, u_k \in \mathbb{C}^r.$$
   Then
   $$\langle v_{i,j,k}, v_{i',j',k'} \rangle = A_{i, j_0} A_{j, j_1} A_{j_0, i'} A_{j_1, j'} A_{k, k'} = P_\sigma(A),$$
   where $\sigma \in S_5$ is the unique permutation with $\sigma(i)=j_0, \sigma(j)=j_1, \sigma(j_0)=i', \sigma(j_1)=j', \sigma(k)=k'$.

2. **Sector $B_{3,2}^{(1)}(j_0, j_1)$ (12 vectors in $(\mathbb{C}^r)^{\otimes 2} \otimes \overline{\mathbb{C}^r}$):** Write $J = \{j_0, j_1\}$. For each $a \in \{0, 1\}$, $x \in J^c$, and ordering $(c, d)$ of $J^c \setminus \{x\}$, define
   $$v_{a,x,c,d}(U) := A_{j_a, x} \left(u_c \otimes u_d \otimes \overline{u_{j_{1-a}}}\right) \in (\mathbb{C}^r)^{\otimes 2} \otimes \overline{\mathbb{C}^r}.$$
   Since $\langle \overline{u}, \overline{v} \rangle = \langle v, u \rangle$,
   $$\langle v_{a,x,c,d}, v_{a',x',c',d'} \rangle = A_{x, j_a} A_{j_{a'}, x'} A_{c, c'} A_{d, d'} A_{j_{1-a'}, j_{1-a}} = P_\sigma(A),$$
   where $\sigma(x)=j_a, \sigma(j_{a'})=x', \sigma(c)=c', \sigma(d)=d', \sigma(j_{1-a'})=j_{1-a}$.

3. **Sector $B_{4,1}^{(1)}(j_0)$ (24 vectors in $(\mathbb{C}^r)^{\otimes 3}$):** Fix $j_0 \in \{0..4\}$ and $J^c = \{0..4\} \setminus \{j_0\}$. For each $x \in J^c$ and permutation $(c, d, e)$ of $J^c \setminus \{x\}$, define
   $$v_{x,c,d,e}(U) := A_{j_0, x} \left(u_c \otimes u_d \otimes u_e\right) \in (\mathbb{C}^r)^{\otimes 3}.$$
   Then
   $$\langle v_{x,c,d,e}, v_{x',c',d',e'} \rangle = A_{x, j_0} A_{j_0, x'} A_{c, c'} A_{d, d'} A_{e, e'} = P_\sigma(A),$$
   where $\sigma(x)=j_0, \sigma(j_0)=x', \sigma(c)=c', \sigma(d)=d', \sigma(e)=e'$.

**Proposition 1 (Vector-Norm SOS Positivity).** *For any block table $\operatorname{tbl}(\alpha,\beta)$ above, any $c \in \mathbb{C}^m$, any real $w > 0$, and any $g \in S_5$, setting $U_g = [u_{g(0)}, \dots, u_{g(4)}]$,*
$$w \left\| \sum_{\alpha} c_\alpha \, v_\alpha(U_g) \right\|^2 = w \sum_{\alpha, \beta} \overline{c_\alpha} c_\beta \, P_{g \cdot \operatorname{tbl}(\alpha, \beta) \cdot g^{-1}}(A) \;\ge\; 0.$$

*Proof.* Replacing $u_k$ by $u_{g(k)}$ replaces $A_{i,j} = \langle u_i, u_j \rangle$ by $A_{g(i), g(j)}$, and for any $\pi \in S_5$, $\prod_i A_{g(i), g(\pi(i))} = \prod_m A_{m, (g \pi g^{-1})(m)} = P_{g \pi g^{-1}}(A)$. Expanding the squared Hilbert-space norm yields the identity immediately. $\square$

---

## 3. Complete Self-Contained Proof for All 5 Transitive Subgroups of $S_5$ (26 Characters)

Fix the canonical transitive subgroups on $\{0, 1, 2, 3, 4\} = \mathbb{Z}/5\mathbb{Z}$ generated by
- $a(x) = x + 1 \bmod 5$, $b(x) = 2x \bmod 5$, $b^2(x) = -x \bmod 5$;
- $C_5 = \langle a \rangle$ (order 5), $D_5 = \langle a, b^2 \rangle$ (order 10), $F_{20} = \langle a, b \rangle$ (order 20), $A_5$ (order 60), $S_5$ (order 120), forming the two chains $C_5 < D_5 < F_{20} < S_5$ and $C_5 < D_5 < A_5 < S_5$ (with $F_{20} \cap A_5 = D_5$, since $b$ is an odd 4-cycle).

Every element of $F_{20}$ is uniquely written $p_{r,s}(x) = 2^s x + r \bmod 5$ ($r \in \{0..4\}, s \in \{0..3\}$):
- $C_5$ irreps: $\chi_k(p_{r,0}) = \zeta_5^{kr}$ ($k = 0..4$, $\zeta_5 = e^{2\pi i / 5}$).
- $D_5$ irreps: $\mathbf{1}_{D_5}, \operatorname{sgn}_{D_5}(p_{r,2t}) = (-1)^t$, and 2D irreps $\rho_1, \rho_2$ with $\rho_k(p_{r,0}) = 2\cos(2\pi k r/5)$, $\rho_k(p_{r,2}) = 0$.
- $F_{20}$ irreps: $\varepsilon_m(p_{r,s}) = i^{ms}$ ($m = 0,1,2,3$; with $\varepsilon_3 = \overline{\varepsilon_1}$ complex-conjugate), and 4D irrep $\psi_4$ ($\psi_4(e)=4$, $\psi_4(p_{r,0})=-1$ for $r\ne 0$, $\psi_4=0$ outside $C_5$).
- $A_5$ irreps: $\mathbf{1}_{A_5}$, $\chi_4$ (4D), $\chi_5$ (5D), and the real-valued $\mathbb{Q}(\sqrt{5})$-Galois-conjugate (and $S_5$-conjugate) 3D pair $\phi_+, \phi_-$ taking values $3, -1, 0, \frac{1\pm\sqrt{5}}{2}, \frac{1\mp\sqrt{5}}{2}$ on $(1^5), (2^2,1), (3,1^2), C_{5a}, C_{5b}$.
- $S_5$ irreps: $(5), (1^5), (4,1), (2,1^3), (3,2), (2^2,1), (3,1^2)$.

### Theorem 3.1 (Exact Zero-Assumption Walled-Brauer SOS Certificates for All 11 Master Cases)

For each of the **11 master irreducible characters** below, `certificates.json` provides an explicit finite list of triples $(B_t, w_t, c_t)$ with **strictly positive exact weights** $w_t$ (in $\mathbb{Q}_{>0}$ or $\mathbb{Q}(\sqrt{5})_{>0}$) and **exact integer / Gaussian-integer / $\mathbb{Z}[\zeta_5]$ vectors** $c_t$ such that the exact polynomial identity
$$\operatorname{per}(A) - d_\chi^H(A) \;\equiv\; \frac{1}{|H|} \sum_{g \in H} \sum_{t=1}^{K} w_t \left\| \sum_{\alpha} c_{t,\alpha} \, v_\alpha^{(B_t)}(U_g) \right\|^2 \;\ge\; 0$$
holds **identically on all 120 permutations $\sigma \in S_5$** (verified with zero floating point by `verify_order5_lieb.py`):

| Master Case | Subgroup $H$ | Exact Field | # Terms $K$ | Highlights |
|---|---|---|---:|---|
| $F_{20}(\varepsilon_0)$ | $F_{20}$ | $\mathbb{Q}$ | **9** | Pure rational vector-norm SOS |
| $F_{20}(\varepsilon_2)$ | $F_{20}$ | $\mathbb{Q}$ | **9** | Pure rational vector-norm SOS |
| $F_{20}(\varepsilon_1)$ | $F_{20}$ | $\mathbb{Q}(i)$ | **10** | Pure Gaussian-rational vector-norm SOS |
| $A_5(\phi_+)$ | $A_5$ | $\mathbb{Q}(\sqrt{5})$ | **7** | Exact $\mathbb{Q}(\sqrt{5})_{>0}$ weights (+ §4 10-line elementary proof) |
| $C_5(\chi_1)$ | $C_5$ | $\mathbb{Q}(\zeta_5)$ | **27** | Exact $\mathbb{Q}(\sqrt{5})_{>0}$ weights (+ §4 5-line elementary proof) |
| $S_5(\det)$ | $S_5$ | $\mathbb{Q}$ | **6** | Pure rational vector-norm SOS |
| $S_5(4,1)$ | $S_5$ | $\mathbb{Q}$ | **1** | Exact 1-term identity: $w = \frac{5}{24}$ on $B_{4,1}^{(1)}(0)$, $c = \mathbf{1}_{24}$ |
| $S_5(2,1^3)$ | $S_5$ | $\mathbb{Q}$ | **6** | Pure rational vector-norm SOS |
| $S_5(3,2)$ | $S_5$ | $\mathbb{Q}$ | **2** | Exact 2-term identity: $\frac{1}{2}$ on $B_{3,2}^{(1)}(0,1)$ ($\mathbf{1}_{12}$) + $\frac{1}{12}$ on $B_{4,1}^{(1)}(0)$ ($\mathbf{1}_{24}$) |
| $S_5(2^2,1)$ | $S_5$ | $\mathbb{Q}$ | **6** | Pure rational vector-norm SOS |
| $S_5(3,1^2)$ | $S_5$ | $\mathbb{Q}$ | **6** | Pure rational vector-norm SOS |

*Explicit closed-form highlights for $S_5(4,1)$ and $S_5(3,2)$:*
$$\operatorname{per}(A) - d_{(4,1)}^{S_5}(A) = \frac{1}{24} \sum_{p=0}^{4} \left\| \sum_{x \ne p} A_{p,x} \sum_{\tau \in S_{[5]\setminus\{p,x\}}} u_{\tau(1)} \otimes u_{\tau(2)} \otimes u_{\tau(3)} \right\|^2 \ge 0,$$
$$\operatorname{per}(A) - d_{(3,2)}^{S_5}(A) = \frac{1}{20} \sum_{\{a,b\}} \left\| \sum_{j \in \{a,b\}} \sum_{x \notin \{a,b\}} A_{j,x} \sum_{(c,d)} u_c \otimes u_d \otimes \overline{u_{\{a,b\}\setminus\{j\}}} \right\|^2 + \frac{1}{60} \sum_{p=0}^{4} \left\| \sum_{x \ne p} A_{p,x} \sum_{\tau} u_{\tau(1)} \otimes u_{\tau(2)} \otimes u_{\tau(3)} \right\|^2 \ge 0.$$

### Theorem 3.2 (Exact Algebraic Implications Covering All Remaining 15 Transitive Characters)

All remaining 15 irreducible characters of $C_5, D_5, F_{20}, A_5, S_5$ follow from exact identities in $\mathbb{C}[S_5]$ (verified identically on all 120 permutations in `verify_order5_lieb.py`):

1. **$S_5(5)$**: $d_{(5)}^{S_5}(A) = \operatorname{per}(A)$ identically.
2. **$A_5(\mathbf{1}), A_5(\chi_4), A_5(\chi_5)$**: Since $S_5 = A_5 \sqcup (01)A_5$,
   $$d_{\mathbf{1}}^{A_5} = \tfrac{1}{2}(\operatorname{per} + \det), \qquad d_{\chi_4}^{A_5} = \tfrac{1}{2}(d_{(4,1)}^{S_5} + d_{(2,1^3)}^{S_5}), \qquad d_{\chi_5}^{A_5} = \tfrac{1}{2}(d_{(3,2)}^{S_5} + d_{(2^2,1)}^{S_5}),$$
   each a convex average of two $S_5$ immanants $\le \operatorname{per}(A)$.
3. **$A_5(\phi_-)$**: $\phi_-$ is the $\mathbb{Q}(\sqrt{5})$-Galois conjugate of the real character $\phi_+$, and conjugation by $(01) \in S_5 \setminus A_5$ swaps $C_{5a} \leftrightarrow C_{5b}$, so $d_{\phi_-}^{A_5}(A) = d_{\phi_+}^{A_5}(P_{(01)} A P_{(01)}^T) \le \operatorname{per}(A)$.
4. **$F_{20}(\varepsilon_3)$**: Since $\varepsilon_3 = \overline{\varepsilon_1}$ (complex conjugation), $d_{\varepsilon_3}^{F_{20}}(A) = d_{\varepsilon_1}^{F_{20}}(A^T) \le \operatorname{per}(A^T) = \operatorname{per}(A)$.
5. **$D_5(\mathbf{1}), D_5(\operatorname{sgn}), C_5(\chi_0)$**:
   $$d_{\mathbf{1}}^{D_5} = \tfrac{1}{2}(d_{\varepsilon_0}^{F_{20}} + d_{\varepsilon_2}^{F_{20}}), \qquad d_{\operatorname{sgn}}^{D_5} = \tfrac{1}{2}(d_{\varepsilon_1}^{F_{20}} + d_{\varepsilon_3}^{F_{20}}), \qquad d_{\chi_0}^{C_5} = \tfrac{1}{2}(d_{\mathbf{1}}^{D_5} + d_{\operatorname{sgn}}^{D_5}).$$
6. **$C_5(\chi_2, \chi_3, \chi_4), D_5(\rho_1, \rho_2), F_{20}(\psi_4)$**: Conjugating by $b^k \in F_{20}$ ($b(x) = 2x \bmod 5$) acts transitively on $\{\chi_1, \chi_2, \chi_4, \chi_3\}$, so all four satisfy $d_{\chi_k}^{C_5}(A) \le \operatorname{per}(A)$. Moreover,
   $$d_{\rho_1}^{D_5} = \tfrac{1}{2}(d_{\chi_1}^{C_5} + d_{\chi_4}^{C_5}), \qquad d_{\rho_2}^{D_5} = \tfrac{1}{2}(d_{\chi_2}^{C_5} + d_{\chi_3}^{C_5}), \qquad d_{\psi_4}^{F_{20}} = \tfrac{1}{2}(d_{\rho_1}^{D_5} + d_{\rho_2}^{D_5}).$$

This completes a **100% self-contained, zero-external-theorem proof** for all 26 irreducible characters of all 5 transitive subgroups of $S_5$. $\square$

---

## 4. Independent Paper-and-Pencil Elementary Proofs for $C_5$ and $A_5(\phi_+)$

As an independent human-readable cross-check (requiring zero computer certificates), both $C_5$ and $A_5(\phi_+)$ admit 10-line elementary proofs. Since scaling $A \mapsto D A D$ ($D > 0$ diagonal) scales both sides by $\prod A_{ii} > 0$ (and if any $A_{ii} = 0$, both sides are $0$), assume $A_{ii} = 1$, so $|A_{ij}| \le 1$.

**Lemma 4.1 (Sharp $3 \times 3$ Permanent Bound).** *For every $3 \times 3$ Hermitian PSD matrix $B$ with $B_{ii} = 1$, letting $s = |B_{12}|^2 + |B_{23}|^2 + |B_{31}|^2$,*
$$\operatorname{per}(B) \;\ge\; 1 + \frac{2}{3} s.$$

*Proof.* Since $\det(B) = 1 - s + 2\operatorname{Re}(B_{12}B_{23}B_{31}) \ge 0$, we have $\operatorname{per}(B) = \det(B) + 2s \ge 2s$.
- If $s \ge \frac{3}{4}$, then $2s = 1 + \frac{2}{3}s + \frac{4}{3}(s - \frac{3}{4}) \ge 1 + \frac{2}{3}s$.
- If $s \le \frac{3}{4}$, AM-GM gives $|B_{12}B_{23}B_{31}| \le (s/3)^{3/2} = \frac{s}{3}\sqrt{s/3} \le \frac{s}{6}$, hence $\operatorname{per}(B) \ge 1 + s - 2|B_{12}B_{23}B_{31}| \ge 1 + \frac{2}{3}s$. $\square$

**Lemma 4.2 (Averaged $3+2$ Lieb Bound).** *For every $5 \times 5$ Hermitian PSD $A$ with $A_{ii} = 1$,*
$$\operatorname{per}(A) \;\ge\; 1 + \frac{3}{10} \sum_{e \in E(K_5)} |A_e|^2 + \frac{2}{15} \sum_{\substack{\{e_1,e_2\} \\ e_1 \cap e_2 = \emptyset}} |A_{e_1}|^2 |A_{e_2}|^2.$$

*Proof.* For each of the 10 partitions $\{0..4\} = T \sqcup e$ ($|T|=3, |e|=2$), Lieb's block inequality (§5.1) and Lemma 4.1 give
$$\operatorname{per}(A) \ge \operatorname{per}(A_T)\operatorname{per}(A_e) \ge \left(1 + \frac{2}{3}\sum_{f \subset T} |A_f|^2\right)(1 + |A_e|^2).$$
Averaging over all 10 partitions: each edge appears once as $e$ and three times inside $T$ (coefficient $(1 + 3\cdot\frac{2}{3})/10 = \frac{3}{10}$), and each of the 15 disjoint edge pairs appears twice (coefficient $2\cdot\frac{2}{3}/10 = \frac{2}{15}$). $\square$

- **Elementary Proof for $C_5(\chi_k)$:** Let $x_i = |A_{i,i+1}|^2$, $y_i = |A_{i,i+2}|^2$ (indices modulo $5$), $z_1 = \prod_i A_{i,i+1}$, $z_2 = \prod_i A_{i,i+2}$. The $15$ vertex-disjoint edge pairs of $K_5$ decompose into the $5$ outer-cycle disjoint pairs $\bigl\{\{i,i+1\},\{i+2,i+3\}\bigr\}$ (weights $x_i x_{i+2}$), the $5$ inner-star disjoint pairs $\bigl\{\{i,i+2\},\{i+1,i+3\}\bigr\}$ (weights $y_i y_{i+1}$), and $5$ mixed disjoint pairs. Since $|z_1|, |z_2| \le 1$, $\prod_i x_i x_{i+2} = |z_1|^4$, and $\prod_i y_i y_{i+1} = |z_2|^4$, AM-GM gives
  $$\frac{3}{10}\sum_{i=0}^4 x_i + \frac{2}{15}\sum_{i=0}^4 x_i x_{i+2} \ge \frac{3}{2}|z_1|^{2/5} + \frac{2}{3}|z_1|^{4/5} \ge \frac{13}{6}|z_1| \ge 2|z_1|,$$
  $$\frac{3}{10}\sum_{i=0}^4 y_i + \frac{2}{15}\sum_{i=0}^4 y_i y_{i+1} \ge \frac{3}{2}|z_2|^{2/5} + \frac{2}{3}|z_2|^{4/5} \ge \frac{13}{6}|z_2| \ge 2|z_2|.$$
  Dropping the 5 nonnegative mixed disjoint pairs in Lemma 4.2 yields $\operatorname{per}(A) \ge 1 + 2|z_1| + 2|z_2| \ge |d_{\chi_k}^{C_5}(A)|$. $\square$

- **Elementary Proof for $A_5(\phi_+)$:** The 24 five-cycles form 6 undirected cycles $C_r^{(a)}$ in $C_{5a}$ (cycle products $z_r$) and 6 undirected cycles $C_r^{(b)}$ in $C_{5b}$ (cycle products $w_r$), so
  $$d_{\phi_+}^{A_5}(A) \le 1 - \frac{1}{3} S_{2,2}(A) + \frac{1+\sqrt{5}}{3} \sum_{r=1}^6 |z_r| + \frac{\sqrt{5}-1}{3} \sum_{r=1}^6 |w_r|.$$
  Subtracting from Lemma 4.2 gives $\frac{3}{10} S_2(A) + \frac{7}{15} S_{2,2}(A)$ to dominate the 12 cycle moduli. By $A_5$-transitivity, every edge lies in $3$ cycles of $C_{5a}$ (and $3$ of $C_{5b}$), and every disjoint edge pair lies in $2$ cycles of $C_{5a}$ (and $2$ of $C_{5b}$). Allocating $p = \frac{1}{10}$ of $S_2$ to $C_{5a}$, $u = \frac{2}{15}$ of $S_{2,2}$ to $C_{5a}$, and $v = \frac{1}{10}$ of $S_{2,2}$ to $C_{5b}$ ($3p = \frac{3}{10}$, $2u + 2v = \frac{7}{15}$) yields by AM-GM on each cycle:
  $$\frac{3}{10} S_2 + \frac{7}{15} S_{2,2} \ge \left(\frac{1}{2} + \frac{2}{3}\right)\sum_{r=1}^6 |z_r| + \frac{1}{2}\sum_{r=1}^6 |w_r| = \frac{7}{6}\sum_{r=1}^6 |z_r| + \frac{1}{2}\sum_{r=1}^6 |w_r|.$$
  Since $\frac{7}{6} > \frac{1+\sqrt{5}}{3}$ and $\frac{1}{2} > \frac{\sqrt{5}-1}{3}$ (both equivalent to $25 > 20$), we obtain $\operatorname{per}(A) \ge d_{\phi_+}^{A_5}(A)$. $\square$

---

## 5. Complete Proof for All 14 Intransitive Subgroups of $S_5$ (52 Characters)

### 5.1 Self-Contained Proof of Lieb's Block Permanent Inequality for $(1,4)$ and $(2,3)$

**Lemma 5.1 (Lieb 1966, self-contained for $n_1 \in \{1, 2\}$).** *For any Hermitian PSD block matrix $A = \begin{pmatrix} B & C \\ C^* & D \end{pmatrix} \succeq 0$ with $B$ of size $n_1 \times n_1$ ($n_1 \in \{1, 2\}$) and $D$ of size $n_2 \times n_2$, we have $\operatorname{per}(A) \ge \operatorname{per}(B)\operatorname{per}(D)$.*

*Proof.* By continuity we may assume $B \succ 0$. Decompose $A = R + (0 \oplus S)$ where $R = \begin{pmatrix} B & C \\ C^* & E \end{pmatrix} \succeq 0$, $E = C^* B^{-1} C \succeq 0$, and $S = D - E \succeq 0$ is the Schur complement. Write $B = V^* V$ ($V = [v_1, \dots, v_{n_1}]$) and $W = (V^*)^{-1} C = [w_1, \dots, w_{n_2}]$, so $R = [V, W]^*[V, W]$ and $E = W^* W$.

By Laplace expansion of the permanent of a sum (since row/col indices of $0 \oplus S$ lie in $\{n_1+1, \dots, n_1+n_2\}$),
$$\operatorname{per}(A) - \operatorname{per}(B)\operatorname{per}(D) = \sum_{m=0}^{n_2} \sum_{|I|=|J|=m} \Big(\operatorname{per}\big(R_{[n_1]\cup I^c,\, [n_1]\cup J^c}\big) - \operatorname{per}(B)\operatorname{per}(E_{I^c, J^c})\Big) \operatorname{per}(S_{I, J}),$$
where $I, J \subseteq \{1, \dots, n_2\}$ and $I^c = \{1,\dots,n_2\} \setminus I$. For each fixed $m$, let $k = n_2 - m$. The matrix $Q^{(m)}_{I, J} := \operatorname{per}(S_{I, J})$ is $\frac{1}{m!}$ times the Gram matrix of the symmetric tensors $\sum_{\pi \in S_m} y_{i_{\pi(1)}} \otimes \dots \otimes y_{i_{\pi(m)}}$ (where $S = Y^* Y$), hence $Q^{(m)} \succeq 0$. By the Schur product theorem, it suffices to show that for every $k = 0, \dots, n_2$, the $\binom{n_2}{k} \times \binom{n_2}{k}$ matrix
$$M^{(k)}_{I^c, J^c} := \operatorname{per}\big(R_{[n_1]\cup I^c,\, [n_1]\cup J^c}\big) - \operatorname{per}(B)\operatorname{per}(E_{I^c, J^c})$$
is Hermitian PSD. For any subset $T \subseteq \{1,\dots,n_2\}$ of size $t$, denote $\psi_T := \sum_{\tau \in S_t} w_{t_{\tau(1)}} \otimes \dots \otimes w_{t_{\tau(t)}} \in (\mathbb{C}^{n_1})^{\otimes t}$, so that $\langle \psi_S, \psi_T \rangle = t! \, \operatorname{per}(E_{S, T})$.

- **Case $n_1 = 1$:** Here $v_1 \in \mathbb{C}$ is a scalar, so $\operatorname{per}(R_{\{1\}\cup I^c, \{1\}\cup J^c}) = (k+1) B_{11} \operatorname{per}(E_{I^c, J^c})$, whence $M^{(k)}_{I^c, J^c} = k B_{11} \operatorname{per}(E_{I^c, J^c}) = \frac{k B_{11}}{k!} \langle \psi_{I^c}, \psi_{J^c} \rangle$, which is Hermitian PSD.

- **Case $n_1 = 2$:** Partition the $(k+2)!$ bijections $\pi: \{1,2\}\cup I^c \to \{1,2\}\cup J^c$ by the number $s \in \{0, 1, 2\}$ of elements of $\{1, 2\}$ mapped into $J^c$:
  - **$s = 0$:** $\pi$ preserves $\{1,2\}$ and $I^c \to J^c$, contributing identically $\operatorname{per}(B)\operatorname{per}(E_{I^c, J^c})$, which cancels the subtracted term.
  - **$s = 1$ (exists for $k \ge 1$):** $\pi$ sends one $a' \in \{1,2\}$ to $j \in J^c$, sends one $i \in I^c$ to $a \in \{1,2\}$, sends $3-a'$ to $3-a$, and bijects $I^c \setminus \{i\} \to J^c \setminus \{j\}$. Defining
    $$\Psi_{I^c} := \sum_{a \in \{1,2\}} \sum_{i \in I^c} \langle v_a, w_i \rangle \left(\overline{v_{3-a}} \otimes \psi_{I^c \setminus \{i\}}\right) \in \overline{\mathbb{C}^2} \otimes (\mathbb{C}^2)^{\otimes (k-1)},$$
    and using $\langle \overline{v_{3-a}}, \overline{v_{3-a'}} \rangle = \langle v_{3-a'}, v_{3-a} \rangle$, we compute
    $$\frac{1}{(k-1)!} \langle \Psi_{I^c}, \Psi_{J^c} \rangle = \sum_{a,a' \in \{1,2\}} \sum_{i \in I^c, j \in J^c} \langle w_i, v_a \rangle \langle v_{a'}, w_j \rangle \langle v_{3-a'}, v_{3-a} \rangle \operatorname{per}(E_{I^c\setminus\{i\}, J^c\setminus\{j\}}),$$
    which equals the exact $s = 1$ contribution to $M^{(k)}_{I^c, J^c}$ and is therefore Hermitian PSD.
  - **$s = 2$ (exists for $k \ge 2$):** $\pi$ maps $\{1,2\}$ onto some $\{j_1 < j_2\} \subseteq J^c$ and some $\{i_1 < i_2\} \subseteq I^c$ onto $\{1,2\}$. Defining
    $$\Omega_{I^c} := \sum_{\{i_1 < i_2\} \subseteq I^c} \operatorname{per}\big([v_1, v_2]^* [w_{i_1}, w_{i_2}]\big) \, \psi_{I^c \setminus \{i_1, i_2\}} \in (\mathbb{C}^2)^{\otimes (k-2)},$$
    and using $\overline{\operatorname{per}([v_1, v_2]^* [w_{i_1}, w_{i_2}])} = \operatorname{per}([w_{i_1}, w_{i_2}]^* [v_1, v_2])$, we compute
    $$\frac{1}{(k-2)!} \langle \Omega_{I^c}, \Omega_{J^c} \rangle = \sum_{\{i_1<i_2\} \subseteq I^c} \sum_{\{j_1<j_2\} \subseteq J^c} \operatorname{per}(R_{\{i_1,i_2\},\{1,2\}}) \operatorname{per}(R_{\{1,2\},\{j_1,j_2\}}) \operatorname{per}(E_{I^c\setminus\{i_1,i_2\}, J^c\setminus\{j_1,j_2\}}),$$
    which equals the exact $s = 2$ contribution to $M^{(k)}_{I^c, J^c}$ and is therefore Hermitian PSD.

Thus $M^{(k)} \succeq 0$ for every $k$, and $\operatorname{per}(A) - \operatorname{per}(B)\operatorname{per}(D) = \sum_m \sum_{I,J} M^{(n_2-m)}_{I^c, J^c} Q^{(m)}_{I, J} \ge 0$. $\square$

### 5.2 Subdirect-Product Reduction Lemma for Orbit-Type $(2,3)$ Subgroups in $S_3 \times S_2$

**Lemma 5.2.** *For every subgroup $H \le S_3 \times S_2$ with orbit partition $(2,3)$ (Classes #10, #11, #15) and every $\chi \in \operatorname{Irr}(H)$, $d_\chi^H(A) \le \operatorname{per}(A)$ follows from order $\le 3$ subgroup permanental dominance and Lemma 5.1.*

*Proof.* Write $A_1 = A_{\{0,1,2\}}$ and $A_2 = A_{\{3,4\}} = \begin{pmatrix} a & b \\ \bar b & c \end{pmatrix} \succeq 0$ (so $ac \ge |b|^2 \ge 0$). Let $\tau = (34)$ be the generator of $S_2$.
- **Case 1 (Direct products, Classes #10 and #15):** $(e, \tau) \in H$, so $H = H_1 \times S_2$ with $H_1 \in \{C_3, S_3\}$. Every $\chi \in \operatorname{Irr}(H)$ factors as $\chi_1 \boxtimes \chi_2$, whence $d_\chi^H(A) = d_{\chi_1}^{H_1}(A_1) \, d_{\chi_2}^{S_2}(A_2)$. Since $d_\psi^K(M) \ge 0$ for every PSD $M$ (Schur 1918), order-3 and order-2 dominance give $d_\chi^H(A) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A)$.
- **Case 2 (Subdirect product, Class #11):** $H = S_3^{\mathrm{diag}} = \{(\sigma, \operatorname{sgn}(\sigma)) : \sigma \in S_3\}$. Here $(e, \tau) \notin H$, the projection $\pi_1: H \xrightarrow{\sim} S_3$ is an isomorphism, and $K := H \cap (S_3 \times \{e\}) = A_3 \times \{e\}$ has index $2$ in $H$. Writing $ac = (ac - |b|^2) + |b|^2$ yields the exact identity
  $$d_\chi^H(A) = (ac - |b|^2) \left[\frac{1}{\chi(1)} \sum_{\sigma \in A_3} \chi(\sigma, e) P_\sigma(A_1)\right] + |b|^2 \, d_{\chi \circ \pi_1^{-1}}^{S_3}(A_1).$$
  Restricting $\chi$ to $A_3$ decomposes $\chi|_{A_3} = \sum_j m_j \psi_j$ ($\sum_j m_j \psi_j(1) = \chi(1)$), so the first bracket is a convex combination of $d_{\psi_j}^{A_3}(A_1) \le \operatorname{per}(A_1)$. The second term satisfies $d_{\chi \circ \pi_1^{-1}}^{S_3}(A_1) \le \operatorname{per}(A_1)$. Since $ac - |b|^2 \ge 0$ and $|b|^2 \ge 0$,
  $$d_\chi^H(A) \le (ac - |b|^2)\operatorname{per}(A_1) + |b|^2 \operatorname{per}(A_1) = ac\operatorname{per}(A_1) \le (ac + |b|^2)\operatorname{per}(A_1) = \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A). \quad \square$$

*(Remark on direct indicator reduction for $S_3^{\mathrm{diag}}$:* Class #11 also follows directly from prior order-$\le 3$ results and Lieb's $(3,2)$ block inequality: setting $\tilde\chi = \chi \circ \pi_1^{-1} \in \operatorname{Irr}(S_3)$ and inserting the subgroup indicator $\mathbf{1}_{S_3^{\mathrm{diag}}}(\sigma,\tau) = \frac{1}{2}(1 + \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau))$ gives $d_\chi^{S_3^{\mathrm{diag}}}(A) = \frac{1}{2}(d_{\tilde\chi}^{S_3}(A_1)\operatorname{per}(A_2) + d_{\tilde\chi\cdot\operatorname{sgn}}^{S_3}(A_1)\det(A_2)) \le \operatorname{per}(A_1)\operatorname{per}(A_2) \le \operatorname{per}(A)$.)

### 5.3 Reduction of All 11 Classes in $S_4 \times S_1$ and Verification of Order $\le 4$

For any $H \le S_4 \times S_1$ (fixing vertex $0$), $d_\chi^H(A) = A_{00} \, d_\chi^{H_1}(A_{\{0\}^c})$. By Lemma 5.1, $\operatorname{per}(A) \ge A_{00} \operatorname{per}(A_{\{0\}^c})$, reducing all 37 characters in these 11 classes to order $\le 4$:

- **Order $\le 3$ (all 4 subgroup classes of $S_3$, 100% self-contained):**
  - $\{e\}$ and $C_2$: $1 \le 1 + |A_{01}|^2$ and $1 - |A_{01}|^2 \le 1 + |A_{01}|^2$.
  - $S_3$: $\operatorname{per}(B) - \det(B) = 2 S_2(B) \ge 0$; $\operatorname{per}(B) - d_{(2,1)}^{S_3}(B) = \frac{1}{2}\sum_{\text{cyc}} \|B_{31} u_2 + B_{32} u_1\|^2 \ge 0$.
  - $C_3(\chi_k)$: with $B_{ii} = 1$, $|B_{12}B_{23}B_{31}| \le (|B_{12}|^2 |B_{23}|^2 |B_{31}|^2)^{1/3} \le \frac{1}{3} S_2(B)$, so $d_{\chi_k}^{C_3}(B) \le 1 + 2|B_{12}B_{23}B_{31}| \le 1 + \frac{2}{3} S_2(B) \le \operatorname{per}(B)$ by Lemma 4.1.

- **Order $4$ (all 11 subgroup classes of $S_4$, 37 irreps):**
  - **6 intransitive classes** reduce via Lemma 5.1 + Lemma 5.2 (for $S_2 \times S_2$ subdirect product $C_2^{\mathrm{diag}} = \langle (01)(23) \rangle$) to order $\le 3$.
  - **$S_4$ (all 5 irreps):** Proved completely from scratch in `certificates.json` via 1-term and 2-term exact rational Walled-Brauer SOS identities:
    - $\operatorname{per} - d_{(3,1)}^{S_4}$: 1 term ($w = \frac{2}{3}$ on $B_{3,1}^{(1)}(0)$, $c = \mathbf{1}_6$).
    - $\operatorname{per} - d_{(2,2)}^{S_4}$: 1 term ($w = \frac{3}{2}$ on $B_{2,2}^{(1)}(0,1)$, $c = \mathbf{1}_4$).
    - $\operatorname{per} - \det$: 2 terms ($\frac{3}{2}$ on $B_{2,2}^{(1)}(0,1)$ with $[1,1,1,1]$ and $[1,-1,-1,1]$).
    - $\operatorname{per} - d_{(2,1,1)}^{S_4}$: 2 terms ($\frac{2}{3}$ on $B_{3,1}^{(1)}(0)$ with $\mathbf{1}_6$, plus $1$ on $B_{2,2}^{(1)}(0,1)$ with $[1,-1,1,-1]$).
  - **$V_4$ and $C_4$ (all 8 irreps):** By AM-GM on 4-cycles ($2|B_{01}B_{12}B_{23}B_{30}| \le |B_{01}|^2|B_{23}|^2 + |B_{12}|^2|B_{30}|^2$), every character of $V_4$ or $C_4$ satisfies $d_\chi^H(B) \le 1 + S_{2,2}(B) = \frac{1}{6}\operatorname{per}(B) + \frac{1}{6}\det(B) + \frac{2}{3} d_{(2,2)}^{S_4}(B) \le \operatorname{per}(B)$ (identity verified on all 24 permutations in `verify_order5_lieb.py`).
  - **$D_4$ (all 5 irreps):** The 2D irrep is the average of $C_4(\chi_1), C_4(\chi_3)$; all 4 linear characters are proved completely from scratch via exact rational Walled-Brauer SOS identities in `certificates.json` (1 term for $D_4(+,+)$, 2 terms for $D_4(-,+)$, 6 terms for $D_4(-,-)$, 7 terms for $D_4(+,-)$).
  - **$A_4$ (4 irreps):** $d_{\mathbf{1}}^{A_4} = \frac{1}{2}(\operatorname{per} + \det)$ and $d_{\chi_3}^{A_4} = \frac{1}{2}(d_{(3,1)}^{S_4} + d_{(2,1,1)}^{S_4})$ follow immediately from $S_4$. The complex-conjugate pair $A_4(\omega), A_4(\bar\omega)$ (the only 2 of the 78 irreducible subgroup characters across the 19 conjugacy classes of $S_5$ not proved from first principles here) reduces via $d_\omega^{A_4 \times S_1}(A) = A_{00} d_\omega^{A_4}(A_{\{0\}^c}) \le A_{00}\operatorname{per}(A_{\{0\}^c}) \le \operatorname{per}(A)$ directly to the order-4 theorem of Siwei Zeng (*The General Subgroup Permanental-Dominance Conjecture in Order Four*, arXiv:2608.21749, August 2026, Lean-4 verified).

*(Remark on the structural contrast between $n=4$ and $n=5$:* At $n=4$, the non-real character $A_4(\omega)$ cannot lie in the Walled-Brauer SOS cone generated by $B_{2,2}^{(2)}, B_{2,2}^{(1)}, B_{3,1}^{(1)}$ by a direct coefficient obstruction: $B_{2,2}^{(2)}$ contains neither transpositions ($T_2$) nor $3$-cycles ($C_3$), whereas in both $B_{2,2}^{(1)}$ and $B_{3,1}^{(1)}$ every diagonal entry is a transposition (contributing $w_t |c_{t,\alpha}|^2$ to $\sum_{\tau \in T_2} \gamma_\tau$), no off-diagonal entry is a transposition, and each row $\alpha$ and column $\beta$ contains exactly two off-diagonal $3$-cycle entries. By the triangle inequality and $|c_{t,\alpha}||c_{t,\beta}| \le \frac{1}{2}(|c_{t,\alpha}|^2 + |c_{t,\beta}|^2)$, every element $\sum_{\sigma \in S_4} \gamma_\sigma P_\sigma$ in this cone satisfies $\frac{1}{2}\sum_{\sigma \in C_3} |\gamma_\sigma| \le \sum_{\tau \in T_2} \gamma_\tau$. For $\operatorname{per} - d_\omega^{A_4}$, however, the left-hand side is $\frac{1}{2}\cdot 8|1-\omega| = 4\sqrt{3}$ while the right-hand side is $6$, contradicting $4\sqrt{3} > 6$. (Moreover, as originally observed by G. D. James (1992; cf. Cheon–Wanless 2005; Wanless 2022; Zeng `arXiv:2608.21749` §1), on the rank-2 matrix $B = J_4 + 2(0 \oplus v v^*)$ with $v = (1, \omega, \omega^2)^T$, $\operatorname{per}(B) - d_\omega^{A_4}(B) = 0$ nontrivially.) By contrast, at $n = 5$, Theorems 3.1 and 3.2 show that $\operatorname{per} - d_\chi^H$ lies inside the degree-5 Walled-Brauer SOS cone generated by $B_{3,2}^{(2)}, B_{3,2}^{(1)}, B_{4,1}^{(1)}$ for **every** transitive subgroup character across $C_5, D_5, F_{20}, A_5, S_5$, with strictly positive exact weights establishing nonnegativity for all complex Hermitian PSD matrices $A \succeq 0$.)

This completes the proof of Lieb's Permanental Dominance Conjecture for all 19 subgroup conjugacy classes and all 78 irreducible subgroup characters of $S_5$. $\blacksquare$

---

## References

1. W. Barrett, H. T. Hall, and R. Loewy, *The cone of class function inequalities for the $4$-by-$4$ positive semidefinite matrices*, Proc. London Math. Soc. (3) **79** (1999), no. 1, 107–130.
2. G.-S. Cheon and I. M. Wanless, *An update on Minc's survey of open problems involving permanents*, Linear Algebra Appl. **403** (2005), 314–342.
3. P. Heyfron, *Immanant dominance orderings for hook partitions*, Linear Multilinear Algebra **24** (1988), no. 1, 65–78.
4. G. D. James, *Immanants*, Linear Multilinear Algebra **32** (1992), no. 3–4, 197–210.
5. N. Jing, Y. Liu, and J. Zhang, *Immanant inequalities and weight spaces*, `arXiv:2508.20382` (2025).
6. Y. Lavi, *A conjecture on the permanent of positive semidefinite matrices*, Hexagon Math preprint `hexagon:2611.00429v1` (Nov 13, 2026), `https://hexagonmath.org/2611.00429v1`.
7. Y. Lavi, *Minc's list of open problems on permanents — Problem 2 (Permanent dominance for degree-one characters)*, online status tracker, `https://yair-lavi.com/mincs-list/problem-2/index.html`.
8. Y. Li, *Lieb's Permanental Dominance Conjecture for Ordinary Immanants through Order Fifteen*, `arXiv:2609.13412` (Sep 2026).
9. E. H. Lieb, *Proofs of some conjectures on permanents*, J. Math. Mech. **16** (1966), no. 2, 127–134.
10. R. Merris, *The permanental dominance conjecture*, in Current Trends in Matrix Theory (R. Grone and F. Uhlig, eds.), North-Holland, New York, 1987, pp. 213–223.
11. R. Merris and W. Watkins, *Inequalities and identities for generalized matrix functions*, Linear Algebra Appl. **64** (1985), 223–242.
12. T. H. Pate, *Partitions, irreducible characters, and inequalities for generalized matrix functions*, Trans. Amer. Math. Soc. **325** (1991), no. 2, 875–894; *Row appending maps, $\Psi$-functions, and immanant inequalities for Hermitian positive semi-definite matrices*, Proc. London Math. Soc. (3) **76** (1998), no. 2, 307–358; *Tensor inequalities, $\xi$-functions and inequalities involving immanants*, Linear Algebra Appl. **295** (1999), 31–59.
13. K. Rodtes, *Some remarks on permanental dominance conjecture*, Adv. Appl. Math. **160** (2024), 102758 (`arXiv:2303.00316`).
14. I. Schur, *Über endliche Gruppen und Hermitesche Formen*, Math. Z. **1** (1918), 184–207.
15. G. W. Soules, *An approach to the permanental-dominance conjecture*, Linear Algebra Appl. **201** (1994), 211–229.
16. R. Tabata, *The values of the generalized matrix functions of $3 \times 3$ matrices*, Hiroshima Math. J. **45** (2015), no. 1, 1–8.
17. I. M. Wanless, *Lieb's permanental dominance conjecture*, in The Physics and Mathematics of Elliott Lieb: The 90th Anniversary, Vol. 2, EMS Press, Berlin, 2022, pp. 501–516 (`arXiv:2202.01867`).
18. S. Zeng, *The General Subgroup Permanental-Dominance Conjecture in Order Four*, `arXiv:2608.21749` (Aug 2026).
19. F. Zhang, *An update on a few permanent conjectures*, Special Matrices **4** (2016), no. 1, 305–316.
