# Proof of Lieb's Permanental Dominance Conjecture in Order Five

## Main Result

**Theorem (Order-5 General Subgroup Permanental Dominance Conjecture).**
*For every subgroup $H \le S_5$ (all $156$ subgroups in $19$ conjugacy classes), every irreducible complex character $\chi \in \operatorname{Irr}(H)$ ($78$ irreducible characters across the $19$ subgroup conjugacy classes, comprising $617$ labelled pairs $(H,\chi)$ in $65$ simultaneous $S_5$-conjugacy orbits), and every $5 \times 5$ complex Hermitian positive semidefinite (PSD) matrix $A \succeq 0$,*
$$d_\chi^H(A) := \frac{1}{\chi(1)} \sum_{\sigma \in H} \chi(\sigma) \prod_{i=0}^{4} A_{i,\sigma(i)} \;\le\; \operatorname{per}(A) := \sum_{\sigma \in S_5} \prod_{i=0}^{4} A_{i,\sigma(i)}.$$

This completely resolves Lieb's General Subgroup Permanental Dominance Conjecture (1966) at order $n = 5$, advancing the general-subgroup frontier beyond $n \le 3$ (R. Tabata, 2015; cf. I. M. Wanless, 2022, `arXiv:2202.01867`) and the August 2026 order-4 resolution of Siwei Zeng (*"The General Subgroup Permanental-Dominance Conjecture in Order Four"*, `arXiv:2608.21749`, Lean-4 verified). While ordinary $S_n$ immanants were already established through $n \le 13$ by T. H. Pate (1999) and through $n \le 15$ by Yinjie Li (`arXiv:2609.13412`, Sep 2026) — alongside recent matrix-class, weight-space, and quadratic-ordinary-immanant results of K. Rodtes (2024, `arXiv:2303.00316`), N. Jing, Y. Liu, & J. Zhang (`arXiv:2508.20382`, Aug 2025), and Y. Lavi (`hexagon:2611.00429v1`, Nov 13, 2026) — those results do not cover proper subgroups $H < S_5$ (and Lavi's public status tracker `https://yair-lavi.com/mincs-list/problem-2/index.html` reports 38 of 45 order-5 degree-1 symmetry cases without a dated complete proof of those 38).

### Known vs. New Breakdown Across All 19 Subgroup Conjugacy Classes ($78$ Subgroup Characters)

Note that $S_5$ itself has $7$ irreducible characters; summing $|\operatorname{Irr}(H)|$ over one representative per conjugacy class yields $78$ irreducible subgroup characters ($617$ labelled pairs $(H,\chi)$ in $65$ simultaneous $S_5$-conjugacy orbits). In particular, Class #11 ($S_3^{\mathrm{diag}} = \ker(\operatorname{sgn}\otimes\operatorname{sgn}) \le S_3 \times S_2$, 3 characters) also follows directly from prior order-$\le 3$ results and Lieb's $(3,2)$ block inequality via its indicator $\frac{1}{2}(1 + \operatorname{sgn}\otimes\operatorname{sgn})$ (and is re-proved self-containedly by Lemma 5.2 in `PROOF.md`).

| Literature Status | Conjugacy Classes of $S_5$ | # Classes | # Chars | Attribution / Contribution |
|:---|:---|---:|---:|:---|
| **Already known ($S_n$ immanants)** | #19 $S_5$ (7 chars) + 3 of 5 chars of #18 $A_5$ ($\mathbf{1}, \chi_4, \chi_5$) | 1 full + 1 partial | 10 | Merris–Watkins (1985), Heyfron (1988), Pate (1991/1998/1999, $n \le 13$), Y. Li (`arXiv:2609.13412`, $n \le 15$). *(Re-proved here via 1–6 term vector-norm SOS.)* |
| **Immediate (Lieb 1966 + order $\le 3$)** | #1 $\{e\}$ (1), #2 $C_2^{\mathrm{t}}$ (2), #3 $C_2^{\mathrm{d}}$ (2), #4 $C_3$ (3), #6 $C_2^2$ (4), #9 $S_3$ (3), #10 $C_3 \times C_2$ (6), #11 $S_3^{\mathrm{diag}}$ (3), #15 $S_3 \times C_2$ (6) | 9 | 30 | Lieb (1966) block inequality + Schur (1918) + R. Tabata (2015); #11 via indicator $\frac{1}{2}(1 + \operatorname{sgn}\otimes\operatorname{sgn})$ (also self-contained via Lemma 5.2). |
| **Immediate (Lieb 1966 + Zeng 2026)** | #5 $V_4$ (4), #7 $C_4$ (4), #12 $D_4$ (5), #14 $A_4$ (4), #17 $S_4$ (5) (inside $S_4 \times S_1$) | 5 | 22 | Lieb (1966) + S. Zeng (`arXiv:2608.21749`, Aug 2026) (with 20/22 also re-proved here via exact rational Walled-Brauer SOS). |
| **Elementary (Lieb 1966 + AM–GM)** | #13 $D_5(\rho_1, \rho_2)$ (2), #16 $F_{20}(\theta_4)$ (1) | partial | 3 | Direct 5-cycle Lieb $(2,2,1)$ / $(2,1,1,1)$ + AM–GM ($\sum_{\sigma\neq e}|\chi(\sigma)|/\chi(1) \le \sqrt{5} < 3$); also certified via our SOS / $C_5$-average framework. |
| **Non-trivial transitive (this work)** | **#8 $C_5$ (5 deg-1), #13 $D_5(\mathbf{1}, \operatorname{sgn})$ (2 deg-1), #16 $F_{20}$ deg-1 (4), #18 $A_5(\phi_+, \phi_-)$ (2)** | **1 full + 3 completed** | **13** | **First complete proof of all 13 remaining transitive proper-subgroup characters**, closing the Order-5 General Subgroup Conjecture. |

Of the $78$ irreducible characters across all $19$ subgroup conjugacy classes of $S_5$, **$76$ of $78$** — including **all $26$ transitive subgroup characters** across $C_5, D_5, F_{20}, A_5, S_5$ and $35$ of $37$ subgroup characters of $S_4$ — are proved from first principles using exact symbolic Walled-Brauer vector-norm sum-of-squares (SOS) certificates and self-contained elementary reductions; only the complex-conjugate pair $A_4(\omega), A_4(\bar\omega)$ in $A_4 \times S_1$ invokes Zeng's order-4 theorem via Lieb's $(1,4)$ block permanent inequality.

---

## Proof Overview

Direct enumeration of the subgroup lattice of $S_5$ (recomputed from scratch in `verify_order5_lieb.py`) partitions all $156$ subgroups into $19$ conjugacy classes supporting $78$ irreducible subgroup characters:

| Family | Conjugacy Classes | Subgroup Characters | Proof Architecture |
|:---|---:|---:|:---|
| **Transitive ($C_5, D_5, F_{20}, A_5, S_5$)** | 5 | 26 | **100% self-contained**: 11 exact Walled-Brauer vector-norm SOS certificates (`certificates.json`, zero floating point) + exact algebraic implications in $\mathbb{C}[S_5]$, plus independent 5- and 10-line elementary proofs for $C_5$ and $A_5(\phi_+)$. |
| **Intransitive in $S_3 \times S_2$** | 3 | 15 | Self-contained proof of Lieb's $(2,3)$ block inequality (Lemma 5.1) + direct product factorization ($C_3 \times C_2$, $S_3 \times C_2$) + self-contained **Subdirect-Product Lemma** (Lemma 5.2) and direct indicator reduction for $S_3^{\mathrm{diag}} \le S_3 \times S_2$. |
| **Intransitive in $S_4 \times S_1$** | 11 | 37 | Self-contained proof of Lieb's $(1,4)$ block inequality reducing to order $\le 4$: 35/37 characters proved from scratch (including 8 exact rational Walled-Brauer SOS certificates for $S_4$ and $D_4$ in `certificates.json`); remaining pair $A_4(\omega), A_4(\bar\omega)$ by Zeng (`arXiv:2608.21749`). |
| **Total** | **19** | **78** | **All 156 subgroups and 78 irreducible subgroup characters of $S_5$ completely proved.** |

### Master Exact Walled-Brauer SOS Certificates ($S_5$ Transitive Core)

For every complex Hermitian PSD matrix $A = U^* U$, each of the 11 master transitive characters satisfies an exact, rank-independent polynomial identity across all $120$ permutations of $S_5$:
$$\operatorname{per}(A) - d_\chi^H(A) \;\equiv\; \frac{1}{|H|} \sum_{g \in H} \sum_{t=1}^{K} w_t \left\| \sum_{\alpha} c_{t,\alpha} \, v_\alpha^{(B_t)}(U_g) \right\|^2 \;\ge\; 0,$$
with strictly positive exact weights $w_t$ and explicit contraction vectors in the partial-transpose walled Brauer sectors $B_{3,2}^{(2)}, B_{3,2}^{(1)}, B_{4,1}^{(1)}$:

| Master Case | Subgroup $H$ | Exact Field | # Terms $K$ | Notes |
|:---|:---|:---|---:|:---|
| `F20_eps0` | $F_{20} = \operatorname{AGL}(1,5)$ | $\mathbb{Q}$ | 9 | Pure rational vector-norm SOS |
| `F20_eps2` | $F_{20} = \operatorname{AGL}(1,5)$ | $\mathbb{Q}$ | 9 | Pure rational vector-norm SOS |
| `F20_eps1` | $F_{20} = \operatorname{AGL}(1,5)$ | $\mathbb{Q}(i)$ | 10 | Pure Gaussian-rational vector-norm SOS |
| `A5_phi+` | $A_5$ | $\mathbb{Q}(\sqrt{5})$ | 7 | Exact $\mathbb{Q}(\sqrt{5})_{>0}$ weights + independent 10-line elementary proof |
| `C5_chi1` | $C_5$ | $\mathbb{Q}(\zeta_5)$ | 27 | Exact $\mathbb{Q}(\sqrt{5})_{>0}$ weights + independent 5-line elementary proof |
| `S5_det` | $S_5$ | $\mathbb{Q}$ | 6 | Pure rational vector-norm SOS |
| `S5_41` | $S_5$ | $\mathbb{Q}$ | 1 | Closed-form 1-term identity ($w = 5/24$ on $B_{4,1}^{(1)}(0)$, $c = \mathbf{1}_{24}$) |
| `S5_2111` | $S_5$ | $\mathbb{Q}$ | 6 | Pure rational vector-norm SOS |
| `S5_32` | $S_5$ | $\mathbb{Q}$ | 2 | Closed-form 2-term identity ($w = 1/2$ on $B_{3,2}^{(1)}(0,1)$ + $w = 1/12$ on $B_{4,1}^{(1)}(0)$) |
| `S5_221` | $S_5$ | $\mathbb{Q}$ | 6 | Pure rational vector-norm SOS |
| `S5_311` | $S_5$ | $\mathbb{Q}$ | 6 | Pure rational vector-norm SOS |

In addition, `certificates.json` contains all **8** exact rational Walled-Brauer SOS certificates covering $S_4$ (1- and 2-term identities) and $D_4$ (1- to 7-term identities), totaling 111 strictly positive weights and 1,512 exact coefficients. Structurally, unlike order $4$ where $A_4(\omega)$ lies outside the degree-4 Walled-Brauer SOS cone generated by $B_{2,2}^{(2)}, B_{2,2}^{(1)}, B_{3,1}^{(1)}$ (via the coefficient obstruction $4\sqrt{3} > 6$ as well as the nontrivial rank-2 equality witness of G. D. James, 1992), every transitive subgroup character of $S_5$ lies inside the degree-5 Walled-Brauer SOS cone with strictly positive exact weights establishing nonnegativity for all $A \succeq 0$.

---

## Files

| File | Purpose |
|:---|:---|
| [`PROOF.md`](PROOF.md) | Complete mathematical proof covering all 19 subgroup conjugacy classes and all 78 irreducible subgroup characters of $S_5$, including the Walled-Brauer SOS formalism, independent elementary proofs for $C_5$ and $A_5(\phi_+)$, self-contained proofs of Lieb's $(1,4)$ and $(2,3)$ block inequalities, the Subdirect-Product Lemma and indicator reduction for $S_3^{\mathrm{diag}}$, and the order-$\le 4$ reductions. |
| [`certificates.json`](certificates.json) | Exact symbolic Carathéodory-compressed Walled-Brauer vector-norm SOS certificates for all 11 master $S_5$ cases and all 8 master $S_4/D_4$ cases (32,518 bytes, zero floating point). |
| [`verify_order5_lieb.py`](verify_order5_lieb.py) | Standalone Python 3 (stdlib-only) zero-floating-point verifier: enumerates the complete subgroup lattices of $S_4$ and $S_5$ from scratch, verifies all 19 exact certificates identically on all $120$ (and $24$) permutations in exact $\mathbb{Q}, \mathbb{Q}(i), \mathbb{Q}(\sqrt{5}), \mathbb{Q}(\zeta_5)$ arithmetic, verifies all algebraic implication identities, and runs an independent Hilbert-space numerical cross-check across ranks $1\text{--}5$. |

---

## Reproduction

```bash
# Zero-dependency exact algebraic verification (Python 3 stdlib only):
python3 verify_order5_lieb.py
```