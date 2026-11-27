# Disproof of Unimodality of Order-Complex $h$-Polynomials of Geometric Lattices

## Headline Result

**Theorem A (Non-Unimodal Order-Complex $h$-Polynomials of Geometric Lattices).**  
*For every rank $r \ge 4$ and every prime power $q$, let $L_{r,q}$ denote either the projective Gabidulin absorption geometric lattice $\mathcal{G}_{r,q} = \mathrm{Gab}_{r,q}$ (Bérczi–Coron–Eur–Li, `arXiv:2610.17135` §4.2, on $\frac{q^{2(r-1)}-1}{q-1} + q^{r-1}$ elements, $E_0 = \frac{(r-1)(3r-4)}{2}$) or our smaller affine Gabidulin absorption counterpart $\mathcal{A}_{r,q}$ (on $q^{2(r-2)} + q^{r-2}$ elements, $E_0 = \frac{3(r-2)(r-1)}{2}$). As $q \to \infty$ over prime powers, the $h$-polynomial $h_{L_{r,q}}(t) = \sum_{j=0}^{r-1} h_j t^j = (1-t)^{r-1} c_{\overline{L_{r,q}}}\!\left(\frac{t}{1-t}\right)$ of the EL-shellable Cohen–Macaulay order complex $\Delta(\overline{L_{r,q}})$ satisfies*
$$h_{r-3} = \frac{(r-3)^2}{2}\,q^{E_0-1} + O(q^{E_0-2}), \qquad h_{r-2} = \frac{7r - 18}{2}\,q^{E_0-1} + O(q^{E_0-2}), \qquad h_{r-1} = q^{E_0} + O(q^{E_0-1}).$$
*Consequently:*
1. ***All ranks $r \ge 11$:** Since $(r-3)^2 - (7r-18) = r^2 - 13r + 27 > 0 \iff r \ge 11$, $h_{L_{r,q}}(t)$ is **strictly non-unimodal** ($h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}$) for every rank $r \ge 11$ and all sufficiently large prime powers $q$, with arbitrarily deep valley $h_{r-2}/h_{r-3} \to \frac{7r-18}{(r-3)^2} = O(1/r)$ and arbitrarily tall final jump $h_{r-1}/h_{r-2} \sim \frac{2q}{7r-18} \to \infty$.*
2. ***Rank $r = 10$ (exact global window):** Both $\mathcal{A}_{10,q}$ and $\mathcal{G}_{10,q}$ have strictly non-unimodal $h_L(t)$ ($h_6 < h_7 > h_8 < h_9$) if and only if $q$ lies in the exact finite set of 16 prime powers $\{27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73\}$ (certified globally for all prime powers $q \ge 2$ via exact $\mathbb{Q}[q]$ Taylor shift at $q = 75$; smallest witness within the two complete families $\{\mathcal{G}_{r,q}, \mathcal{A}_{r,q}\}$: $\mathcal{A}_{10,27}$ with $h_8/h_7 \approx 0.902044$, $h_9/h_8 \approx 1.023914$; smallest prime in these families: $q = 29$; deleting a single auxiliary point from $\mathcal{A}_{10,27}$ still leaves a strict valley on $79{,}766{,}443{,}077{,}154{,}939{,}399{,}841$ elements).*

### Positioning Beyond `arXiv:2610.17135`
- **Athanasiadis & Kalampogia-Evangelinou** (*Combinatorial Theory* 3(1), Paper No. 12, 2023, `arXiv:2205.03796`) conjectured that $c_L(t)$ (equivalently $h_L(t)$) is real-rooted for every geometric lattice $L$; **Brändén & Saud Maia Leite** (*Algebr. Comb.* 9(5), Oct 2026, `arXiv:2508.13810`) proved this for all paving matroids (hence rank $r \le 3$).
- **Nyman & Swartz** (*Discrete Comput. Geom.* 32, 2004, `arXiv:math/0405535`) proved that $\Delta(\bar{L})$ admits a convex ear decomposition and hence that $h_L(t)$ is *strongly flawless* ($h_0 \le \dots \le h_{\lfloor(r-1)/2\rfloor}$ and $h_i \le h_{r-1-i}$), recently extended to arbitrary nested set complexes by **Coron, Ferroni, & Li** (`arXiv:2601.05188`, Jan 2026), leaving the upper half $j > (r-1)/2$ unconstrained — precisely where Theorem A exhibits the strict valley $h_{r-3} > h_{r-2} < h_{r-1}$.
- **Bérczi, Coron, Eur, & Li** (`arXiv:2610.17135`, Oct 2026) disproved real-rootedness and **log-concavity** of Chow, augmented Chow, chain, and $h$-polynomials via hyperplane absorption (§3.2), the odd-$q$ affine packing family $\mathcal{M}_q^{\mathrm{pk}}$ (§4.1), and the projective Gabidulin family $\mathrm{Gab}_{k,q}$ (§4.2, evaluated at $k=4$ in Theorem B(c) and $k=5,6$ LC tables), without addressing $h_L(t)$ unimodality. Our Theorem A settles $h_L(t)$ unimodality negatively, introduces the smaller affine counterpart $\mathcal{A}_{r,q}$, and is accompanied by three structural/frontier theorems:

### Companion Theorems (Proved in `PROOF.md`)
- **Theorem B (Universal Low-Rank Chain-Polynomial Unimodality Barrier):** Double counting $(k+1)c_{k+1}(\bar{L}) \ge 2(r-1-k)c_k(\bar{L})$ proves **$c_{\bar{L}}(t)$ is unimodal for every geometric lattice of rank $r \le 6$** and **$c_L(t) = (1+t)^2 c_{\bar{L}}(t)$ is unimodal for every geometric lattice of rank $r \le 8$**.
- **Theorem C (Strict Log-Concavity of Rank-4 Orientable & Constant-Line-Size Lattices):** Every rank-4 orientable (in particular $\mathbb{R}$-realizable, $\mathbb{Q}$-representable, regular, or graphic) simple matroid satisfies $c_2(\bar{L})^2 > 2 c_1(\bar{L}) c_3(\bar{L})$ via Melchior's inequality ($f_{123} \le 3 f_{23} - 3 W_3$); every constant-line-size rank-4 geometric lattice likewise satisfies $c_2(\bar{L})^2 > 2 c_1(\bar{L}) c_3(\bar{L})$ via Basterfield–Kelly / Greene ($W_1 \le W_3$).
- **Theorem D (Exact Whittle $q$-Lift Multichain Identity & Representable/Graphic Frontier):** Building on the maximal-flag (catenary-data) framework of Bonin–Kung (`arXiv:1510.00682`, *Adv. Appl. Math.* 94, 2018), for any simple $\mathbb{F}_q$-representable matroid $M$ we prove $Z_{L_q(M)}(m) = \sum_{\hat{0} \le G_1 \le \dots \le G_m \le E(M)} (1 + q^{\mathrm{rk}(G_1)} + \dots + q^{\mathrm{rk}(G_m)})$ (factoring termwise under direct sums). Certified **0 failures** in 100% exact integer/rational arithmetic across all $1{,}024$ $n=5$ graphs ($728$ connected rank-4), all $112$ connected rank-5 graphs (chain & Chow), $1{,}708$ rank 6–8 graphs ($1{,}424$ Chow, exact `Fraction` Sturm), all $31{,}232$ rank-4 binary matroids in $\mathrm{PG}(3,2)$ (incl. $840$ bases $B_4$), $2{,}977$ rank-5 binary in $\mathrm{PG}(4,2)$, $2{,}499$ rank-4 ternary in $\mathrm{PG}(3,3)$, Coxeter $A_4$–$H_4$ (over $\mathbb{Q}(\sqrt{5})$), Reye, 3D grids, Matt Larson's $\Theta(1,26,26,26)$ (rank 76; fails Whitney LC at rank 74, unique Whitney peak at rank 39), and seven sampled $\mathbb{F}_q$-representable Whittle lifts $L_q(\Theta(a_1,a_2,a_3,a_4)^{\oplus K})$ up to rank 153 ($q \le 101$, each with a unique Whitney peak, inside the `arXiv:2607.22515` / `arXiv:2608.07342` family).

*(Rank-4 attribution & domain note: On BCEL §4.1's named odd-$q$ uncoalesced domain for $\mathcal{M}_q^{\mathrm{pk}}$, the $c_L$ LC threshold $79/81$ independently confirms `arXiv:2610.17135` Theorem B(b), while our exact calculations from their flag counts give Sturm RR $11/13$ and $c_{\bar{L}}$ LC $61/67$ — evaluating the same formula on even $q$ or coalescing $P$ also passes at $q=64$. On $\mathcal{G}_{4,q}$ (all $q$), $c_L$ LC $79/81$ confirms Theorem B(c), while Sturm RR $11/13$, $c_{\bar{L}}$ LC $64/67$, and the affine family $\mathcal{A}_{4,q}$ ($c_{\bar{L}}$ LC $67/71$) are computed here. At $q=2$, `verify_all.py` checks the coalesced-$P$ 7-spread packing with $W_3 = 477$ and $c_{\bar{L}} = [1, 753, 4650, 4858]$, whereas the uncoalesced 7-spread absorption has $W_3 = 511$ and $c_{\bar{L}} = [1, 787, 4832, 5026]$.)*

---

## Independent Verification Scope

All certifications use **100% exact integer / rational arithmetic (`int` / `Fraction` / `__int128`)** with **zero floating-point reliance**:
- Independently re-run from scratch with zero code reuse during adversarial refereeing: Theorems A–D (including the global rank-10 Taylor shift at $q=75$ for all $j=0..8$), concrete zero-trust matroids $\mathcal{A}_{4,2}$ (20 elements) and $\mathcal{G}_{4,2}$ (71 elements), Table 6.3, Coxeter $H_4$, all $1{,}024$ graphs on $n=5$ ($728$ connected), all $112$ connected graphs on $n=6$ (chain & Chow), and all $31{,}232$ rank-4 subsets of $\mathrm{PG}(3,2)$.
- Code-audited during adversarial refereeing and verified end-to-end by `python3 -W error verify_all.py`: the rank 6–8 graphic sweep ($1{,}708$ chain + $1{,}424$ Chow via exact Python `Fraction` Sturm), $\mathrm{PG}(4,2)$ ($2{,}977$), and $\mathrm{PG}(3,3)$ ($2{,}499$).

---

## Package Contents & Reproduction

| File | Purpose |
|:---|:---|
| `PROOF.md` | Complete, self-contained publication-grade proofs of Lemmas 1–2 and Theorems A–D, exact computational tables, attribution notes, and references. |
| `verify_all.py` | Standalone zero-floating-point master verifier (Python 3 stdlib + `matroid_lab.py` only). Runs Parts 1–4 in ~20 s: concrete matroid axiom cross-checks ($U_{4,6}+2$ cuts, $U_{5,8}+2$ cuts, $\mathcal{A}_{4,2}$, $\mathcal{M}_2^{\mathrm{pk}}$, C++ $\mathcal{G}_{4,2}$), global rank-10 $\mathbb{Q}[q]$ Taylor shift at $q=75$, symbolic $\mathbb{Q}[q]$ check ($r=4..14$), rank-4 Sturm/LC thresholds, Theorems B–D, and all C++20 `__int128` + exact Python `Fraction` Sturm graphic/binary frontier certifications. |
| `matroid_lab.py` | Exact arbitrary-precision `SimpleMatroid` engine, flat-axiom verifier, chain/Chow polynomials, and exact `Fraction` Sturm sequence engine. |
| `verify_gabidulin_concrete.cpp` | Standalone C++20 zero-trust verifier constructing $\mathcal{G}_{4,2}$ (71 elements) from explicit $q$-linearized cosets over $\mathbb{F}_8$ and checking every flat-covering axiom. |
| `hunt_graphic_binary.cpp` | Exact `__int128` C++20 certifier for all $1{,}024$ $n=5$ graphs, all $31{,}232$ rank-4 $\mathrm{PG}(3,2)$ binary matroids, $2{,}977$ $\mathrm{PG}(4,2)$ rank-5, and $2{,}499$ $\mathrm{PG}(3,3)$ rank-4. |
| `exhaust_graphic_r5_r8.cpp` | 64-bit partition-coded C++20 certifier for all $112$ connected rank-5 graphic matroids ($n=6$, exact `__int128` quartic RR + ULC for chain & Chow) and $1{,}708$ rank 6–8 graphs (`--dump-high-rank` for exact `Fraction` Sturm). |
| `test_coxeter_and_realizable.py` | Exact $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{5})$ certification of Coxeter $A_4, D_4, B_4, F_4, H_4$ (60 roots), Reye configuration, and 3D affine grids. |
| `test_whittle_qlift.py` | Exact certification of Theorem D on $L_2(K_4), L_3(U_{3,4}), L_2(\Theta(1,2,2))$ and Whittle $q$-lifts $L_q(\Theta(1,26,26,26)^{\oplus K})$ up to rank 153 ($q \le 101$). |

### How to Run
```bash
python3 -W error verify_all.py
python3 test_coxeter_and_realizable.py
python3 test_whittle_qlift.py
```
