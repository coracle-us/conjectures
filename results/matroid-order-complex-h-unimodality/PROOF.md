# Disproof of Unimodality of Order-Complex $h$-Polynomials of Geometric Lattices & Post-`arXiv:2610.17135` Frontier

**Scope:** Athanasiadis–Kalampogia-Evangelinou Conjecture & Post-October-2026 Chain / Order-Complex $h$-Polynomial Frontier  
**Verification Standard:** 100% exact arbitrary-precision integer / rational (`int` / `Fraction` / `__int128`) arithmetic, zero floating-point reliance for any certification, and zero-trust concrete matroid flat-axiom cross-checks (`python3 -W error verify_all.py`).

---

## 1. Executive Summary & Literature Positioning

For a finite geometric lattice $L$ of rank $r$ with proper part $\bar{L} = L \setminus \{\hat{0}, \hat{1}\}$, let
$$c_{\bar{L}}(t) = \sum_{k=0}^{r-1} c_k(\bar{L})\,t^k, \qquad c_L(t) = (1+t)^2 c_{\bar{L}}(t), \qquad h_L(t) = \sum_{j=0}^{r-1} h_j(L)\,t^j = (1-t)^{r-1} c_{\bar{L}}\!\left(\frac{t}{1-t}\right)$$
denote the proper chain polynomial, the full chain polynomial, and the $h$-polynomial of the $(r-2)$-dimensional Cohen–Macaulay, EL-shellable order complex $\Delta(\bar{L})$ (Björner 1980), where $c_k(\bar{L})$ counts $k$-element chains in $\bar{L}$ (with $c_0 = 1$). Note that $h_j(L) = \sum_{k=0}^{j} (-1)^{j-k}\binom{r-1-k}{j-k} c_k(\bar{L}) > 0$ for all $0 \le j \le r-1$, and $c_{\bar{L}}(t)$ is real-rooted if and only if $c_L(t)$ is real-rooted if and only if $h_L(t)$ is real-rooted.

**Known Frontier (November 2026):**
- **C. A. Athanasiadis & K. Kalampogia-Evangelinou** (*Combinatorial Theory* 3(1), 2023, Paper No. 12, `arXiv:2205.03796`) conjectured that $c_L(t)$ is real-rooted for every geometric lattice $L$ (proving it for partition and subspace lattices).
- **K. Nyman & E. Swartz** (*Discrete Comput. Geom.* 32, 2004, 533–548, `arXiv:math/0405535`) proved that $\Delta(\bar{L})$ admits a convex ear decomposition and hence that $h_L(t)$ is **strongly flawless** ($h_0 \le \dots \le h_{\lfloor(r-1)/2\rfloor}$ and $h_i \le h_{r-1-i}$ for $0 \le i \le \lfloor(r-1)/2\rfloor$), and **B. Coron, L. Ferroni, & S. Li** (*"Structural properties of nested set complexes"*, `arXiv:2601.05188`, Jan 2026) recently extended convex ear decompositions and strong flawlessness to nested set complexes of matroids with arbitrary building sets — leaving the upper half $j > (r-1)/2$ unconstrained.
- **P. Brändén & L. Saud Maia Leite** (*Algebraic Combinatorics* 9(5), Oct 2026, 1405–1424, `arXiv:2508.13810`) proved real-rootedness for all **paving** matroids (hence all geometric lattices of rank $r \le 3$), Dowling lattices, and perfect matroid designs.
- **G. Bérczi, B. Coron, C. Eur, & S. Li** (*"Chow and chain polynomials of matroids are not log-concave"*, `arXiv:2610.17135`, Oct 2026) disproved the general real-rootedness conjecture — and indeed **log-concavity** of Chow, augmented Chow, chain, and $h$-polynomials — by introducing *hyperplane coalescence* and *hyperplane absorption* (§3.2) and applying them to finite geometries, including the odd-$q$ affine packing family $\mathcal{M}_q^{\mathrm{pk}}$ (§4.1) and the **projective Gabidulin family $\mathrm{Gab}_{k,q}$** (§4.2; denoted $\mathcal{G}_{r,q}$ here with $r = k$), which they evaluate at rank $4$ in Theorem B(c) (plus rank $5, 6$ log-concavity data tables). Crucially, `arXiv:2610.17135` addresses **non-log-concavity only** and never examines unimodality of $h_L(t)$ or ranks $r \ge 10$.

**Our Four New Contributions on the Open Post-`arXiv:2610.17135` Frontier:**

1. **Theorem A (Disproof of Unimodality of Order-Complex $h$-Polynomials $h_L(t)$ of Geometric Lattices — Main Result):**  
   Analyzing both the projective Gabidulin absorption family $\mathcal{G}_{r,q} = \mathrm{Gab}_{r,q}$ of Bérczi–Coron–Eur–Li (`arXiv:2610.17135`, §4.2) and our new, smaller **affine Gabidulin absorption counterpart $\mathcal{A}_{r,q}$** (on $q^{2(r-2)}+q^{r-2}$ elements), we derive the complete all-$r \ge 4$ leading asymptotic expansion as $q \to \infty$ over prime powers:
   $$h_{r-3} = \frac{(r-3)^2}{2} q^{E_0-1} + O(q^{E_0-2}), \qquad h_{r-2} = \frac{7r - 18}{2} q^{E_0-1} + O(q^{E_0-2}), \qquad h_{r-1} = q^{E_0} + O(q^{E_0-1}),$$
   with $E_0(\mathcal{G}_{r,q}) = \frac{(r-1)(3r-4)}{2}$ and $E_0(\mathcal{A}_{r,q}) = \frac{3(r-2)(r-1)}{2}$. Since $(r-3)^2 - (7r-18) = r^2 - 13r + 27 > 0 \iff r \ge 11$, **$h_L(t)$ is strictly non-unimodal** ($h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}$ — sitting precisely in the upper half unconstrained by Nyman–Swartz strong flawlessness — with arbitrarily deep valley $h_{r-2}/h_{r-3} \to \frac{7r-18}{(r-3)^2} = O(1/r)$ and arbitrarily tall final jump $h_{r-1}/h_{r-2} \sim \frac{2q}{7r-18}$) for **every rank $r \ge 11$** and all sufficiently large prime powers $q$. Moreover, owing to the exact $q^{E_0-2}$ subleading excess, **both $\mathcal{G}_{10,q}$ and $\mathcal{A}_{10,q}$ are strictly non-unimodal already at rank $r = 10$** over the **exact global set** of 16 prime powers $q \in \{27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73\}$ (certified globally for all prime powers $q \ge 2$ via exact $\mathbb{Q}[q]$ Taylor shift at $q = 75$; smallest witness within the two complete families $\{\mathcal{G}_{r,q}, \mathcal{A}_{r,q}\}$: $\mathcal{A}_{10,27}$ on $27^{16}+27^8$ elements, $h_8/h_7 \approx 0.902044$, $h_9/h_8 \approx 1.023914$; smallest prime in these families: $q = 29$; deleting a single auxiliary point from $\mathcal{A}_{10,27}$ still leaves a strict valley on $79{,}766{,}443{,}077{,}154{,}939{,}399{,}841$ elements).

2. **Theorem B (Universal Low-Rank Unimodality Barrier for Chain Polynomials):**  
   Every finite geometric lattice $L$ of rank $r \ge 2$ satisfies $(k+1)\,c_{k+1}(\bar{L}) \ge 2(r-1-k)\,c_k(\bar{L})$ for $0 \le k \le r-2$. Consequently, **$c_{\bar{L}}(t)$ is unimodal for every geometric lattice of rank $r \le 6$**, and **$c_L(t)$ is unimodal for every geometric lattice of rank $r \le 8$**.

3. **Theorem C (Strict Log-Concavity of Rank-4 Orientable, $\mathbb{R}$-Realizable, and Constant-Line-Size Geometric Lattices):**  
   For every rank-4 simple **orientable** matroid (in particular every rank-4 $\mathbb{R}$-realizable, $\mathbb{Q}$-representable, regular, or graphic matroid), Melchior's inequality ($f_{12}(H) \le 3\ell_H - 3$) yields $c_2(\bar{L})^2 > 2\,c_1(\bar{L})\,c_3(\bar{L})$, proving strict log-concavity of both $c_{\bar{L}}(t)$ and $c_L(t)$. Likewise, every rank-4 geometric lattice with **constant line size** $a \ge 2$ satisfies $c_2(\bar{L})^2 > 2\,c_1(\bar{L})\,c_3(\bar{L})$ via Basterfield–Kelly / Greene ($W_1 \le W_3$). This explains structurally why rank-4 log-concavity counterexamples must be both non-orientable and have variable line sizes.

4. **Theorem D (Exact Whittle $q$-Lift Multichain Identity & Representable/Graphic Frontier):**  
   Building on the maximal-flag (catenary-data) framework of Bonin–Kung (`arXiv:1510.00682`, *Adv. Appl. Math.* 94, 2018), for any simple $\mathbb{F}_q$-representable matroid $M$ the zeta polynomial of Whittle's $q$-lift $L_q(M)$ (Whittle 1989) satisfies
   $$Z_{L_q(M)}(m) = \sum_{\hat{0} \le G_1 \le \dots \le G_m \le E(M)} \left(1 + q^{\mathrm{rk}_M(G_1)} + \dots + q^{\mathrm{rk}_M(G_m)}\right),$$
   which factors termwise under direct sums. Using this identity together with 100% exact `__int128` discriminant and arbitrary-precision `Fraction` Sturm certifications, we certify **0 failures** of real-rootedness / ULC across all $1{,}024$ labeled graphs on $n=5$ ($728$ connected, rank 4), all $112$ unlabeled connected rank-5 graphic matroids ($n=6$, both chain and Chow), $1{,}708$ rank 6–8 graphic matroids ($1{,}424$ Chow), all $31{,}232$ rank-4 binary simple matroids in $\mathrm{PG}(3,2)$ (including the $840$ bases $B_4$), $2{,}977$ rank-5 binary matroids in $\mathrm{PG}(4,2)$, $2{,}499$ rank-4 ternary matroids in $\mathrm{PG}(3,3)$, Coxeter $A_4, D_4, B_4, F_4, H_4$, Reye, 3D grids, Matt Larson's $\Theta(1,26,26,26)$ (rank 76; fails Whitney LC at rank 74, unique Whitney peak at rank 39), and seven sampled $\mathbb{F}_q$-representable Whittle lifts $L_q(\Theta(a_1,a_2,a_3,a_4)^{\oplus K})$ up to rank 153 ($q \le 101$, each with a unique Whitney peak, inside the Divoux–Lowen–Wang / Divoux–Larson–Lowen–Wang family).

**Independent Verification Scope:** Theorems A–D (including the global rank-10 Taylor shift at $q=75$ for all $j=0..8$), the concrete $\mathcal{A}_{4,2}$ and $\mathcal{G}_{4,2}$ matroids, Table 6.3, Coxeter $H_4$, all $1{,}024$ graphs on $n=5$ ($728$ connected), all $112$ connected graphs on $n=6$ (chain & Chow), and all $31{,}232$ rank-4 subsets of $\mathrm{PG}(3,2)$ were independently re-run from scratch with zero code reuse during adversarial refereeing. The rank 6–8 graphic sweep ($1{,}708$ chain + $1{,}424$ Chow, exact `Fraction` Sturm), $\mathrm{PG}(4,2)$ ($2{,}977$), and $\mathrm{PG}(3,3)$ ($2{,}499$) were code-audited and verified end-to-end via `python3 -W error verify_all.py`.

---

## 2. Theorem A: Disproof of Unimodality of Order-Complex $h$-Polynomials $h_L(t)$

### 2.1 Hyperplane Absorption & Gabidulin Families $\mathcal{G}_{r,q}$ (Bérczi–Coron–Eur–Li) and $\mathcal{A}_{r,q}$

Let $r \ge 4$ and let $q$ be any prime power. We recall sequential hyperplane absorption via Crapo modular-cut extensions (Bérczi–Coron–Eur–Li, `arXiv:2610.17135`, §3.2) and give the exact flat-lattice characterization needed for both exact computation and our all-$r$ asymptotic proof.

**Lemma 1 (Sequential Crapo Modular-Cut Absorption).**  
Let $M_0$ be a simple rank-$r$ matroid ($r \ge 3$) on ground set $E_0$, and let $\mathcal{H}_1, \dots, \mathcal{H}_m$ be pairwise disjoint sets of hyperplanes (rank-$(r-1)$ flats) of $M_0$ such that for every $1 \le i \le m$ and every pair of distinct $H, H' \in \mathcal{H}_i$,
$$\mathrm{rk}_{M_0}(H \cap H') \le r - 3.$$
Define inductively $M_i$ on $E_i = E_0 \cup \{p_1, \dots, p_i\}$ ($p_1, \dots, p_m$ distinct new elements) as the Crapo single-element extension of $M_{i-1}$ by $\widetilde{\mathcal{M}}_i = \mathcal{H}_i \cup \{E_{i-1}\}$. Then:
1. For every $1 \le i \le m$, $\widetilde{\mathcal{M}}_i$ is a valid modular cut of $M_{i-1}$, so $M_m$ is a valid simple rank-$r$ matroid on $E_0 \cup P$ ($P = \{p_1, \dots, p_m\}$), independent of the ordering of $\mathcal{H}_1, \dots, \mathcal{H}_m$.
2. The proper flats (rank $0 \le \mathrm{rk} \le r - 1$) of $M_m$ are the disjoint union of:
   - **Type I:** $F \cup S$, where $F \in L(M_0)$ has rank $d \in \{0, \dots, r-2\}$, $S \subseteq P$ has size $s = |S|$ with $d + s \le r - 1$, **excluding** precisely the pairs $(F, \{p_j\})$ with $d = r - 2$, $s = 1$ such that $F \subset H$ for some (necessarily unique) $H \in \mathcal{H}_j$. Each such flat has rank $d + s$, and its lower interval in $L(M_m)$ is $[\hat{0}, F \cup S]_{L(M_m)} \cong [\hat{0}, F]_{L(M_0)} \times 2^S$.
   - **Type II:** $H \in \mathcal{F}_{r-1}(M_0) \setminus \bigcup_{j=1}^m \mathcal{H}_j$, of rank $r - 1$, with lower interval $[\hat{0}, H]_{L(M_0)}$.
   - **Type III:** $H \cup \{p_j\}$ for $1 \le j \le m$ and $H \in \mathcal{H}_j$, of rank $r - 1$. Its proper subflats in $L(M_m)$ are all $F \subsetneq H$ ($\mathrm{rk}(F) \in \{0, \dots, r-2\}$) together with all $F \cup \{p_j\}$ for $F \subsetneq H$ of rank $\mathrm{rk}(F) \in \{0, \dots, r-3\}$.

*Proof.* By induction on $i = 0, \dots, m$. The base case $i = 0$ is trivial. Assume the flat characterization holds for $M_{i-1}$. Since $\mathcal{H}_i$ is disjoint from $\mathcal{H}_1, \dots, \mathcal{H}_{i-1}$, every $H \in \mathcal{H}_i$ is a Type II hyperplane of $M_{i-1}$. Hence $\widetilde{\mathcal{M}}_i = \mathcal{H}_i \cup \{E_{i-1}\}$ is an upper order ideal of $L(M_{i-1})$. For any distinct $H, H' \in \mathcal{H}_i$, their intersection in $L(M_{i-1})$ lies inside $E_0$ and coincides with $H \cap H'$ in $M_0$ (as $M_{i-1}|_{E_0} = M_0$), so $\mathrm{rk}_{M_{i-1}}(H \cap H') \le r - 3 < (r-1)+(r-1) - r = r - 2$. Thus no two distinct hyperplanes in $\mathcal{H}_i$ form a modular pair in $L(M_{i-1})$, proving that $\widetilde{\mathcal{M}}_i$ is a valid modular cut of $M_{i-1}$.

By Crapo's theorem (Oxley, *Matroid Theory*, Prop. 7.2.3), the flats of $M_i = M_{i-1} +_{p_i} \widetilde{\mathcal{M}}_i$ are: (a) $X \cup \{p_i\}$ for $X \in \widetilde{\mathcal{M}}_i$; (b) $X$ for $X \notin \widetilde{\mathcal{M}}_i$; and (c) $X \cup \{p_i\}$ (of rank $\mathrm{rk}(X) + 1$) for $X \notin \widetilde{\mathcal{M}}_i$ that is **not covered** by any element of $\widetilde{\mathcal{M}}_i$.
- Rule (a) replaces every $H \in \mathcal{H}_i$ (Type II) by $H \cup \{p_i\}$ (Type III, rank $r - 1$) and $E_{i-1}$ by $E_i$.
- A proper flat $X \notin \widetilde{\mathcal{M}}_i$ of $M_{i-1}$ is covered by $E_{i-1} \in \widetilde{\mathcal{M}}_i$ iff $\mathrm{rk}(X) = r - 1$ (so no rank-$(r-1)$ flat outside $\widetilde{\mathcal{M}}_i$ acquires $p_i$).
- A proper flat $X$ of rank $\le r - 2$ is covered by some $H \in \mathcal{H}_i$ iff $\mathrm{rk}(X) = r - 2$ and $X \subset H \subseteq E_0$; hence $X$ must have $X \cap P_{i-1} = \emptyset$, i.e., $X = F \in \mathcal{F}_{r-2}(M_0)$ with $F \subset H \in \mathcal{H}_i$ (and $H$ is unique since distinct $H, H' \in \mathcal{H}_i$ intersect in rank $\le r-3$). For these $F$, $F \cup \{p_i\}$ is excluded.
- Every other flat $X = F \cup S$ of rank $d + |S| \le r - 2$ (none of which was excluded at steps $< i$, since exclusions only occur at rank $r - 1$) yields $F \cup (S \cup \{p_i\})$ of rank $d + |S| + 1 \le r - 1$.

Finally, for any valid Type I flat $F \cup S$, every proper subflat has rank $\le r - 2$, so no subflat can be excluded; hence $[\hat{0}, F \cup S] \cong [\hat{0}, F] \times 2^S$. For a Type III flat $H \cup \{p_j\}$, $H$ itself is no longer a flat, and for $F \subsetneq H$ of rank $r - 2$, $F \cup \{p_j\}$ is excluded; all other $F$ and $F \cup \{p_j\}$ with $\mathrm{rk}(F) \le r - 3$ remain flats. $\square$

**Lemma 2 (Projective Gabidulin $\mathcal{G}_{r,q}$ and Affine Gabidulin $\mathcal{A}_{r,q}$ Modular-Cut Families).**
1. **Projective family $\mathcal{G}_{r,q} = \mathrm{Gab}_{r,q}$ (Bérczi–Coron–Eur–Li `arXiv:2610.17135`, §4.2; $r \ge 4$, $n = r - 1 \ge 3$):**  
   Take $M_0 = T_r(\mathrm{PG}(2n - 1, q))$ on $E_0 = \mathbb{P}(\mathbb{F}_{q^n} \oplus \mathbb{F}_{q^n})$ ($|E_0| = \frac{q^{2n}-1}{q-1}$). Let
   $$C = \left\{\sum_{j=0}^{n-2} c_j x^{q^j} : c_0, \dots, c_{n-2} \in \mathbb{F}_{q^n}\right\} \subset \mathrm{End}_{\mathbb{F}_q}(\mathbb{F}_{q^n}).$$
   For each $\alpha \in \mathbb{F}_{q^n}$, let $\mathcal{H}_\alpha = \{H_f : f \in \alpha x^{q^{n-1}} + C\}$, where $H_f = \{(x, f(x)) : x \in \mathbb{F}_{q^n}\}$ is the graph of $f$ (an $n$-dimensional $\mathbb{F}_q$-subspace, hence a hyperplane of $M_0$). Then $\{\mathcal{H}_\alpha\}_{\alpha \in \mathbb{F}_{q^n}}$ consists of $m = q^n$ pairwise disjoint hyperplane families of size $s_{\mathrm{cut}} = q^{n(n-1)}$ each (total $m s_{\mathrm{cut}} = q^{n^2}$ absorbed hyperplanes), and for distinct $H_f, H_g \in \mathcal{H}_\alpha$,
   $$\mathrm{rk}_{M_0}(H_f \cap H_g) = \dim_{\mathbb{F}_q}\ker(f - g) \le n - 2 = r - 3,$$
   because $0 \ne f - g \in C$ is a nonzero polynomial in $\mathbb{F}_{q^n}[x]$ of degree at most $q^{n-2}$, hence has at most $q^{n-2}$ roots in $\mathbb{F}_{q^n}$. Applying Lemma 1 defines the simple rank-$r$ geometric lattice $\mathcal{G}_{r,q}$ on $\frac{q^{2(r-1)}-1}{q-1} + q^{r-1}$ elements.

2. **Affine counterpart $\mathcal{A}_{r,q}$ (new smaller family; $r \ge 4$, $n_{\mathrm{aff}} = r - 2 \ge 2$):**  
   Take $M_0 = T_r(\mathrm{AG}(2n_{\mathrm{aff}}, q))$ on $E_0 = \mathbb{F}_{q^{n_{\mathrm{aff}}}} \oplus \mathbb{F}_{q^{n_{\mathrm{aff}}}}$ ($|E_0| = q^{2n_{\mathrm{aff}}}$), where flats of rank $d \in \{1, \dots, r-1\}$ are $(d-1)$-dimensional affine $\mathbb{F}_q$-subspaces. Let
   $$C_{\mathrm{aff}} = \left\{\sum_{j=0}^{n_{\mathrm{aff}}-2} c_j x^{q^j} : c_j \in \mathbb{F}_{q^{n_{\mathrm{aff}}}}\right\}.$$
   For each $\alpha \in \mathbb{F}_{q^{n_{\mathrm{aff}}}}$, let $\mathcal{H}_\alpha = \{H_{f,b} : f \in \alpha x^{q^{n_{\mathrm{aff}}-1}} + C_{\mathrm{aff}},\, b \in \mathbb{F}_{q^{n_{\mathrm{aff}}}}\}$ where $H_{f,b} = \{(x, f(x) + b) : x \in \mathbb{F}_{q^{n_{\mathrm{aff}}}}\}$. Then $\{\mathcal{H}_\alpha\}$ consists of $m = q^{n_{\mathrm{aff}}}$ pairwise disjoint hyperplane families of size $s_{\mathrm{cut}} = q^{n_{\mathrm{aff}}(n_{\mathrm{aff}}-1)} \cdot q^{n_{\mathrm{aff}}} = q^{n_{\mathrm{aff}}^2}$ (total $m s_{\mathrm{cut}} = q^{n_{\mathrm{aff}}(n_{\mathrm{aff}}+1)}$). For distinct $H_{f,b}, H_{g,b'} \in \mathcal{H}_\alpha$: if $f = g$ then $H_{f,b} \cap H_{g,b'} = \emptyset$ (rank $0$); if $f \ne g$, the intersection is either empty or a coset of $\ker(f-g)$ of affine dimension $\le n_{\mathrm{aff}} - 2$, hence matroid rank $\le (n_{\mathrm{aff}} - 2) + 1 = n_{\mathrm{aff}} - 1 = r - 3$. Applying Lemma 1 defines the simple rank-$r$ geometric lattice $\mathcal{A}_{r,q}$ on $q^{2(r-2)} + q^{r-2}$ elements. $\square$

### 2.2 Exact Closed-Form Multichain Formula (for Exact Integer Computation)

In the setting of Lemma 1, let $\mathcal{H} := \bigsqcup_{j=1}^m \mathcal{H}_j$ be the set of all absorbed hyperplanes (with total size $M := |\mathcal{H}| = \sum_{j=1}^m |\mathcal{H}_j|$) and $\mathcal{U} := \mathcal{F}_{r-1}(M_0) \setminus \mathcal{H}$ the set of unabsorbed hyperplanes. Let $A(t)$ count $t$-element multichains $\hat{0} \le X_1 \le \dots \le X_t < \hat{1}$ in $L(M_m) \setminus \{\hat{1}\}$ ($t \ge 1$, $A(0) = 1$). Let $N_0(d, t)$ be the number of $t$-multichains in $L(M_0)$ ending at a rank-$d$ flat, and for each hyperplane $H \in \mathcal{F}_{r-1}(M_0)$ let $N_H(d, t)$ be the count ending at a rank-$d$ flat inside $[\hat{0}, H]_{L(M_0)}$. Partitioning by the top flat $X_t$ according to Lemma 1(2) yields the unconditional identity (for arbitrary simple $M_0$ and arbitrary cut sizes $|\mathcal{H}_j|$):
$$A(t) = \sum_{d=0}^{r-2} \sum_{s=0}^{r-1-d} N_0(d, t)\binom{m}{s} t^s \;-\; \sum_{H \in \mathcal{H}} N_H(r-2, t)\, t \;+\; \sum_{H \in \mathcal{U}} N_H(r-1, t) \;+\; \sum_{H \in \mathcal{H}} B_H^{\mathrm{abs}}(t),$$
where $B_H^{\mathrm{abs}}(1) = 1$ and, for $t \ge 2$,
$$B_H^{\mathrm{abs}}(t) = B_H^{\mathrm{abs}}(t - 1) + \sum_{d=0}^{r-2} N_H(d, t - 1) + (t - 1)\sum_{d=0}^{r-3} N_H(d, t - 1).$$
(Note that summing $B_{M_0}(F, t)$ over all rank-$(r-2)$ subflats $F \subset H$ equals $N_H(r-2, t)$ identically without assuming ridge-homogeneity; replacing $N_H(r-2, t)$ by a global average $\kappa_H N_0(r-2,t)/W_{r-2}(M_0)$ fails on non-ridge-homogeneous bases such as $M_0 = U_{2,3} \oplus U_{2,3}$ with a singleton cut, where the true count $A(2) = 208$ matches the exact formula above.)

When all hyperplanes $H \in \mathcal{F}_{r-1}(M_0)$ have isomorphic lower intervals, $N_H(d, t)$ and $B_H^{\mathrm{abs}}(t)$ are independent of $H$, and setting $u = W_{r-1}(M_0) - M$ gives
$$A(t) = \sum_{d=0}^{r-2} \sum_{s=0}^{r-1-d} N_0(d, t)\binom{m}{s} t^s \;-\; M\, N_H(r-2, t)\, t \;+\; u\, N_H(r-1, t) \;+\; M\, B_H^{\mathrm{abs}}(t),$$
with $M = m s_{\mathrm{cut}}$ when $|\mathcal{H}_j| = s_{\mathrm{cut}}$ for all $j$. Both $T_r(\mathrm{PG}(D-1,q))$ and $T_r(\mathrm{AG}(D,q))$ are transitive under $\mathrm{GL}_D(\mathbb{F}_q)$ and $\mathrm{AGL}_D(\mathbb{F}_q)$ on flats of every fixed rank $d \in \{1, \dots, r-1\}$, so they satisfy both hyperplane-homogeneity and ridge-homogeneity ($N_H(r-2, t) = \kappa_H N_0(r-2, t) / W_{r-2}(M_0)$). By inclusion–exclusion on multichains not containing $\hat{1}$,
$$c_k(\overline{M_m}) = \sum_{t=0}^{k} (-1)^{k-t} \binom{k}{t} A(t) \qquad (0 \le k \le r - 1).$$
This formula is cross-checked to the last digit against brute-force flat-lattice enumeration on concrete zero-trust matroids (Section 6.1).

### 2.3 Analytic Proof of Theorem A for All Ranks $r \ge 4$

**Theorem A.** *Let $r \ge 4$ and let $L_{r,q}$ denote either $\mathcal{G}_{r,q}$ (with $E_0 = \frac{(r-1)(3r-4)}{2}$) or $\mathcal{A}_{r,q}$ (with $E_0 = \frac{3(r-2)(r-1)}{2}$). Then as $q \to \infty$ over prime powers, the proper chain polynomial and order-complex $h$-polynomial satisfy:*
1. *$c_k(\overline{L_{r,q}}) = O(q^{E_0 - 2})$ for $0 \le k \le r - 4$;*
2. *$c_{r-3}(\overline{L_{r,q}}) = \frac{(r-3)^2}{2} q^{E_0 - 1} + O(q^{E_0 - 2})$;*
3. *$c_{r-2}(\overline{L_{r,q}}) = \frac{r(2r - 5)}{2} q^{E_0 - 1} + O(q^{E_0 - 2})$;*
4. *$c_{r-1}(\overline{L_{r,q}}) = q^{E_0} + O(q^{E_0 - 1})$;*
5. *Consequently,*
   $$h_{r-3}(L_{r,q}) = \frac{(r-3)^2}{2} q^{E_0 - 1} + O(q^{E_0 - 2}), \qquad h_{r-2}(L_{r,q}) = \frac{7r - 18}{2} q^{E_0 - 1} + O(q^{E_0 - 2}), \qquad h_{r-1}(L_{r,q}) = q^{E_0} + O(q^{E_0 - 1}).$$
*In particular, since $(r-3)^2 - (7r-18) = r^2 - 13r + 27 > 0$ for all $r \ge 11$, for **every rank $r \ge 11$** and all sufficiently large prime powers $q$, the order-complex $h$-polynomial $h_{L_{r,q}}(t)$ is strictly non-unimodal with dip $h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}$, valley depth $h_{r-2}/h_{r-3} \to \frac{7r-18}{(r-3)^2} = O(1/r)$, and final jump $h_{r-1}/h_{r-2} \sim \frac{2q}{7r-18} \to \infty$.*

*Proof.* We give the complete strict-chain proof for $\mathcal{G}_{r,q}$ ($n = r - 1 \ge 3$, $D = 2n$, $E_0 = n^2 + \binom{n}{2}$) and note the identical exponent structure for $\mathcal{A}_{r,q}$ at the end.

**Step 1 (Flags in $M_0 = T_r(\mathrm{PG}(2n-1, q))$).**  
For any strict rank sequence $0 < d_1 < \dots < d_a \le n$, the number of strict flags $F_1 < \dots < F_a$ in $M_0$ is $\binom{2n}{d_a}_q \prod_{i=1}^{a-1}\binom{d_{i+1}}{d_i}_q$, which is a monic polynomial in $q$ of degree
$$\Phi(d_1, \dots, d_a) = d_a(2n - d_a) + \sum_{i=1}^{a-1} d_i(d_{i+1} - d_i) = d_a(2n - d_a) + \binom{d_a}{2} - \frac{1}{2}\sum_{u=1}^a \delta_u(\delta_u - 1),$$
where $\delta_1 = d_1$ and $\delta_u = d_u - d_{u-1}$ ($u \ge 2$). Thus the deficit $\Delta(d_1, \dots, d_a) := \frac{1}{2}\sum_{u=1}^a \delta_u(\delta_u - 1) \ge 0$ satisfies:
- $\Delta = 0$ iff $(d_1, \dots, d_a) = (1, 2, \dots, d_a)$ (the complete flag up to $d_a$);
- $\Delta = 1$ iff $(d_1, \dots, d_a)$ omits **precisely one** rank $j \in \{1, \dots, d_a - 1\}$ (either $\delta_1 = 2$ omitting $j=1$, or $\delta_u = 2$ for one $u \ge 2$ omitting $j = d_{u-1}+1$);
- $\Delta \ge 2$ for all other rank sequences.

**Step 2 (Classification of strict chains $\hat{0} < X_1 < \dots < X_k$ in $\overline{\mathcal{G}_{r,q}}$ by top flat $X_k$).**

- **Case A: $X_k = F \cup S$ is Type I ($\mathrm{rk}(F) = d \in \{0, \dots, n-1\}$, $|S| = s \ge 0$, $1 \le d + s \le n$).**  
  - If $d = 0$, the number of choices of $S$ is $\binom{q^n}{s} = O(q^{n^2})$ with $E_0 - n^2 = \binom{n}{2} \ge 3$ (negligible).
  - For $1 \le d \le n - 1$, $\binom{q^n}{s} = \frac{1}{s!} q^{ns}(1 + O(q^{-n}))$ with $n \ge 3$. The maximum $q$-degree of chains ending at $(d, s)$ is
    $$E_{\mathrm{I}}(d, s) = d(2n - d) + \binom{d}{2} + ns = E_0 - \binom{n - d}{2} - n(n - d - s).$$
  - Whenever $d + s \le n - 1$, $E_0 - E_{\mathrm{I}}(d, s) \ge n \ge 3$ (negligible). Thus only Type I hyperplanes ($s = n - d \ge 1$) can reach $q^{E_0}$ or $q^{E_0 - 1}$:
    - **$s \ge 3$ ($d = n - s \le n - 3$):** $\binom{n - d}{2} = \binom{s}{2} \ge 3$, negligible ($O(q^{E_0 - 3})$).
    - **$s = 1$ ($d = n - 1$): Double cancellation via absorption.** Although $E_{\mathrm{I}}(n-1, 1) = E_0$, the number of *valid* (non-excluded) pairs $(F_{n-1}, \{p_\alpha\})$ is
      $$q^n \left[\begin{matrix} 2n \\ n - 1 \end{matrix}\right]_q - q^{n^2}\left[\begin{matrix} n \\ n - 1 \end{matrix}\right]_q = q^{n^2+n-1}\!\left[(1 + q^{-1} + 2q^{-2} + \dots) - (1 + q^{-1} + q^{-2} + \dots)\right] = q^{n^2 + n - 3}(1 + O(q^{-1})),$$
      where we used $\prod_{i=0}^{n-2}\frac{1 - u^{2n-i}}{1 - u^{n-1-i}} = 1 + u + 2u^2 + O(u^3)$ for $n \ge 3$. Multiplying by $q^{\binom{n-1}{2}}$ yields degree $(n^2+n-3)+\binom{n-1}{2} = E_0 - 2$. Thus **all** valid $(n-1, 1)$ Type I flats contribute $O(q^{E_0 - 2})$!
    - **$s = 2$ ($d = n - 2$):** $\binom{2}{2} = 1$, so $E_{\mathrm{I}}(n-2, 2) = E_0 - 1$. The count of choices of $(F_{n-2}, \{a, b\})$ and a complete flag $F_1 < \dots < F_{n-2}$ inside $F_{n-2}$ is $\frac{1}{2} q^{E_0 - 1} + O(q^{E_0 - 2})$ (any non-complete flag drops to $O(q^{E_0 - 2})$). Fixing $F_1 < \dots < F_{n-2}$ and $\{a, b\}$, a strict chain $X_1 < \dots < X_k = F_{n-2} \cup \{a, b\}$ in $\{0, 1, \dots, n-2\} \times 2^{\{a,b\}}$ whose $M_0$-ranks hit all of $\{1, \dots, n-2\}$ has length $k \in \{n-2, n-1, n\}$:
      - **$k = n - 2 = r - 3$:** No repeated $M_0$-ranks, so $X_j = (j, S_j)$ for $j = 1, \dots, n-2$ with $\emptyset \subseteq S_1 \subseteq \dots \subseteq S_{n-2} = \{a, b\}$. Each of $a, b$ independently chooses its first index in $\{1, \dots, n-2\}$, giving $(n-2)^2 = (r-3)^2$ chains. Multiplying by $\frac{1}{2}$ contributes $\frac{(r-3)^2}{2} q^{E_0 - 1}$ to $c_{r-3}$.
      - **$k = n - 1 = r - 2$:** Exactly one extra step: either (i) $X_1 = (0, S_1)$ ($S_1 \ne \emptyset$) followed by $r_j = j - 1$, giving $(n-1)^2 - (n-2)^2 = 2n - 3$ chains; or (ii) one rank $j \in \{1, \dots, n-2\}$ appears twice as $(j, S') < (j, S'')$, giving $(n-1)^2 - (n-2)^2 = 2n - 3$ chains for each of the $n - 2$ choices of $j$. Total: $(1 + (n-2))(2n-3) = (n-1)(2n-3) = (r-2)(2r-5)$ chains. Multiplying by $\frac{1}{2}$ contributes $\frac{(r-2)(2r-5)}{2} q^{E_0 - 1}$ to $c_{r-2}$.
      - **$k = n = r - 1$:** Contributes $O(q^{E_0 - 1})$ to $c_{r-1}$ (subleading to $q^{E_0}$).

- **Case B: $X_k = H$ is Type II (unabsorbed hyperplane of $M_0$).**  
  The number of unabsorbed hyperplanes is $u = \binom{2n}{n}_q - q^{n^2} = q^{n^2 - 1} + O(q^{n^2 - 2})$. Inside $H$, a flag has max degree $\binom{n}{2}$ only for the complete flag ($k = n = r - 1$). Thus Type II contributes $O(q^{E_0 - 1})$ to $c_{r-1}$ and $O(q^{E_0 - 2})$ to all $c_k$ ($k \le r - 2$).

- **Case C: $X_k = H \cup \{p_\alpha\}$ is Type III (absorbed hyperplane, count $q^{n^2}$).**  
  Let the distinct nonzero $M_0$-ranks among $X_1, \dots, X_{k-1}$ be $0 < d_1 < \dots < d_a \le n - 1$. The flag count inside $H$ has degree $\binom{n}{2} - \Delta(d_1, \dots, d_a, n)$.
  - **$\Delta = 0$ ($q^{E_0}$):** $(d_1, \dots, d_a) = (1, 2, \dots, n-1)$. Since $(F_{n-1}, \{p_\alpha\})$ is excluded, $X_{k-1} = F_{n-1}$ cannot contain $p_\alpha$, forcing $X_1, \dots, X_{k-1}$ to all avoid $p_\alpha$. Thus there is a **unique** chain $F_1 < \dots < F_{n-1} < H \cup \{p_\alpha\}$ (length $k = n = r - 1$), giving **$c_{r-1} = q^{E_0} + O(q^{E_0 - 1})$** and $0$ at $q^{E_0}$ for $k \le r - 2$.
  - **$\Delta = 1$ ($q^{E_0 - 1}$):** Exactly one rank $j \in \{1, \dots, n - 1\}$ is omitted:
    - If $j \in \{1, \dots, n - 2\}$ is omitted, then $n - 1$ is present, again forcing all $X_i$ ($i < k$) to avoid $p_\alpha$: each of the $n - 2 = r - 3$ choices of $j$ gives $1$ chain of length $k = n - 1 = r - 2$.
    - If $j = n - 1$ is omitted, $(d_1, \dots, d_a) = (1, \dots, n-2)$ and $p_\alpha$ is allowed. For $k = n - 1 = r - 2$ ($k - 1 = n - 2$ elements below $X_k$), there are no repeated $M_0$-ranks, so the presence of $p_\alpha$ is a weak binary sequence $0 \le b_1 \le \dots \le b_{n-2} \le 1$, giving $(n-2) + 1 = r - 2$ chains (while $k = r - 1$ contributes $O(q^{E_0 - 1})$ to $c_{r-1}$).
  - Total Type III contribution to $c_{r-2}$ at $q^{E_0 - 1}$ is $(r - 3) + (r - 2) = 2r - 5$, and $0$ to $c_k$ for all $k \le r - 3$.

**Step 3 (Combining Cases A, B, C and Passing to $h_L$).**  
Summing gives $c_k = O(q^{E_0 - 2})$ for $k \le r - 4$, $c_{r-3} = \frac{(r-3)^2}{2} q^{E_0 - 1} + O(q^{E_0 - 2})$, $c_{r-2} = \left(\frac{(r-2)(2r-5)}{2} + (2r-5)\right) q^{E_0 - 1} + O(q^{E_0 - 2}) = \frac{r(2r-5)}{2} q^{E_0 - 1} + O(q^{E_0 - 2})$, and $c_{r-1} = q^{E_0} + O(q^{E_0 - 1})$. Applying $h_j = \sum_{k=0}^j (-1)^{j-k}\binom{r-1-k}{j-k} c_k$ yields:
$$h_{r-3} = c_{r-3} + O(q^{E_0 - 2}) = \frac{(r-3)^2}{2} q^{E_0 - 1} + O(q^{E_0 - 2}),$$
$$h_{r-2} = c_{r-2} - 2 c_{r-3} + O(q^{E_0 - 2}) = \frac{r(2r-5) - 2(r-3)^2}{2} q^{E_0 - 1} + O(q^{E_0 - 2}) = \frac{7r - 18}{2} q^{E_0 - 1} + O(q^{E_0 - 2}),$$
$$h_{r-1} = c_{r-1} + O(q^{E_0 - 1}) = q^{E_0} + O(q^{E_0 - 1}).$$
For $\mathcal{A}_{r,q}$ ($n_{\mathrm{aff}} = r - 2 \ge 2$, $D = 2n_{\mathrm{aff}}$), affine flags of dimensions $0 \le a_1 < \dots < a_k \le n_{\mathrm{aff}}$ (ranks $d_i = a_i + 1$) have count $q^{2n_{\mathrm{aff}} - a_1}\binom{2n_{\mathrm{aff}}}{a_k}_q \prod_{i=1}^{k-1}\binom{a_{i+1}}{a_i}_q$, which has maximum degree $E_0^{\mathrm{aff}} = 2n_{\mathrm{aff}} + n_{\mathrm{aff}}^2 + \binom{n_{\mathrm{aff}}}{2} = \frac{3(r-2)(r-1)}{2}$ at the complete flag, exact deficit $1$ for omitting any single rank $j \in \{1, \dots, d-1\}$, Type I exponent ($1 \le d \le r - 2$, $a = d - 1$, $k = r - 1 - d = n_{\mathrm{aff}} - a$)
$$E_{\mathrm{I}}^{\mathrm{aff}}(d, s) = 2n_{\mathrm{aff}} + a(2n_{\mathrm{aff}} - a) + \binom{a}{2} + n_{\mathrm{aff}} s = E_0^{\mathrm{aff}} - \binom{r - 1 - d}{2} - n_{\mathrm{aff}}(r - 1 - d - s)$$
(with $d=0$ having deficit $\binom{r-1}{2} \ge 3$), and the identical double cancellation $q^{n_{\mathrm{aff}}}\cdot q^{n_{\mathrm{aff}}+1}\binom{2n_{\mathrm{aff}}}{n_{\mathrm{aff}}-1}_q - q^{n_{\mathrm{aff}}(n_{\mathrm{aff}}+1)} \cdot q\binom{n_{\mathrm{aff}}}{n_{\mathrm{aff}}-1}_q = O(q^{n_{\mathrm{aff}}^2 + 2n_{\mathrm{aff}} - 2})$ at $(r-2, 1)$. Every combinatorial count is identical, yielding the exact same formulas for $c_k$ and $h_j$ with $E_0 = E_0^{\mathrm{aff}}$. $\square$

---

## 3. Theorem B: Universal Low-Rank Unimodality of Chain Polynomials

**Theorem B.** *For every finite geometric lattice $L$ of rank $r \ge 2$,*
$$(k + 1)\, c_{k+1}(\bar{L}) \ge 2(r - 1 - k)\, c_k(\bar{L}) \qquad (0 \le k \le r - 2).$$
*Consequently:*
1. *$c_{\bar{L}}(t)$ is unimodal for every geometric lattice $L$ of rank $r \le 6$ (any counterexample requires $r \ge 7$).*
2. *$c_L(t) = (1 + t)^2 c_{\bar{L}}(t)$ is unimodal for every geometric lattice $L$ of rank $r \le 8$ (any counterexample requires $r \ge 9$).*

*Proof.* Count pairs $(C, y)$ where $C = (x_1 < \dots < x_k)$ is a $k$-chain in $\bar{L}$ and $y \in \bar{L} \setminus C$ satisfies $C \cup \{y\}$ is a $(k+1)$-chain in $\bar{L}$. Each $(k+1)$-chain yields exactly $k + 1$ such pairs, giving $(k + 1)\, c_{k+1}(\bar{L})$. On the other hand, setting $x_0 = \hat{0}$, $x_{k+1} = \hat{1}$, and $g_i = \mathrm{rk}(x_i) - \mathrm{rk}(x_{i-1}) \ge 1$ ($\sum_{i=1}^{k+1} g_i = r$), each closed interval $[x_{i-1}, x_i]$ is a geometric lattice of rank $g_i$ and therefore contains an isomorphic copy of the Boolean lattice $B_{g_i}$ (generated by the closures of subsets of any basis of atoms of $[x_{i-1}, x_i]$). Hence $|(x_{i-1}, x_i)| \ge 2^{g_i} - 2 \ge 2(g_i - 1)$ for every $g_i \ge 1$. Summing over $i = 1, \dots, k + 1$ gives at least $2\sum_{i=1}^{k+1}(g_i - 1) = 2(r - 1 - k)$ valid choices for $y$ per $k$-chain $C$, proving $(k + 1)\, c_{k+1}(\bar{L}) \ge 2(r - 1 - k)\, c_k(\bar{L})$.

- **Part 1 ($c_{\bar{L}}$ for $r \le 6$):** Whenever $2(r - 1 - k) \ge k + 1 \iff k \le \lfloor \frac{2r-3}{3}\rfloor$, we have $c_k \le c_{k+1}$. For $r \le 6$, $\lfloor \frac{2r-3}{3}\rfloor \ge r - 3$, so $c_0 \le c_1 \le \dots \le c_{r-2}$. A nonnegative sequence of length $r$ that is nondecreasing up to the penultimate term $c_{r-2}$ is automatically unimodal regardless of $c_{r-1}$.
- **Part 2 ($c_L$ for $r \le 8$):** Write $c_L(t) = \sum_{j=0}^{r+1} d_j t^j$ where $d_j = c_j + 2 c_{j-1} + c_{j-2}$ ($c_k = 0$ outside $0 \le k \le r-1$). For $r \le 6$, multiplying a unimodal nonnegative sequence by the log-concave factor $(1+t)^2$ preserves unimodality (Ibragimov 1956).
  - **$r = 7$:** The bound yields $c_0 < c_1 < c_2 < c_3 < c_4$ with $c_3 \ge \frac{8}{3}c_2$, $c_4 \ge \frac{3}{2}c_3$, $c_5 \ge \frac{4}{5}c_4$. Hence $d_0 < \dots < d_4$; also $c_5 \ge \frac{4}{5} \cdot \frac{3}{2} \cdot \frac{8}{3} c_2 = \frac{16}{5} c_2 > c_2$, so $d_5 - d_4 = (c_4 - c_3) + (c_5 - c_2) > 0$. Moreover $d_7 = 2 c_6 + c_5 > c_6 = d_8$. Thus the only conceivable valley is $d_5 > d_6 < d_7$, which requires $c_4 + c_3 > c_6 + c_5$ and $c_6 > c_5 + c_4$; adding these forces $c_3 > 2 c_5$, contradicting $2 c_5 \ge 2 \cdot \frac{4}{5} \cdot \frac{3}{2} c_3 = \frac{12}{5} c_3 > c_3$.
  - **$r = 8$:** The bound yields $c_0 < c_1 < c_2 < c_3 < c_4 < c_5$ with $c_4 \ge 2 c_3$, $c_5 \ge \frac{6}{5} c_4$, $c_6 \ge \frac{2}{3} c_5$. Hence $d_0 < \dots < d_5$; also $c_6 \ge \frac{2}{3} \cdot \frac{6}{5} \cdot 2 c_3 = \frac{8}{5} c_3 > c_3$, so $d_6 - d_5 = (c_5 - c_4) + (c_6 - c_3) > 0$. Moreover $d_8 = 2 c_7 + c_6 > c_7 = d_9$. The only conceivable valley is $d_6 > d_7 < d_8$, which requires $c_5 + c_4 > c_7 + c_6$ and $c_7 > c_6 + c_5$; adding these forces $c_4 > 2 c_6$, contradicting $2 c_6 \ge 2 \cdot \frac{2}{3} \cdot \frac{6}{5} c_4 = \frac{8}{5} c_4 > c_4$. $\square$

---

## 4. Theorem C: Strict Log-Concavity of Rank-4 Orientable & Constant-Line-Size Lattices

**Theorem C.** *Let $L$ be a rank-4 geometric lattice (simple rank-4 matroid $M$). Suppose EITHER:*
1. *$M$ is **orientable** (in particular, $\mathbb{R}$-realizable, $\mathbb{Q}$-representable, regular, or graphic); OR*
2. *Every line (rank-2 flat) of $L$ has the **same size** $a \ge 2$.*

*Then $c_1(\bar{L})^2 > 2 c_0(\bar{L}) c_2(\bar{L})$ and $c_2(\bar{L})^2 > 2 c_1(\bar{L}) c_3(\bar{L})$. In particular, both $c_{\bar{L}}(t)$ and $c_L(t)$ are **strictly log-concave**.*

*Proof.* Let $W_1, W_2, W_3$ be the numbers of points, lines, and planes, and $f_{12}, f_{13}, f_{23}, f_{123}$ the flag counts, so $c_0 = 1$, $c_1 = W_1 + W_2 + W_3$, $c_2 = f_{12} + f_{13} + f_{23}$, $c_3 = f_{123}$. Since $f_{ij} \le W_i W_j$, we always have $c_1^2 > 2(W_1W_2 + W_1W_3 + W_2W_3) \ge 2 c_2 = 2 c_0 c_2$. Set $x = f_{12} > 0$, $y = f_{13} > 0$, $z = f_{23} > 0$.

- **Case 1 ($M$ orientable):** Every point lies in at least $3$ planes (extending $\{p\}$ to a basis $\{p, a, b, c\}$ gives 3 distinct planes $\mathrm{cl}(p,a,b), \mathrm{cl}(p,a,c), \mathrm{cl}(p,b,c)$), so $f_{13} \ge 3 W_1$; every line has $\ge 2$ points, so $f_{12} \ge 2 W_2$; every plane has $\ge 3$ points, so $f_{13} \ge 3 W_3$. Hence $c_1 \le \frac{1}{2} x + \frac{2}{3} y$.
  For each plane $H$, the restriction $M|_H$ is a simple rank-3 orientable matroid. By the Folkman–Lawrence Topological Representation Theorem (1978), $M|_H$ corresponds to a simple essential arrangement of $|H|$ pseudolines in $\mathbb{RP}^2$ (vertices $V = \ell_H$ correspond to lines $\ell \subset H$, each of degree $2|\ell|$). Thus $E = \frac{1}{2}\sum_{\ell \subset H} 2|\ell| = f_{12}(H)$. Since the arrangement is essential (rank 3) and two distinct pseudolines meet in a unique point in $\mathbb{RP}^2$, there are no $1$-gons or $2$-gons, so every face has degree $\ge 3$, giving $3 F \le 2 E$. By Euler's formula on $\mathbb{RP}^2$ ($\chi(\mathbb{RP}^2) = 1$),
  $$1 = V - E + F \le \ell_H - \frac{1}{3} f_{12}(H) \implies f_{12}(H) \le 3\ell_H - 3.$$
  Summing over all planes $H$ gives $c_3 = f_{123} \le 3 f_{23} - 3 W_3 < 3 z$. Therefore $2 c_1 c_3 < 3 x z + 4 y z$, and
  $$c_2^2 - 2 c_1 c_3 > (x + y + z)^2 - (3xz + 4yz) = (x + y - z)^2 + xz > 0.$$

- **Case 2 (Constant line size $a \ge 2$):** We have $x = f_{12} = a W_2$ and $c_3 = f_{123} = a f_{23} = a z$. Every plane contains a line ($a$ points) plus at least one external point, so $y = f_{13} \ge (a+1)W_3 > a W_3$. By Basterfield–Kelly (1968) / Greene (1970), $W_1 \le W_3$, hence $a W_1 \le a W_3 < y$. Thus $c_1 c_3 = (a W_2 + a W_1 + a W_3) z < (x + 2y) z$, giving
  $$c_2^2 - 2 c_1 c_3 > (x + y + z)^2 - (2xz + 4yz) = (x + y - z)^2 + 2xz > 0.$$

Finally, strict log-concavity of $c_{\bar{L}}(t)$ implies strict log-concavity of $c_L(t) = (1+t)^2 c_{\bar{L}}(t)$ since $(1+t)^2$ is strictly log-concave with positive coefficients (Hoggar 1974). $\square$

---

## 5. Theorem D: Exact Whittle $q$-Lift Multichain Identity

Whittle's $q$-lift $L_q(M)$ (G. Whittle, *J. London Math. Soc. (2)* 39(1), 1989, 9–15) was recently used on Matt Larson's generalized theta graphs $\Theta(1, 26, 26, 26)$ by A. Divoux, C. Lowen, & S. Wang (*"Matroid flat counts are not unimodal"*, `arXiv:2607.22515`, Jul 2026) and A. Divoux, M. Larson, C. Lowen, & S. Wang (*"Matroid flat counts can have many peaks"*, `arXiv:2608.07342`, Aug 2026) to disprove Rota's unimodality conjecture for Whitney numbers of the second kind $W_k$ (corresponding to $m = 1$ flat counts). Building on the maximal-flag (catenary-data) framework of J. E. Bonin & J. P. S. Kung (*Adv. Appl. Math.* 94, 2018, 39–70, `arXiv:1510.00682`), we establish an exact multichain identity for $L_q(M)$ across all $m \ge 1$.

**Theorem D.** *Let $M$ be a simple $\mathbb{F}_q$-representable matroid of rank $r$ realized by $\{v_e : e \in E(M)\} \subset \mathbb{F}_q^r$, and let $L_q(M)$ be Whittle's $q$-lift on $E(L_q(M)) = \{e_0\} \cup \{(\lambda, v_e) : \lambda \in \mathbb{F}_q, e \in E(M)\} \subset \mathbb{F}_q \oplus \mathbb{F}_q^r$ ($e_0 = (1, 0)$). Then the zeta polynomial $Z_{L_q(M)}(m)$ counting $m$-multichains $\hat{0} \le F_1 \le \dots \le F_m \le \hat{1}$ in the full lattice $L(L_q(M))$ is*
$$Z_{L_q(M)}(m) = \sum_{j=0}^{m} S_M(m, j; q), \qquad S_M(m, j; q) := \sum_{\hat{0} \le G_1 \le \dots \le G_m \le E(M)} q^{\mathrm{rk}_M(G_j)} \quad (G_0 := \hat{0}).$$
*Moreover, under direct sums $M = M_1 \oplus M_2$, $S_{M_1 \oplus M_2}(m, j; q) = S_{M_1}(m, j; q) \cdot S_{M_2}(m, j; q)$.*

*Proof.* Flats $F$ of $L_q(M)$ split into:
- **Type A ($e_0 \in F$):** $F = \{e_0\} \cup (\mathbb{F}_q \times H)$ for a unique flat $H \in L(M)$ (rank $\mathrm{rk}_M(H)+1$).
- **Type B ($e_0 \notin F$):** The projection $\pi: \mathbb{F}_q \oplus \mathbb{F}_q^r \to \mathbb{F}_q^r$ restricts to an isomorphism $\mathrm{span}(F) \xrightarrow{\sim} W_G = \mathrm{span}\{v_e : e \in G\}$ for a unique flat $G \in L(M)$, so $F = F_{G,\varphi} := \{(\varphi(v_e), v_e) : e \in G\}$ for a unique linear functional $\varphi \in W_G^*$ ($q^{\mathrm{rk}_M(G)}$ choices).

Inclusion holds iff: $F_{G,\varphi} \le F_{G',\varphi'} \iff G \le G'$ and $\varphi'|_{W_G} = \varphi$; $F_{G,\varphi} \le \{e_0\} \cup (\mathbb{F}_q \times H) \iff G \le H$; Type A $\le$ Type A iff $H \le H'$; and never Type A $\le$ Type B. Splitting any $m$-multichain $F_1 \le \dots \le F_m$ by the last index $j \in \{0, \dots, m\}$ with $F_j$ of Type B, the projected multichain $G_1 \le \dots \le G_m$ in $L(M)$ lifts in $1$ way for $j = 0$ and in $q^{\mathrm{rk}_M(G_j)}$ ways for $j \ge 1$ (choosing $\varphi_j \in W_{G_j}^*$ uniquely restricts to $\varphi_1, \dots, \varphi_{j-1}$). Multiplicativity under $M_1 \oplus M_2$ follows directly from $\mathrm{rk}_{M_1 \oplus M_2}(G_j^{(1)} \cup G_j^{(2)}) = \mathrm{rk}_{M_1}(G_j^{(1)}) + \mathrm{rk}_{M_2}(G_j^{(2)})$. $\square$

---

## 6. Exact Computational Certifications

All results in Sections 6.1–6.4 (except Coxeter $H_4$ in `test_coxeter_and_realizable.py` and the full Whittle lift table in `test_whittle_qlift.py`) are reproduced in **~20 seconds** with **zero floating-point reliance** by running `python3 -W error verify_all.py`.

### 6.1 Zero-Trust Concrete Matroid Axiom & Formula Cross-Checks

Every concrete matroid below is constructed explicitly on its ground set, verified against ALL matroid flat axioms from scratch (`verify_axioms()` / C++ flat-covering partition check), and its brute-force chain polynomial matches the closed-form absorption / Whittle formula identically:

| Concrete Matroid | Rank | $|E|$ | $(W_1, W_2, W_3, \dots)$ | Brute-Force $c_{\bar{L}}(t)$ = Formula | Verifier |
|---|---:|---:|---|---|---|
| $U_{4,6} + 2$ disjoint cuts | 4 | 8 | $(8, 28, 44)$ | $[1, 80, 336, 288]$ | `verify_all.py` Part 1 |
| $U_{5,8} + 2$ disjoint cuts | 5 | 10 | $(10, 45, 120, 194)$ | $[1, 369, 3570, 7880, 4800]$ | `verify_all.py` Part 1 |
| **$\mathcal{A}_{4,2}$ (4 affine Gabidulin cosets over $\mathbb{F}_4$)** | 4 | **20** | $(20, 190, 336)$ | $[1, 546, 3276, 3368]$ | `verify_all.py` Part 1 |
| **$q=2$ 7-spread packing (uncoalesced, 35 separate triples)** | 4 | **23** | $(23, 253, 511)$ | $[1, 787, 4832, 5026]$ | Formula + concrete axiom check |
| **$q=2$ 7-spread packing (coalesced $P$, Denniston packing of $\mathrm{PG}(3,2)$)** | 4 | **23** | $(23, 253, 477)$ | $[1, 753, 4650, 4858]$ | `verify_all.py` Part 1 |
| **$\mathcal{G}_{4,2}$ (8 projective Gabidulin cosets over $\mathbb{F}_8$)** | 4 | **71** | $(71, 1183, 4839)$ | $[1, 6093, 50555, 61999]$ | `verify_gabidulin_concrete.cpp` |
| $L_2(K_4)$ (Whittle $2$-lift) | 4 | 13 | — | $[1, 62, 283, 270]$ | `verify_all.py` Part 3 |
| $L_3(U_{3,4})$ (Whittle $3$-lift) | 4 | 13 | — | $[1, 104, 502, 480]$ | `verify_all.py` Part 3 |
| $L_2(\Theta(1,2,2))$ (Whittle $2$-lift) | 4 | 11 | — | $[1, 54, 231, 210]$ | `verify_all.py` Part 3 |

*(Note: At $q = 2$, the 7-spread Denniston packing on $16 + 7 = 23$ elements yields two distinct valid rank-4 geometric lattices: keeping the $\binom{7}{3}=35$ extension-only triples separate gives $W_3 = 511$ and $c_{\bar{L}} = [1, 787, 4832, 5026]$, whereas coalescing those 35 triples into one hyperplane $P$ gives $W_3 = 477$ and $c_{\bar{L}} = [1, 753, 4650, 4858]$, which is the concrete $q=2$ witness verified in `verify_all.py` Part 1.)*

### 6.2 Certified Non-Unimodal Order-Complex $h$-Polynomial Witnesses (Theorem A)

- **Exact Symbolic Verification in $\mathbb{Q}[q]$ ($r = 4..14$):** Verified for **both** $\mathcal{G}_{r,q}$ and $\mathcal{A}_{r,q}$ that $h_{r-3} = \frac{(r-3)^2}{2} q^{E_0-1} + \dots$, $h_{r-2} = \frac{7r-18}{2} q^{E_0-1} + \dots$, $h_{r-1} = q^{E_0} + \dots$. At $r = 10$:
  - $\mathcal{G}_{10,q}$ ($E_0 = 117$): $h_7 = \frac{49}{2} q^{116} + \frac{355}{2} q^{115} + \dots$, $h_8 = 26 q^{116} + 72 q^{115} + \dots$, $h_9 = q^{117} + \dots$.
  - $\mathcal{A}_{10,q}$ ($E_0 = 108$): $h_7 = \frac{49}{2} q^{107} + 153 q^{106} + \dots$, $h_8 = 26 q^{107} + 47 q^{106} + \dots$, $h_9 = q^{108} + \dots$.
- **GLOBAL Rank $r = 10$ Exact Non-Unimodal Prime-Power Set (ALL prime powers $q \ge 2$):**  
  For BOTH $\mathcal{G}_{10,q}$ and $\mathcal{A}_{10,q}$, exact full $\mathbb{Q}[q]$ Taylor expansion at $q = 75$ verifies that every consecutive difference $h_{j+1}(75+u) - h_j(75+u)$ ($j = 0, \dots, 8$) has all strictly positive coefficients, proving $h_0 < h_1 < \dots < h_9$ for **all real $q \ge 75$**. Combined with exact integer checks for all prime powers $q < 75$, the exact global set of non-unimodal prime powers at rank 10 is precisely the 16 prime powers `[27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73]`. Note that $\mathcal{A}_{10,27}$ is minimal strictly within the two complete families $\{\mathcal{G}_{r,q}, \mathcal{A}_{r,q}\}$ (deleting a single auxiliary point from $\mathcal{A}_{10,27}$ still leaves a strict valley $h_6 < h_7 > h_8 < h_9$ on $27^{16}+27^8-1 = 79{,}766{,}443{,}077{,}154{,}939{,}399{,}841$ elements).
- **Rank $r \ge 11$ Prime-Power Thresholds ($q \le 101$, both $\mathcal{G}_{r,q}$ and $\mathcal{A}_{r,q}$):**  
  $r = 11$: all $20$ prime powers $q \ge 31$; $r = 12, 13$: all $18$ prime powers $q \ge 37$; $r = 14$: all $17$ prime powers $q \ge 41$.

| Witness | Rank $r$ | $q$ | Strict Dip | $h_{r-2} / h_{r-3}$ | $h_{r-1} / h_{r-2}$ | Digits of $h_{r-2}$ |
|---|---:|---:|---|---:|---:|---:|
| **$\mathcal{A}_{10,27}$ (smallest in families)** | **10** | **27** | $h_6 < h_7 > h_8 < h_9$ | `0.902044` | `1.023914` | 155 |
| $\mathcal{G}_{10,27}$ | 10 | 27 | $h_6 < h_7 > h_8 < h_9$ | `0.901838` | `1.025673` | 168 |
| $\mathcal{A}_{10,29}$ (smallest prime in fam.) | 10 | 29 | $h_6 < h_7 > h_8 < h_9$ | `0.912101` | `1.101025` | 158 |
| $\mathcal{G}_{10,29}$ | 10 | 29 | $h_6 < h_7 > h_8 < h_9$ | `0.911842` | `1.102764` | 172 |
| $\mathcal{A}_{11,31}$ | 11 | 31 | $h_7 < h_8 > h_9 < h_{10}$ | `0.795498` | `1.037539` | 202 |
| $\mathcal{G}_{11,31}$ | 11 | 31 | $h_7 < h_8 > h_9 < h_{10}$ | `0.795275` | `1.038874` | 217 |
| $\mathcal{G}_{12,37}$ | 12 | 37 | $h_8 < h_9 > h_{10} < h_{11}$ | `0.717034` | `1.110104` | 276 |
| $\mathcal{G}_{13,37}$ | 13 | 37 | $h_9 < h_{10} > h_{11} < h_{12}$ | `0.640462` | `1.003158` | 330 |
| $\mathcal{G}_{14,41}$ | 14 | 41 | $h_{10} < h_{11} > h_{12} < h_{13}$ | `0.586096` | `1.015128` | 399 |
| $\mathcal{G}_{15,53}$ | 15 | 53 | $h_{11} < h_{12} > h_{13} < h_{14}$ | `0.549423` | `1.209261` | 495 |
| $\mathcal{G}_{20,101}$ | 20 | 101 | $h_{16} < h_{17} > h_{18} < h_{19}$ | `0.400493` | `1.648842` | 1067 |

### 6.3 Exact Sharp Rank-4 Sturm Real-Rootedness & Log-Concavity Prime-Power Thresholds

Across prime powers $q \le 101$, the sharp thresholds (matching the asymptotic cubic discriminant $\Delta \sim 9 q^{32} - \frac{1}{2} q^{33}$ and LC ratio $c_2^2/(c_1 c_3) \sim 72/q$) are summarized below. **Domain & Attribution note:** Bérczi–Coron–Eur–Li (`arXiv:2610.17135`, §4.1) define the named affine packing family $\mathcal{M}_q^{\mathrm{pk}}$ (with separate extension-only triples, `coalesce_P=False`) for **odd prime powers $q$**. On that named odd-$q$ domain, the full chain polynomial $c_L(t)$ log-concavity threshold ($q = 79$ pass / $q = 81$ fail) **independently reproduces and confirms** `arXiv:2610.17135` Theorem B(b), while our exact Sturm and log-concavity calculations from their flag counts yield the real-rootedness threshold ($q = 11$ pass / $q = 13$ fail) and the proper chain polynomial $c_{\bar{L}}(t)$ log-concavity threshold **$q = 61$ pass / $q = 67$ fail** (evaluating the same formula on even prime powers or with `coalesce_P=True` also passes at $q = 64$, with identical first fail $q = 67$). Likewise, for $\mathcal{G}_{4,q} = \mathrm{Gab}_{4,q}$ (defined for all prime powers $q$), the $c_L$ LC threshold ($79/81$) confirms Theorem B(c), while the Sturm ($11/13$) and $c_{\bar{L}}(t)$ ($64/67$) thresholds and the affine Gabidulin family $\mathcal{A}_{4,q}$ are computed here.

| Rank-4 Family | Sturm RR: Last / First Fail | $c_{\bar{L}}$ LC: Last / First Fail | $c_L$ LC: Last / First Fail | Status |
|---|---:|---:|---:|---|
| $\mathcal{M}_q^{\mathrm{pk}}$ (odd $q$, uncoalesced) | $q = 11$ / **$q = 13$** | $q = 61$ / **$q = 67$** | $q = 79$ / **$q = 81$** | $c_L$ confirms `2610.17135` Thm B(b); RR & $c_{\bar{L}}$ computed here from their flag counts (even $q=64$ also passes formula) |
| $\mathcal{G}_{4,q} = \mathrm{Gab}_{4,q}$ (all $q$) | $q = 11$ / **$q = 13$** | $q = 64$ / **$q = 67$** | $q = 79$ / **$q = 81$** | $c_L$ confirms `2610.17135` Thm B(c); RR & $c_{\bar{L}}$ computed here from their flag counts |
| **$\mathcal{A}_{4,q}$ (new affine family, all $q$)** | $q = 11$ / **$q = 13$** | $q = 67$ / **$q = 71$** | $q = 79$ / **$q = 81$** | **New family** |

### 6.4 Representable, Graphic, Coxeter, and Whittle $q$-Lift Certification Frontier (100% Exact Arithmetic)

Every single row below is certified with **100% exact integer / rational arithmetic** (exact `__int128` cubic/quartic discriminants & ULC, or exact Python `Fraction` Sturm & `int` ULC — **zero floating-point certifications**):

| Matroid Class | Exact Scope Certified | Exact Invariants Certified | Failures | Source |
|---|---|---|---:|---|
| Graphic $n = 5$ (all ranks $\le 4$) | **ALL** $2^{10} = 1{,}024$ labeled graphs (**$728$ connected, rank 4**; exhaustive) | Exact `__int128` cubic disc RR + ULC (`c_bar`) | **0** | `hunt_graphic_binary.cpp` |
| Graphic rank 5 ($n = 6$) | **ALL** $112$ connected unlabeled simple graphs (exhaustive) | Exact `__int128` quartic `(disc27>0, P<0, D<0)` RR + ULC (`c_bar` & Chow $H_M$) | **0** | `exhaust_graphic_r5_r8.cpp` |
| Graphic ranks 6–8 ($n = 7..9$) | $1{,}708$ connected simple graphs ($1{,}217$ rk-6, $452$ rk-7, $39$ rk-8; $1{,}424$ Chow; 64-bit partitions) | Exact `__int128` ULC + **Exact Python `Fraction` Sturm RR** (`c_bar` & Chow) | **0** | `exhaust_graphic_r5_r8.cpp` + `verify_all.py` |
| Binary rank 4 in $\mathrm{PG}(3,2)$ | **ALL** **$31{,}232$** rank-4 binary simple matroids (incl. $840$ bases $B_4$; exhaustive) | Exact `__int128` cubic disc RR + ULC (`c_bar`) | **0** | `hunt_graphic_binary.cpp` |
| Binary rank 5 / Ternary rank 4 | $2{,}977$ random in $\mathrm{PG}(4,2)$ + $2{,}499$ in $\mathrm{PG}(3,3)$ | Exact `__int128` quartic/cubic RR + ULC (`c_bar`) | **0** | `hunt_graphic_binary.cpp` |
| Coxeter / $\mathbb{Q},\mathbb{R}$ rank 4 | $A_4, D_4, B_4, F_4, H_4$ (60 roots over $\mathbb{Q}(\sqrt{5})$), Reye, $[2]^3, [3]^3, [4]^3$ | Exact `Fraction` Sturm RR + ULC + Melchior $f_{123}/f_{23} \le 2.5352 < 3$ | **0** | `test_coxeter_and_realizable.py` |
| Larson Theta graph | $\Theta(1, 26, 26, 26)$ (rank 76; fails Whitney LC at rk 74, unique Whitney peak at rk 39) | Exact `int` ULC (`c_bar` & `h_L`) | **0** | `test_whittle_qlift.py` |
| Sampled Whittle $q$-lifts | 7 sampled lifts $L_q(\Theta(a_1,a_2,a_3,a_4)^{\oplus K})$ up to rank 153, $q \le 101$ (each with unique Whitney peak; $\mathbb{F}_q$-representable) | Exact `int` ULC (`c_bar` & `h_L`) | **0** | `test_whittle_qlift.py` |

---

## 7. Remaining Open Frontier & Structural Barriers

1. **Unimodality of $c_{\bar{L}}(t)$ ($r \ge 7$) and $c_L(t)$ ($r \ge 9$):** Remains open. By Theorem B, no counterexample exists for $r \le 6$ ($c_{\bar{L}}$) or $r \le 8$ ($c_L$). In $\mathcal{G}_{r,q}$ and $\mathcal{A}_{r,q}$, Theorem A gives $c_{r-3} < c_{r-2} < c_{r-1}$ asymptotically as $q \to \infty$ (whereas the $-2 c_{r-3}$ subtraction in $h_{r-2} = c_{r-2} - 2 c_{r-3} + \dots$ exposes the valley in $h_L$; at small $q$, $c_{\bar{L}}$ can peak before the top rank, e.g., $c_{\bar{L}}(\mathcal{A}_{5,2}) = [1, 128266, 2339756, 7052488, 5252688]$). Attempting to create a valley directly in $c_{\bar{L}}$ via $t$-fold MDS absorption (placing $t$ auxiliary points per hyperplane to push the $(d, s)$ mass to $s = t + 1$) hits a Singleton-type information-theoretic barrier: requiring $|S_H| \le t$ bounds the number of absorbed points by $K \le t q^M$, whereas balancing $s = t + 1$ against $s = 0$ demands $K \sim q^{M + t/2} \gg q^M$.
2. **Real-rootedness & Log-Concavity of Representable / Graphic Chain Polynomials ($r \ge 5$):** Remains open. Theorem C proves strict log-concavity for all rank-4 orientable ($\mathbb{R}$-realizable, graphic, regular) matroids, and our exact searches up to rank 153 found zero real-rootedness or ULC failures among graphic, binary, ternary, Coxeter, and Whittle $q$-lift representable matroids.

---

## 8. References

- C. A. Athanasiadis & K. Kalampogia-Evangelinou, *Chain enumeration, partition lattices and polynomials with only real roots*, Combinatorial Theory 3(1) (2023), Paper No. 12, `arXiv:2205.03796`.
- J. G. Basterfield & L. M. Kelly, *A characterization of sets of $n$ points which determine $n$ hyperplanes*, Math. Proc. Cambridge Philos. Soc. 64 (1968), 585–588.
- G. Bérczi, B. Coron, C. Eur, & S. Li, *Chow and chain polynomials of matroids are not log-concave*, `arXiv:2610.17135` (Oct 2026).
- A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260 (1980), 159–183.
- J. E. Bonin & J. P. S. Kung, *The $\mathcal{G}$-invariant and catenary data of a matroid*, Adv. Appl. Math. 94 (2018), 39–70, `arXiv:1510.00682`.
- P. Brändén & L. Saud Maia Leite, *On chain polynomials of geometric lattices*, Algebraic Combinatorics 9(5) (2026), 1405–1424, `arXiv:2508.13810`.
- B. Coron, L. Ferroni, & S. Li, *Structural properties of nested set complexes*, `arXiv:2601.05188` (Jan 2026).
- A. Divoux, C. Lowen, & S. Wang, *Matroid flat counts are not unimodal*, `arXiv:2607.22515` (Jul 2026); A. Divoux, M. Larson, C. Lowen, & S. Wang, *Matroid flat counts can have many peaks*, `arXiv:2608.07342` (Aug 2026).
- J. Folkman & J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
- C. Greene, *A rank inequality for geometric lattices*, J. Combin. Theory 9 (1970), 357–364.
- S. G. Hoggar, *Chromatic polynomials and logarithmic concavity*, J. Combin. Theory Ser. B 16 (1974), 248–254.
- E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Math. 5 (1941), 461–475.
- K. Nyman & E. Swartz, *Inequalities for the $h$- and flag $h$-vectors of geometric lattices*, Discrete Comput. Geom. 32 (2004), 533–548, `arXiv:math/0405535`.
- J. Oxley, *Matroid Theory* (2nd ed.), Oxford University Press (2011).
- G. Whittle, *$q$-Lifts of tangential $k$-blocks*, J. London Math. Soc. (2) 39(1) (1989), 9–15.
