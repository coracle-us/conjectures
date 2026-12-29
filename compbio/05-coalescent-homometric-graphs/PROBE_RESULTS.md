# Problem #5 — Homometric Collisions & Non-Monotone Read-Span Phase Transitions in $\delta$-Coalescent Interval De Bruijn Graphs

## Executive Summary & Main Theorems

We establish a complete, exact discrete-mathematical and algorithmic characterization of noiseless physical genome-map assembly uniqueness and partial-digest homometricity under finite spatial resolution ($\delta$-coalescence), verified across **12,003 C++20 exhaustive backtracking tests (0 mismatches)**, an **independent zero-code-reuse Python `Fraction` verifier** (`verify_coalescent_assembly.py`), and a **self-contained zero-Mathlib Lean 4.33.1 formalization** (`CoalescentAssembly.lean`, 0 unfinished proofs, 0 unverified evaluations).

| Result | Mathematical Statement | Computational & Formal Anchors |
| :--- | :--- | :--- |
| **Theorem 0** *(Window–Sub-Barcode Duality)* | For circular colored interval maps of circumference $L$ (or linear maps padded by an exterior sentinel gap $\infty$) and any $W > 0$, continuous sliding-window Lebesgue-measure spectrum equality $\mathcal{S}_W^{\text{win,open}}(G_1) = \mathcal{S}_W^{\text{win,open}}(G_2)$ holds iff $L(G_1) = L(G_2)$ and $\mathcal{S}_{<W}^{\text{clip}}(G_1) = \mathcal{S}_{<W}^{\text{clip}}(G_2)$ (and $\le W$ for closed windows). | `[COMPUTED: verify_coalescent_assembly.py#check_1_window_subbarcode_duality]` |
| **Theorem A.3** *(Exact Unoriented Colored Interval Ukkonen Theorem)* | A rational colored linear interval map $M = (C_1, \Delta_1, \dots, \Delta_{m-1}, C_m)$ is uniquely reconstructible (up to global reversal) from its span-$W$ unoriented sub-barcode multiset $\mathcal{S}_{\le W}^{\text{clip}}(M)$ iff $W \ge W^*(M)$, where $W^*(M) \in \mathbb{Q}_{\ge 0}$ is the maximum over $\max_i \Delta_i$, all non-trivial **Move I** ($\kappa$-inversions across disjoint inverted repeats $(R, \operatorname{rev}(R))$ of extended continuous length $\min(\Delta_{L,1}, \Delta_{R,2}) + \operatorname{span}(R) + \min(\Delta_{R,1}, \Delta_{L,2})$), and all non-trivial **Move II** (continuous-coordinate interleaved or shared-anchor direct transpositions) on $M_{\text{circ}} = (M, \infty)$. Computed in $O(m^4)$ exact rational arithmetic. | **12,003 / 12,003** exact matches (`src/probe_a_ukkonen.cpp`); `[COMPUTED: verify_coalescent_assembly.py#check_2_probe_a_ukkonen_and_negative_evidence]`; Lean Theorem 1 (`CoalescentAssembly.lean:690`) |
| **Proposition A.4** *(Negative-Evidence Resolution)* | $W^*(M)$ need *not* belong to the set of contiguous sub-barcode spans of $M$: the *absence* of a span-$W$ sub-barcode in $\mathcal{S}_{\le W}^{\text{clip}}(M)$ eliminates isomers $M'$ that would contain one. Minimal 4-site witness: $M = (1 \xrightarrow{3} 3 \xrightarrow{2} 2 \xrightarrow{1} 3)$ has sub-barcode spans $\{1, 2, 3, 5, 6\}$ yet $W^*(M) = 4$. | `[COMPUTED: verify_coalescent_assembly.py#check_2_probe_a_ukkonen_and_negative_evidence]` |
| **Theorem B.1 & B.2** *(Oscillatory & Arbitrary Phase-Sequence Non-Monotonicity of $W^*(G, \delta)$)* | Increasing coalescence threshold $\delta_1 < \delta_2$ can cause **arbitrarily large upward jumps** (*Coalescence Repeat Explosion*) **and arbitrarily large downward drops** (*Repeat Shattering* and *Core-Symmetrization Repeat Annihilation*) in $W^*(G, \delta)$, even for **1-color** chromosomes under **reversal-symmetric Centroid Single-Linkage Coalescence** (as well as Left-Anchor, Gap-Deletion, and Span-Aware coalescence), including starting directly at $\delta_1 = 0$ and realizing any finite sequence $(\sigma_0, \dots, \sigma_K) \in \{\text{LOW}, \text{HIGH}\}^{K+1}$. | Explicit 63-site 1-color 4-phase oscillator ($12{,}805 \to 61{,}950 \to 13{,}900 \to 61{,}950\text{ bp}$, `src/probe_b_nonmonotone.cpp`); Lean Witnesses A & B (`CoalescentAssembly.lean:728-800`); `[COMPUTED: verify_coalescent_assembly.py#check_3_probe_b_oscillation_and_lean_witnesses]` |
| **Theorem C.1–C.3** *($\delta$-Coalescent / $\delta$-Quantized Homometric Sets & Multicolor Factorization)* | (1) Every non-monochromatic 2-coloring (**62/62 = 100%**) eliminates all $n = 6, d \le 13$ Rosenblatt–Seymour homometric pairs because $F_{A_6}(z) = (1+z^2)(1+z+z^4)(1-z^3+z^5)$ requires a virtual negative monomial; however, **prime $n = 7, d = 12$** admits 2-color homometric collisions via cyclotomic factors paired with reciprocal non-cyclotomic virtual factors $(1-z^2+z^3)$ and $(1-z+z^3)$, and $n = 9, d = 11$ admits 3-color Minkowski-sum collisions. (2) At $\delta = 2$, non-congruent $7 \to 6$ Left-Anchor collisions start at exact raw diameter $d = 22$, whereas **$7 \to 6$ Centroid collisions are impossible at all diameters** (Lemma C.1), with minimal equal-size Centroid collision occurring at **$8 \to 6, d = 22$**. (3) $\delta$-Quantized Partial Digest ($\lfloor \Delta / 2 \rfloor$, all gaps $\ge 2$) breaks the classical $n = 6$ barrier down to **$n = 3$ and $n = 4, d = 7$**. | `src/probe_c_homometric.cpp`, `src/probe_bc_deep.cpp`; Lean Witness C (`CoalescentAssembly.lean:820-861`); `[COMPUTED: verify_coalescent_assembly.py#check_4_probe_c_homometric_and_2color]` |

---

## Lemma Dependency DAG & Contract Table

| Node ID | Lemma / Theorem | Hypotheses (Inputs) | Conclusion (Outputs) | Verification Layer |
| :--- | :--- | :--- | :--- | :--- |
| **L0** | Inclusion–Exclusion Window Duality | Circular colored maps $G_1, G_2$, $W > 0$ | $\mathcal{S}_W^{\text{win,open}}(G_1) = \mathcal{S}_W^{\text{win,open}}(G_2) \iff L_1 = L_2 \land \mathcal{S}_{<W}^{\text{clip}}(G_1) = \mathcal{S}_{<W}^{\text{clip}}(G_2)$ | Analytic + `verify_coalescent_assembly.py#check_1` |
| **L1** | Universal Palindrome Cancellation | Lists $U, Z \in \Sigma^*$ with $|Z| > 0$, $U \mathbin{++} Z = Z^{\text{rev}} \mathbin{++} U$ | $U^{\text{rev}} = U$ (hence $X \mathbin{++} U \mathbin{++} Z = Z^{\text{rev}} \mathbin{++} U \mathbin{++} X^{\text{rev}} \land X \ne Z^{\text{rev}} \implies U^{\text{rev}} = U$) | Lean 4 (`append_eq_rev_append_imp_pal`, `flank_eq_rev_flank_imp_pal`) |
| **L2** | Unoriented Inverted-Repeat Flip Theorem | $X, R, Y, Z \in \Sigma^*$, $k \le |R| + 1$, $Y \ne Y^{\text{rev}}$, $X \ne Z^{\text{rev}}$ (arbitrary $\|X\|, \|Z\|$) | $G_1 = X R Y R^{\text{rev}} Z$ and $G_2 = X R Y^{\text{rev}} R^{\text{rev}} Z$ satisfy $\mathcal{S}_k(G_1) = \mathcal{S}_k(G_2)$ and $G_1 \notin \{G_2, G_2^{\text{rev}}\}$ | Lean 4 (`unoriented_inverted_repeat_flip_theorem`, `0 sorry`) |
| **L3** | Bidirected Kotzig–Ukkonen Escape Theorem | Rational map $M$, $W \ge \max_i \Delta_i$, scaled token de Bruijn graph $\mathcal{B}_{2DW}(M_{\text{circ}})$ | $\ge 2$ non-congruent tours exist iff $M_{\text{circ}}$ admits a single non-trivial Move I or Move II of effective continuous length $> W$ | Analytic + **12,003/12,003** C++20 exact tests + `verify_coalescent_assembly.py#check_2` |
| **L4** | Re-Entrant & Core-Symmetrization Phase Transitions | Raw 1-color genome $G$, coalescence thresholds $0 \le \delta_0 < \delta_1 < \dots < \delta_K$ | Unbounded upward jumps and downward drops in $W^*(I_\delta(G))$ across all 4 coalescence operators | C++20 (`src/probe_b_nonmonotone.cpp`) + Lean Witnesses A & B + `verify_coalescent_assembly.py#check_3,#check_5` |
| **L5** | Mod-1 Parity Rigidity & Colored Rosenblatt–Seymour Structure | Integer point sets $A, B \subset \mathbb{Z}$, $\delta = 2$ centroid vs left-anchor, 2-color polynomial decompositions | $7 \to 6$ centroid impossibility; $8 \to 6$ centroid & $7 \to 6$ left-anchor minimal $d=22$ witnesses; $n=6$ 100% 2-color elimination vs $n=7$ reciprocal virtual-factor survival | Analytic + C++20 (`src/probe_c_homometric.cpp`, `src/probe_bc_deep.cpp`) + Lean Witness C + `verify_coalescent_assembly.py#check_4` |

---

## Lamport-Structured Proofs of Core Theorems

### Proof 1: Exact Window–Sub-Barcode Inclusion–Exclusion Duality (Theorem 0)
1. **ASSUME** $G$ is a circular colored interval map of circumference $L = \sum_{i=1}^m \Delta_i$ and $W > 0$.
2. For any contiguous site-to-site sub-barcode $B = M[a..b]$ of physical span $s = \sum_{i=a}^{b-1} \Delta_i < W$ with immediate flanking intervals $d_1 = \Delta_{a-1} > 0$ and $d_2 = \Delta_b > 0$, an open sliding window $(t, t+W)$ intersects $G$ in **exactly** the site block $M[a..b]$ iff its left overhang $u = x_a - t$ satisfies $0 < u < d_1$ and its right overhang $v = W - s - u$ satisfies $0 < v < d_2$, i.e., $u \in \big(\max(0, W - s - d_2), \min(W - s, d_1)\big)$.
   - **2.1.** **CASE** $d_1 + s + d_2 \ge W$: Then $\max(0, W - s - d_2) \le \min(W - s, d_1)$, and on $(0, W - s)$:
     $$\mathbf{1}_{(\max(0, W-s-d_2),\, \min(W-s, d_1))}(u) = \mathbf{1}_{(0, W-s)}(u) - \mathbf{1}_{(0, W-s-d_2)\cap(0,W-s)}(u) - \mathbf{1}_{(d_1, W-s)\cap(0,W-s)}(u).$$
   - **2.2.** **CASE** $d_1 + s + d_2 < W$: No open window of length $W$ contains $M[a..b]$ alone ($0$ density), while $\mathbf{1}_{(0, W-s)} - \mathbf{1}_{(0, W-s-d_2)} - \mathbf{1}_{(d_1, W-s)} + \mathbf{1}_{(d_1, W-s-d_2)} \equiv 0$ identically on $(0, W - s)$.
   - **2.3.** Summing over all occurrences of $\{B, \operatorname{rev}(B)\}$ (orienting canonically when $B \ne \operatorname{rev}(B)$, and folding $u \leftrightarrow W - s - u$ around $(W - s)/2$ when $B = \operatorname{rev}(B)$) expresses the exact overhang density of $\{B, \operatorname{rev}(B)\}$ in $\mathcal{S}_W^{\text{win,open}}(G)$ as an explicit linear functional of the counts in $\mathcal{S}_{<W}^{\text{clip}}(G)$ of $\{B\}$, its 1-site extensions of span $< W$, and its 2-site extensions of span $< W$.
3. Empty-window measure equals $L - \text{measure}(\text{non-empty windows})$. Thus $L(G_1) = L(G_2) \land \mathcal{S}_{<W}^{\text{clip}}(G_1) = \mathcal{S}_{<W}^{\text{clip}}(G_2) \implies \mathcal{S}_W^{\text{win,open}}(G_1) = \mathcal{S}_W^{\text{win,open}}(G_2)$.
4. Conversely, assuming $\mathcal{S}_W^{\text{win,open}}(G_1) = \mathcal{S}_W^{\text{win,open}}(G_2)$, total window measure fixes $L(G_1) = L(G_2)$, and downward induction on site cardinality $|B|$ from $m$ down to $1$ uniquely recovers $\#\{B, \operatorname{rev}(B)\}$ in $\mathcal{S}_{<W}^{\text{clip}}$ (at $|B| = r$, all 1-site and 2-site extensions of $B$ of span $< W$ have $r+1$ and $r+2$ sites and are already determined by the induction hypothesis). **Q.E.D.** `[COMPUTED: verify_coalescent_assembly.py#check_1_window_subbarcode_duality]`

### Proof 2: Exact Unoriented Colored Interval Ukkonen Theorem (Theorem A.3)
1. **ASSUME** $M = (C_1, \Delta_1, \dots, \Delta_{m-1}, C_m)$ is a linear colored interval map with rational gaps $\Delta_i \in \mathbb{Q}_{>0}$, and $W \ge \max_{1 \le i \le m-1} \Delta_i$ is rational.
2. Any map $M'$ satisfying $\mathcal{S}_{\le W}^{\text{clip}}(M') = \mathcal{S}_{\le W}^{\text{clip}}(M)$ has $m$ sites (from 0-interval single-site counts) and therefore exactly $m - 1$ intervals, all of which must match the $m - 1$ observed 1-intervals of $M$ (since $W \ge \max_i \Delta_i(M)$). Hence $L(M') = \sum \Delta_i(M') = L(M)$ automatically.
3. Embed $M$ and $M'$ onto a circle of circumference $C_{\text{len}} = L(M) + \Delta_{\infty}$ via a single exterior gap $\Delta_{\infty} = 2 L(M) + \max_i \Delta_i > 2W$, and scale all coordinates by $2D$ where $D$ is the common denominator of $\{\Delta_i, W\}$.
   - **3.1.** By Theorem 0 (closed-window version `[t, t+W]`, adding endpoint atoms $u = 0, v = 0$), $\mathcal{S}_{\le W}^{\text{clip}}(M') = \mathcal{S}_{\le W}^{\text{clip}}(M)$ iff the $(4DW + 1)$-token unoriented $q$-gram spectra of the alternating parity-locked token cycles $\tau_{2D}(M'_{\text{circ}})$ and $\tau_{2D}(M_{\text{circ}})$ coincide, i.e., iff $\tau_{2D}(M'_{\text{circ}})$ and $\tau_{2D}(M_{\text{circ}})$ define Eulerian tours of the same order-$4DW$ bidirected de Bruijn multigraph $\mathcal{B}_{4DW}(M)$.
4. **Bidirected Eulerian Tour Connectivity:** Let $T, T'$ be two Eulerian paths from $\Delta_\infty$ to $\Delta_\infty$ in $\mathcal{B}_{4DW}(M)$. We prove by induction on remaining tour length after their longest common prefix `Prefix` that $T$ and $T'$ are connected by **Move I** (single $\kappa$-inversion `U -> v -> Y -> rev(v) -> Z` $\leftrightarrow$ `U -> v -> rev(Y) -> rev(v) -> Z`) and **Move II** (single interleaved or 3-visit direct transposition):
   - **4.1.** Let $(v, +)$ be the vertex-port at the end of `Prefix`, where $T$ exits via edge $e_1$ and $T'$ exits via $e_2 \ne e_1$. Since $T$ is Eulerian, $e_2$ occurs later in $T$.
   - **4.2.** **CASE** $e_2$ is traversed in reverse ($\operatorname{rev}(e_2)$ entering $\operatorname{rev}(v)$) later in $T$: Applying one **Move I** between $v$ and $\operatorname{rev}(v)$ brings $e_2$ immediately after `Prefix -> v`, strictly extending the common prefix with $T'$.
   - **4.3.** **CASE** $e_2$ is traversed forward at a second visit $v_2$ (`Prefix -> v_1 -> e_1 -> A -> v_2 -> e_2 -> B`): Tracing $T'$ after `Prefix -> v -> e_2` until its first entry into the edge set of cycle $(v_1 \xrightarrow{e_1} A \to v_2)$ hits a shared vertex $w$ (either in the same orientation on $A$ and $B$, yielding one **Move II** extending `Prefix` by $e_2$; or in opposite orientations $w$ on $A$ and $\operatorname{rev}(w)$ on $B$, where one **Move I** on $(w, \operatorname{rev}(w))$ followed by one **Move I** on $(v_1, \operatorname{rev}(v_2))$ extends `Prefix` by $e_2$).
5. **Equivalence-Class Escape:** Both Move I and Move II commute with global reversal $\operatorname{rev}$. If $\exists T' \notin \{T, \operatorname{rev}(T)\}$, the first step along the Move I/II path $T = T_0 \to T_1 \to \dots \to T_r = T'$ exiting $\{T, \operatorname{rev}(T)\}$ yields a **single** Move I or Move II directly on $T$ exiting $\{T, \operatorname{rev}(T)\}$ (reversing the step if $T_{j-1} = \operatorname{rev}(T)$).
6. Translating maximal parity-locked repeats on $\tau_{2D}(M_{\text{circ}})$ back to rational interval coordinates gives:
   - **Move I effective length** across disjoint $r$-site inverted blocks $(i, j)$: $\min(\Delta_{i-1}, \Delta_j) + \sum_{t=0}^{r-2} \Delta_{i+t} + \min(\Delta_{i+r-1}, \Delta_{j-r})$ (requiring $\ge 2$ gaps in both complementary arcs so neither arc is a single palindromic gap, and flipped canonical map $\ne M^{\text{can}}$).
   - **Move II effective length** across maximal forward repeat pairs $(u, v)$: $\min(L_{\text{eff}}(u), L_{\text{eff}}(v))$ whenever trimmed continuous cut anchors $s_1, s_2$ and $t_1, t_2$ either strictly interleave around $C_{\text{len}}$ or share 1 of 3 distinct circular anchors, preserve $\Delta_\infty$, and yield swapped canonical map $\ne M^{\text{can}}$. **Q.E.D.** `[COMPUTED: src/probe_a_ukkonen.cpp (12,003/12,003); verify_coalescent_assembly.py#check_2; CoalescentAssembly.lean#unoriented_inverted_repeat_flip_theorem]`

---

## Probe B — Explicit Non-Monotonicity & Oscillatory Phase-Transition Witnesses

### 1. Four-Phase Re-Entrant 1-Color Oscillator (`LOW -> HIGH -> LOW -> HIGH` under Centroid Coalescence)
Constructed on $M = 63$ monochromatic sites (`c_i = 1`, total span $129{,}350\text{ bp}$):
- **Left flank $X$:** site at $1{,}000$.
- **Arm 1 ($10$ loci):** base positions $b_0 = 7{,}000$, spacings $(5100, 5300, 5700, 6100, 5200, 5900, 6300, 5400, 6000)$; each locus $k$ has **2 sites** $\{b_k, b_k + 300\}$ (raw gap $300$, centroid $b_k + 150$).
- **Asymmetric core $Y$:** site at $(b_9 + 150) + 4{,}800 = 62{,}950$, followed by distance $7{,}900$ ($4800 \ne 7900$) to Arm 2's first locus centroid $70{,}850$.
- **Arm 2 ($10$ reversed loci):** locus centroids $c_k$ spaced by the reversed spacing list; each locus around $y_k = c_k - 150$ has **4 sites** $\{y_k - 45, y_k + 45, y_k + 255, y_k + 345\}$ (raw gaps **$90, 210, 90$**; pair centroids at $\delta \in (90, 210]$ are $\{y_k, y_k + 300\}$ matching Arm 1; 4-site centroid at $\delta > 210$ is $y_k + 150 = c_k$).
- **Right flank $Z$:** site at $c_9 + 8{,}500 = 130{,}350$.

| Coalescence Threshold $\delta$ (bp) | Coalesced Sites $m$ | Exact $W^*(G, \delta)$ (bp) | Phase & Structural Mechanism |
| :---: | :---: | :---: | :--- |
| **$0 \le \delta \le 90$** | $63$ | **$12{,}805$** | **LOW:** Arm 1 `(300)` vs Arm 2 `(90, 210, 90)` completely distinct |
| **$90 < \delta \le 210$** | $43$ | **$61{,}950$** | **HIGH ($4.84\times$ jump):** Arm 2 `90`-doublets merge to `(y_k, y_k+300)`, creating a $61.95\text{ kbp}$ inverted repeat |
| **$210 < \delta \le 300$** | $33$ | **$13{,}900$** | **LOW ($4.46\times$ drop):** Arm 2 inner `210` gap bridges to 1 site $c_k$, while Arm 1 `300` stays 2 sites — repeat shattered! |
| **$\delta > 300$** (e.g. $301 \dots 4500$) | $23$ | **$61{,}950$** | **HIGH ($4.46\times$ jump):** Arm 1 `300` gap merges to centroid $b_k+150$, resurrecting the $61.95\text{ kbp}$ inverted repeat! |

*(Replacing $10$ loci by $N$ loci scales the HIGH plateau as $\Theta(N)$ while keeping both LOW plateaus $O(1)$, yielding unbounded upward and downward jump ratios as $N \to \infty$.)* `[COMPUTED: verify_coalescent_assembly.py#check_3_probe_b_oscillation_and_lean_witnesses]`

### 2. Minimal All-Integer Core-Symmetrization Downward Drop Starting at $\delta = 0$ (Lean Witness B)
Even starting directly from exact base-pair ground truth ($\delta_1 = 0$), coarsening resolution to $\delta_2 = 5$ under reversal-symmetric 1-color Centroid Coalescence strictly **reduces** $W^*$:
- **Raw coordinates (11 sites):** `rawDownCoords = [0, 9, 19, 29, 39, 40, 44, 53, 63, 73, 84]`
- **At $\delta = 0$:** gaps `[9, 10, 10, 10, 1, 4, 9, 10, 10, 11] = [9] ++ [10, 10] ++ [10, 1, 4, 9] ++ rev [10, 10] ++ [11]`. Exact critical span **$W^*(G, 0) = 38$** (ambiguous for all $W \le 37$ via core flip `[10, 1, 4, 9] -> [9, 4, 1, 10]`).
- **At $\delta = 5$:** `{39, 40, 44}` merges to exact integer centroid $(39 + 40 + 44)/3 = 41$, transforming the asymmetric core `[10, 1, 4, 9]` into the **palindrome `[12, 12]`** (`[9, 10, 10, 12, 12, 10, 10, 11]`), annihilating the central inversion and dropping **$W^*(G, 5) = 30 < 38$**! (Scaling `R = [10]^k` makes $W^*(G, 0) = 10k + 18 \to \infty$ while $W^*(G, 5)$ drops by nearly $2\times$, or to $O(1)$ if `R` has distinct gaps `[10, 11, ..., 10+k]` so boundary end-attachment cannot reuse `R`!)
- Strict downward drops from $\delta = 0$ are likewise verified across **Left-Anchor** ($49 \to 40$ at $\delta = 2$, and $122 \to 54 = 2.26\times$ in `src/probe_b_nonmonotone.cpp`), **Gap-Deletion** ($41 \to 35$ at $\delta = 3$), and **Span-Aware Centroid** ($38 \to 30$ at $\delta = 6$). `[COMPUTED: verify_coalescent_assembly.py#check_5_discrete_lean_theorem_and_all_four_coalescence_modes]`

---

## Probe C — $\delta$-Coalescent & $\delta$-Quantized Homometric Point Sets and Multicolor Elimination

### 1. Exact Rosenblatt–Seymour Factorization & The $n=6$ vs $n=7$ vs $n=9$ Multicolor Hierarchy
- **$n \le 5$:** Exhaustively confirmed $0$ homometric pairs.
- **$n = 6$ (Minimal diameter $d = 11$):**
  $$A_6 = \{0, 1, 2, 6, 8, 11\}, \qquad B_6 = \{0, 1, 6, 7, 9, 11\}, \qquad \Delta A_6 = \Delta B_6 = \{1^2, 2^2, 3, 4, 5^2, 6^2, 7, 8, 9, 10, 11\}.$$
  Exact irreducible factorization in $\mathbb{Z}[z]$:
  $$F_{A_6}(z) = (1 + z^2)(1 + z + z^4)(1 - z^3 + z^5), \qquad F_{B_6}(z) = (1 + z^2)(1 + z + z^4)(1 - z^2 + z^5).$$
  Because any 2-term $\{0,1\}$-polynomial $1 + z^p$ is self-reciprocal, no $n = 6$ non-congruent homometric pair factors over $\mathbb{Z}_{\ge 0}[z]$; the mandatory negative virtual term $-z^3$ prevents fiber-constant physical site coloring, causing **62 / 62 (100.00%)** of non-monochromatic 2-colorings to eliminate both $d = 11$ and $d = 13$ $n = 6$ collisions!
- **Prime $n = 7$ (Unexpected 2-Color Survival at $d = 12$):** Out of $630$ non-monochromatic 2-colorings across all $5$ homometric families ($10$ homometric sets) for $n = 7, d \le 14$, $622 / 630$ ($98.73\%$) are eliminated, **but 8 survive**! Minimal witness:
  $$A_7 = \{0, 1, 3, 6\}_{c=2} \sqcup \{7, 8, 12\}_{c=1} \quad \text{vs} \quad B_7 = \{0, 1, 5\}_{c=1} \sqcup \{6, 7, 9, 12\}_{c=2}.$$
  Algebraic mechanism: $1 + z + z^5 = (1+z+z^2)(1 - z^2 + z^3)$ and $1 + z^3 + z^5 + z^6 = (1+z+z^2+z^3)(1 - z + z^3)$ pair cyclotomic factors with mutually reciprocal non-cyclotomic virtual factors $R(z) = 1 - z^2 + z^3$ and $R^*(z) = 1 - z + z^3$, making their cross-difference polynomial $(1+z+z^5)(1+z^3+z^5+z^6)$ self-reciprocal!
- **$n = 9$ ($d = 11$ Positive Minkowski-Sum 3-Color Survival):** $P = \{0, 1, 4\}$, $Q = \{0, 2, 7\}$, $Q^* = \{0, 5, 7\}$ gives $A_9 = \{0, 1, 2, 3, 4, 6, 7, 8, 11\} \not\cong B_9 = \{0, 1, 4, 5, 6, 7, 8, 9, 11\}$, which survives **even 3-color labeling** (coloring each $Q$-coset $p + Q$ by a distinct color $c \in \{1, 2, 3\}$).

### 2. Minimal Genuine Non-Congruent $\delta$-Coalescent & $\delta$-Quantized Collisions ($\delta = 2$)
1. **Lemma C.1 ($7 \to 6$ Centroid Impossibility at $\delta = 2$):** No 7-point integer sets collapsing to 6 clusters under Centroid Coalescence at $\delta = 2$ can ever form a non-congruent homometric pair $T_2^{\text{cent}}(A) \not\cong T_2^{\text{cent}}(B)$ (at any diameter). *Proof:* Merging one integer doublet yields 5 integers $S_5 \subset \mathbb{Z}$ and 1 half-integer $h \in \mathbb{Z} + \frac{1}{2}$; separating $\Delta$ mod $1$ isolates $\Delta(S_5)$ (fixing $S_5$ by $n=5$ rigidity) and $\{|h - s| : s \in S_5\}$ (whose quadratic second moment $\sum (h - s)^2$ and extreme distances force $S_5$ symmetric and $h_B = d - h_A$, hence congruence). Exhaustively confirmed to diameter $25$ (`src/probe_bc_deep.cpp`).
2. **Minimal Equal-Size Centroid Collision ($8 \to 6$, exact minimal raw diameter $d = 22$, Lean Witness C):**
   - $A_{\text{raw}} = \{0, 2, 4, \mathbf{11, 12, 13}, 16, 22\}$, $B_{\text{raw}} = \{0, 2, 12, 14, \mathbf{17, 18, 19}, 22\}$ ($\Delta A_{\text{raw}} \ne \Delta B_{\text{raw}}$ at $\delta = 0$).
   - At $\delta = 2$: $T_2^{\text{cent}}(A_{\text{raw}}) = \{0, 2, 4, 12, 16, 22\} \not\cong \{0, 2, 12, 14, 18, 22\} = T_2^{\text{cent}}(B_{\text{raw}})$, with $\Delta(T_2^{\text{cent}}(A_{\text{raw}})) = \Delta(T_2^{\text{cent}}(B_{\text{raw}}))$.
3. **Minimal Left-Anchor Collision ($7 \to 6$, exact minimal raw diameter $d = 22$):**
   - $A_{\text{raw}} = \{0, 1, 4, 8, 10, 20, 22\} \to \{0, 4, 8, 10, 20, 22\} \cong \{0, 2, 12, 14, 18, 22\}$,
   - $B_{\text{raw}} = \{0, 1, 6, 10, 18, 20, 22\} \to \{0, 6, 10, 18, 20, 22\} \cong \{0, 2, 4, 12, 16, 22\}$, $\Delta A_{\text{raw}} \ne \Delta B_{\text{raw}}$ at $\delta = 0$, $\Delta(T_2^{\text{left}}(A_{\text{raw}})) = \Delta(T_2^{\text{left}}(B_{\text{raw}}))$.
4. **Minimal Well-Separated $\delta$-Quantized Collision ($n = 4$, exact minimal equal diameter $d = 7$, $\delta = 2$):**
   - $A = \{0, 2, 4, 7\}$ ($\Delta A = \{2, 2, 3, 4, 5, 7\}$) vs $B = \{0, 2, 5, 7\}$ ($\Delta B = \{2, 2, 3, 5, 5, 7\}$): all adjacent site gaps $\ge 2$ (zero site coalescence!), $A \not\cong B$, $\Delta A \ne \Delta B$, yet $\lfloor \Delta A / 2 \rfloor = \lfloor \Delta B / 2 \rfloor = \{1, 1, 1, 2, 2, 3\}$.

---

## Literature References
- **Rosenblatt, J. & Seymour, P. D. (1982).** *The structure of homometric sets.* SIAM Journal on Algebraic and Discrete Methods, 3(3), 343–350.
- **Skiena, S. S., Smith, W. D., & Lemke, P. (1990).** *Reconstructing sets from interpoint distances.* Proc. 6th ACM Symposium on Computational Geometry, 332–339.
- **Ukkonen, E. (1992).** *Approximate string-matching with $q$-grams and maximal matches.* Theoretical Computer Science, 92(1), 191–211.
- **Pevzner, P. A. (1995).** *DNA physical mapping and alternating Eulerian cycles in colored graphs.* Algorithmica, 13(1–2), 77–105.
- **Valouev, A., Schwartz, D. C., Zhou, S., & Waterman, M. S. (2006).** *An algorithm for assembly of ordered restriction maps from single DNA molecules.* PNAS, 103(42), 15770–15775.
- **Medvedev, P., Georgiou, K., Myers, G., & Brudno, M. (2007).** *Computability of models for sequence assembly.* WABI 2007, LNCS 4645, 289–301.
- **Nagarajan, N. & Pop, M. (2009).** *Parametric complexity of sequence assembly: theory and applications to next generation sequencing.* Journal of Computational Biology, 16(7), 897–908.
- **Bresler, G., Bresler, M., & Tse, D. (2013).** *Optimal assembly for high throughput shotgun sequencing.* BMC Bioinformatics, 14(Suppl 5), S18.
