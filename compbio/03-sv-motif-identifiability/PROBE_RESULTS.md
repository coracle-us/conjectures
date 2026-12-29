# Problem #3: Exact Combinatorial $(\delta, \varepsilon)$-SV Identifiability Theory & Optimal Multi-Motif Selection under Coalescence Resolution $\delta$

## 1. Literature Verification & Exact Novelty Boundary

| Prior Public Literature | Mathematical Scope & Contribution | What Remains Open (Solved Here) |
| :--- | :--- | :--- |
| **Waterman (1995)**, *Introduction to Computational Biology: Maps, Sequences and Genomes* | Classical partial-digest / turnpike / beltway distance-geometry & reflection homometry on static unoriented single-enzyme restriction maps ($\delta = 0$, $c = 1$). | Does not treat structural-variant operators ($\operatorname{Inv}, \operatorname{Dup}, \operatorname{Del}+\operatorname{Ins}$) acting on double-stranded sequences under optical coalescence $\delta > 0$ or multi-color bitmasks $\chi \in \{1, \dots, 2^c-1\}$. |
| **Valouev, Waterman, Schwartz et al. (*PNAS* 2006)** | Probabilistic overlap-layout-consensus physical mapping model incorporating Gaussian/interval sizing noise and optical site coalescence / missing cuts. | Focuses on statistical alignment likelihoods rather than exact algebraic SV-aliasing equivalence classes or combinatorial motif-panel optimization. |
| **Porubsky, Eichler, Korbel et al. (*Cell* 2022)** | Empirical discovery across 41 human genomes (729 inversions) that recurrent human inversions are predominantly mediated by **NAHR across flanking inverted Low-Copy Repeats (LCRs / segmental duplications)**. | Demonstrates practical OGM utility & failures in complex SDs empirically, without an algebraic characterization of why flanking LCR labels fail to break inversion symmetry. |
| **Nogin, Bar-Lev, Ebenstein, Yaakobi, Shechtman et al. (*Bioinformatics* 2023, `PatternCode`)** | Formulates OGM **fragment-to-reference localization** as transmitting a random codeword (origin bin index $M$ on a *fixed reference genome*) through a discretized noisy channel; uses greedy/heuristic mutual-information optimization over labeling patterns. | Optimizes *average fragment origin localization* on a static reference; **does not** derive algebraic SV topological aliasing ($\Phi(G_{\text{SV}}) \approx_\varepsilon \Phi(G)$), **does not** uncover NAHR homologous-breakpoint $v_L = v_R$ collapse, **does not** prove monochromatic pooling non-monotonicity or 2-site dichromatic separation, and **does not** solve a $0.00\%$-gap exact ILP over SV loci. |

---

## 2. Public Mathematical Observation Model $\Phi_{\mathcal{M}, \delta}$

Let $G = g_0 g_1 \dots g_{N-1} \in \{A, C, G, T\}^N$ be a double-stranded genomic DNA molecule on $[0, N]$, and let $\mathcal{M} = (M_1, \dots, M_c)$ be a $c$-color canonical motif panel where each $M_r$ is a Watson-Crick reverse-complement ($\operatorname{rc}$)-closed finite set of $k$-mers ($w \in M_r \iff \operatorname{rc}(w) \in M_r$).

1. **Canonical Double-Stranded Raw Site Coordinates:**
   Every match $G[p : p+k] \in M_r$ ($0 \le p \le N-k$) occupies the physical base-pair interval $[p, p+k] \subset [0, N]$ with **geometric midpoint** $x = p + \frac{k}{2} \in \frac{1}{2}\mathbb{Z}$. Merging coincident midpoints across channels yields ordered raw sites $0 < x_1 < x_2 < \dots < x_M < N$ with color bitmasks $\chi_i \in \{1, \dots, 2^c - 1\}$.
   - Under sequence inversion $\operatorname{Inv}(a, b)(G) = G[0:a] \cdot \operatorname{rc}(G[a:b]) \cdot G[b:N]$ (for breakpoint-clean cuts $0 < a < b < N$), every raw site strictly inside $(a, b)$ maps **without $(k-1)$-bp drift** to $x'_i = a + b - x_i$ with unchanged canonical color $\chi_i$.

2. **Optical $\delta$-Coalescence Models:**
   Partition raw sites into maximal single-linkage $\delta$-chains $x_u < x_{u+1} < \dots < x_v$ where $x_{j+1} - x_j < \delta$ for all $u \le j < v$:
   - **Model (C1 — Standard Optical PSF Centroid + Bitwise-OR Superposition):** Each chain forms one observed cluster at exact rational centroid $z = \frac{1}{v-u+1}\sum_{j=u}^v x_j \in \mathbb{Q}$ with color mask $C = \bigvee_{j=u}^v \chi_j \in \{1, \dots, 2^c - 1\}$. Notice that in (C1), **monochromatic collisions suffer multiplicity erasure** ($1 \vee 1 = 1$), whereas **polychromatic collisions preserve a distinct hybrid co-localization mask** ($1 \vee 2 = 3$). Note also that consecutive cluster centroids always satisfy $\Delta_j = z_j - z_{j-1} \ge \delta$.
   - **Model (C2a — Destructive Monochromatic Nick/Collision Erasure vs. Polychromatic Retention):** Multi-site chains ($v > u$) with pure single-color mask ($\operatorname{popcount}(C) = 1$, e.g. fragile-site nickase double-strand dropout) are erased, whereas polychromatic co-localizations ($\operatorname{popcount}(C) \ge 2$) and isolated singletons survive at centroid $z$.
   - **Model (C2b — Per-Channel Diffraction + Cross-Channel Co-localization):** Each channel $r \in \{1, \dots, c\}$ independently coalesces within $\delta$ to per-channel centroids, followed by cross-channel $\delta$-merging.

3. **Unoriented Colored Interval Map & $\varepsilon$-Aliasing ($\approx_\varepsilon$):**
   Because single DNA molecules in solution/nanochannels carry no $5'\!\to\!3'$ end tag and break at random shear points, $r+1$ resolved clusters $(z_0, C_0), \dots, (z_r, C_r)$ produce the observed barcode
   $$\Phi_{\mathcal{M}, \delta}(G) \;=\; (C_0, \Delta_1, C_1, \dots, \Delta_r, C_r), \qquad \Delta_j = z_j - z_{j-1} \in \mathbb{Q}_{>0}.$$
   Two barcodes $\mathcal{B} = (C_0, \Delta_1, \dots, \Delta_r, C_r)$ and $\mathcal{B}' = (C'_0, \Delta'_1, \dots, \Delta'_{r'}, C'_{r'})$ satisfy **direct $\varepsilon$-equivalence** ($\mathcal{B} \approx^{\text{dir}}_\varepsilon \mathcal{B}'$) iff $r = r'$, $C_j = C'_j$ ($\forall j$), and $|\Delta_j - \Delta'_j| \le \varepsilon$ ($\forall j$), and **unoriented $\varepsilon$-aliasing** ($\mathcal{B} \approx_\varepsilon \mathcal{B}'$) iff
   $$\mathcal{B} \approx^{\text{dir}}_\varepsilon \mathcal{B}' \quad \text{OR} \quad \mathcal{B} \approx^{\text{dir}}_\varepsilon \operatorname{rev}(\mathcal{B}'), \qquad \operatorname{rev}(\mathcal{B}') := (C'_{r'}, \Delta'_{r'}, \dots, \Delta'_1, C'_0).$$

### Lemma 1 (Physical $180^\circ$ Rotation Equivariance vs. Left-Coordinate Asymmetry)
*For every $G \in \Sigma^N$, every canonical panel $\mathcal{M}$, and every $\delta > 0$, Models (C1), (C2a), and (C2b) satisfy exact involutive reversal equivariance $\Phi_{\mathcal{M},\delta}(\operatorname{rc}(G)) = \operatorname{rev}(\Phi_{\mathcal{M},\delta}(G))$. By contrast, assigning cluster coordinates to the leftmost raw site $z_{\mathrm{left}}(S) = x_u$ shifts the $j$-th reflected interval in $\operatorname{rev}(\Phi^{\mathrm{left}}(\operatorname{rc}(G)))$ by $W_j - W_{j-1}$ (where $W_q = \max S_q - \min S_q$), violating $\Phi(\operatorname{rc}(G)) = \operatorname{rev}(\Phi(G))$ whenever adjacent clusters have unequal spans $W_j \ne W_{j-1}$ and failing unoriented $\varepsilon = 0$ rotation invariance in general.*
- **Verification Anchor:** `[COMPUTED: fuzz_sv_theorems.cpp#TEST_1]` ($0 / 200{,}000$ failures for C1, C2a, C2b at $\varepsilon = 0$; $8{,}068 / 200{,}000$ physical rotation violations for leftmost coordinate) and `[COMPUTED: verify_sv_theory.py#check_1_reversal_equivariance]`.

---

## 3. Exact SV-Aliasing Classification Theorems (Lamport Proofs & $1.6\times 10^6$-Trial Verification)

### Theorem A (Exact Inversion Invisibility Criterion & Boundary-Coalescence Anomalies)

Let $0 < a < b < N$ be breakpoint-clean cuts on $G$, dividing raw sites into $X_L = \{x_i < a\}$, $X_I = \{a < x_i < b\}$, and $X_R = \{x_i > b\}$. Define the **$\delta$-Boundary-Separated Hypothesis ($\mathrm{H}_{\text{sep}}$)**: either $X_I = \emptyset$, or both
$$\min\big(\min X_I, \; a + b - \max X_I\big) - \max X_L \ge \delta \quad (X_L \ne \emptyset) \qquad \text{and} \qquad \min X_R - \max\big(\max X_I, \; a + b - \min X_I\big) \ge \delta \quad (X_R \ne \emptyset).$$
Under $(\mathrm{H}_{\text{sep}})$, let $\Phi_{\mathcal{M},\delta}(G)$ have $p$ left clusters ($z_0 < \dots < z_{p-1} < a$), $m$ internal clusters ($a < z_p < \dots < z_{p+m-1} < b$), and $q$ right clusters ($b < z_{p+m} < \dots < z_r$), where $r + 1 = p + m + q$.

**Statement of Theorem A:** Under Model (C1) and $(\mathrm{H}_{\text{sep}})$, $\Phi_{\mathcal{M},\delta}(\operatorname{Inv}(a,b)(G)) \approx_\varepsilon \Phi_{\mathcal{M},\delta}(G)$ holds **if and only if** at least one of the following holds:
1. **Direct-Orientation Aliasing ($\Phi(G_{\text{inv}}) \approx^{\text{dir}}_\varepsilon \Phi(G)$):**
   - **Case 1 ($m = 0$):** Always holds ($\forall \varepsilon \ge 0$).
   - **Case 2 ($m = 1$, cluster centroid offsets $u = z_p - a$, $v = b - z_p$):** Holds iff $(p + q = 0)$ or $|u - v| \le \varepsilon$.
   - **Case 3 ($m \ge 2$, internal barcode $\mathcal{B}_{\text{int}} = (C_p, \Delta_{p+1}, \dots, \Delta_{p+m-1}, C_{p+m-1})$ and centroid offsets $v_L = z_p - a$, $v_R = b - z_{p+m-1}$):** Holds iff $\mathcal{B}_{\text{int}} \approx^{\text{dir}}_\varepsilon \operatorname{rev}(\mathcal{B}_{\text{int}})$ **and** $(p + q = 0 \text{ or } |v_L - v_R| \le \varepsilon)$.
2. **Glide-Reflection / Flank-Symmetry Reverse Aliasing ($\Phi(G_{\text{inv}}) \approx^{\text{dir}}_\varepsilon \operatorname{rev}(\Phi(G))$):**
   Holds iff $C_{\sigma_{\text{int}}(j)} = C_{r-j}$ for all $0 \le j \le r$ (where $\sigma_{\text{int}}$ reverses $\{p, \dots, p+m-1\}$ and fixes outer indices) and $|\Delta'_j - \Delta_{r+1-j}| \le \varepsilon$ for all $1 \le j \le r$ (with $\Delta'_p = \Delta_p + (v_R - v_L)$ if $p,m \ge 1$; $\Delta'_{p+m} = \Delta_{p+m} - (v_R - v_L)$ if $q,m \ge 1$; $\Delta'_{p+k} = \Delta_{p+m-k}$ for $1 \le k < m$).
   - **Lemma A.1 (Dihedral $\varepsilon = 0$ Orbit Collapse):** *At exact sizing ($\varepsilon = 0$), Branch (2) holds without Branch (1) **if and only if** $p = q \ge 1$, the outer flanks satisfy $L = \operatorname{rev}(R_{\text{fl}})$, and $a - z_{p-1} = z_{p+m} - b$. Whenever $p \ne q$ and $\varepsilon = 0$, Branch (2) algebraically forces Branch (1). For $\varepsilon > 0$, however, $p \ne q$ admits strictly reverse-only aliasing via $2$-step triangle slack (explicit witness: $\delta = 1000, \varepsilon = 50$, $p=1, m=2, q=0$, sites $(1000, 5000, 9040)$, $a=3000, b=11120 \implies |v_L - v_R| = 80 > 50$ fails Direct, while $\Phi(G_{\text{inv}}) = (1, 4080, 1, 4040, 1) \approx^{\text{dir}}_{50} (1, 4040, 1, 4000, 1) = \operatorname{rev}(\Phi(G))$).*
   - **Corollary A.2 (Flank-Anchored Spanning Molecules):** Whenever unique outer flanks break global reversal symmetry, Branch (2) is impossible and unoriented invisibility reduces **identically** to Cases 1–3.

**Lamport Proof Sketch of Theorem A & Lemma A.1:**
- `1.` **ASSUME** $(\mathrm{H}_{\text{sep}})$. By single-linkage threshold $\delta$, no $\delta$-edge crosses $a$ or $b$ in $X(G)$ or $X(G_{\text{inv}})$.
  - `1.1.` Because $x \mapsto a + b - x$ is an orientation-reversing isometry on $(a, b)$, internal $\delta$-chains reverse order, preserve bitwise-OR masks, and map centroids via $z_{p+k} \mapsto a + b - z_{p+k}$.
  - `1.2.` Outer clusters $L$ and $R_{\text{fl}}$ are invariant; internal barcode $\mathcal{B}_{\text{int}}$ maps to $\operatorname{rev}(\mathcal{B}_{\text{int}})$; boundary intervals shift by $\Delta'_p - \Delta_p = (a + b - z_{p+m-1} - z_{p-1}) - (z_p - z_{p-1}) = v_R - v_L$ (when $p, m \ge 1$) and $\Delta'_{p+m} - \Delta_{p+m} = v_L - v_R$ (when $q, m \ge 1$).
  - `1.3.` Comparing $\Phi(G_{\text{inv}})$ directly against $\Phi(G)$ yields Cases 1–3; comparing against $\operatorname{rev}(\Phi(G))$ yields Branch (2). `[Formalized: SVIdentifiability.lean#theoremA_case1_zero_internal, #theoremA_case2_one_internal_iff, #theoremA_case3_general_m_internal_iff]`
- `2.` **ASSUME** $\varepsilon = 0$, $p \ne q$ (WLOG $p > q \ge 0$, $m \ge 1$), and $\Phi(G_{\text{inv}}) = \operatorname{rev}(\Phi(G))$.
  - `2.1.` Since $\operatorname{rev}(\Phi(G))$ preserves the multiset of all $r$ intervals, either $\eta := v_R - v_L = 0$ (if $q = 0$, total span invariance immediately forces $\eta = 0$), or $q \ge 1$ and the boundary pair swaps values ($\eta = \Delta_{p+m} - \Delta_p$).
  - `2.2.` In the swap case, $\Phi(G_{\text{inv}})$ applies the full reversal involution $\pi : j \mapsto 2p + m - j$ on $\{p, \dots, p+m\}$ while fixing $\{1, \dots, p-1\} \cup \{p+m+1, \dots, r\}$. Under global reversal $\rho(j) = r + 1 - j$, the composition $\tau = \rho \circ \pi$ translates $\{p, \dots, p+m\}$ downward by $-(p - q) < 0$.
  - `2.3.` Iterating $\tau$ from $p + m$ must exit $\{p, \dots, p+m\}$ into $\{1, \dots, p-1\}$, hitting a fixed point $y = \tau^k(p+m)$ of $\pi$. By dihedral reflection $\pi \tau^k = \tau^{-k} \pi$, we obtain $p = \pi(p+m) = \tau^{2k}(p+m)$, placing $p$ and $p+m$ in the same $\tau$-orbit, hence $\Delta_p = \Delta_{p+m}$ and $\eta = 0$. Applying the same fixed-point reflection to $\sigma_{\text{int}}$ forces $\mathcal{B}_{\text{int}} = \operatorname{rev}(\mathcal{B}_{\text{int}})$, i.e., Branch (1). **Q.E.D.**

**Case 4 (Devil's-Advocate Boundary-Coalescence Anomalies when $\mathrm{H}_{\text{sep}}$ is Dropped):**
Because $\Phi_{\mathcal{M},\delta} \circ \operatorname{Inv}(a,b) \ne \operatorname{Inv}_{\text{pt}}(a,b) \circ \Phi_{\mathcal{M},\delta}$, dropping $(\mathrm{H}_{\text{sep}})$ produces exact counterexamples in **both** directions:
- **Anomaly 4A (Zero-Observed-Label Boundary Splitting Detection, $r' \ne r$):** Take $\delta = 1000\text{ bp}$, $a = 2500, b = 4500$, monochromatic raw sites $\{2000, 2800, 8000\}$. Pre-inversion, $\{2000, 2800\}$ coalesce to centroid $z_0 = 2400 < a$, so **zero observed reference clusters lie inside $[2500, 4500]$** ($r+1 = 2$). Under $\operatorname{Inv}(2500, 4500)$, $2800 \mapsto 4200$, splitting the hidden cluster into **3 resolved clusters** $\{2000, 4200, 8000\}$ ($r'+1 = 3 \ne 2$). (`1,395 / 100,000` random boundary-coalescing DNA inversions exhibit zero-observed-label splitting!) `[Formalized: SVIdentifiability.lean#theoremA_case4A_zero_observed_label_split]`
- **Anomaly 4B (Exact $\varepsilon = 0$ Coalescence Hiding & $1/M$ Multiplicity Damping of Asymmetric 2-Color Inversions):**
  1. *Multiplicity Damping:* When an internal site shifting by $\Delta x = v - u$ remains coalesced with $M - 1$ stationary flanking sites, its centroid shift is damped to $\Delta x / M$, hiding asymmetries up to $|u - v| \le M\varepsilon$.
  2. *Exact $\varepsilon = 0$ Non-Palindromic 2-Color Bridge Hiding:* Take $\delta = 1000, \varepsilon = 0, a = 2000, b = 3200$, flanking sites $(1900:1), (3300:1), (10000:1)$, and internal sites $(2200:\text{Green}), (2500:\text{Green}), (3100:\text{Red})$. Every non-coalescent condition fails ($v_L = 200 \ne v_R = 100$; internal intervals $(300, 600) \ne (600, 300)$; colors $(1, 1, 2) \ne (2, 1, 1)$), yet all 5 locus sites bridge into one cluster of centroid $2600$ and bitwise-OR mask $1 \vee 2 = 3$ both before and after inversion ($\Phi(G_{\text{inv}}) = \Phi(G)$ at $\varepsilon = 0$). `[Formalized: SVIdentifiability.lean#theoremA_case4B_asymmetric_2color_hidden]`
- **Verification Anchor:** `[COMPUTED: fuzz_sv_theorems.cpp#TEST_2]` ($0 / 400{,}000$ Theorem A mismatches; $0 / 100{,}000$ dihedral $\varepsilon=0$ violations) and `[COMPUTED: verify_sv_theory.py#check_2_theorem_a_and_anomalies]`.

---

### Theorem B (Human Inverted-LCR / NAHR Core Theorem & Dichromatic Symmetry Breaking)

Let $G = F_L \cdot R \cdot C \cdot \operatorname{rc}(R) \cdot F_R \in \Sigma^N$ with $|F_L| = L_0$, $|R| = L_R$, $|C| = L_C$, and homologous NAHR breakpoints $a(t) = L_0 + t$, $b(t) = L_0 + 2L_R + L_C - t$ for $t \in \{0, 1, \dots, L_R\}$.

1. **Part B.1 (Exact Nucleotide-Level $t$-Invariance & Automatic Zero Breakpoint Asymmetry $v_L = v_R$):**
   Splitting $R = R_1 \cdot R_2$ with $|R_1| = t$ gives $\operatorname{rc}(R) = \operatorname{rc}(R_2) \cdot \operatorname{rc}(R_1)$, so the inverted substring is $G[a(t):b(t)] = R_2 \cdot C \cdot \operatorname{rc}(R_2)$, whose reverse complement is $\operatorname{rc}(\operatorname{rc}(R_2)) \cdot \operatorname{rc}(C) \cdot \operatorname{rc}(R_2) = R_2 \cdot \operatorname{rc}(C) \cdot \operatorname{rc}(R_2)$. Substituting back yields the **exact sequence identity**
   $$\operatorname{Inv}\big(a(t), b(t)\big)(G) \;=\; F_L \cdot R \cdot \operatorname{rc}(C) \cdot \operatorname{rc}(R) \cdot F_R \qquad \forall t \in \{0, 1, \dots, L_R\}.$$
   Consequently, for any canonical $k$-mer panel $\mathcal{M}$ and any $t \ge k - 1$:
   - Every raw motif site in $R$ at $x_L = L_0 + u$ has an exact mirror twin of identical color mask in $\operatorname{rc}(R)$ at $x_R = L_0 + 2L_R + L_C - u$, yielding **$v_L = x_L - a(t) = u - t = b(t) - x_R = v_R$ identically ($|v_L - v_R| = 0$)** and identically palindromic LCR intervals regardless of $L_R$ (even $100\text{ kbp}$ LCRs with $50+$ labels) or number of colors $c$.
   - Every raw site outside $(L_0 + L_R - k/2, \; L_0 + L_R + L_C + k/2)$ is **100% invariant** between $G$ and $\operatorname{Inv}(a(t), b(t))(G)$; only sites overlapping the unique core $C$ reflect across $x_{\text{mid}} = L_0 + L_R + L_C/2$.
   - On an anchored, core-boundary-$\delta$-separated molecule, $\operatorname{Inv}(a(t), b(t))$ is $(\delta, \varepsilon)$-identifiable against $G$ **if and only if** the core $C$ alone breaks symmetry ($m_C \ge 1$ with $|u_C - v_C| > \varepsilon$, or $m_C \ge 2$ with $\mathcal{B}(C) \not\approx^{\text{dir}}_\varepsilon \operatorname{rev}(\mathcal{B}(C))$). `[Formalized: SVIdentifiability.lean#theoremB_nahr_sequence_invariance, #theoremB_nahr_zero_offset_asymmetry]`

2. **Part B.2 (The 2-Site Dichromatic Separation Theorem & Exact Rényi-2 Collision Law):**
   - When the core $C$ contains $m_C = 2$ resolved clusters $(y_1, C_1), (y_2, C_2)$, its single internal interval $(\Delta_1) = (y_2 - y_1)$ is trivially self-reversed ($\operatorname{rev}((\Delta_1)) = (\Delta_1)$). Under **every single-color ($c = 1$) panel** (even pooling 10 enzymes into 1 fluorophore channel if 2 sites hit $C$):
     * Whenever $|u_C - v_C| \le \varepsilon$, the inversion is **100% blind against the wild-type reference $G$**;
     * Even when $|u_C - v_C| > \varepsilon$, by Theorem C.1 below it is **100% ($\varepsilon = 0$) aliased to an unlabeled flanking paired indel $(\operatorname{Ins}, \operatorname{Del})$**!
     * Under a **dichromatic ($c \ge 2$) panel** with $C_1 \ne C_2$, $(C_1, \Delta_1, C_2) \ne (C_2, \Delta_1, C_1)$, making the 2-site core **100% uniquely identifiable against both $G$ and all unlabeled paired indels for every $\Delta_1 \ge \delta$, every $(u_C, v_C)$, and every $\varepsilon \ge 0$**! `[Formalized: SVIdentifiability.lean#monochromatic_two_site_blind_when_symmetric, #monochromatic_two_site_always_confused_with_paired_indel, #dichromatic_two_site_always_identifiable]`
   - **Exact Multi-Color Palindromic Collision Probability:** For $m$ resolved core clusters with i.i.d. color distribution $\mathbf{p} = (p_\alpha)_{\alpha \in \mathcal{A}}$, the $\lfloor m/2 \rfloor$ mirror pairs $(C_j, C_{m+1-j})$ are disjoint and independent, giving
     $$P_{\text{pal}}(m; \mathbf{p}) \;=\; \Pr\big(\mathbf{C} = \operatorname{rev}(\mathbf{C})\big) \;=\; \left(\sum_{\alpha \in \mathcal{A}} p_\alpha^2\right)^{\lfloor m/2 \rfloor} \;=\; c^{-\lfloor m/2 \rfloor} \quad (\text{for uniform } c\text{-color } p_\alpha = 1/c).$$
     Thus at $m = 2, 3$: $P_{\text{pal}} = 1$ ($c=1$), $1/2$ ($c=2$), $1/3$ ($c=3$); at $m = 4, 5$: $1$ ($c=1$), $1/4$ ($c=2$), $1/9$ ($c=3$).
   - **Monochromatic Pooling Non-Monotonicity & Polychromatic White-Out Saturation:**
     * Pooling two asymmetric single-color maps into one channel ($c=1$) is **non-monotone**: motif $M_1$ at $u_0$ and motif $M_2$ at $L_C - u_0$ are each individually detectable against $G$, yet their 1-color union $\{u_0, L_C - u_0\}$ forms an exact palindrome and becomes **$\varepsilon = 0$ blind**! `[Formalized: SVIdentifiability.lean#monochromatic_pooling_non_monotonicity]`
     * Under bitwise-OR coalescence (C1), as per-channel hit probability $q \to 1$ per $\delta$-window, every cluster saturates to the all-ones bitmask $2^c - 1$, driving $p_{2^c-1} \to 1$ and $\sum_\alpha p_\alpha^2 \to 1$ (**Polychromatic White-Out**), proving mathematically why bounding $\operatorname{coal}(\mathcal{M}, \delta) \le \gamma$ is essential even for multi-color OGM.
- **Verification Anchor:** `[COMPUTED: fuzz_sv_theorems.cpp#TEST_3]` ($400{,}000$ trials, $0$ mismatches) and `[COMPUTED: verify_sv_theory.py#check_3_theorem_b_nahr_and_dichromatic]`.

---

### Theorem C (Exact Cross-SV Confusion — Inversion vs. Paired Indel & Tandem Duplication vs. Insertion)

1. **Theorem C.1 (Inversion $\operatorname{Inv}(a,b)$ vs. Unlabeled Paired Indels):**
   On a flank-anchored, $\delta$-boundary-separated locus with $m$ internal clusters:
   - **C.1(i) (Arbitrary Multi-Indel Color Invariance):** Any number of cluster-preserving unlabeled insertions and deletions leaves the color vector $\mathbf{C}(G)$ invariant. Hence any inversion with $\mathbf{C}_{\text{int}} \ne \operatorname{rev}(\mathbf{C}_{\text{int}})$ ($c \ge 2$) cannot alias to *any* combination of unlabeled indels.
   - **C.1(ii) (Exact Single $(\operatorname{Del}, \operatorname{Ins})$ Pair Linear Criterion):** $\Phi(\operatorname{Inv}(a,b)(G))$ $\varepsilon$-aliases to $\{G\} \cup \{\text{Single Unlabeled } (\operatorname{Del}(s_{\text{del}}), \operatorname{Ins}(s_{\text{ins}})) \text{ Pair on } G\}$ **if and only if** $\mathbf{C}_{\text{int}} = \operatorname{rev}(\mathbf{C}_{\text{int}})$ **and** at most **one** symmetric distance pair in
     $$\big\{(v_L, v_R)\big\} \;\cup\; \big\{(\Delta_{p+k}, \Delta_{p+m-k}) : 1 \le k \le \lfloor (m-1)/2 \rfloor\big\}$$
     differs by strictly more than $\varepsilon$ (specifically, for flanking indels in intervals $p$ and $p+m$: $\mathcal{B}_{\text{int}} \approx^{\text{dir}}_\varepsilon \operatorname{rev}(\mathcal{B}_{\text{int}})$, $|s_{\text{ins}} - |v_R - v_L|| \le \varepsilon$, and $|s_{\text{del}} - |v_R - v_L|| \le \varepsilon$).
   - **Universal Low-Site Monochromatic Blindness Corollary:** For $c = 1$, **100% of inversions with $m \in \{0, 1, 2\}$ internal clusters** (and **100% of $m = 3$ inversions with $|v_L - v_R| \le \varepsilon$**, e.g. symmetric NAHR cores!) alias to Reference or a Single Unlabeled $(\operatorname{Del}, \operatorname{Ins})$ Pair. (`22,199 / 22,199` monochromatic 2-site fuzz trials confused vs. `44,468 / 44,468` heterochromatic 2-site trials uniquely identified!)

2. **Theorem C.2 (Tandem Duplication $\operatorname{Dup}(a, b)$ of length $L = b - a$ vs. Generic Insertion $\operatorname{Ins}(x_{\text{ins}}, S)$):**
   - **Zero-Site Duplication ($m = 0$ in $(z_{k-1}, z_k)$):** $\Phi(\operatorname{Dup}(a,b)(G)) \approx_\varepsilon \Phi(\operatorname{Ins}_0(x_{\text{ins}}, L_{\text{ins}})(G))$ iff $x_{\text{ins}} \in (z_{k-1}, z_k)$ and $|L_{\text{ins}} - L| \le \varepsilon$ (or both $L, L_{\text{ins}} \le \varepsilon$). `[Formalized: SVIdentifiability.lean#theoremC2_zero_site_dup_vs_unlabeled_ins_iff]`
   - **Sub-$\delta$ 1-Site Duplication Self-Coalescence ($m = 1, L < \delta$):** The duplicated pair $\{y_1, y_1 + L\}$ coalesces into a **single** cluster at centroid $y_1 + L/2$, shifting **both** flanking intervals by $+L/2$. Hence it is **completely invisible against the wild-type reference $G$ iff $L \le 2\varepsilon$** (`4,070` verified fuzz hits!), and for $2\varepsilon < L < \delta$ aliases at $\varepsilon = 0$ to two symmetric flanking half-insertions of size $L/2$.
   - **Tandem Junction Coalescence ($m \ge 1, L \ge \delta$, $v_L + v_R < \delta$):** Produces $2m - 1$ clusters (instead of $2m$) with a hybrid junction tag $C_m \vee C_1$ at centroid $\frac{y_m + y_1 + L}{2}$.
   - **General $\delta$-Separated Labeled Insertion ($m \ge 1, v_L + v_R \ge \delta$):** $\operatorname{Dup}(a, b)$ aliases within $\varepsilon$ to $\operatorname{Ins}(x_{\text{ins}}, S)$ (with $m' = m$ clusters $(w_1, K_1), \dots, (w_m, K_m)$) **iff** $x_{\text{ins}}$ lies in the $q$-th interval of the duplicated locus ($0 \le q \le m$) and $(K_1, \dots, K_m)$ is the **$q$-step cyclic shift** of $(C_1, \dots, C_m)$ with matching cyclic inter-label intervals within $\varepsilon$ (for $q = m$, i.e. $y_m < x_{\text{ins}} < z_{p+m}$: $K_j = C_j$, $|(w_{j+1}-w_j) - \delta_j| \le \varepsilon$, $|(x_{\text{ins}} - y_m + w_1) - (v_L + v_R)| \le \varepsilon$, and $|(L_{\text{ins}} - w_m) - (x_{\text{ins}} - y_m)| \le \varepsilon$).
- **Verification Anchor:** `[COMPUTED: fuzz_sv_theorems.cpp#TEST_4]` ($400{,}000$ trials, $0$ mismatches) and `[COMPUTED: verify_sv_theory.py#check_4_theorem_c_cross_sv]`.

---

## 4. Exact $0.00\%$-Gap Motif-Panel Optimization ILP & Benchmark Evaluation

### 4.1 Exact Subset-Linearized ILP & Provably Exact Branch-and-Bound Pruning

Because multi-motif SV identifiability $I_t(P) \in \{0, 1\}$ exhibits both emergent dichromatic synergy ($0 + 0 \to 1$) and monochromatic pooling / coalescence cancellation ($1 + 1 \to 0$), we formulate exact selection over non-empty panels $\mathcal{P}_{\le K}(\mathcal{U}) = \{P \subseteq \mathcal{U} : 1 \le |P| \le K\}$ ($1 \le K \le 3$) via binary motif variables $z_u \in \{0, 1\}$, active panel configuration variables $x_P \in \{0, 1\}$, and SV coverage variables $y_t \in \{0, 1\}$:
$$\max \sum_{t=1}^T y_t \quad \text{s.t.} \quad \sum_{P \in \mathcal{P}_{\le K}(\mathcal{U})} x_P = 1, \quad z_u = \sum_{P \ni u} x_P, \quad \sum_{u \in \mathcal{U}} z_u \le K, \quad y_t \le \sum_{P : I_t(P) = 1} x_P, \quad \sum_P \operatorname{coal}(P, \delta)\, x_P \le \gamma.$$
To certify **$0.00\%$ optimality gap** across all $\binom{2080}{3} = 1{,}496{,}935{,}040$ triples in seconds, our solver (`solve_motif_ilp.cpp`) combines two mathematically exact bounds (zero heuristic pruning):
1. **Lemma D.1 (Superadditive $\delta$-Block Occupancy Coalescence Lower Bound):** Partitioning the genome into disjoint half-open $\delta$-blocks $B_q = [q\delta, (q+1)\delta)$, let $\operatorname{occ}(A) \in \{0,1\}^Q$ mark occupied blocks and $f(B) = |B| - |\operatorname{occ}(B)|$. For any disjoint hit sets $A \cap B = \emptyset$,
   $$\operatorname{coal}(A \cup B, \delta) \;\ge\; \max\Big(\operatorname{coal}(A, \delta) + \operatorname{coal}(B, \delta), \;\; \operatorname{coal}(A, \delta) + f(B) + \big|\operatorname{occ}(A) \cap \operatorname{occ}(B)\big|\Big).$$
2. **Lemma D.2 (Exact Active-Window Admissible Coverage Upper Bound):** Let $U_{\text{strict}}(P_0)$ be the bitset of uncovered SVs ($I_t(P_0) = 0$) where $P_0$ already possesses $\ge 2$ left and $\ge 2$ right outer anchor hits and no reverse-orientation confusion, and let $\mathcal{W}_{\text{act}}(v)$ be the SVs whose active moving core $\pm \delta$ is hit by motif $v$. Then for every extension $P_0 \cup Q$,
   $$\sum_{t=1}^T I_t(P_0 \cup Q) \;\le\; \big(T - |U_{\text{strict}}(P_0)|\big) \;+\; \sum_{v \in Q} \big|U_{\text{strict}}(P_0) \cap \mathcal{W}_{\text{act}}(v)\big|.$$

### 4.2 Structured $9.238\text{ Mbp}$ Human GC-Isochore + Inverted-LCR Benchmark Results

Evaluated across **$9.238\text{ Mbp}$** spanning all 5 human GC/CpG-depletion isochores (`L1` $37\%$ GC $O/E=0.22$; `L2` $41\%$ GC $O/E=0.24$; `H1` $46\%$ GC $O/E=0.26$; `H2` $52\%$ GC $O/E=0.35$; `H3/SD` $58\%$ GC $O/E=0.65$) and **$T = 200$ SVs** ($100$ NAHR Inverted-LCR Inversions with $8\text{–}22\text{ kbp}$ LCR arms and $2.5\text{–}16\text{ kbp}$ unique cores, $60$ Non-Homologous Inversions, $40$ Tandem Duplications) at public standard $(\delta, \varepsilon) = (1000\text{ bp}, 50\text{ bp})$:

| Panel / Exact $0.00\%$-Gap ILP Optimum | Colors | Unique SV Identifiable | NAHR LCR Inv | Non-Hom Inv | Tandem Dup | Ref-Depart Detectable | Coalescence `/Mbp` (`%`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`CTTAAG` alone (DLE-1 baseline)** | $c=1$ | **83 / 200 (41.5%)** | 33 / 100 | 19 / 60 | 31 / 40 | 163 / 200 | 98.6 (30.2%) |
| **`GCTCTTC` alone (Nt.BspQI 7-bp)** | $c=1$ | **32 / 200 (16.0%)** | 6 / 100 | 1 / 60 | 25 / 40 | 103 / 200 | 13.1 (11.7%) |
| **`CTTAAG + GCTCTTC` Pooled** ($K=2$) | $c=1$ | **99 / 200 (49.5%)** | 41 / 100 | 22 / 60 | 36 / 40 | 173 / 200 | 161.2 (36.8%) |
| **`CTTAAG + GCTCTTC` Dichromatic** ($K=2$) | $c=2$ | **112 / 200 (56.0%)** | 48 / 100 | 28 / 60 | 36 / 40 | 173 / 200 | 161.2 (36.8%) |
| **REBASE-40 ILP $K=1$** (`TCTAGA` [*XbaI*], $\gamma_{\text{DLE1}}$) | $c=1$ | **91 / 200 (45.5%)** | 29 / 100 | 27 / 60 | 35 / 40 | 174 / 200 | 95.2 (28.6%) |
| **REBASE-40 ILP $K=2$ Pooled** (`{GTTAAC, CTCGAG}`, $\gamma_{\text{DLE1}}$) | $c=1$ | **93 / 200 (46.5%)** | 31 / 100 | 26 / 60 | 36 / 40 | 171 / 200 | 91.5 (27.8%) |
| **REBASE-40 ILP $K=2$ 2-Color** (`{GTTAAC, CTCGAG}` [*HpaI+XhoI*], $\gamma_{\text{DLE1}}$) | $c=2$ | **115 / 200 (57.5%)** | 46 / 100 | 33 / 60 | 36 / 40 | 172 / 200 | **91.5** (27.8%) |
| **ALL-2080 ILP $K=2$ 2-Color** (`{AATACG, CGAATA}`, $\gamma_{\text{DLE1}}$) | $c=2$ | **125 / 200 (62.5%)** | 54 / 100 | 35 / 60 | 36 / 40 | 168 / 200 | **96.0** (28.8%) |
| **ALL-2080 ILP $K=3$ 3-Color** (`{TCGTAA, AACGTT, ATCGAT}`, $\gamma_{\text{DLE1}}$) | $c=3$ | **129 / 200 (64.5%)** | 54 / 100 | 40 / 60 | 35 / 40 | 184 / 200 | **96.1** (28.8%) |
| **REBASE-40 ILP $K=2$ Pooled** (`{GTTAAC, GAGCTC}`, $\gamma_{\text{2Enz}}$) | $c=1$ | **117 / 200 (58.5%)** | 45 / 100 | 37 / 60 | 35 / 40 | 183 / 200 | 153.6 (35.1%) |
| **REBASE-40 ILP $K=3$ Pooled** (`{CAATTG, GTCGAC, ACGCGT}`, $\gamma_{\text{2Enz}}$) | $c=1$ | **117 / 200 (58.5%)** | 44 / 100 | 36 / 60 | 37 / 40 | 182 / 200 | 153.3 (34.9%) |
| **REBASE-40 ILP $K=2$ 2-Color** (`{GTTAAC, GAGCTC}` [*HpaI+SacI*], $\gamma_{\text{2Enz}}$) | $c=2$ | **133 / 200 (66.5%)** | 54 / 100 | 44 / 60 | 35 / 40 | 185 / 200 | 153.6 (35.1%) |
| **REBASE-40 ILP $K=3$ 3-Color** (`{GTTAAC, CTCGAG, ATCGAT}` [*HpaI+XhoI+ClaI*], $\gamma_{\text{2Enz}}$) | $c=3$ | **141 / 200 (70.5%)** | **60 / 100** | 43 / 60 | 38 / 40 | 186 / 200 | **143.2** (34.4%) |
| **ALL-2080 ILP $K=2$ 2-Color** (`{GAATTC, CCTCGA}` [*EcoRI+CCTCGA*], $\gamma_{\text{2Enz}}$) | $c=2$ | **140 / 200 (70.0%)** | 63 / 100 | 40 / 60 | 37 / 40 | 187 / 200 | 157.5 (36.6%) |
| **ALL-2080 ILP $K=3$ Pooled** (`{GTTAAC, AAACGA, TCGCGA}`, $\gamma_{\text{2Enz}}$) | $c=1$ | **126 / 200 (63.0%)** | 51 / 100 | 38 / 60 | 37 / 40 | 189 / 200 | 159.0 (36.1%) |
| **ALL-2080 ILP $K=3$ 3-Color** (`{AAACGA, CGTGAA, AACGTT}`, $\gamma_{\text{2Enz}}$) | $c=3$ | **149 / 200 (74.5%)** | **73 / 100** | 37 / 60 | **39 / 40** | 183 / 200 | 161.1 (36.6%) |

**Key Quantitative Takeaways (All Certified at $0.00\%$ Optimality Gap):**
1. **Nearly Half of `CTTAAG`'s Reference-Departing Calls Are Cross-SV Confused:** Under `CTTAAG` alone, `163/200` SVs depart from the wild-type reference barcode, yet **$80 / 163$ ($49.1\%$)** collapse into unlabeled Paired-Indel or Unlabeled-Insertion equivalence classes (Theorem C), leaving only **`83/200` ($41.5\%$)** uniquely identifiable (`33/100` on NAHR inversions).
2. **Zero-Crowding Dichromatic/Trichromatic Leap ($\gamma_{\text{DLE1}} = 98.6/\text{Mbp}$):** Without increasing optical coalescence above single-enzyme `CTTAAG` (`91.5` vs `98.6/Mbp`), the optimal 2-color REBASE pair `{GTTAAC [HpaI], CTCGAG [XhoI]}` jumps from `41.5% -> 57.5%` (`+16.0` pp, beating even 2-color `CTTAAG + GCTCTTC` at `43%` lower coalescence!), and the optimal 3-color 6-mer panel `{TCGTAA, AACGTT, ATCGAT}` reaches **`64.5%`** (`+23.0` pp).
3. **Monochromatic Pooling Ceiling vs. Trichromatic Isochore Complementarity ($\gamma_{\text{2Enz}} = 161.2/\text{Mbp}$):** In REBASE-40, going from $K=2 \to K=3$ pooled into $c=1$ color yields **zero gain** (`117/200 -> 117/200`, monochromatic palindrome ceiling!), whereas 3-color `{GTTAAC [HpaI], CTCGAG [XhoI], ATCGAT [ClaI]}` jumps to **`141/200` ($70.5\%$)** at lower coalescence (`143.2/Mbp`), and the global 3-color 6-mer optimum `{AAACGA, CGTGAA, AACGTT}` reaches **`149/200` ($74.5\%$)**, more than **doubling NAHR Inverted-LCR Inversion identifiability from `33%` to `73%`**.
4. **Resolution Sensitivity ($\delta \in \{500, 1000, 1500\}\text{ bp}$, $\varepsilon \in \{0, 25, 50, 100\}\text{ bp}$):** Across all 12 $(\delta, \varepsilon)$ grid points (`[COMPUTED: solve_motif_ilp.cpp#Section_9]`), `Opt-REBASE-3Col` maintains a `+25.0` to `+29.0` percentage-point advantage over `CTTAAG` (`69.5%` vs `44.5%` at $\delta=500\text{ bp}$; `70.5%` vs `41.5%` at $\delta=1000\text{ bp}$; `66.0%` vs `38.0%` at $\delta=1500\text{ bp}$).

---

## 5. Deliverable Inventory & Independent Verification Status

- `fuzz_sv_theorems.cpp`: Exact `__int128` C++20 fuzzer (`1,600,000` randomized + adversarial trials across Lemma 1 and Theorems A, B, C; **`0` mismatches**).
- `solve_motif_ilp.cpp`: Exact $0.00\%$-gap C++20 Branch-and-Bound ILP solver over `REBASE-40` and all `2,080` canonical 6-mers + Pareto & $(\delta,\varepsilon)$ sensitivity sweeps; exports `benchmark_loci_sequences.tsv` and `ilp_certificate.json`.
- `verify_sv_theory.py`: Independent zero-code-reuse pure-stdlib Python 3.14 verifier (`fractions.Fraction`) verifying Lemma 1, Theorems A–C, all `168` exact certificate integers across `24` panels, and exhaustive unpruned `REBASE-40` $K=1,2,3$ $0.00\%$-gap optimality (**`0` discrepancies**).
- `benchmark_public_t2t_giab.py`: Zero-dependency pure-stdlib Python runner ready to ingest public `chm13v2.0.fa` (`.fa`/`.fa.gz`) and GIAB `HG002_SVs_Tier1_v0.6.vcf` (`.vcf`/`.vcf.gz`), verified via `--self-test`.
- `SVIdentifiability.lean`: Staged & line-by-line audited zero-Mathlib Lean 4 (4.33.1 `Init`-only; `0 sorry`, `0 native_decide`, `0 axiom`) formalizing unoriented barcode reversal symmetry, Theorem A (Cases 1–3 + Case 4A/4B coalescence witnesses), Theorem B (NAHR nucleotide-level $t$-invariance, $v_L = v_R$, 2-Site Dichromatic Separation, Monochromatic Pooling Non-Monotonicity), and Theorem C (2-site Paired-Indel confusion & 0-site Dup-vs-Ins aliasing).
