# Dead Ends, Falsified Hypotheses & Counterexamples (`DEAD_ENDS.md`)

During algebraic derivation, devil's-advocate fuzzing (`1,600,000` trials), and ILP calibration, six plausible shortcuts/hypotheses were systematically falsified and replaced by exact formulations:

## 1. Naive $5'$ Forward-Strand Motif Coordinate ($x = p$ vs. Canonical Midpoint $x = p + k/2$)
- **Hypothesis:** Assign a $k$-mer match $G[p : p+k] \in M_r$ the coordinate $x = p$.
- **Obstruction / Counterexample:** Under full-molecule reverse complement $G' = \operatorname{rc}(G)$, the $k$-mer occupying indices $\{p, \dots, p+k-1\}$ maps to start index $p' = N - k - p \ne N - p$, introducing a $(k - 1)$-bp shift ($5\text{ bp}$ for 6-mers, $6\text{ bp}$ for 7-mers) and breaking exact point-reflection $x' = a + b - x$ under $\operatorname{Inv}(a, b)$!
- **Resolution:** Assigning the physical double-stranded motif midpoint $x = p + \frac{k}{2}$ (stored as exact integer $2x = 2p + k$) satisfies $x' = (N - k - p) + \frac{k}{2} = N - x$ and $x_{\text{inv}} = a + b - x$ with **zero drift** for all even and odd $k$.

## 2. Leftmost-Site Cluster Coordinate (`z = min S`) under $\delta$-Coalescence
- **Hypothesis:** Localize a $\delta$-coalesced cluster $S = \{x_u < \dots < x_v\}$ at its leftmost site $z_{\text{left}} = x_u$.
- **Obstruction / Counterexample:** On an unoriented molecule, $G$ and $\operatorname{rc}(G)$ represent the *exact same physical DNA molecule* rotated $180^\circ$. For raw sites $\{1000, 1400, 5000\}$ on $N = 10000$ with $\delta = 500$, $z_{\text{left}}$ gives interval $5000 - 1000 = 4000$ on $G$, whereas $\operatorname{rc}(G)$ has raw sites $\{5000, 8600, 9000\}$ giving interval $8600 - 5000 = 3600 \ne 4000$ (`8,068 / 200,000` random DNA sequences fail physical rotation invariance at $\varepsilon = 0$!).
- **Resolution:** Optical PSF intensity superposition localizes unresolved fluorophores at the reflection-symmetric **centroid** $z = \frac{1}{|S|}\sum_{x \in S} x \in \mathbb{Q}$, which passed `200,000 / 200,000` rotation-invariance tests at $\varepsilon = 0$ across Models C1, C2a, and C2b.

## 3. Assuming $p = q$ Is Necessary for Reverse-Orientation Aliasing when $\varepsilon > 0$
- **Hypothesis:** On an unoriented molecule in the $\delta$-boundary-separated regime, $\Phi(G_{\text{inv}}) \approx^{\text{dir}}_\varepsilon \operatorname{rev}(\Phi(G))$ without $\Phi(G_{\text{inv}}) \approx^{\text{dir}}_\varepsilon \Phi(G)$ can only occur when left and right flanking cluster counts are equal ($p = q$).
- **Obstruction / Counterexample:** True at $\varepsilon = 0$ (proved via our Dihedral Orbit Collapse Lemma A.1), **false for every $\varepsilon > 0$**! Explicit witness at $\delta = 1000, \varepsilon = 50$ with $p = 1 \ne q = 0$ and $m = 2$: monochromatic sites $(1000, 5000, 9040)$ with $a = 3000, b = 11120$ give $|v_L - v_R| = |2000 - 2080| = 80 > 50$ (Direct fails), yet $\Phi(G_{\text{inv}}) = (1, 4080, 1, 4040, 1)$ matches $\operatorname{rev}(\Phi(G)) = (1, 4040, 1, 4000, 1)$ within $40 \le 50$ via 2-step triangle slack along the glide-reflection orbit!
- **Resolution:** Theorem A explicitly includes the exact permutation/interval glide-reflection criterion $\tau = \rho \circ \sigma_{\text{int}}$, achieving `0 / 400,000` discrepancies (capturing all `13,390` reverse-only fuzz hits).

## 4. Treating Observation $\Phi_{\mathcal{M},\delta}$ and Inversion $\operatorname{Inv}(a,b)$ as Commuting Operators
- **Hypothesis:** Test inversion identifiability by inverting the already-coalesced reference map $\Phi_{\mathcal{M},\delta}(G)$.
- **Obstruction / Counterexample:** Fails in both directions when $\mathrm{H}_{\text{sep}}$ is violated:
  - *False Negative (Anomaly 4A):* Raw sites $\{2000, 2800, 8000\}$ with $\delta = 1000, [a,b] = [2500, 4500]$ have pre-inversion cluster centroids $\{2400, 8000\}$ (**zero** observed clusters in $[2500, 4500]$!), yet $\operatorname{Inv}(2500, 4500)$ moves $2800 \mapsto 4200$ and splits the map into **3** clusters!
  - *False Positive (Anomaly 4B):* Asymmetric non-palindromic 2-color sites $(2200:\text{G}, 2500:\text{G}, 3100:\text{R})$ inside $[2000, 3200]$ flanked by $(1900:\text{G}, 3300:\text{G})$ collapse to the exact same centroid $2600$ and hybrid mask `3` at $\varepsilon = 0$!
- **Resolution:** Theorem A isolates $(\mathrm{H}_{\text{sep}})$ explicitly and classifies Anomalies 4A/4B; our ILP evaluates exact raw-sequence coalescence on both $G_t$ and $G'_t$.

## 5. Naive Additive Set-Cover ILP ($y_t \le \sum_{u : I_t(\{u\})=1} z_u$)
- **Hypothesis:** Formulate $K$-motif panel selection as standard linear set cover where panel $P$ covers SV $t$ iff at least one individual motif $u \in P$ covers SV $t$.
- **Obstruction / Counterexample:** Doubly invalid:
  1. *Misses Dichromatic Synergy ($0 + 0 \to 1$):* On a 2-site NAHR core where $u$ hits once and $v$ hits once, $I^{\text{uniq}}_t(\{u\}) = 0$ and $I^{\text{uniq}}_t(\{v\}) = 0$ (both confused with Paired Indels), yet $I^{\text{uniq}}_t(\{u, v\}_{c=2}) = 1$!
  2. *Ignores Monochromatic Pooling Cancellation ($1 + 1 \to 0$) & Polychromatic White-Out:* Pooling `{u, v}` into 1 color on symmetric offsets $\{u_0, L_C - u_0\}$ turns two Reference-detectable maps into an $\varepsilon = 0$ invisible palindrome!
- **Resolution:** Formulated the exact subset-linearized ILP over active panel configurations $x_P$ with provably admissible Branch-and-Bound bounds (Lemmas D.1 & D.2), certified against unpruned brute force at $0.00\%$ gap.

## 6. Sub-Poisson Coalescence Cap ($\gamma = 35\text{ coal/Mbp}$ on Raw 6-mers)
- **Hypothesis:** Impose $\gamma = 35\text{ coalesced sites/Mbp}$ at $\delta = 1000\text{ bp}$ as a primary 6-mer density cap.
- **Obstruction:** A standard non-CpG palindromic 6-mer (`CTTAAG`, $\lambda \approx 326\text{ raw sites/Mbp}$ across human GC isochores) naturally experiences Poisson proximity coalescence $\lambda(1 - e^{-\lambda\delta}) \approx 98.6\text{ coal/Mbp}$ ($30.2\%$). Setting $\gamma = 35/\text{Mbp}$ excluded `CTTAAG` itself and restricted feasible motifs solely to rare CpG-depleted 6-mers (`27.0%` coverage).
- **Resolution:** Calibrated primary ILP regimes directly to exact public baseline coalescence budgets — **Regime I ($\gamma_{\text{DLE1}} = 98.6/\text{Mbp}$, zero added crowding over `CTTAAG`)** and **Regime II ($\gamma_{\text{2Enz}} = 161.2/\text{Mbp}$, matched to `CTTAAG + GCTCTTC`)** — alongside the full Pareto sweep $\gamma \in [35, 220]/\text{Mbp}$.
