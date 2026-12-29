# Probe Results — Equivariant Reverse-Complement Mykkeltveit Theory, `rc-MDS` / `dsUHS`, and Exact Canonical Minimizer & Local-Scheme Density Bounds

**Workspace:** `/Users/mcbee/Documents/GitHub/coracle/conjectures/compbio/01-canonical-minimizers/`
**Deliverables:**
- `probe_canonical_density.cpp` — Exact zero-float `__int128` C++20 solver (`Canonical-OptMini`: $O(n^2 2^n)$ SOS-Zeta Subset DP for forward/T1/T3 minimizers up to $16! \approx 2.09 \times 10^{13}$ orders + monotone-bitset `dsUHS`-pruned Branch-and-Bound for non-forward T2/T2A canonical minimizers + constraint-propagated de Bruijn B&B for local schemes).
- `probe_rc_mykkeltveit.cpp` — Exact zero-float $\mathbb{Z}[\zeta_{2k}]/(\zeta^k + 1)$ Fourier & Mykkeltveit verifier, pure necklace $\operatorname{rc}$-classifier, and exact cycle-packing Branch-and-Bound solver for `rc-MDS` and `dsUHS`.
- `verify_independent.py` — Zero-code-reuse Python 3.14 `fractions.Fraction` independent verifier (Hierholzer circular de Bruijn superstring simulator, transfer-automaton DP, $\mathbb{Q}[\zeta]/(\zeta^k+1)$ algebra, and 3-color DFS / exhaustive subset proofs).
- `CanonicalMinimizers.lean` — Clean zero-Mathlib Lean 4.33.1 formalization (`0 sorry`, `0 native_decide`).
- `DEAD_ENDS.md` — Falsified hypotheses, exact counterexamples, and structural obstructions.

---

## Executive Summary of Major Discoveries

### Discovery 1: Canonical Minimizers Strictly Beat *Every* Forward Minimizer at Even $k$ (Including DNA $q = 4, k = 2$)
Contrary to the widespread folklore that folding $k$-mers into canonical space ($\rho(\operatorname{rc}(x)) = \rho(x)$) necessarily degrades or at best ties minimum sampling density ($\Delta_{\operatorname{rc}} \ge 0$), exact rational optimization across all permutations reveals a sharp **even-$k$ vs. odd-$k$ dichotomy**:

1. **DNA ($q = 4, k = 2$, solved to 100% exactness over all $10! = 3{,}628{,}800$ canonical orders vs. all $16! = 20{,}922{,}789{,}888{,}000$ forward orders):**
   - At **$w = 2$**: $d_{\mathrm{can\text{-}min, T2}}^* = d_{\mathrm{can\text{-}min, T3}}^* = \mathbf{159/256} \approx 0.621094 < \mathbf{81/128} = 162/256 \approx 0.632813 = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta_{\operatorname{rc}} = \mathbf{-3/256}$).
   - At **$w = 3$**: $d_{\mathrm{can\text{-}min, T2}}^* = \mathbf{467/1024} \approx 0.456055 < \mathbf{469/1024} \approx 0.458008 = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta_{\operatorname{rc}} = \mathbf{-1/512}$).
   - At **$w \in \{4, 5, 6\}$**: a phase crossover occurs where $d_{\mathrm{can\text{-}min, T2}}^* > d_{\mathrm{fwd\text{-}min}}^*$ by tiny margins ($+27/65536$ at $w=4$, $+955/524288$ at $w=5$, $+89579/16777216$ at $w=6$).
2. **Binary ($q = 2, k = 2$):** Canonical minimizers under T2 **strictly beat every forward minimizer across ALL tested window sizes $w \in \{2, 3, 4, 5, 6\}$** ($5/8 < 11/16$, $15/32 < 1/2$, $99/256 < 25/64$, $165/512 < 21/64$, $1171/4096 < 75/256$). Crucially, at even $w \in \{2, 4, 6\}$, window length $\ell = w + 1$ is **odd**, so **zero palindromic windows exist** — T2 is 100% strictly strand-equivariant on *every* window of *every* string while still strictly beating all $4!$ forward minimizers.
3. **Binary ($q = 2, k = 4$):** At $w = 2$, $d_{\mathrm{can\text{-}min, T2}}^* = d_{\mathrm{can\text{-}min, T3}}^* = \mathbf{37/64} < \mathbf{19/32} = d_{\mathrm{fwd\text{-}min}}^*$, hitting Kille et al.'s strengthened forward lower bound $g'_2(2, 4) = 37/64$ with **zero gap**; at $w = 3$, T2 matches $d_{\mathrm{fwd\text{-}min}}^* = g'_2(3, 4) = \mathbf{7/16}$ exactly.
4. **Odd $k$ ($k \in \{1, 3, 5\}$ for $q = 2$; $k = 3$ for DNA $q = 4$):** $\Delta_{\operatorname{rc}} > 0$ **everywhere** for canonical minimizers (though a Mode-B canonical *local* scheme beats $d_{\mathrm{fwd\text{-}min}}^*$ at $q=2, k=1, w=4$: $1/2 < 9/16$).
5. **Comparison against Kille et al.'s forward lower bounds $g_q(w, k)$ and $g'_q(w, k)$:** No tested canonical minimizer or canonical local scheme drops below $g'_q(w, k)$ (several beat $g_q(w, k)$? No, $g'_q(w, k) \ge g_q(w, k)$, and at $(q=2, k=2, w=2)$ and $(q=2, k=4, w=2, 3)$ canonical minimizers attain $g'_2(w, k)$ *tightly* where standard forward minimizers fail at $w=2$).

**Exact Two-Part Mechanism Explaining $\Delta_{\operatorname{rc}} < 0$ at Even $k$:**
- **Mechanism M1 (Homopolymer Equivariant Tie-Breaking + Palindrome Priority Separation, active even for *forward* canonical schemes at $w=2$):** Every standard forward minimizer breaks ties uniformly leftmost, forcing $f(a^\ell) = 0$ on *every* homopolymer $a^\ell$. A strand-equivariant canonical minimizer instead sets $f(a^\ell) = 0$ for $a < \bar{a}$ and $f(\bar{a}^\ell) = w - 1$, unlocking extra uncharged transitions $f(W_0) = 1 \to f(W_1) = 0$ out of $\bar{a}^\ell$. Simultaneously, when $k$ is even, the $q^{k/2}$ palindromic $k$-mers (`01, 10` or `AT, TA, CG, GC`) are singleton $\operatorname{rc}$-orbits whose ranks do *not* tie with each other (e.g. `{01} < {00, 11} < {10}` achieves $5/8 < 11/16$ at $q=2, k=2, w=2$).
- **Mechanism M2 (Controlled Non-Forwardness of T2 at $w \ge 3$):** Under Martayan–Groot Koerkamp innermost tie-breaking (T3), canonical minimizers remain strictly **forward** (Theorem 3, formalized in Lean 4), so at $w = 3$ on DNA $k=2$, T3 is lower-bounded by $59/128 = 472/1024 > 469/1024 = d_{\mathrm{fwd\text{-}min}}^*$. Switching to canonical-window tie-breaking (T2) allows rare backward jumps when adjacent windows flip canonical strand orientation, dropping density to $467/1024 < 469/1024$ (and $15/32 < 1/2$ at $q=2, k=2, w=3$).

---

### Discovery 2: Exact Parity Dichotomy for Reverse-Complement Minimum Decycling Sets (`rc-MDS`) and the Zero-Potential Palindrome-Antichain Theorem
Let $M_q^*(k) = \sum_{p \mid k} M_q(p)$ be the classical Mykkeltveit minimum decycling set size of the de Bruijn graph $B(q, k)$. We prove and verify an exact parity dichotomy for $\operatorname{rc}$-closed decycling sets $U = \operatorname{rc}(U) \subseteq \Sigma^k$:

1. **Even-$k$ Tightness:** For **every tested even $k$** ($q = 2, k \in \{2, 4, 6, 8\}$; $q = 4, k \in \{2, 4\}$; $q = 6, k = 2$) as well as $k = 1$, **an $\operatorname{rc}$-closed decycling set of exact classical Mykkeltveit size exists**:
   $$|\operatorname{rc-MDS}(q, k)| = M_q^*(k), \qquad |\operatorname{rc-MDS}(q, k) / \operatorname{rc}| = P_{\mathrm{pair}}(q, k) + P_{\mathrm{self}}(q, k).$$
   By our **Self-RC Necklace Parity Theorem** (Theorem 4 below), every self-RC pure $k$-necklace has even period $p \mid k$ and contains *exactly two* antipodal $k$-mer palindromes, allowing a weight-1 palindromic transversal on every self-RC pure cycle.
2. **Odd-$k$ Strict Excess ($k \ge 3$):** For **every tested odd $k \ge 3$**, $|\operatorname{rc-MDS}(q, k)| > M_q^*(k)$ strictly:
   - Binary ($q = 2$): gaps at $k = 3, 5, 7$ are **$+2, +4, +8$** ($6 > 4$, $12 > 8$, $28 > 20$ — matching $2^{(k-1)/2}$!).
   - DNA ($q = 4, k = 3$): **$|\operatorname{rc-MDS}(4, 3)| = 30 > 24 = M_4^*(3)$** (gap **$+6$**, requiring $15$ canonical 3-mer orbits instead of $12$).
3. **Why Naive Imaginary-Axis Mykkeltveit Fails & Why Odd $k$ Has an Topological Barrier:**
   - Under the half-shifted Fourier map $\widetilde{Z}(x) = \sum_{j=0}^{k-1} \varphi(x_j) e^{i\pi(2j+1)/k}$ ($\varphi(\bar{a}) = -\varphi(a)$), we prove $\widetilde{Z}(\operatorname{rc}(x)) = -\overline{\widetilde{Z}(x)}$ and $\widetilde{Z}(\sigma(x)) = e^{-2\pi i/k}\widetilde{Z}(x)$. However, every de Bruijn edge $x \to y$ satisfies the exact invariant $\operatorname{Im}(e^{i\pi/k}\widetilde{Z}(y)) = \operatorname{Im}(e^{-i\pi/k}\widetilde{Z}(x))$, placing the phase attractor at $\theta = 0$ and repeller at $\theta = \pi$. Cutting an $\operatorname{rc}$-invariant wedge around $+i\mathbb{R}_{>0}$ (`ImagWedge`) **fails to decycle $B(q, k)$ for all $k \ge 3$** because real-axis cycles (`010 <-> 101`) jump straight from $\theta = 0$ to $\theta = \pi$.
   - Viewing $B(q, k) = L(B(q, k-1))$, for odd $k$ the base vertices of length $k - 1$ contain $q^{(k-1)/2}$ palindromes $\mathcal{P}_{k-1}$. By our **Zero-Potential Palindrome-Antichain Theorem** (Theorem 5, formalized in `CanonicalMinimizers.lean`), in any $\operatorname{rc}$-symmetric DAG $B(q, k-1) \setminus U$, the antisymmetric topological potential $\Phi(v) = \tau(v) - \tau(\operatorname{rc}(v))$ strictly increases along every surviving edge while $\Phi(p) = 0$ for all $p \in \mathcal{P}_{k-1}$, forcing *every* non-empty directed walk between $(k-1)$-mer palindromes to be cut by $U$.

---

## 1. Exact Definitions & Formal Taxonomy

Let $\Sigma = \{0, \dots, q-1\}$ ($q \in \{2, 4\}$ even) carry the fixed-point-free complement involution $\bar{a} = (q - 1) - a$ ($0 \leftrightarrow 1$ for $q = 2$; $\mathrm{A}=0 \leftrightarrow \mathrm{T}=3, \mathrm{C}=1 \leftrightarrow \mathrm{G}=2$ for $q = 4$), and define $\operatorname{rc}(w_0 \cdots w_{\ell-1}) = \overline{w_{\ell-1}} \cdots \overline{w_0}$. Let $\ell = w + k - 1$ be the window length ($w$ consecutive $k$-mers).

1. **Local & Forward Schemes:**
   - A (general, possibly multi-selecting) **local scheme** is a map $F: \Sigma^\ell \to \mathcal{P}_{\ge 1}(\{0, \dots, w-1\})$ (single-position when $F(W) = \{f(W)\}$).
   - A single-position local scheme $f: \Sigma^\ell \to \{0, \dots, w-1\}$ is **forward** iff $f(B[1..\ell]) \ge f(B[0..\ell-1]) - 1$ for every $(w+k)$-mer $B \in \Sigma^{w+k}$.
   - **Exact Zero-Float Density Formula:** In a uniform i.i.d. infinite string (equivalently, circular de Bruijn sequence of order $C = 2w + k - 2$), central $k$-mer index $w - 1$ of context $U \in \Sigma^{2w+k-2}$ is sampled iff $\exists i \in \{0, \dots, w-1\}$ with $(w - 1 - i) \in F(U[i .. i + \ell))$. Hence:
     $$d(F) = \frac{N(F)}{q^{2w+k-2}} \in \mathbb{Q}, \qquad \text{and if } f \text{ is forward, } d(f) = \frac{\#\{B \in \Sigma^{w+k} : f(B[1..\ell]) \ne f(B[0..\ell-1]) - 1\}}{q^{w+k}}.$$
2. **Canonical Local Schemes (Mode A vs. Mode B):**
   - For every non-palindromic window $W \ne \operatorname{rc}(W)$, strand equivariance requires $F(\operatorname{rc}(W)) = \{w - 1 - j : j \in F(W)\}$ (i.e. $f(\operatorname{rc}(W)) = w - 1 - f(W)$ for single-position schemes).
   - When $\ell = w + k - 1$ is **odd** ($w, k$ same parity), **no palindromic windows exist** (`no_odd_palindrome`), so Mode A and single-position Mode B coincide.
   - When $\ell = w + k - 1$ is **even** ($w, k$ opposite parity), $q^{\ell/2}$ palindromic windows $W = \operatorname{rc}(W)$ exist:
     * **Mode A (Strict Double-Stranded Invariance):** $F(\operatorname{rc}(W)) = \{w - 1 - j : j \in F(W)\}$ holds for *all* $W$, including $W = \operatorname{rc}(W)$. If $w$ is odd and $k$ is even, $F(W) = \{(w-1)/2\}$ (or $\{j, w-1-j\}$) is legal; if $w$ is even and $k$ is odd, $2j = w - 1$ has no integer solution, so $|F(W)| \ge 2$ (`modeA_palindrome_needs_distinct_pair`).
     * **Mode B (Single-Position Canonical Local Scheme):** $|F(W)| = 1$ everywhere, enforcing $f(\operatorname{rc}(W)) = w - 1 - f(W)$ on all $W \ne \operatorname{rc}(W)$ and breaking symmetry deterministically to a single index $f(W) \in \{0, \dots, w-1\}$ on $W = \operatorname{rc}(W)$.
3. **Canonical Minimizer Schemes ($\rho(x) = \rho(\operatorname{rc}(x))$ on $\mathcal{O}_k = \Sigma^k / \operatorname{rc}$):**
   Let $I(W) = \arg\min_{0 \le j < w} \rho(W[j..j+k))$:
   - **T1 (Read-Strand Leftmost):** $f(W) = \min I(W)$. Forward, *not* strand-equivariant when $|I(W)| \ge 2$.
   - **T2 (Canonical-Window Tie-Breaking, Mode B):** $f(W) = \min I(W)$ if $W \le_{\text{lex}} \operatorname{rc}(W)$, else $\max I(W)$. Strand-equivariant on all $W \ne \operatorname{rc}(W)$; *not* forward for $w \ge 3$. (**T2A** is its strict Mode-A counterpart selecting $\{\min_{\text{inner}} I(W), w - 1 - \min_{\text{inner}} I(W)\}$ when $W = \operatorname{rc}(W)$).
   - **T3 (Martayan–Groot Koerkamp Innermost Canonical Tie-Breaking):** Restrict $I(W)$ to $I_{\mathrm{in}}(W) = \arg\min_{j \in I(W)} |2j - (w - 1)|$, then pick $\min I_{\mathrm{in}}(W)$ if $W \le_{\text{lex}} \operatorname{rc}(W)$ else $\max I_{\mathrm{in}}(W)$. **Simultaneously strand-equivariant on all $W \ne \operatorname{rc}(W)$ AND strictly forward!**

---

## 2. Complete Exact Rational Density Tables

### Table 1: Binary Alphabet ($q = 2$), $k \in \{1, 2, 3, 4\}$, $w \in \{2, 3, 4, 5, 6\}$
*(All entries are exact reduced rationals $N / 2^{2w+k-2}$; `<=` indicates an exact forward-canonical-local upper bound where unrestricted non-forward local B&B exceeds tractable branching).*

| $k$ | $w$ | $g_2(w,k)$ | $g'_2(w,k)$ | $d_{\mathrm{fwd\text{-}min}}^*$ | $d_{\mathrm{fwd\text{-}loc}}^*$ | $d_{\mathrm{can\text{-}T1}}^*$ | $d_{\mathrm{can\text{-}T3}}^*$ | $d_{\mathrm{can\text{-}T2}}^*$ | $d_{\mathrm{can\text{-}T2A}}^*$ | $d_{\mathrm{canloc\text{-}B}}^*$ | $d_{\mathrm{canloc\text{-}A}}^*$ | $d_{\mathrm{gen\text{-}loc}}^*$ | Regime / Key Phenomenon |
| :-: | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 1 | 2 | `3/4` | `3/4` | `3/4` | `3/4` | `1` | `7/8` | `7/8` | `1` | `3/4` | `1` | `3/4` | Parity obstruction: Mode A $= 1 > 3/4 =$ Mode B |
| 1 | 3 | `9/16` | `9/16` | `5/8` | `9/16` | `1` | `1` | `13/16` | `13/16` | `5/8` | `5/8` | `9/16` | $\ell = 3$ odd; Mode A $=$ Mode B $= d_{\mathrm{fwd\text{-}min}}^*$ |
| 1 | 4 | `7/16` | `7/16` | `9/16` | `7/16` | `1` | `27/32` | `53/64` | `53/64` | **`1/2`** | `9/16` | `7/16` | **Mode B canonical local (`1/2`) < fwd-min (`9/16`)!** |
| 1 | 5 | `23/64` | `23/64` | `17/32` | `23/64` | `1` | `1` | `13/16` | `13/16` | `<=7/16` | `<=7/16` | — | Forward canonical local (`7/16`) < fwd-min (`17/32`) |
| 1 | 6 | `19/64` | `19/64` | `33/64` | — | `1` | `107/128` | `209/256` | `417/512` | — | — | — | $k=1$ has only 1 canonical orbit `{0,1}` |
| **2** | **2** | `9/16` | `5/8` | `11/16` | `5/8` | `11/16` | **`5/8`** | **`5/8`** | **`5/8`** | **`5/8`** | **`5/8`** | `5/8` | **T2 & T3 (`5/8`) BEAT fwd-min (`11/16`), hit $g'_2$!** |
| **2** | **3** | `7/16` | `7/16` | `1/2` | `15/32` | `1/2` | `1/2` | **`15/32`** | `1/2` | **`15/32`** | `1/2` | `15/32` | **T2 (`15/32`) BEATS fwd-min (`1/2`), matches gen-loc!** |
| **2** | **4** | `23/64` | `23/64` | `25/64` | `3/8` | `25/64` | `25/64` | **`99/256`** | **`99/256`** | `<=3/8` | `<=3/8` | — | **$\ell=5$ odd (0 pals): T2/T2A (`99/256`) < fwd-min (`100/256`)!** |
| **2** | **5** | `19/64` | `19/64` | `21/64` | — | `21/64` | `21/64` | **`165/512`** | **`167/512`** | — | — | — | **Both T2 (`165/512`) & T2A (`167/512`) < fwd-min (`168/512`)!** |
| **2** | **6** | `33/128` | `33/128` | `75/256` | — | `75/256` | `75/256` | **`1171/4096`** | **`1171/4096`** | — | — | — | **$\ell=7$ odd (0 pals): T2/T2A (`1171/4096`) < fwd-min (`1200/4096`)!** |
| 3 | 2 | `5/8` | `5/8` | `5/8` | `5/8` | `23/32` | `23/32` | `23/32` | `13/16` | `11/16` | `13/16` | `5/8` | Odd $k=3$: $\Delta_{\operatorname{rc}} > 0$; Mode A (`13/16`) > Mode B (`11/16`) |
| 3 | 3 | `23/64` | `7/16` | `29/64` | `29/64` | `17/32` | `17/32` | `33/64` | `33/64` | `31/64` | `31/64` | — | Odd $k=3$: canloc (`31/64`) < can-min (`33/64`), $> 29/64$ |
| 3 | 4 | `19/64` | `43/128` | `23/64` | — | `27/64` | `27/64` | `27/64` | `115/256` | — | — | — | Odd $k=3$: $\Delta_{\operatorname{rc}} = +4/64 = +1/16$ |
| 3 | 5 | `33/128` | `35/128` | `19/64` | — | `45/128` | `45/128` | `179/512` | `179/512` | — | — | — | Odd $k=3$: T2 (`179/512`) < T1, T3 (`180/512`) |
| 3 | 6 | `29/128` | `473/2048` | `65/256` | — | `159/512` | `159/512` | `2513/8192` | `325/1024` | — | — | — | Odd $k=3$: T2 (`2513/8192`) < T1, T3 (`2544/8192`) |
| **4** | **2** | `17/32` | `37/64` | `19/32` | `37/64` | `19/32` | **`37/64`** | **`37/64`** | **`37/64`** | **`37/64`** | **`37/64`** | `37/64` | **T2 & T3 (`37/64`) BEAT fwd-min (`38/64`), hit $g'_2$!** |
| **4** | **3** | `7/16` | `7/16` | `7/16` | `7/16` | `57/128` | `57/128` | **`7/16`** | **`7/16`** | **`7/16`** | **`7/16`** | `7/16` | **T2/T2A MATCH fwd-min & hit $g_2 = g'_2 = 7/16$!** |
| 4 | 4 | `33/128` | `43/128` | `87/256` | — | `91/256` | `23/64` | `89/256` | `89/256` | — | — | — | Small penalty $\Delta_{\operatorname{rc}} = +2/256 = +1/128$ |
| 4 | 5 | `29/128` | `35/128` | `145/512` | — | `151/512` | `19/64` | `303/1024` | `19/64` | — | — | — | $\Delta_{\operatorname{rc}} = +13/1024$ |
| 4 | 6 | `207/1024` | `473/2048` | `125/512` | — | `259/1024` | `133/512` | `521/2048` | `521/2048` | — | — | — | $\Delta_{\operatorname{rc}} = +21/2048$ |

### Table 2: Binary Alphabet ($q = 2$), $k = 5$ (Exact Over All $16! \approx 2.09 \times 10^{13}$ Canonical Orders via $2^{16}$ Subset DP)

| $k$ | $w$ | $g_2(w,5)$ | $g'_2(w,5)$ | $d_{\mathrm{can\text{-}T1}}^*$ | $d_{\mathrm{can\text{-}T3}}^*$ | Decimal ($T1$ / $T3$) |
| :-: | :-: | :---: | :---: | :---: | :---: | :---: |
| 5 | 2 | `37/64` | `37/64` | `79/128` | `79/128` | `0.617188` / `0.617188` |
| 5 | 3 | `99/256` | `411/1024` | `109/256` | `57/128` | `0.425781` / `0.445312` |
| 5 | 4 | `43/128` | `43/128` | `179/512` | `183/512` | `0.349609` / `0.357422` |
| 5 | 5 | `207/1024` | `35/128` | `295/1024` | `153/512` | `0.288086` / `0.298828` |
| 5 | 6 | `187/1024` | `473/2048` | `1/4` | `65/256` | `0.250000` / `0.253906` |

### Table 3: DNA Alphabet ($q = 4$), $k = 2$ — Exact Global Optima Over All $16!$ Forward Orders vs. All $10!$ Canonical Orders

| $w$ | $g_4(w,2)$ | $g'_4(w,2)$ | $d_{\mathrm{fwd\text{-}min}}^*$ ($16!$) | $d_{\mathrm{can\text{-}T1}}^*$ ($10!$) | $d_{\mathrm{can\text{-}T3}}^*$ ($10!$) | $d_{\mathrm{can\text{-}T2}}^*$ ($10!$) | $d_{\mathrm{can\text{-}T2A}}^*$ | $\Delta_{\operatorname{rc}} = d_{\mathrm{T2}}^* - d_{\mathrm{fwd}}^*$ | Optimal DNA Canonical 2-mer Order (Rank $0 \to 9$) |
| :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **2** | `65/128` | `77/128` | `81/128` (`0.632812`) | `81/128` | **`159/256`** (`0.621094`) | **`159/256`** (`0.621094`) | **`159/256`** | **`-3/256`** (**BEATS $16!$ FWD!**) | `AG/CT < CA/TG < AT < AA/TT < CG < AC/GT < CC/GG < GA/TC < GC < TA` |
| **3** | `103/256` | `439/1024` | `469/1024` (`0.458008`) | `59/128` | `59/128` (`0.460938`) | **`467/1024`** (`0.456055`) | `59/128` | **`-1/512`** (**BEATS $16!$ FWD!**) | `AG/CT < CG < CA/TG < AT < AA/TT < TA < GA/TC < CC/GG < AC/GT < GC` |
| 4 | `685/2048` | `685/2048` | `1479/4096` (`0.361084`) | `373/1024` | `1495/4096` (`0.364990`) | `23691/65536` (`0.361496`) | `23691/65536` | `+27/65536` (`+0.000412`) | `AG/CT < AT < CG < CA/TG < TA < AA/TT < GC < GA/TC < CC/GG < AC/GT` |
| 5 | `1171/4096` | `1171/4096` | `1231/4096` (`0.300537`) | `4969/16384` | `4985/16384` (`0.304260`) | `158523/524288` (`0.302359`) | `79469/262144` | `+955/524288` (`+0.001822`) | `AG/CT < AT < CG < CA/TG < TA < AA/TT < GA/TC < GC < CC/GG < AC/GT` |
| 6 | `8195/32768` | `8195/32768` | `8489/32768` (`0.259064`) | `17191/65536` | `17359/65536` (`0.264877`) | `4435947/16777216` (`0.264403`) | `4435947/16777216` | `+89579/16777216` (`+0.005339`) | `AG/CT < AT < CG < CA/TG < TA < AA/TT < GA/TC < GC < CC/GG < AC/GT` |

*(Look at the top 6 orbits of the optimal DNA $w = 4, 5, 6$ canonical orders: `{AG/CT, AT, CG, CA/TG, TA, AA/TT}` or `{AG/CT, CG, CA/TG, AT, AA/TT}` — 6 orbits of total raw size $2+1+1+2+1+2 = 9$ or $10$, closely tracking our exact `rc-MDS(4, 2)` of size 10 = 6 orbits!)*

### Table 4: DNA Alphabet ($q = 4$), $k = 3$ ($64$ 3-mers, $32$ Canonical Orbits — Mykkeltveit / Double-Wedge Priority + Steepest-Descent Exact Rational Local Optima)

| $w$ | $g'_4(w,3)$ | Best Forward Minimizer ($64$) | Best Canonical T1 ($32$) | Best Canonical T3 ($32$) | Best Canonical T2 ($32$) | Decimal (`fwd` / `T1` / `T3` / `T2`) |
| :-: | :---: | :---: | :---: | :---: | :---: | :--- |
| 2 | `77/128` | **`77/128`** (**TIGHT $= g'_4$!**) | `311/512` | `311/512` | `311/512` | `0.601562` / `0.607422` / `0.607422` / `0.607422` |
| 3 | `439/1024` | `1783/4096` | `1821/4096` | `941/2048` | `3689/8192` | `0.435303` / `0.444580` / `0.459473` / `0.450317` |
| 4 | `10923/32768` | `1427/4096` | `2911/8192` | `1477/4096` | `94395/262144` | `0.348389` / `0.355347` / `0.360596` / `0.360088` |
| 5 | `35747/131072` | `9455/32768` | `9799/32768` | `1247/4096` | `318589/1048576` | `0.288544` / `0.299042` / `0.304443` / `0.303830` |

---

## 3. Equivariant Reverse-Complement Mykkeltveit Theory, `rc-MDS`, and `dsUHS`

### Proved Theorems

* **Theorem 1 (Exact Cyclotomic Fourier Reflection, Shift, and Edge Identities):**
  For $\widetilde{Z}(x) = \sum_{j=0}^{k-1} \varphi(x_j) \zeta^{2j+1}$ ($\zeta = e^{i\pi/k}$, $\varphi(\bar{a}) = -\varphi(a)$):
  1. $\widetilde{Z}(\operatorname{rc}(x)) = -\overline{\widetilde{Z}(x)}$ identically in $\mathbb{Z}[\zeta]/(\zeta^k + 1)$ (hence $\operatorname{Re}\widetilde{Z}(x) = 0$ for every palindrome $x = \operatorname{rc}(x)$).
  2. $\widetilde{Z}(\sigma(x)) = \zeta^{-2} \widetilde{Z}(x) = e^{-2\pi i/k} \widetilde{Z}(x)$.
  3. Along every de Bruijn edge $x \to y$ ($x = a u, y = u b$), $\zeta \widetilde{Z}(y) - \zeta^{-1} \widetilde{Z}(x) = \varphi(b) - \varphi(a) \in \mathbb{Z}$, so $\operatorname{Im}(e^{i\pi/k}\widetilde{Z}(y)) = \operatorname{Im}(e^{-i\pi/k}\widetilde{Z}(x))$.
* **Theorem 2 (Palindromic-Window Parity Obstruction — formalized in `CanonicalMinimizers.lean`):**
  When $w$ is even and $k$ is odd ($\ell = w + k - 1$ even), no single-position local scheme $f: \Sigma^\ell \to \{0, \dots, w-1\}$ can satisfy $f(\operatorname{rc}(W)) = w - 1 - f(W)$ for all $W \in \Sigma^\ell$, and every Mode-A set-valued scheme must select $\ge 2$ distinct positions on every palindromic window.
* **Theorem 3 (Forwardness of Innermost Canonical Tie-Breaking — formalized in `CanonicalMinimizers.lean`):**
  If $1 \le a < b < w$ satisfy $|2b - (w-1)| \le |2a - (w-1)|$, then $|2(b-1) - (w-1)| < |2(a-1) - (w-1)|$ strictly. Consequently, every canonical minimizer under T3 satisfies $f(W_1) \ge f(W_0) - 1$.
* **Theorem 4 (Self-RC Pure Necklace Parity Theorem):**
  Every self-reverse-complementary pure $k$-necklace $C = \operatorname{rc}(C)$ in $B(q, k)$ has **even** minimal period $p \mid k$ (so $P_{\mathrm{self}}(q, k) = 0$ for all odd $k$) and contains **exact two** antipodal $k$-mer palindromes $\{y, \sigma^{p/2}(y)\}$.
  *Proof sketch:* On a periodic word $x$ of period $p \mid k$ with $\operatorname{rc}(x) = \sigma^t(x)$, $x_{j+t} = \overline{x_{-1-j \bmod p}}$. If $t$ were odd, setting $j = (-1-t)/2$ yields $x_s = \overline{x_s}$, contradicting $\bar{a} \ne a$. Thus $t = 2r$ is even, so $y = \sigma^r(x) \in C$ satisfies $\operatorname{rc}(y) = y$. Since odd-length words cannot be palindromes, $k$ is even; if $p$ were odd, $p \mid (k/2)$ would make $y[0..p-1]$ an odd-length palindrome, contradiction. Thus $p$ is even and $2r' \equiv t \pmod p$ has exactly two solutions $r, r + p/2$. $\square$
* **Theorem 5 (Zero-Potential Palindrome-Antichain Theorem & Binary Sub-Alphabet Lifting — formalized in `CanonicalMinimizers.lean`):**
  Viewing $B(q, k) = L(B(q, k-1))$ for odd $k = 2m + 1$, let $U = \operatorname{rc}(U) \subseteq \Sigma^k$ be any $\operatorname{rc}$-closed decycling set and $\tau$ any topological order on the $\operatorname{rc}$-symmetric DAG $H = B(q, 2m) \setminus U$. Then $\Phi(v) := \tau(v) - \tau(\operatorname{rc}(v))$ satisfies $\Phi(u) < \Phi(v)$ for every edge $u \to v \in E(H)$ and $\Phi(p) = 0$ for all $q^m$ palindromes $p \in \mathcal{P}_{2m}$. Hence no non-empty directed path in $H$ can connect any two $2m$-mer palindromes. Furthermore, partitioning $\Sigma$ into $q/2$ disjoint complement pairs $\{a_i, \bar{a}_i\}$ gives:
  $$|\operatorname{rc-MDS}(q, k)| - M_q^*(k) \;\ge\; \frac{q}{2}\Big(|\operatorname{rc-MDS}(2, k)| - M_2^*(k)\Big).$$

### Table 5: Exact `rc-MDS` Sizes vs. Pure Necklace Lower Bounds and Equivariant Mykkeltveit Cuts

| $q$ | $k$ | $M_q^*(k)$ | $P_{\mathrm{pair}}$ | $P_{\mathrm{self}}$ | $\widetilde{Z}=0$ Cycles | Pure LB $|U|$ | **Exact OPT $|U|$** | Pure LB Orbits | **Exact OPT Orbits** | Imag-Axis Wedge | Symm. Real Double-Wedge | Exact Excess $|U| - M_q^*(k)$ |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- |
| 2 | 1 | 2 | 1 | 0 | 0 | 2 | **2** | 1 | **1** | `2 (OK)` | `2 (OK)` | **`0` (TIGHT)** |
| 2 | 2 | 3 | 1 | 1 | 2 | 3 | **3** | 2 | **2** | `3 (OK)` | `3 (OK)` | **`0` (TIGHT)** |
| 2 | 3 | 4 | 2 | 0 | 2 | 4 | **6** | 2 | **3** | `4 (FAIL)` | `6 (OK)` | **`+2` (STRICT GAP)** |
| 2 | 4 | 6 | 2 | 2 | 3 | 6 | **6** | 4 | **4** | `7 (FAIL)` | `10 (OK)` | **`0` (TIGHT)** |
| 2 | 5 | 8 | 4 | 0 | 2 | 8 | **12** | 4 | **6** | `8 (FAIL)` | `14 (OK)` | **`+4` (STRICT GAP)** |
| 2 | 6 | 14 | 5 | 4 | 5 | 14 | **14** | 9 | **9** | `19 (FAIL)` | `28 (OK)` | **`0` (TIGHT)** |
| 2 | 7 | 20 | 10 | 0 | 2 | 20 | **28** | 10 | **14** | `20 (FAIL)` | `38 (OK)` | **`+8` (STRICT GAP)** |
| 2 | 8 | 36 | 14 | 8 | 6 | 36 | **36** | 22 | **22** | `46 (FAIL)` | `76 (OK)` | **`0` (TIGHT)** |
| 4 | 1 | 4 | 2 | 0 | 0 | 4 | **4** | 2 | **2** | `4 (OK)` | `4 (OK)` | **`0` (TIGHT)** |
| 4 | 2 | 10 | 4 | 2 | 4 | 10 | **10** | 6 | **6** | `10 (OK)` | `10 (OK)` | **`0` (TIGHT)** |
| 4 | 3 | 24 | 12 | 0 | 4 | 24 | **30** | 12 | **15** | `24 (FAIL)` | `44 (OK)` | **`+6` (STRICT GAP)** |
| 4 | 4 | 70 | 31 | 8 | 10 | 70 | **70** | 39 | **39** | `76 (FAIL)` | `136 (OK)` | **`0` (TIGHT)** |
| 6 | 2 | 21 | 9 | 3 | 6 | 21 | **21** | 12 | **12** | `21 (OK)` | `21 (OK)` | **`0` (TIGHT — held-out)** |

**Explicit Optimal `rc-MDS` Certificates (independently verified by 3-color DFS in `verify_independent.py`):**
- `q=2, k=2` (`|U|=3`, 2 orbits): `{00/11, 01}`
- `q=2, k=3` (`|U|=6`, 3 orbits): `{000/111, 001/011, 010/101}`
- `q=2, k=4` (`|U|=6`, 4 orbits): `{0000/1111, 0011, 0100/1101, 0101}`
- `q=4, k=2` (`|U|=10`, 6 orbits): `{AA/TT, AG/CT, AT, CA/TG, CC/GG, CG}`
- `q=4, k=3` (`|U|=30`, 15 orbits): `{AAA/TTT, AAT/ATT, ACA/TGT, ACG/CGT, ACT/AGT, AGA/TCT, AGC/GCT, AGG/CCT, ATA/TAT, ATC/GAT, CCA/TGG, CCC/GGG, CCG/CGG, CGC/GCG, GCA/TGC}`

**Open Conjectures Surfaced by Exact Data (Updated after Held-Out $k=9$ & $k=6$ Extensions):**
1. *Even-$k$ Reverse-Complement Mykkeltveit Conjecture:* For every even alphabet $q \ge 2$ and every **even** $k \ge 2$, $|\operatorname{rc-MDS}(q, k)| = M_q^*(k)$ (verified for all 7 tested even-$k$ pairs up to $256$ vertices).
2. *Binary Odd-$k$ Sub-$2^m$ Palindrome-Antichain Excess (`k = 9` Refutation of Naive $+2^m$):* At $k = 3, 5, 7$ ($m = 1, 2, 3$), exact excesses are $+2, +4, +8$. However, at held-out $k = 9$ ($m = 4, M_2^*(9) = 60$), `probe_deep_extensions.cpp` constructs an independently verified $\operatorname{rc}$-closed decycling set of size **$|U| = 74$** (`37` orbits, saved in `deep_certificates.txt`), proving $|\operatorname{rc-MDS}(2, 9)| - M_2^*(9) \le \mathbf{+14} < 16 = 2^4$ and refuting the naive $2^m$ extrapolation!
3. *Exact $w = 2$ Even-$k$ Homopolymer Gain Theorem & $k = 6$ ($64!$) Separation:* Formalized in `CanonicalMinimizers.lean` (`no_w2_rc_tie_even_k`, `homopolymer_pair_uncharged_gain`, `no_odd_self_rc_necklace`): for every even $k = 2m$, non-loop $\operatorname{rc}$-ties are impossible at $w = 2$, giving $d_{\mathrm{T1}}(\rho) - d_{\mathrm{T2}}(\rho) = q^{-(2m+2)} \sum_{a < \bar{a}} (r_a - s_a)$ (`+3/256` on DNA $k=2$; `+1/16, +1/64, +1/256` on Binary $k=2,4,6$). At $q = 2, k = 6, w = 2$, Canonical T2/T3 attains $g'_2(2, 6) = \mathbf{143/256}$ tightly, strictly beating all $64! \approx 1.27\times 10^{89}$ forward minimizers ($\ge 144/256 = 9/16$ by pure necklace unit propagation).

### Table 6: Exact Double-Stranded Universal Hitting Sets `dsUHS(q, k, w)` — `min_raw_size (min_canonical_orbits)`

| $(q, k) \setminus w$ | $w = 2$ | $w = 3$ | $w = 4$ | $w = 5$ | $w = 6$ | `rc-MDS` ($w \to \infty$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **$q=2, k=1$** | `2 (1)` | `2 (1)` | `2 (1)` | `2 (1)` | `2 (1)` | `2 (1)` |
| **$q=2, k=2$** | `3 (2)` | `3 (2)` | `3 (2)` | `3 (2)` | `3 (2)` | `3 (2)` |
| **$q=2, k=3$** | `8 (4)` | `6 (3)` | `6 (3)` | `6 (3)` | `6 (3)` | `6 (3)` |
| **$q=2, k=4$** | `10 (6)` | `9 (6)` | `7 (4)` | `7 (4)` | `6 (4)` | `6 (4)` |
| **$q=4, k=2$ (DNA)** | `12 (7)` | `11 (7)` | `10 (6)` | `10 (6)` | `10 (6)` | `10 (6)` |
