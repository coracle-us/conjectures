# Dead Ends & Falsified Hypotheses (`01-canonical-minimizers`)

Following error-corrected mathematical research discipline, every plausible conjecture or algorithmic route that was tested and falsified during this investigation is recorded here with its exact counterexample and structural obstruction.

---

## Dead End 1: "Canonicalization Always Penalizes Minimum Minimizer Density ($\Delta_{\operatorname{rc}} \ge 0$)"
* **Hypothesis:** Because a canonical minimizer order must satisfy $\rho(\operatorname{rc}(x)) = \rho(x)$ (collapsing $q^k$ distinct priorities down to $|\Sigma^k / \operatorname{rc}|$ priorities and creating mandatory ties whenever $x$ and $\operatorname{rc}(x)$ co-occur in a window), the minimum possible canonical minimizer density should be at least the minimum forward minimizer density: $d_{\mathrm{can\text{-}min}}^* \ge d_{\mathrm{fwd\text{-}min}}^*$.
* **Verdict:** **FALSIFIED for even $k$ across both Binary ($q=2$) and DNA ($q=4$)!**
* **Exact Counterexamples (independently verified by C++20 and `verify_independent.py`):**
  * **Binary $q = 2, k = 2$:** Canonical minimizer T2 strictly beats **every** forward minimizer across **all** tested window sizes $w \in \{2, 3, 4, 5, 6\}$:
    * $w = 2$: $d_{\mathrm{can\text{-}T2}}^* = d_{\mathrm{can\text{-}T3}}^* = \mathbf{5/8} < \mathbf{11/16} = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta = -1/16$).
    * $w = 3$: $d_{\mathrm{can\text{-}T2}}^* = \mathbf{15/32} < \mathbf{1/2} = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta = -1/32$).
    * $w = 4$ ($\ell = 5$ odd, **zero** palindromic windows, 100% strictly strand-equivariant): $d_{\mathrm{can\text{-}T2}}^* = d_{\mathrm{can\text{-}T2A}}^* = \mathbf{99/256} < \mathbf{25/64} = 100/256 = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta = -1/256$).
    * $w = 5$: $d_{\mathrm{can\text{-}T2}}^* = \mathbf{165/512} < d_{\mathrm{can\text{-}T2A}}^* = \mathbf{167/512} < \mathbf{21/64} = 168/512 = d_{\mathrm{fwd\text{-}min}}^*$.
    * $w = 6$ ($\ell = 7$ odd, 100% strictly strand-equivariant): $d_{\mathrm{can\text{-}T2}}^* = d_{\mathrm{can\text{-}T2A}}^* = \mathbf{1171/4096} < \mathbf{75/256} = 1200/4096 = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta = -29/4096$).
  * **Binary $q = 2, k = 4, w = 2$:** $d_{\mathrm{can\text{-}T2}}^* = d_{\mathrm{can\text{-}T3}}^* = \mathbf{37/64} < \mathbf{19/32} = 38/64 = d_{\mathrm{fwd\text{-}min}}^*$ (attaining Kille et al.'s bound $g'_2(2, 4) = 37/64$ exactly).
  * **DNA $q = 4, k = 2$ (exact optimum over all $10! = 3{,}628{,}800$ canonical orders vs all $16! = 20{,}922{,}789{,}888{,}000$ forward orders):**
    * $w = 2$: $d_{\mathrm{can\text{-}T2}}^* = d_{\mathrm{can\text{-}T3}}^* = \mathbf{159/256} \approx 0.621094 < \mathbf{81/128} = 162/256 \approx 0.632812 = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta = -3/256$).
    * $w = 3$: $d_{\mathrm{can\text{-}T2}}^* = \mathbf{467/1024} \approx 0.456055 < \mathbf{469/1024} \approx 0.458008 = d_{\mathrm{fwd\text{-}min}}^*$ ($\Delta = -1/512$).
* **Exact Mechanism:** Two distinct effects drive $\Delta_{\operatorname{rc}} < 0$ at even $k$:
  1. *Strand-equivariant homopolymer symmetry breaking* (active even at $w=2$ where every single-position scheme is forward): standard forward minimizers break ties uniformly leftmost ($f(a^\ell) = 0$ for all $a \in \Sigma$), whereas canonical tie-breaking assigns $f(a^\ell) = 0$ for $a < \bar{a}$ and $f(\bar{a}^\ell) = w - 1$, creating extra uncharged boundary transitions while even-$k$ palindromes (`01, 10` or `AT, TA, CG, GC`) remain independent singleton orbits whose relative priorities are unconstrained.
  2. *Localized non-forwardness of T2 at $w \ge 3$*: orientation flips between consecutive windows allow T2 to execute rare backward jumps ($f(W_1) < f(W_0) - 1$) that outperform every forward minimizer (and outperform forward innermost canonical tie-breaking T3).

---

## Dead End 2: "Single-Position Strand Equivariance $f(\operatorname{rc}(W)) = w - 1 - f(W)$ Holds Globally, or Midpoint Selection Is Costless When $w$ Is Odd"
* **Hypothesis A:** One can define a single-position local scheme $f: \Sigma^{w+k-1} \to \{0, \dots, w-1\}$ satisfying $f(\operatorname{rc}(W)) = w - 1 - f(W)$ for *all* windows $W \in \Sigma^{w+k-1}$.
* **Verdict A:** **IMPOSSIBLE whenever $w$ is even and $k$ is odd** ($\ell = w + k - 1$ even): palindromic windows $W = \operatorname{rc}(W)$ exist ($q^{\ell/2}$ of them) and force $2 f(W) = w - 1$, which has no integer solution (formalized as `even_w_odd_k_parity_obstruction` in `CanonicalMinimizers.lean`). Resolving this via strict double-stranded multi-selection (Mode A: selecting $\{j, w-1-j\}$ on palindromic windows) incurs a strict density penalty over Mode B (e.g. $q=2, k=1, w=2$: Mode A $= 1$ vs Mode B $= 3/4$; $q=2, k=1, w=4$: Mode A $= 9/16$ vs Mode B $= 1/2 < 9/16 = d_{\mathrm{fwd\text{-}min}}^*$).
* **Hypothesis B:** When $w$ is odd and $k$ is even ($\ell$ even), setting $f(W) = (w - 1)/2$ on palindromic windows $W = \operatorname{rc}(W)$ achieves strict single-position strand equivariance with zero density penalty over Mode B.
* **Verdict B:** **FALSIFIED!** At $(q=2, k=2, w=3)$, Mode B achieves $15/32$ while Mode A (forcing $f(W) = 1$ or $\{0, 2\}$ on palindromes) is bounded below by $1/2$. Likewise, on DNA $(q=4, k=2, w=3)$, T2 achieves $467/1024$ whereas T2A (strict Mode A on palindromic 4-mer windows) rises to $59/128 = 472/1024$.

---

## Dead End 3: "An Imaginary-Axis Symmetric Wedge Cut of $\widetilde{Z}(x)$ Yields an $\operatorname{rc}$-Closed Mykkeltveit Decycling Set"
* **Hypothesis:** Because $\widetilde{Z}(\operatorname{rc}(x)) = -\overline{\widetilde{Z}(x)}$ reflects across the imaginary axis and $\widetilde{Z}(\sigma(x)) = e^{-2\pi i/k}\widetilde{Z}(x)$ rotates by $-2\pi/k$, cutting the $\operatorname{rc}$-symmetric wedge $W_{\mathrm{sym}} = \{z \ne 0 : |\arg z - \pi/2| \le \pi/k\}$ (together with $\widetilde{Z}(x) = 0$) should decycle $B(q, k)$ at near-Mykkeltveit size.
* **Verdict:** **FALSIFIED for EVERY $k \ge 3$ (`ImagWedge = FAIL` for all $q \in \{2, 4\}, k \ge 3$)!**
* **Exact Obstruction:** Every de Bruijn edge $x \to y$ ($x = a u, y = u b$) satisfies $e^{i\pi/k}\widetilde{Z}(y) - e^{-i\pi/k}\widetilde{Z}(x) = \varphi(b) - \varphi(a) \in \mathbb{R}$, so $\operatorname{Im}(e^{i\pi/k}\widetilde{Z}(y)) = \operatorname{Im}(e^{-i\pi/k}\widetilde{Z}(x))$. This forces non-necklace phase drift toward the **real-axis attractor** $\theta = 0$ and away from the repeller $\theta = \pi$. Period-2 real-axis cycles like `010 <-> 101` ($\widetilde{Z} = +2 \leftrightarrow -2$) jump straight across the imaginary axis without ever entering $W_{\mathrm{sym}}$. Topologically, because $\operatorname{rc}$ reverses directed edges in $B(q, k)$, *every* forward Mykkeltveit attractor is mapped by $\operatorname{rc}$ to its repeller; symmetrizing the valid real-axis cut (`DblRealWedge` $= M_{\mathrm{real}} \cup \operatorname{rc}(M_{\mathrm{real}})$) always decycles $B(q, k)$ (`OK` for all $(q, k)$) at roughly $2 M_q^*(k)$ size.

---

## Dead End 4: "Minimum $\operatorname{rc}$-Closed Decycling Sets (`rc-MDS`) Match Classical Mykkeltveit Size $M_q^*(k)$ for All $k$"
* **Hypothesis:** Since pure $k$-necklaces partition $B(q, k)$ and every dual pair $\{C, \operatorname{rc}(C)\}$ can be hit symmetrically by $\{x, \operatorname{rc}(x)\}$ (cost 2 for 2 cycles) while every even-$k$ self-RC pure necklace contains 2 palindromes (cost 1 for 1 cycle), one might conjecture $|\operatorname{rc-MDS}(q, k)| = M_q^*(k)$ for all $(q, k)$.
* **Verdict:** **FALSIFIED for all odd $k \ge 3$ tested** (while **TRUE** for all even $k$ tested: $q=2, k \in \{2,4,6,8\}$, $q=4, k \in \{2,4\}$, $q=6, k=2$!).
  * $q = 2, k = 3$: $|\operatorname{rc-MDS}(2, 3)| = 6 > 4 = M_2^*(3)$ (gap $+2$).
  * $q = 2, k = 5$: $|\operatorname{rc-MDS}(2, 5)| = 12 > 8 = M_2^*(5)$ (gap $+4$).
  * $q = 2, k = 7$: $|\operatorname{rc-MDS}(2, 7)| = 28 > 20 = M_2^*(7)$ (gap $+8$).
  * $q = 4, k = 3$: $|\operatorname{rc-MDS}(4, 3)| = 30 > 24 = M_4^*(3)$ (gap $+6$).
* **Proved Structural Cause:** Viewing $B(q, k) = L(B(q, k-1))$, for odd $k$ the base vertices of length $k-1$ include $q^{(k-1)/2}$ palindromes $\mathcal{P}_{k-1}$. Under the antisymmetric topological potential $\Phi(v) = \tau(v) - \tau(\operatorname{rc}(v))$, $\Phi$ strictly increases along every surviving edge of $B(q, k-1) \setminus U$ while $\Phi(p) = 0$ for all $p \in \mathcal{P}_{k-1}$, forcing $\mathcal{P}_{k-1}$ to form a strict reachability antichain (`palindrome_antichain_obstruction` in `CanonicalMinimizers.lean`).

---

## Dead End 5: "Direct $2^{|\Sigma^k/\operatorname{rc}|}$ Subset DP for Non-Forward T2 Canonical Minimizers"
* **Obstruction:** Shur's $O(w \cdot 2^{q^k})$ subset DP relies on the forward $(w+k)$-mer charged-edge formula, where the single highest-priority orbit in $B \in \Sigma^{w+k}$ permanently decides whether $B$ is charged. Because T2 violates forwardness for $w \ge 3$, exact density must be evaluated on $(2w+k-2)$-mer contexts whose $w$ windows are decided at distinct ranks, breaking Markovian subset additivity.
* **Resolution:** Use $O(n^2 2^n)$ Subset DP + SOS Zeta Transform on forward schemes (standard forward minimizers up to $16!$, T1, and innermost canonical T3) to obtain an exact 6-ms optimal T3 baseline, then use T3 as the root upper-bound seed for an exact monotone-bitset Branch-and-Bound with `dsUHS` dead-orbit symmetry pruning (solving DNA $q=4, k=2, w=6$ over all $10! = 3{,}628{,}800$ canonical permutations in just `6,038` B&B nodes).

---

## Dead End 6: "Naive $+2^m$ Binary Odd-$k$ Excess Formula $|\operatorname{rc-MDS}(2, 2m+1)| - M_2^*(2m+1) = 2^m$"
* **Hypothesis:** From the first three odd orders $k = 3, 5, 7$ ($m = 1, 2, 3$), where exact optimal excesses over $M_2^*(k) = 4, 8, 20$ are $+2, +4, +8$ ($|U| = 6, 12, 28$), one naturally conjectures $|\operatorname{rc-MDS}(2, 2m+1)| - M_2^*(2m+1) = 2^m$ for all $m \ge 1$ (predicting $60 + 16 = 76$ at $k = 9, m = 4$).
* **Verdict:** **FALSIFIED at the very first held-out order $k = 9$ ($m = 4$)!**
* **Exact Counterexample (`deep_certificates.txt`, verified independently by Kahn DAG check in `verify_independent.py` Suite `[6/6]`):**
  `probe_deep_extensions.cpp` constructs an explicit $\operatorname{rc}$-closed decycling set $U \subset \{0,1\}^9$ of raw size **$|U| = 74$** (`37` canonical 9-mer orbits vs. $M_2^*(9) = 60$, `30` pure necklace pairs), establishing $|\operatorname{rc-MDS}(2, 9)| - M_2^*(9) \le \mathbf{+14} < 16 = 2^4$. Because higher-order $(2m)$-palindromes share overlapping antipalindromic bridges in $B(2, 8)$, hitting all palindrome-to-palindrome paths in $B(2, 8)$ requires strictly fewer than $2^m / 2 = 8$ extra orbit removals once $m \ge 4$.
