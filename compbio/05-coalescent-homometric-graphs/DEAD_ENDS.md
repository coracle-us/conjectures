# Dead Ends & Falsified Hypotheses Log — Problem #5

Following error-corrected mathematical research hygiene, every naive conjecture or intermediate algorithmic shortcut that was falsified during exploration is recorded below with its exact counterexample so it is never repeated.

---

### Dead End 1: Restricting Candidate Critical Thresholds $W^*(M)$ to Sub-Barcode Spans of $M$
- **Naive Hypothesis:** Since the site-clipped sub-barcode multiset $\mathcal{S}_{\le W}^{\text{clip}}(M)$ only changes when $W$ crosses a pairwise site distance $x_b - x_a$ of $M$, one might binary-search for $W^*(M)$ exclusively over $\{x_b - x_a : 1 \le a < b \le m\}$.
- **Exact Obstruction & Counterexample:** **FALSIFIED** on the 4-site colored map $M = (1 \xrightarrow{3} 3 \xrightarrow{2} 2 \xrightarrow{1} 3)$.
  - All positive sub-barcode spans of $M$ are $\{1, 2, 3, 5, 6\}$ (`4` is **not** a sub-barcode span of $M$).
  - At $W = 3$, $M' = (1 \xrightarrow{3} 3 \xrightarrow{1} 2 \xrightarrow{2} 3) \not\cong M$ satisfies $\mathcal{S}_{\le 3}^{\text{clip}}(M') = \mathcal{S}_{\le 3}^{\text{clip}}(M)$.
  - At $W = 4$, $\mathcal{S}_{\le 4}^{\text{clip}}(M) = \mathcal{S}_{\le 3}^{\text{clip}}(M)$ is unchanged, **yet $M$ becomes uniquely reconstructible at $W = 4$** because $M'$ gains the span-4 sub-barcode $(1 \xrightarrow{3} 3 \xrightarrow{1} 2)$, whose *absence* in $\mathcal{S}_{\le 4}^{\text{clip}}(M)$ eliminates $M'$ (*Negative-Evidence Resolution*).
- **Resolution:** Binary search in exact backtracking must cover all candidate spans across competing isomers (all integers in $[\max \Delta_i, L + 1]$ after clearing denominators), which aligned exact backtracking with our algebraic repeat formula (`Proposition A.4`).

---

### Dead End 2: Discrete Site-Index Interleaving & Naive 3-Way Minimum Flank Extension for Triple Repeats
- **Naive Hypothesis:** Extending Ukkonen's triple-repeat formula to variable-length interval maps via $L_{\text{naive}}(x, y, z) = \min(\Delta_{x-1}, \Delta_{y-1}, \Delta_{z-1}) + \operatorname{span}(R) + \min(\Delta_{x+r-1}, \Delta_{y+r-1}, \Delta_{z+r-1})$ and testing interleaving strictly on discrete site indices $a_1 < b_1 < a_2 < b_2$.
- **Exact Obstruction & Counterexample:** **FALSIFIED** on $29 / 4{,}003$ adversarial maps, exemplified by the 6-site map $M = (1 \xrightarrow{4} 2 \xrightarrow{1} 1 \xrightarrow{4} 2 \xrightarrow{6} 1 \xrightarrow{4} 2)$ vs $M' = (1 \xrightarrow{4} 2 \xrightarrow{6} 1 \xrightarrow{4} 2 \xrightarrow{1} 1 \xrightarrow{4} 2)$.
  - Naive 3-way minimum across the three copies of $R = (1 \xrightarrow{4} 2)$ gives $\min(\infty, 1, 6) + 4 + \min(1, 6, \infty) = 1 + 4 + 1 = 6$, whereas exact ground truth is **$W^*(M) = 11$**!
  - Why: swapping the `-1-` and `-6-` spacers changes flank pairs $\{(\infty, 1), (1, 6), (6, \infty)\} \mapsto \{(\infty, 6), (6, 1), (1, \infty)\}$, which preserves **both** left-marginal and right-marginal 1-sided flank distributions! Resolution requires bridging *both* flanks simultaneously ($1 + 4 + 6 = 11$). In continuous circular coordinates, `0x6 [R_3]` and `[R_3] 0x6` share the discrete site index $i_2 = 4$ while having distinct continuous start coordinates $\text{pos}[4] - 6 < \text{pos}[4] - 1$ that strictly interleave with `0x6 [R_1]` and `[R_2] 0x6`!
- **Resolution:** Formulating Move II using trimmed continuous circular cut coordinates (`s = (pos[i] - cut_l) mod C_len`) with both 4-point strict interleaving and 3-point shared-anchor transpositions achieved **12,003 / 12,003 (100.000%)** exact matches (`0` mismatches).

---

### Dead End 3: Attempting a Universal Lower Bound $W^*(I_\delta^{\text{cent}}(G)) \ge \frac{1}{5} W^*(G, 0)$ from $\delta = 0$
- **Naive Hypothesis:** Because Centroid Single-Linkage Coalescence is reversal-symmetric ($I_\delta^{\text{cent}}(\operatorname{rev}(G)) = \operatorname{rev}(I_\delta^{\text{cent}}(G))$) and any single-linkage chain collapse of physical width $w$ leaves behind empty flanking gaps of width $\ge w/2$ (forcing $\max \Delta_i \ge w/2$), $W^*(I_\delta^{\text{cent}}(G))$ might be universally lower-bounded by a constant fraction of $W^*(G, 0)$.
- **Exact Obstruction & Counterexample:** **FALSIFIED mid-proof** by auditing the non-triviality side condition `M2.canonical() != M.canonical()`!
  - Take $G = X \cdot R \cdot Y \cdot \operatorname{rev}(R) \cdot Z$ where $(R, \operatorname{rev}(R))$ are untouched $100\text{ kbp}$ inverted arms (all gaps $\ge 5{,}000\text{ bp}$), $X = (6000) \ne (7000) = \operatorname{rev}(Z)$, and the spacer $Y$ has raw gaps $(4999, 1, 4, 4998) \ne \operatorname{rev}(Y)$.
  - At $\delta = 0$, $Y$ is asymmetric so $W^*(G, 0) > 100{,}000\text{ bp}$.
  - At $\delta = 5\text{ bp}$, the 3-site micro-cluster $\{4999, 5000, 5004\}$ merges into its exact centroid $5001$, turning $Y$ into $(5001, 5001) = \operatorname{rev}(Y)$ (an exact palindrome!). Flipping $Y$ becomes the identity operation, and $W^*(G, 5)$ drops instantaneously to $7{,}000\text{ bp}$ — an arbitrarily large $\Lambda\times$ drop from $\delta = 0$ without touching a single site of $R$ (*Core-Symmetrization Repeat Annihilation*, `Theorem B.2` & Lean Witness B).

---

### Dead End 4: Naive Positive-Factorization Intuition for 2-Color Rosenblatt–Seymour Homometric Sets
- **Naive Hypothesis A:** Expecting $(1 + z^p)(1 + z^a + z^b)$ to yield a surviving 2-color $n = 6$ homometric pair by coloring the two 3-point translates of $Q$ with Color 1 and Color 2.
  - **Falsification:** Any 2-term $\{0,1\}$-polynomial $P(z) = 1 + z^p$ is self-reciprocal ($P^* = P$), so $P Q^*$ is simply the global reflection $(P Q)^*$, which is congruent to $P Q$! Every non-congruent $n = 6$ homometric pair (such as $\{0,1,2,6,8,11\}$ vs $\{0,1,6,7,9,11\}$) requires a factor $(1 - z^3 + z^5)$ with a **negative coefficient**, causing **100% (62/62)** of non-monochromatic 2-colorings to eliminate the collision.
- **Naive Hypothesis B:** Concluding from $n = 6$ that 2-color homometricity requires composite Minkowski-sum cardinality $n \ge 3 \times 3 = 9$ (so prime $n = 7$ should also have 100% 2-color elimination).
  - **Falsification:** Exhaustive C++20 enumeration of $n = 7$ uncovered **8 surviving 2-colorings** starting at $d = 12$: $A_7 = \{0,1,3,6\}_{c=2} \sqcup \{7,8,12\}_{c=1}$ vs $B_7 = \{0,1,5\}_{c=1} \sqcup \{6,7,9,12\}_{c=2}$, driven by cyclotomic factors paired with mutually reciprocal non-cyclotomic virtual factors $(1 - z^2 + z^3)$ and $(1 - z + z^3)$ making the cross-color polynomial $(1+z+z^5)(1+z^3+z^5+z^6)$ palindromic!

---

### Dead End 5: Searching for $7 \to 6$ Centroid $\delta$-Coalescent Homometric Collisions on $\mathbb{Z}$ at $\delta = 2$
- **Naive Hypothesis:** Since Left-Anchor coalescence at $\delta = 2$ produces non-congruent $7 \to 6$ homometric collisions at diameter $d = 22$ by splitting one cluster into a gap-1 doublet $\{x, x+1\}$, Centroid coalescence at $\delta = 2$ should also admit a $7 \to 6$ collision around $d \approx 22$.
- **Exact Obstruction:** **IMPOSSIBLE AT ALL DIAMETERS (`Lemma C.1`)**. Under Centroid coalescence at $\delta = 2$, a $7 \to 6$ collapse on $\mathbb{Z}$ produces five integer points $S_5 \subset \mathbb{Z}$ and one half-integer point $h \in \mathbb{Z} + \frac{1}{2}$. Partitioning $\Delta$ into $\mathbb{Z}$ vs $\mathbb{Z} + \frac{1}{2}$ isolates $\Delta(S_5)$ (uniquely fixing $S_5$ by $n = 5$ rigidity) and $\{|h - s| : s \in S_5\}$ (forcing $S_5$ symmetric and $h_B = d - h_A$). Equal-size non-congruent Centroid collisions at $\delta = 2$ require **$|A| = |B| = 8 \to 6$** via an integer-centroid 3-cluster $\{x-1, x, x+1\} \mapsto x$ (minimal diameter $d = 22$, formalized in Lean Witness C).
