# `DEAD_ENDS.md` — Falsified Hypotheses, Obstructions, and Algorithmic Counterexamples

This ledger documents every false shortcut, subtle combinatorial obstruction, and algorithmic dead end encountered and resolved during our investigation of **Exact Bounded-Length Multi-Probe & Biochemically Constrained Double-Stranded $k$-mer Library Design**.

---

## Dead End 1: Raw Zero-Waste $\operatorname{rc}$-Eulerian Halving Without Modulo-$W$ Trail Splicing

* **Naive Hypothesis:** Adding $N_0 = (q^m - q)/2$ virtual return edge pairs $\{e^*_j, \iota(e^*_j)\}_{j=1}^{N_0}$ to $B(q, 2m) + \mathcal{P}$ and running $\operatorname{rc}$-Eulerian halving decomposes $B(q, 2m) + \mathcal{P}$ into $N_0$ open trails $Q_1, \dots, Q_{N_0}$ of total half-length $\sum_{i=1}^{N_0} \ell_i = M_q(2m)$ with zero wasted edges ($|D| = 0$). Slicing each $Q_i$ directly into probes of window capacity $W = L - 2m + 1$ should improve over `ShortCAKE`.
* **Why It Fails (Exact Counterexample):** Direct slicing yields $\sum_{i=1}^{N_0} \lceil \ell_i / W \rceil = (M_q(2m) + \sum_{i=1}^{N_0} ((-\ell_i) \bmod W)) / W$ probes. Across $N_0$ trails with generic remainders modulo $W$, boundary slack wastes $\approx \frac{W-1}{2W} N_0$ probes—often **strictly worse** than single-walk `ShortCAKE` slicing:
  * **$q=4, k=6, L=36$ ($W=31, M_4(6)=2{,}080, N_0=30$):** Raw zero-waste halving produces **82 probes**, worse than `ShortCAKE` (**70 probes**) and $+14$ above the information-theoretic bound (**68 probes**).
  * **$q=4, k=10, L=36$ ($W=27, M_4(10)=524{,}800, N_0=510$):** Un-spliced remainders waste $\sim 245$ probes ($\sim 19{,}683$ probes vs.\ `ShortCAKE`'s $19{,}512$).
* **Resolution:** $\operatorname{rc}$-preserving 2-trail vertex crossovers ($Q_i \times Q_j$ and $Q_i \times \operatorname{rc}(Q_j)$) paired with zero-cost remainder teleportation across locked ($\ell_k \equiv 0 \pmod W$) trails concentrate all nonzero remainders into a single trail, achieving $\lceil M_q(2m)/W \rceil$ identically ($68$ probes at $k=6, L=36$; $19{,}438$ probes at $k=10, L=36$).

---

## Dead End 2: Fixed Arbitrary Virtual-Edge Pairing in the Binary ($q = 2$) Sub-Threshold Regime ($N < N_0$)

* **Naive Hypothesis:** When $N < N_0$ and $N \cdot W \ge M_q(2m) + \operatorname{cost}_q(2m; N)$, any fixed pairing of the $2N$ unmatched vertex-deficit tokens into $N$ virtual return edge pairs allows 2-trail vertex crossovers to balance all $N$ trail lengths below $W$.
* **Why It Fails:** For binary alphabet $q = 2$, every non-palindrome vertex in $B(2, 2m)$ has out-degree $q = 2$, so a half-Eulerian decomposition visits $\{v, \operatorname{rc}(v)\}$ only $q / 2 = 1$ time! At $q = 2, k = 8, L = 35$ ($W = 28, M_2(8) = 136, N_0 = 7, N = 5, \operatorname{cost}_2(8; 5) = 3$), total windows are $139 \le 140 = 5 \times 28$ (only $1$ window of slack). A fixed virtual-edge pairing can isolate a short trail from under-capacity trails, stalling at $6 > 5$ probes; similarly, keeping only 1 visit slot per `(vertex, trail)` in the crossover hash table misses repeat visits with distinct residues modulo $W$.
* **Resolution:** Indexing up to 8 `(trail, pos, strand)` visits with distinct modulo-$W$ residues per vertex and varying the virtual-edge pairing over the $2N$ exposed tokens reconnects the trail intersection graph and hits `num_probes == exact_lb` with zero gap across all tested binary and DNA instances.

---

## Dead End 3: Restricting `ShortCAKE` Palindrome Matching to Legal Palindromes $\mathcal{P}_{\mathcal{F}}$ on $G_{\mathcal{F}}$

* **Naive Hypothesis:** Under biochemical synthesis and Golden Gate cloning constraints $\mathcal{F} = \operatorname{rc}(\mathcal{F}) \subset \Sigma^{\le k}$ (homopolymers $\mathrm{A}^r,\mathrm{C}^r,\mathrm{G}^r,\mathrm{T}^r$ plus `EcoRI` `GAATTC`, `BsaI` `GGTCTC`/`GAGACC`, `BsmBI` `CGTCTC`/`GAGACG`), one can simply delete forbidden $k$-mers and run `ShortCAKE`'s greedy or MWPM palindrome matching on surviving palindromes $\mathcal{P}_{\mathcal{F}}$.
* **Why It Fails (Three Structural Breakdowns):**
  1. **Odd Cardinality of $\mathcal{P}_{\mathcal{F}}$:** Because `GAATTC` (`EcoRI`) is itself a 6-mer palindrome, $|\mathcal{P}_{\mathcal{F}}|$ is **odd** ($|\mathcal{P}_{\mathcal{F}}| = 63$ at $k=6$; $979$ under `Homo4+GG` and $1{,}003$ under `Homo5+GG` at $k=10$). No perfect matching on $\mathcal{P}_{\mathcal{F}}$ exists.
  2. **Non-Palindrome Imbalance & Higher Multiplicity Deficits:** Deleting forbidden non-palindrome pairs creates vertex deficits $b_{\mathcal{F}}(v) \in \{-3, -2, -1, 0, +1, +2, +3\}$ across $k \in \{6..10\}$ at non-palindrome vertices—including $b_{\mathcal{F}}(v) \in \{-2, -1, 0, +1, +2\}$ at **odd $k \in \{7, 9\}$** where $\mathcal{P}_{\mathcal{F}} = \emptyset$ (`I_F = 198` at $k=7$ and `I_F = 3,123` at $k=9$ under `Homo4+GG`).
  3. **Failure of Greedy Distance Matching:** Motif deletions break the prefix/suffix ultrametric symmetry of $B(q, 2m)$; greedy shortest-path matching is strictly suboptimal on **all 10** constrained benchmarks (losing up to $+105$ bp at $k=10$).

---

## Dead End 4: Standard LP Min-Cost Circulation (`MCMF`) Without Fixed-Vertex Parity or Even-Palindrome Multiplicity on $G_{\mathcal{F}}$

* **Naive Hypothesis:** Solving a standard unit-cost directed min-cost circulation (`MCMF`) balancing $b_{\mathcal{F}}(v)$ on $G_{\mathcal{F}}$ yields half-cost $C_{\mathrm{MCMF}} / 2$ equal to the minimum circular constrained dsDNA length $L_{\mathcal{F}}(k) - M_{\mathcal{F}}(k)$.
* **Why It Fails (Two Exact Parity Obstructions in Four-Letter DNA $q = 4$):**
  1. **Odd-$k$ Fixed-Vertex Odd-Degree Obstruction:** When $k$ is odd, $(k-1)$-mer palindromes $w = \operatorname{rc}(w) \in V_{\mathcal{F}}^{\operatorname{rc}}$ satisfy $b_{\mathcal{F}}(w) = 0$ (balanced!) yet can have **odd out-degree** $\operatorname{out}_{G_{\mathcal{F}}}(w) \equiv 1 \pmod 2$ (e.g., $w = \texttt{TTTTAAAA}$ at $k=9$ under $r=5$ homopolymers has legal outgoing edges `C, G, T` and forbidden `A`, so $\operatorname{out}(w) = \operatorname{in}(w) = 3$). Because $\operatorname{out}_{C \sqcup \operatorname{rc}(C)}(w) = 2\operatorname{out}_C(w)$ is always even for any closed walk $C$, `MCMF` leaves odd-degree fixed vertices untouched and produces an **unhalvable** Eulerian graph:
     * `Homo4+GG`, $k=7$ ($F_{\mathrm{odd}} = 4$): $C_{\mathrm{MCMF}}/2 = 327 < 334 = \operatorname{cost}_{\mathrm{exact}}$ ($+7$ bp gap).
     * `Homo4+GG`, $k=9$ ($F_{\mathrm{odd}} = 13$): $C_{\mathrm{MCMF}}/2 = 7{,}760 < 7{,}794 = \operatorname{cost}_{\mathrm{exact}}$ ($+34$ bp gap).
     * `Homo5+GG`, $k=9$ ($F_{\mathrm{odd}} = 5$): $C_{\mathrm{MCMF}}/2 = 2{,}759 < 2{,}772 = \operatorname{cost}_{\mathrm{exact}}$ ($+13$ bp gap).
  2. **First Four-Letter DNA ($q = 4$) Even-Multiplicity Palindrome Obstruction (`Homo4+GG`, $k = 10$):** At $k = 10$ (`Homo4+GG`, $F_{\mathrm{odd}} = 0$), standard `MCMF` achieves $74{,}602 / 2 = \mathbf{37{,}301}$, whereas globally LP-dual-certified Edmonds Blossom MWPM on $\mathcal{T}$ proves $\operatorname{cost}_{\mathrm{exact}} = \mathbf{37{,}304}$ ($+3$ bp gap, $L_{\mathcal{F}}(10) = 514{,}425$ vs.\ $514{,}422$), because `MCMF` shortcuts across legal 10-mer palindromes with forbidden odd multiplicity $D(z) = 1$. (In unconstrained $B(q, 2m)$ of Preprint 58, this obstruction appeared only for binary $q = 2$ and never for $q = 4$ DNA.)
* **Resolution:** Exact reduction of feasible $\operatorname{rc}$-flows to general-graph MWPM on the unified token multiset $\mathcal{T} = S^+ \sqcup W_{\mathrm{odd}}$ ($|\mathcal{T}| = I_{\mathcal{F}}(k) + F_{\mathrm{odd}} = 2 N_0(\mathcal{F}, k)$), solved across all cardinalities $K = 1..N_0$ by simultaneous-tree primal-dual Edmonds Blossom with global symmetrized-potential LP dual verification.

---

## Dead End 5: Naive Counting Lower Bound $\lceil M_{\mathcal{F}}(k) / W \rceil$ on 150-bp Oligo Pools

* **Naive Hypothesis:** For long oligo-pool probes ($L = 150$), $P_{\mathcal{F}}(k, 150)$ equals the counting bound $\lceil M_{\mathcal{F}}(k) / (150 - k + 1) \rceil$.
* **Why It Fails:** Under `Homo4+GG`, homopolymer and restriction-site exclusions inflate $N_0(\mathcal{F}, k)$ above $\lceil M_{\mathcal{F}}(k) / W \rceil$ for **all** $k \in \{6, 7, 8, 9, 10\}$ at $L = 150$ (e.g., at $k = 10, L = 150, W = 141$: $\lceil 477{,}121 / 141 \rceil = 3{,}384 < N_0 = 6{,}607$). Every probe library in this sub-threshold regime is forced to pay at least $\operatorname{cost}_{\mathcal{F}}(k; N) > 0$ excess transitions, pushing the exact minimum probe count at $k = 10, L = 150$ from $3{,}384$ up to **$3{,}488$ probes** ($+104$ forced probes, verified constructively with $0$ gap).
