# Exact Bounded-Length Multi-Probe & Biochemically Constrained Double-Stranded $k$-mer Library Design

**Provably Optimal Multi-Probe Replacement for `ShortCAKE` (Extending Preprint 58)**

---

## 1. Executive Summary & Verification Ledger

Physical protein-binding microarrays (PBMs; Berger et al., *Nat. Biotechnol.* 2006; Philippakis et al., *J. Comput. Biol.* 2008) and massively parallel reporter assay (MPRA) enhancer libraries (Smith et al., *Genome Biol.* 2013) synthesize $N$ **linear double-stranded DNA (dsDNA) probes** $P_1, \dots, P_N$, each of length $|P_j| \le L$ (yielding at most $W = L - k + 1$ contiguous $k$-mer windows per probe), so that every $k$-mer $x \in \Sigma^k$ (or every biochemically legal $k$-mer $x \in E_{\mathcal{F}} := \Sigma^k \setminus E(\mathcal{F})$) appears as a contiguous substring of $P_j$ or $\operatorname{rc}(P_j)$ for some $1 \le j \le N$.

Existing single-sequence designs (`ShortCAKE`, Orenstein & Shamir, *Bioinformatics* 2013; corrigendum 2015) first build a single circular $\operatorname{rc}$-complete word of length $L_q(k) = M_q(k) + \operatorname{cost}_q(k)$ and slice it into overlapping intervals of length $L$ (with $(k-1)$-bp overlap), requiring $\lceil (M_q(k) + \operatorname{cost}_q(k)) / W \rceil$ probes. For even $k = 2m$, this inherits the full palindrome-matching overhead $\operatorname{cost}_q(2m)$; under realistic biochemical constraints (homopolymer + Golden Gate restriction-site exclusions), `ShortCAKE`'s palindrome-matching formulation breaks down completely because surviving legal palindromes $\mathcal{P}_{\mathcal{F}}$ have **odd cardinality** and non-palindrome deletions create severe vertex degree imbalances even at odd $k$.

This directory establishes the **exact multi-probe endpoint-absorption, generalized $\operatorname{rc}$-Eulerian halving, and biochemically constrained dsDNA flow theory**, backed by a zero-Mathlib Lean 4 formalization (`MultiProbeHalving.lean`), an exact C++20 constructive solver (`multiprobe_solver.cpp`), and an independent zero-code-reuse Python stdlib verifier (`verify_multiprobe.py`):

| Result / Deliverable | Mathematical Formula / Value | Verification Status | File Anchor |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Generalized $\operatorname{rc}$-Eulerian Halving with Fixed Vertices) | $\tilde{E} = C \sqcup \iota(C) \iff \forall w \in V^{\operatorname{rc}},\; 2 \mid \operatorname{out}_G(w)$ | Unconditional proof + constructive C++20 | `multiprobe_solver.cpp` |
| **Theorem 2** (Exact Odd-$k$ Bounded-Length Probe Count) | $P_q(2m+1, L) = \lceil q^{2m+1} / (2(L - 2m)) \rceil$, $B_q(2m+1, N) = q^{2m+1}/2 + 2mN$ | Unconditional proof + 18 DNA benchmarks ($0$ gap) | `multiprobe_solver.cpp` |
| **Theorem 3** (Closed-Form Palindrome Vertex Imbalance) | $I_q(2m) = \frac{1}{2}\sum_{v\in\Sigma^{2m-1}} |\operatorname{in}_{\mathcal{P}}(v) - \operatorname{out}_{\mathcal{P}}(v)| = q^m - q$ ($\forall q\ge 2$ even, $m\ge 1$) | Staged & audited zero-Mathlib Lean 4 (`0 sorry`) + Python verify | `MultiProbeHalving.lean` |
| **Theorem 4** (Unified Multi-Probe Endpoint-Absorption & Blossom Reduction) | $N_0(\mathcal{F},k) = \frac{I_{\mathcal{F}}(k) + F_{\mathrm{odd}}}{2}$; $\operatorname{cost}_{\mathcal{F}}(k; N) = \operatorname{cost}_{\mathrm{MWPM}(\mathcal{T})}(k; N)$; $\operatorname{cost}=0 \iff N \ge N_0$ | Unconditional proof + Lean 4 L1/parity lower bound + LP dual cert | `MultiProbeHalving.lean`, `multiprobe_solver.cpp` |
| **Flagship Agilent Universal 10-mer PBM ($k=10, L=36$)** | **$19{,}438$ probes** ($699{,}742$ bp) vs.\ `ShortCAKE` $19{,}512$ probes ($702{,}424$ bp): **$-74$ probes, $-2{,}682$ bp ($0$ gap)** | Constructed on disk + independent Python verify (100% of $4^{10}$ 10-mers) | `output/agilent_pbm_k10_L36_probes.txt` |
| **Flagship Agilent Universal 10-mer PBM ($k=10, L=35$)** | **$20{,}185$ probes** ($706{,}465$ bp) vs.\ `ShortCAKE` $20{,}263$ probes ($709{,}183$ bp): **$-78$ probes, $-2{,}718$ bp ($0$ gap)** | Constructed on disk + independent Python verify (100% of $4^{10}$ 10-mers) | `output/agilent_pbm_k10_L35_probes.txt` |
| **82 Unconstrained Benchmarks ($q=2, 2m\le 12$; $q=4, k=6..12$)** | **82 / 82** match exact lower bound $P_q(k, L) = P_q^{\mathrm{LB}}(k, L)$ with **$0$ gap** (saving $422$ probes & $14{,}758$ bp at $k=12, L=35$) | Internal bitmap + SHA-256 + 77 files independently verified in Python | `output/unconstrained_summary.json` |
| **First $q=4$ DNA Even-Palindrome & Odd-$k$ Fixed-Vertex Parity Obstructions** | `Homo4+GG`: $k=10$ (`MCMF` $37{,}301 < 37{,}304$ exact); $k=7$ ($327 < 334$); $k=9$ ($7{,}760 < 7{,}794$) | Certified over all $\binom{13214}{2} = 87{,}298{,}291$ pairs by Blossom LP duals | `output/constrained_summary.json` |
| **40 Constrained Circular & Bounded Libraries (`Homo4+GG`, `Homo5+GG`, $k=6..10$)** | 100% legal $k$-mer coverage, $0$ forbidden motifs on both strands; saves up to **$1{,}376$ probes** ($k=10, L=36$) | All 40 sequence files independently verified in Python (`8.45s`) | `verify_multiprobe.py` |

---

## 2. Exact Mathematical Theory (Lamport-Structured Proofs)

Notation matches Preprint 58 throughout: $\Sigma$ is an even-sized alphabet ($|\Sigma| = q = 2h \ge 2$) with fixed-point-free complement involution $a \mapsto \bar{a}$, reverse complement $\operatorname{rc}(w_0\cdots w_{n-1}) = \overline{w_{n-1}}\cdots\overline{w_0}$, de Bruijn graph $B(q, k) = (\Sigma^{k-1}, \Sigma^k)$, even-length palindromes $\mathcal{P} = \{P(u) = u\cdot\operatorname{rc}(u) : u \in \Sigma^m\}$ when $k = 2m$, and counting baseline $M_q(k) = q^k/2$ ($k$ odd) or $M_q(2m) = (q^{2m} + q^m)/2$ ($k = 2m$ even).

### 2.1. Generalized $\operatorname{rc}$-Eulerian Halving with Fixed Vertices & Exact Odd-$k$ Theorem

Preprint 58 Theorem 2.1 assumes $\operatorname{rc} : V \to V$ is fixed-point-free (which holds for even $k = 2m$ since $2m-1$ is odd). For **odd $k = 2m + 1$**, vertex length $k - 1 = 2m$ is **even**, so $V = \Sigma^{2m}$ contains $q^m$ **self-reverse-complement fixed vertices** $V^{\operatorname{rc}} = \{w \in V : \operatorname{rc}(w) = w\}$.

**Theorem 1 (Generalized $\operatorname{rc}$-Eulerian Halving with Fixed Vertices).**
*Let $G = (V, \tilde{E})$ be a finite, weakly connected, balanced directed multigraph with no isolated vertices, equipped with a vertex involution $\operatorname{rc} : V \to V$ (with fixed-point set $V^{\operatorname{rc}} = \{w \in V : \operatorname{rc}(w) = w\}$) and a **fixed-point-free** edge-copy involution $\iota : \tilde{E} \to \tilde{E}$ satisfying $\operatorname{tail}(\iota(e)) = \operatorname{rc}(\operatorname{head}(e))$ and $\operatorname{head}(\iota(e)) = \operatorname{rc}(\operatorname{tail}(e))$. Then $\tilde{E}$ partitions into a single dual pair of edge-disjoint directed closed walks $C \sqcup \iota(C)$ **if and only if***
$$\operatorname{out}_G(w) \equiv 0 \pmod{2} \qquad \forall w \in V^{\operatorname{rc}}.$$

*Lamport Proof:*
1. **(`Necessity` $\implies$)** ASSUME $\tilde{E} = C \sqcup \iota(C)$ for a closed walk $C$, and let $w \in V^{\operatorname{rc}}$ ($\operatorname{rc}(w) = w$).
   1.1. Because $C$ is closed, $\operatorname{in}_C(w) = \operatorname{out}_C(w)$.
   1.2. For any $e \in \tilde{E}$, $\operatorname{head}(e) = w \iff \operatorname{tail}(\iota(e)) = \operatorname{rc}(w) = w$, so $\iota$ maps $\operatorname{In}_C(w)$ bijectively onto $\operatorname{Out}_{\iota(C)}(w)$, giving $\operatorname{out}_{\iota(C)}(w) = \operatorname{in}_C(w) = \operatorname{out}_C(w)$.
   1.3. Since $\tilde{E} = C \sqcup \iota(C)$ is disjoint, $\operatorname{out}_G(w) = \operatorname{out}_C(w) + \operatorname{out}_{\iota(C)}(w) = 2\operatorname{out}_C(w) \equiv 0 \pmod 2$.
2. **(`Sufficiency` $\Longleftarrow$)** ASSUME $\operatorname{out}_G(w) \equiv 0 \pmod 2$ for all $w \in V^{\operatorname{rc}}$.
   2.1. *Dual-cycle extraction:* Pick any vertex $v_0$ with $\operatorname{out}(v_0) > 0$, and extend a walk $P_r = (e_1, \dots, e_r)$ from $v_0$ to $v_r$, simultaneously deleting $e_t$ and $\iota(e_t) \ne e_t$ at each step $t$. In the residual graph $G_r = G \setminus (P_r \cup \iota(P_r))$, every vertex $x \in V$ satisfies
        $$\operatorname{out}_{G_r}(x) - \operatorname{in}_{G_r}(x) = -\delta_{v_0}(x) + \delta_{v_r}(x) - \delta_{\operatorname{rc}(v_r)}(x) + \delta_{\operatorname{rc}(v_0)}(x).$$
   2.2. CASE $v_r \ne v_0$ and $v_r \notin V^{\operatorname{rc}}$: Then $\delta_{v_r}(v_r) - \delta_{\operatorname{rc}(v_r)}(v_r) = 1$ and $-\delta_{v_0}(v_r) = 0$, so $\operatorname{out}_{G_r}(v_r) - \operatorname{in}_{G_r}(v_r) = 1 + \delta_{\operatorname{rc}(v_0)}(v_r) \ge 1$, hence $\operatorname{out}_{G_r}(v_r) \ge 1$.
   2.3. CASE $v_r \ne v_0$ and $v_r = w \in V^{\operatorname{rc}}$: Prior to step $r$, every previous visit of $P$ to $w$ entered $w$ (deleting $1$ incoming edge and its $\iota$-twin outgoing edge at $w$) and left $w$ (deleting $1$ outgoing edge and its $\iota$-twin incoming edge at $w$), changing $\operatorname{out}(w)$ by $-2$. Since $w \ne v_0$ started with $\operatorname{out}_G(w)$ even, entering $w$ at step $r$ reduces $\operatorname{out}(w)$ by $1$ to an **odd** integer, so $\operatorname{out}_{G_r}(w) \ge 1$.
   2.4. By 2.2 and 2.3, $P_r$ can terminate only at $v_r = v_0$, yielding a closed dual pair $W_1 \sqcup \iota(W_1)$ while preserving balance everywhere and even out-degree at every $w \in V^{\operatorname{rc}}$ (at $v_0 \in V^{\operatorname{rc}}$, leaving $v_0$ at step $1$ and re-entering $v_0$ at step $r$ reduces $\operatorname{out}(v_0)$ by $2$ plus $2$ per intermediate pass). Repeating partitions $\tilde{E} = \bigsqcup_{i=1}^t (W_i \sqcup \iota(W_i))$.
   2.5. *Symmetric splicing:* While $t \ge 2$, weak connectivity yields $i \ne j$ with $(V(W_i) \cup \operatorname{rc}(V(W_i))) \cap (V(W_j) \cup \operatorname{rc}(V(W_j))) \ne \emptyset$. Swapping $W_j \leftrightarrow \iota(W_j)$ if needed gives $v \in V(W_i) \cap V(W_j)$ (whether $v \in V^{\operatorname{rc}}$ or $v \notin V^{\operatorname{rc}}$). Rotating $W_i$ and $W_j$ to start/end at $v$ and setting $W := W_i \cdot W_j$ produces a single closed walk $W$ whose reverse complement $\iota(W) = \iota(W_j) \cdot \iota(W_i)$ is a single closed walk partitioning $W_i \sqcup \iota(W_i) \sqcup W_j \sqcup \iota(W_j)$, reducing $t$ by $1$ until $t = 1$. Q.E.D.

**Theorem 2 (Exact Odd-$k$ Bounded-Length Multi-Probe Theorem).**
*For every even alphabet size $q \ge 2$, every odd $k = 2m + 1 \ge 1$, every maximum probe length $L \ge k$ ($W = L - k + 1 \ge 1$), and every probe count $N \ge 1$:*
$$P_q(k, L) = \left\lceil \frac{q^k}{2(L - k + 1)} \right\rceil, \qquad B_q(k, N) = \frac{q^k}{2} + N(k - 1).$$

*Proof:* For odd $k$, no $k$-mer is a palindrome ($\iota = \operatorname{rc}$ is fixed-point-free on $E = \Sigma^k$), so there are $M_q(k) = q^k / 2$ canonical pairs $\{x, \operatorname{rc}(x)\}$. Each probe $P_j$ of length $\ell_j \le L$ covers at most $w_j = \ell_j - k + 1 \le W$ pairs, forcing $\sum_{j=1}^N w_j \ge q^k / 2$, $N \ge \lceil (q^k / 2) / W \rceil$, and $\sum_{j=1}^N \ell_j = \sum_{j=1}^N w_j + N(k-1) \ge q^k/2 + N(k-1)$. Conversely, in $B(q, k)$, every fixed vertex $w \in (\Sigma^{k-1})^{\operatorname{rc}}$ has $\operatorname{out}_{B(q,k)}(w) = q \equiv 0 \pmod 2$ because $q$ is even! By Theorem 1, $E(B(q, k)) = C \sqcup \operatorname{rc}(C)$ for a single closed walk $C = (e_0, \dots, e_{M-1})$ of $M = q^k / 2$ edges. Partitioning the contiguous edge sequence $(e_0, \dots, e_{M-1})$ into $N = \lceil M / W \rceil$ consecutive subwalks of lengths $W, \dots, W, M - (N-1)W$ (or into any $N \le M$ non-empty consecutive subwalks for $B_q(k, N)$) spells $N$ linear probes of lengths $\le W + k - 1 = L$ covering every edge of $C$ with zero duplicate transitions and zero residual cycles. Q.E.D.

---

### 2.2. Closed-Form Palindrome Vertex Imbalance $I_q(2m) = q^m - q$ (`MultiProbeHalving.lean`)

**Theorem 3 (Closed-Form Palindrome Degree Imbalance; Formalized in `MultiProbeHalving.lean`).**
*For every alphabet $\Sigma$ of size $q \ge 2$ equipped with a fixed-point-free involution $a \mapsto \bar{a}$ and every $m \ge 1$, let $\mathcal{P} = \{u\cdot\operatorname{rc}(u) : u \in \Sigma^m\}$ be the set of $2m$-mer palindromes in $B(q, 2m) = (\Sigma^{2m-1}, \Sigma^{2m})$. Then:*
1. *For every $v \in \Sigma^{2m-1}$, $\operatorname{out}_{\mathcal{P}}(v) \in \{0, 1\}$ and $\operatorname{in}_{\mathcal{P}}(v) = \operatorname{out}_{\mathcal{P}}(\operatorname{rc}(v)) \in \{0, 1\}$, with $|\{v : \operatorname{out}_{\mathcal{P}}(v) = 1\}| = |\{v : \operatorname{in}_{\mathcal{P}}(v) = 1\}| = q^m$.*
2. *A vertex $v \in \Sigma^{2m-1}$ satisfies **both** $\operatorname{in}_{\mathcal{P}}(v) = 1$ and $\operatorname{out}_{\mathcal{P}}(v) = 1$ if and only if $v$ is one of the $q$ alternating 2-periodic words:*
   $$v = a \bar{a} a \bar{a} \cdots a \in \Sigma^{2m-1} \qquad (a \in \Sigma).$$
3. *Consequently, the exact half-$L^1$ palindrome degree imbalance is:*
   $$I_q(2m) := \frac{1}{2} \sum_{v \in \Sigma^{2m-1}} \big|\operatorname{in}_{\mathcal{P}}(v) - \operatorname{out}_{\mathcal{P}}(v)\big| = q^m - q.$$

*Lamport Proof (matching `MultiProbeHalving.lean` line-for-line):*
1. **(`outPal_unique`, `inPal_iff_outPal_rc`)** If $\operatorname{tail}(P(u)) = \operatorname{pref}_{2m-1}(u\cdot\operatorname{rc}(u)) = v$, then $u = \operatorname{pref}_m(v)$ is uniquely determined, so $\operatorname{out}_{\mathcal{P}}(v) \le 1$ and $\sum_v \operatorname{out}_{\mathcal{P}}(v) = |\mathcal{P}| = q^m$. Since $\operatorname{head}(P(u)) = \operatorname{rc}(\operatorname{tail}(P(u)))$ (`headVertex_pal_eq_rc_tailVertex`), $\operatorname{in}_{\mathcal{P}}(v) = \operatorname{out}_{\mathcal{P}}(\operatorname{rc}(v)) \in \{0, 1\}$.
2. **(`altWord_inPal_and_outPal`)** For each $a \in \Sigma$, let $w^{(a)}_i = a$ for even $i$ and $\bar{a}$ for odd $i$ ($0 \le i < 2m - 1$). Then $w^{(a)} = \operatorname{tail}((\,a\bar{a}\,)^m) = \operatorname{head}((\,\bar{a}a\,)^m)$, and $w^{(a)}_0 = a$ makes $a \mapsto w^{(a)}$ injective (`altWord_injective`).
3. **(`inPal_and_outPal_eq_altWord`)** ASSUME $\operatorname{in}_{\mathcal{P}}(v) = 1$ and $\operatorname{out}_{\mathcal{P}}(v) = 1$.
   3.1. CASE $m = 1$: $2m - 1 = 1$, so $v = v_0 = w^{(v_0)}$.
   3.2. CASE $m \ge 2$:
        3.2.1. (`inPal_pref_symm`) $\operatorname{pref}_{2m-2}(v) \in \mathcal{P}_{2m-2} \implies v_{2m-3-j} = \overline{v_j}$ for all $0 \le j < 2m - 2$.
        3.2.2. (`outPal_suff_symm`) $\operatorname{suff}_{2m-2}(v) \in \mathcal{P}_{2m-2} \implies v_{2m-1-j} = \overline{v_j}$ for all $1 \le j < 2m - 1$.
        3.2.3. For any $0 \le k$ with $k + 2 < 2m - 1$, applying 3.2.1 at $j = k$ and 3.2.2 at $j = k + 2$ yields $\overline{v_k} = v_{2m-3-k} = \overline{v_{k+2}}$, hence $v_{k+2} = v_k$ (2-periodicity).
        3.2.4. By induction, $v_{2t} = v_0$ and $v_{2t+1} = v_1$. Evaluating 3.2.1 at $j = 0$ gives $\overline{v_0} = v_{2m-3} = v_{2(m-2)+1} = v_1$, so $v = w^{(v_0)}$.
4. **(`imbalance_closed_form`)** Partitioning $\Sigma^{2m-1}$ by $(\operatorname{in}_{\mathcal{P}}(v), \operatorname{out}_{\mathcal{P}}(v))$ yields $q$ vertices of type $(1,1)$, $q^m - q$ vertices of type $(1,0)$ ($V^+$), and $q^m - q$ vertices of type $(0,1)$ ($V^-$), so $\frac{1}{2}\sum_v |\operatorname{in}_{\mathcal{P}}(v) - \operatorname{out}_{\mathcal{P}}(v)| = \frac{1}{2}((q^m - q) + (q^m - q)) = q^m - q$. Q.E.D.

---

### 2.3. Unified Multi-Probe Endpoint-Absorption & Constrained $G_{\mathcal{F}}$ Blossom Flow Theorem

Let $\mathcal{F} = \operatorname{rc}(\mathcal{F}) \subset \Sigma^{\le k}$ be any $\operatorname{rc}$-closed set of forbidden motifs of lengths $\le k$ (with $\mathcal{F} = \emptyset$ recovering unconstrained $B(q, k)$). Let $E_{\mathcal{F}} = \Sigma^k \setminus E(\mathcal{F})$ be the legal $k$-mers, $\mathcal{P}_{\mathcal{F}} = \mathcal{P} \cap E_{\mathcal{F}}$ the legal palindromes, $G_{\mathcal{F}} = (V_{\mathcal{F}}, E_{\mathcal{F}})$ the active legal de Bruijn subgraph, $H_0(\mathcal{F}) = G_{\mathcal{F}} + \mathcal{P}_{\mathcal{F}}$ (with $M_{\mathcal{F}}(k) = (|E_{\mathcal{F}}| + |\mathcal{P}_{\mathcal{F}}|)/2$ canonical legal pairs), and
$$b_{\mathcal{F}}(v) := \operatorname{in}_{H_0(\mathcal{F})}(v) - \operatorname{out}_{H_0(\mathcal{F})}(v), \quad I_{\mathcal{F}}(k) := \frac{1}{2}\sum_{v \in V_{\mathcal{F}}} |b_{\mathcal{F}}(v)|, \quad F_{\mathrm{odd}} := \big|\{w \in V_{\mathcal{F}}^{\operatorname{rc}} : 2 \nmid \operatorname{out}_{G_{\mathcal{F}}}(w)\}\big|.$$

**Lemma (Exact Substring Exclusion on $G_{\mathcal{F}}$).** *Because every $f \in \mathcal{F}$ satisfies $|f| \le k$, a word $P$ of length $|P| \ge k$ contains zero motifs from $\mathcal{F}$ on $P$ and $\operatorname{rc}(P)$ if and only if $P$ spells a directed walk in $G_{\mathcal{F}}$.*
*(Proof: Any occurrence of $f \in \mathcal{F}$ in $P$ has length $|f| \le k \le |P|$, so it lies inside at least one contiguous length-$k$ window of $P$.)*

**Theorem 4 (Exact Multi-Probe Flow, Blossom Reduction, & Zero-Waste Threshold).**
*Assume $G_{\mathcal{F}}$ is weakly connected. Then:*
1. **Parity Identity:** $I_{\mathcal{F}}(k) \equiv F_{\mathrm{odd}} \pmod{2}$, so $N_0(\mathcal{F}, k) := \frac{I_{\mathcal{F}}(k) + F_{\mathrm{odd}}}{2}$ is always an integer (for $\mathcal{F} = \emptyset$, $N_0 = \frac{q^m - q}{2}$ for $k = 2m$ and $N_0 = 0$ for odd $k$).
2. **Exact Reduction to Cardinality-$K$ Blossom MWPM:** Define the token multiset $\mathcal{T} = S^+ \sqcup W_{\mathrm{odd}}$ of size $2 N_0(\mathcal{F}, k)$, containing $b_{\mathcal{F}}(u)$ copies of each $u \in V_{\mathcal{F}}$ with $b_{\mathcal{F}}(u) > 0$ and $1$ copy of each odd-degree fixed vertex $w \in W_{\mathrm{odd}}$, equipped with complete-graph weights $w(\alpha, \beta) = \operatorname{dist}_{G_{\mathcal{F}}}(v(\alpha), \operatorname{rc}(v(\beta)))$. For any $N \ge 0$ ($N = 0$ denoting a single circular word; $N \ge 1$ denoting $N$ unbounded-length linear probes), the minimum excess $k$-mer half-cost $\operatorname{cost}_{\mathcal{F}}(k; N) := \min \big(\sum_{j=1}^N (|P_j| - k + 1) - M_{\mathcal{F}}(k)\big)$ equals:
   $$\operatorname{cost}_{\mathcal{F}}(k; N) = \begin{cases} \operatorname{MWM}_{N_0(\mathcal{F},k) - N}\big(\mathcal{K}(\mathcal{T}), w\big) & \text{if } 0 \le N < N_0(\mathcal{F}, k), \\ 0 & \text{if } N \ge N_0(\mathcal{F}, k) \text{ (with } N \ge 1\text{)}, \end{cases}$$
   where $\operatorname{MWM}_K(\mathcal{K}(\mathcal{T}), w)$ is the minimum weight of a size-$K$ matching on $\mathcal{K}(\mathcal{T})$.
3. **Unified Degree + Fixed-Parity & Bounded-Length Lower Bounds (`MultiProbeHalving.lean`):** Every $N$-probe legal library of probe length $\le L$ ($W = L - k + 1$) satisfies $\operatorname{cost}_{\mathcal{F}}(k; N) \ge \max(0, N_0(\mathcal{F}, k) - N)$ and:
   $$P_{\mathcal{F}}(k, L) \;\ge\; P_{\mathcal{F}}^{\mathrm{flow}}(k, L) := \min\big\{ N \ge 1 : N \cdot W \ge M_{\mathcal{F}}(k) + \operatorname{cost}_{\mathcal{F}}(k; N) \big\} \;\ge\; \max\!\left( \left\lceil \frac{M_{\mathcal{F}}(k)}{W} \right\rceil,\; \left\lceil \frac{M_{\mathcal{F}}(k) + N_0(\mathcal{F}, k)}{W + 1} \right\rceil \right).$$

*Proof Sketch:*
- **(Parity)** $|E_{\mathcal{F}}|$ is even (since $\mathcal{F} = \operatorname{rc}(\mathcal{F})$ and $k$ odd has no palindromes; for $k$ even $F_{\mathrm{odd}} = 0$ and $\sum_{v} (b_{\mathcal{F}}(v)) = 0$ with $b(\operatorname{rc}(v)) = -b(v)$ gives $I_{\mathcal{F}}(k)$ even). For odd $k$, $|E_{\mathcal{F}}| = \sum_{w \in V^{\operatorname{rc}}} \operatorname{out}(w) + \sum_{\{x, \operatorname{rc}(x)\}} (\operatorname{out}(x) + \operatorname{in}(x)) \equiv F_{\mathrm{odd}} + \sum_{\{x, \operatorname{rc}(x)\}} |\operatorname{in}(x) - \operatorname{out}(x)| = F_{\mathrm{odd}} + I_{\mathcal{F}}(k) \pmod 2$.
- **(Constructive Upper Bound)** Given a matching $M_K$ of size $K = \max(0, N_0 - N)$ on $\mathcal{T}$, adding $P_\alpha \to \operatorname{rc}(\beta) + \operatorname{rc}(P_{\alpha \to \operatorname{rc}(\beta)})$ for each $\{\alpha, \beta\} \in M_K$ and pairing the $2(N_0 - K)$ unmatched tokens into $N_0 - K$ virtual return edge pairs $\{e^*_j : u_{2j-1} \to \operatorname{rc}(u_{2j}),\; \iota(e^*_j) : u_{2j} \to \operatorname{rc}(u_{2j-1})\}$ produces a balanced multigraph $H^*$ with fixed-point-free edge involution $\iota$ (even multiplicity on all palindromes) and even out-degree at every $w \in V_{\mathcal{F}}^{\operatorname{rc}}$. Theorem 1 partitions $\tilde{E}(H^*) = C \sqcup \iota(C)$. Because no vertex in $S^+$ has incoming virtual edges, no vertex in $\operatorname{rc}(S^+)$ has outgoing virtual edges, and each $w \in W_{\mathrm{odd}}$ has only a single $\iota$-twinned pair $\{e^*, \iota(e^*)\}$ (of which $C$ contains exactly one!), **no two virtual edges are ever consecutive in $C$**. Deleting the virtual edges from $C$ yields $\max(1, N_0 - K) \le N$ non-empty legal walks of total edge count $M_{\mathcal{F}}(k) + w(M_K)$.
- **(Matching Lower Bound)** Conversely, any $N$-probe $\operatorname{rc}$-complete library induces $W_{\mathrm{tot}} = H_0(\mathcal{F}) + D$ with $D(e) = D(\operatorname{rc}(e))$ and $2 \mid D(z)$ for all $z \in \mathcal{P}_{\mathcal{F}}$. Thus $D$ itself carries a fixed-point-free edge-copy involution $\iota_D$. Extracting maximal dual trails $P \cup \iota_D(P)$ from vertices with $\operatorname{out}_D - \operatorname{in}_D > 0$ (and then from remaining odd-degree fixed vertices in $D$) pairs distinct tokens of $\mathcal{T}$ via legal paths in $G_{\mathcal{F}}$ of half-length $\ge \operatorname{dist}_{G_{\mathcal{F}}}(v(\alpha), \operatorname{rc}(v(\beta)))$, leaving at most $2N$ tokens absorbed by the $N$ probe endpoints. Hence $\frac{1}{2}|D| \ge \operatorname{MWM}_{N_0 - N}(\mathcal{K}(\mathcal{T}), w)$. Q.E.D.

---

## 3. Unconstrained Multi-Probe DNA ($q = 4$) & Binary ($q = 2$) Benchmarks

### 3.1. DNA ($q = 4$, $k = 6..12$, $L \in \{35, 36, 40, 60, 100, 150\}$) vs.\ `ShortCAKE` Slicing

Every row below is **constructively realized** by `multiprobe_solver.cpp` and **attains the exact mathematical lower bound $P_4(k, L) = P_4^{\mathrm{LB}}(k, L)$ with $0$ gap** (all $k \le 11$ and $k=12, L=150$ exported to disk and independently verified base-by-base by `verify_multiprobe.py`; all six $k=12$ configurations bit-verified in memory with SHA-256 recorded):

| $k$ | $L$ | $W$ | $M_4(k)$ | $N_0$ | $P_4(k, L)$ (Exact) | Excess $c$ | Total Synthesized bp | `ShortCAKE` Probes | `ShortCAKE` bp | **Saved Probes** | **Saved bp** | SHA-256 (prefix) |
| --: | --: | --: | -------: | ----: | ------------------: | ---------: | -------------------: | -----------------: | -------------: | ---------------: | -----------: | :--------------- |
| 6 | 35 | 30 | 2,080 | 30 | **70** | 0 | 2,430 | 72 | 2,500 | **2** | **70** | `7d21108dd36d` |
| 6 | 36 | 31 | 2,080 | 30 | **68** | 0 | 2,420 | 70 | 2,490 | **2** | **70** | `c8464cdf2ea3` |
| 6 | 40 | 35 | 2,080 | 30 | **60** | 0 | 2,380 | 62 | 2,450 | **2** | **70** | `c5b0abe2a382` |
| 6 | 60 | 55 | 2,080 | 30 | **38** | 0 | 2,270 | 39 | 2,335 | **1** | **65** | `a36ba7babb30` |
| 6 | 100 | 95 | 2,080 | 30 | **22** | 10 | 2,200 | 23 | 2,255 | **1** | **55** | `250e639803b5` |
| 6 | 150 | 145 | 2,080 | 30 | **15** | 24 | 2,179 | 15 | 2,215 | **0** | **36** | `a05099c1ef7f` |
| 7 | 35 | 29 | 8,192 | 0 | **283** | 0 | 9,890 | 283 | 9,890 | 0 | 0 | `780e5ac3e26d` |
| 7 | 36 | 30 | 8,192 | 0 | **274** | 0 | 9,836 | 274 | 9,836 | 0 | 0 | `1193d17dd23b` |
| 7 | 60 | 54 | 8,192 | 0 | **152** | 0 | 9,104 | 152 | 9,104 | 0 | 0 | `809298c6e2d2` |
| 7 | 150 | 144 | 8,192 | 0 | **57** | 0 | 8,534 | 57 | 8,534 | 0 | 0 | `c269e6639562` |
| 8 | 35 | 28 | 32,896 | 126 | **1,175** | 0 | 41,121 | 1,188 | 41,578 | **13** | **457** | `cb182d891bf6` |
| 8 | 36 | 29 | 32,896 | 126 | **1,135** | 0 | 40,841 | 1,147 | 41,291 | **12** | **450** | `f5f8f56dd581` |
| 8 | 40 | 33 | 32,896 | 126 | **997** | 0 | 39,875 | 1,008 | 40,318 | **11** | **443** | `4d45f817a3c4` |
| 8 | 60 | 53 | 32,896 | 126 | **621** | 0 | 37,243 | 628 | 37,658 | **7** | **415** | `4d5cf00bee1c` |
| 8 | 100 | 93 | 32,896 | 126 | **354** | 0 | 35,374 | 358 | 35,768 | **4** | **394** | `71c8d0004235` |
| 8 | 150 | 143 | 32,896 | 126 | **231** | 0 | 34,513 | 233 | 34,893 | **2** | **380** | `2db4dba9531e` |
| 9 | 35 | 27 | 131,072 | 0 | **4,855** | 0 | 169,912 | 4,855 | 169,912 | 0 | 0 | `7665e2a43d05` |
| 9 | 36 | 28 | 131,072 | 0 | **4,682** | 0 | 168,528 | 4,682 | 168,528 | 0 | 0 | `2fdf6c3d4655` |
| 9 | 60 | 52 | 131,072 | 0 | **2,521** | 0 | 151,240 | 2,521 | 151,240 | 0 | 0 | `c622a6a6b9ea` |
| 9 | 150 | 142 | 131,072 | 0 | **924** | 0 | 138,464 | 924 | 138,464 | 0 | 0 | `bb69a39e39ab` |
| **10** | **35** | **26** | **524,800** | **510** | **20,185** | **0** | **706,465** | **20,263** | **709,183** | **78** | **2,718** | `b5190ffe7094` |
| **10** | **36** | **27** | **524,800** | **510** | **19,438** | **0** | **699,742** | **19,512** | **702,424** | **74** | **2,682** | `6c24e2438e22` |
| 10 | 40 | 31 | 524,800 | 510 | **16,930** | 0 | 677,170 | 16,995 | 679,771 | **65** | **2,601** | `19eab650a311` |
| 10 | 60 | 51 | 524,800 | 510 | **10,291** | 0 | 617,419 | 10,330 | 619,786 | **39** | **2,367** | `65a18437f95e` |
| 10 | 100 | 91 | 524,800 | 510 | **5,768** | 0 | 576,712 | 5,790 | 578,926 | **22** | **2,214** | `b562922b2e51` |
| 10 | 150 | 141 | 524,800 | 510 | **3,722** | 0 | 558,298 | 3,737 | 560,449 | **15** | **2,151** | `0c0511910674` |
| 11 | 35 | 25 | 2,097,152 | 0 | **83,887** | 0 | 2,936,022 | 83,887 | 2,936,022 | 0 | 0 | `39af190432e6` |
| 11 | 36 | 26 | 2,097,152 | 0 | **80,660** | 0 | 2,903,752 | 80,660 | 2,903,752 | 0 | 0 | `8a457db291c7` |
| 11 | 60 | 50 | 2,097,152 | 0 | **41,944** | 0 | 2,516,592 | 41,944 | 2,516,592 | 0 | 0 | `d25de6e948a6` |
| 11 | 150 | 140 | 2,097,152 | 0 | **14,980** | 0 | 2,246,952 | 14,980 | 2,246,952 | 0 | 0 | `228753141719` |
| **12** | **35** | **24** | **8,390,656** | **2,046** | **349,611** | **0** | **12,236,377** | **350,033** | **12,251,135** | **422** | **14,758** | `86c4b1caaebe` |
| **12** | **36** | **25** | **8,390,656** | **2,046** | **335,627** | **0** | **12,082,553** | **336,031** | **12,097,113** | **404** | **14,560** | `224e2d766959` |
| 12 | 40 | 29 | 8,390,656 | 2,046 | **289,333** | 0 | 11,573,319 | 289,682 | 11,587,274 | **349** | **13,955** | `06104206029f` |
| 12 | 60 | 49 | 8,390,656 | 2,046 | **171,238** | 0 | 10,274,274 | 171,445 | 10,286,667 | **207** | **12,393** | `eb7839acf6cf` |
| 12 | 100 | 89 | 8,390,656 | 2,046 | **94,278** | 0 | 9,427,714 | 94,391 | 9,439,073 | **113** | **11,359** | `4992b400ebe5` |
| 12 | 150 | 139 | 8,390,656 | 2,046 | **60,365** | 0 | 9,054,671 | 60,438 | 9,065,590 | **73** | **10,919** | `4d85bcfc8010` |

*Note on Literature Baselines:*
* **Universal 10-mer Agilent PBMs (Berger et al. 2006; Philippakis et al. 2008; Orenstein & Shamir 2013):** Standard single-stranded de Bruijn 10-mer PBM arrays use $\sim 41{,}944$ variable 35–36 nt probes ($4^{10} / 25 \approx 41{,}944$). `ShortCAKE` halved this to $19{,}512$ probes at $L=36$ ($20{,}263$ at $L=35$) by exploiting double-strandedness up to circular palindrome-matching cost $\operatorname{cost}_4(10) = 2{,}016$. Our exact multi-probe design absorbs all $I_4(10) = 1{,}020$ imbalanced palindrome endpoints into $N_0 = 510 \ll 19{,}438$ probe boundaries and eliminates chunking remainders via modulo-$27$ $\operatorname{rc}$-Eulerian splicing, reaching the **unconditional information-theoretic minimum** $P_4(10, 36) = \lceil 524{,}800 / 27 \rceil = \mathbf{19{,}438}$ probes ($P_4(10, 35) = \mathbf{20{,}185}$ probes).
* **MPRA 6-mer Enhancer Libraries (Smith et al. 2013):** Standalone un-flanked 15-bp dsDNA probes have $W = 15 - 6 + 1 = 10$ windows and require $P_4(6, 15) = \lceil 2{,}080 / 10 \rceil = 208$ probes (whereas Smith et al.'s 184 cloned 15-bp inserts additionally leverage constant vector flanking overhangs across the restriction junction). Note also $k = 6, L = 100$ ($N = 22 < N_0 = 30, c = 10$) and $k = 6, L = 150$ ($N = 15 < N_0 = 30, c = 24$), where our solver seamlessly enters the sub-threshold Blossom regime ($N < N_0$).

---

### 3.2. Binary ($q = 2$, $2m \in \{4, 6, 8, 10, 12\}$) Including Sub-Threshold Flow Separations

In binary ($q = 2$), **both** $k = 8, L = 150$ ($W = 143$) and $k = 12, L = 150$ ($W = 139$) demonstrate strict separation $P_2(2m, L) > \lceil M_2(2m) / W \rceil$ proven by Theorem 4(3) and matched constructively with $0$ gap:
* **$q = 2, k = 8, L = 150$ ($W = 143, M_2(8) = 136, N_0 = 7$):** Naive counting bound is $\lceil 136 / 143 \rceil = \mathbf{1}$ probe, but $N = 1$ probe forces $\operatorname{cost}_2(8; 1) = 14$ excess transitions ($136 + 14 = 150 > 143 = W$), proving $P_2(8, 150) = \mathbf{2}$ probes ($c = 10$, total $160$ bits vs.\ `ShortCAKE`'s $169$ bits).
* **$q = 2, k = 12, L = 150$ ($W = 139, M_2(12) = 2{,}080, N_0 = 31$):** Naive counting bound is $\lceil 2{,}080 / 139 \rceil = \mathbf{15}$ probes ($15 \times 139 = 2{,}085$ windows), but at $N = 15$ exact Blossom flow proves $\operatorname{cost}_2(12; 15) = 49$ excess transitions ($2{,}080 + 49 = 2{,}129 > 2{,}085$), proving $P_2(12, 150) = \mathbf{16}$ probes ($c = 45$, total $2{,}301$ bits vs.\ `ShortCAKE`'s $2{,}398$ bits).

| $k$ | $M_2(k)$ | $N_0$ | $L=16$ ($P_2$ / SC) | $L=24$ ($P_2$ / SC) | $L=36$ ($P_2$ / SC) | $L=60$ ($P_2$ / SC) | $L=150$ ($P_2$ / SC; cnt LB) |
| --: | -------: | ----: | ------------------: | ------------------: | ------------------: | ------------------: | ---------------------------: |
| 4 | 10 | 1 | **1** / 1 ($13$ vs $14$ b) | **1** / 1 | **1** / 1 | **1** / 1 | **1** / 1 (cnt $=1$) |
| 6 | 36 | 3 | **4** / 4 ($56$ vs $62$ b) | **2** / 3 ($c=1$) | **2** / 2 ($c=1$) | **1** / 1 ($c=3, 44$ vs $47$ b) | **1** / 1 (cnt $=1$) |
| 8 | 136 | 7 | **16** / 18 | **8** / 10 ($S=0$!) | **5** / 6 ($c=3$) | **3** / 3 ($c=7$) | **2** / 2 (**cnt $=1 < 2$!**, $c=10$) |
| 10 | 528 | 15 | **76** / 84 | **36** / 39 | **20** / 22 | **11** / 12 ($c=7$) | **4** / 5 (cnt $=4$, $c=32$) |
| 12 | 2,080 | 31 | **416** / 445 | **160** / 171 ($S=0$!) | **84** / 89 | **43** / 46 | **16** / 16 (**cnt $=15 < 16$!**, $c=45$) |

---

### 3.3. Exact Small-$N$ Min-Cost Flow Transition Curves ($0 \le N \le N_0$)

Complete curves are archived in `output/small_N_transition.json` (every point certified by primal-dual Blossom complementary slackness; marginal drop $\operatorname{cost}_q(2m; N) - \operatorname{cost}_q(2m; N+1)$ is monotonically non-increasing, confirming discrete convexity in $N$):

| $q$ | $k$ | $M_q(k)$ | $I_q(k)$ | $N_0$ | $N=0$ (Circ) | $N=1$ (1 Linear) | $N=2$ | $N=\lfloor N_0/4 \rfloor$ | $N=\lfloor N_0/2 \rfloor$ | $N=\lfloor 3N_0/4 \rfloor$ | $N=N_0-1$ | $N=N_0$ |
| --: | --: | -------: | -------: | ----: | -----------: | ---------------: | ----: | ------------------------: | ------------------------: | -------------------------: | --------: | ------: |
| 2 | 4 | 10 | 2 | 1 | 1 | **0** | 0 | 1 ($N{=}0$) | 1 ($N{=}0$) | 1 ($N{=}0$) | 1 ($N{=}0$) | **0** |
| 2 | 6 | 36 | 6 | 3 | 6 | 3 | 1 | 6 ($N{=}0$) | 3 ($N{=}1$) | 1 ($N{=}2$) | 1 | **0** |
| 2 | 8 | 136 | 14 | 7 | 19 | 14 | 10 | 14 ($N{=}1$) | 7 ($N{=}3$) | 3 ($N{=}5$) | 1 | **0** |
| 2 | 10 | 528 | 30 | 15 | 56 | 49 | 43 | 37 ($N{=}3$) | 19 ($N{=}7$) | 7 ($N{=}11$) | 1 | **0** |
| 2 | 12 | 2,080 | 62 | 31 | 142 | 133 | 125 | 91 ($N{=}7$) | 49 ($N{=}15$) | 19 ($N{=}23$) | 1 | **0** |
| 4 | 4 | 136 | 12 | 6 | 6 | 5 | 4 | 5 ($N{=}1$) | 3 ($N{=}3$) | 2 ($N{=}4$) | 1 | **0** |
| 4 | 6 | 2,080 | 60 | 30 | 60 | 57 | 54 | 40 ($N{=}7$) | 24 ($N{=}15$) | 10 ($N{=}22$) | 1 | **0** |
| 4 | 8 | 32,896 | 252 | 126 | 366 | 361 | 356 | 243 ($N{=}31$) | 147 ($N{=}63$) | 58 ($N{=}94$) | 1 | **0** |
| 4 | 10 | 524,800 | 1,020 | 510 | 2,016 | 2,009 | 2,002 | 1,346 ($N{=}127$) | 834 ($N{=}255$) | 342 ($N{=}382$) | 1 | **0** |

*Exact Single-Linear-Probe Lengths ($N = 1$):* Notice that opening a circular sequence into $N = 1$ optimal linear probe saves $\operatorname{cost}_q(2m; 0) - \operatorname{cost}_q(2m; 1)$ transitions (namely $1, 3, 5, 7, 9$ edges for $q=2, k=4..12$ and $1, 3, 5, 7$ edges for $q=4, k=4..10$), so $L_4^{\mathrm{lin}}(2m) = M_4(2m) + \operatorname{cost}_4(2m; 1) + 2m - 1$ equals $144, 2{,}142, 33{,}264, 526{,}818$ bp for $k = 4, 6, 8, 10$ (strictly shorter by $1, 3, 5, 7$ bp than naive circular wrap-around $L_4(2m) + 2m - 1$).

---

## 4. Biochemically Constrained dsDNA Libraries ($B(4, k) \setminus E(\mathcal{F})$)

We evaluate two realistic DNA synthesis & Golden Gate cloning constraint regimes across $k \in \{6, 7, 8, 9, 10\}$:
* **`Homo4+GG`:** Forbids 4-bp homopolymers ($\mathrm{A}^4, \mathrm{C}^4, \mathrm{G}^4, \mathrm{T}^4$) plus `EcoRI` (`GAATTC`), `BsaI` (`GGTCTC`/`GAGACC`), and `BsmBI` (`CGTCTC`/`GAGACG`).
* **`Homo5+GG`:** Forbids 5-bp homopolymers ($\mathrm{A}^5, \mathrm{C}^5, \mathrm{G}^5, \mathrm{T}^5$) plus `EcoRI`, `BsaI`, and `BsmBI`.

Every legal subgraph $G_{\mathcal{F}}$ is **strongly connected** (`dead_ends = 0`). All 10 circular sequences and all 30 bounded-length probe sets ($L \in \{36, 60, 150\}$) are exported in `./output/` and independently verified (`0` forbidden motifs on both strands, 100% coverage of $E_{\mathcal{F}}$):

### 4.1. Exact Circular Constrained dsDNA Lengths & New Parity Obstructions

| Constraint Set | $k$ | Legal $\|E_{\mathcal{F}}\|$ (% of $4^k$) | Legal $\|\mathcal{P}_{\mathcal{F}}\|$ | $M_{\mathcal{F}}(k)$ | $I_{\mathcal{F}}(k)$ | $F_{\mathrm{odd}}$ | $N_0(\mathcal{F}, k)$ | LP `MCMF` LB | **Exact $\operatorname{cost}_{\mathcal{F}}(k; 0)$** | **Exact Circular $L_{\mathcal{F}}(k)$** | Obstruction Gap | SHA-256 (prefix) |
| :--- | --: | ---------------------------------------: | ------------------------------------: | -------------------: | -------------------: | -----------------: | --------------------: | -----------: | --------------------------------------------------: | --------------------------------------: | --------------: | :--------------- |
| `Homo4+GG` | 6 | 3,931 (95.97%) | 63 (odd!) | 1,997 | 112 | 0 | 56 | 119 | **119** | **2,116** | $0$ | `374dce6bfe3e` |
| `Homo4+GG` | **7** | 15,512 (94.68%) | 0 | 7,756 | 198 | **4** | 101 | 327 | **334** | **8,090** | **$+7$ (Fixed-V)** | `0af44e1b7c6c` |
| `Homo4+GG` | 8 | 61,214 (93.41%) | 248 | 30,731 | 1,012 | 0 | 506 | 1,977 | **1,977** | **32,708** | $0$ | `8a1292bccbf1` |
| `Homo4+GG` | **9** | 241,564 (92.15%) | 0 | 120,782 | 3,123 | **13** | 1,568 | 7,760 | **7,794** | **128,576** | **$+34$ (Fixed-V)** | `cb8769698866` |
| `Homo4+GG` | **10** | 953,263 (90.91%) | 979 (odd!) | 477,121 | 13,214 | 0 | 6,607 | 37,301 | **37,304** | **514,425** | **$+3$ (Even-Pal!)** | `52c572a78dae` |
| `Homo5+GG` | 6 | 4,063 (99.19%) | 63 (odd!) | 2,063 | 76 | 0 | 38 | 77 | **77** | **2,140** | $0$ | `31b5b44fc742` |
| `Homo5+GG` | 7 | 16,184 (98.78%) | 0 | 8,092 | 68 | 0 | 34 | 108 | **108** | **8,200** | $0$ | `c5ed06928004` |
| `Homo5+GG` | 8 | 64,464 (98.36%) | 252 | 32,358 | 518 | 0 | 259 | 928 | **928** | **33,286** | $0$ | `152cc064bdfd` |
| `Homo5+GG` | **9** | 256,770 (97.95%) | 0 | 128,385 | 1,067 | **5** | 536 | 2,759 | **2,772** | **131,157** | **$+13$ (Fixed-V)** | `59e09f0b7439` |
| `Homo5+GG` | 10 | 1,022,757 (97.54%) | 1,003 (odd!) | 511,880 | 5,226 | 0 | 2,613 | 14,956 | **14,956** | **526,836** | $0$ | `3a9889c89279` |

### 4.2. Bounded-Length Constrained dsDNA Probe Libraries ($L \in \{36, 60, 150\}$)

| Constraint Set | $k$ | $L=36$: Flow LB / **Constructed** (Circ-Slice, **Saved**) | $L=60$: Flow LB / **Constructed** (Circ-Slice, **Saved**) | $L=150$: Counting LB $\to$ **Flow LB** / **Constructed** (Circ-Slice, **Saved**) |
| :--- | --: | --------------------------------------------------------: | --------------------------------------------------------: | -------------------------------------------------------------------------------: |
| `Homo4+GG` | 6 | 65 / **65** (69, **$-4$**) | 37 / **37** ($c{=}32$; 39, **$-2$**) | $14 \to \mathbf{15}$ / **15** ($c{=}76$; 15, $0$) |
| `Homo4+GG` | 7 | 259 / **259** (270, **$-11$**) | 144 / **144** (150, **$-6$**) | $54 \to \mathbf{55}$ / **55** ($c{=}138$; 57, **$-2$**) |
| `Homo4+GG` | 8 | 1,060 / **1,060** (1,128, **$-68$**) | 580 / **583** (618, **$-35$**) | $215 \to \mathbf{222}$ / **223** ($c{=}961$; 229, **$-6$**) |
| `Homo4+GG` | 9 | 4,314 / **4,314** (4,592, **$-278$**) | 2,323 / **2,323** (2,473, **$-150$**) | $851 \to \mathbf{872}$ / **874** ($c{=}2{,}977$; 906, **$-32$**) |
| `Homo4+GG` | **10** | 17,672 / **17,677** (19,053, **$-1{,}376$**) | 9,356 / **9,360** (10,087, **$-727$**) | $3{,}384 \to \mathbf{3{,}488}$ / **3,500** ($c{=}14{,}583$; 3,649, **$-149$**) |
| `Homo5+GG` | 6 | 67 / **67** (70, **$-3$**) | 38 / **38** (39, **$-1$**) | 15 / **15** ($c{=}34$; 15, $0$) |
| `Homo5+GG` | 7 | 270 / **270** (274, **$-4$**) | 150 / **150** (152, **$-2$**) | 57 / **57** ($c{=}0$; 57, $0$) |
| `Homo5+GG` | 8 | 1,116 / **1,116** (1,148, **$-32$**) | 611 / **611** (629, **$-18$**) | 227 / **228** ($c{=}56$; 233, **$-5$**) |
| `Homo5+GG` | 9 | 4,586 / **4,586** (4,685, **$-99$**) | 2,469 / **2,469** (2,523, **$-54$**) | 905 / **905** ($c{=}0$; 924, **$-19$**) |
| `Homo5+GG` | **10** | 18,959 / **18,959** (19,513, **$-554$**) | 10,037 / **10,039** (10,331, **$-292$**) | 3,631 / **3,634** ($c{=}0$; 3,737, **$-103$**) |

*Key Physical Insights from Constrained Benchmarks:*
1. **Massive Multi-Probe Endpoint-Absorption Gain on Constrained Arrays:** Because biochemical exclusions inflate circular transition overhead to $\operatorname{cost}_{\mathcal{F}}(10; 0) = 37{,}304$ bp (`Homo4+GG`) and $14{,}956$ bp (`Homo5+GG`), multi-probe endpoint absorption saves **$1{,}376$ Agilent 36-bp probes** (`Homo4+GG`, $19{,}053 \to 17{,}677$, within $5$ probes / $0.028\%$ of the information-theoretic ceiling $17{,}672$) and **$554$ probes** (`Homo5+GG`, $19{,}513 \to 18{,}959$, **$0$-gap exact optimum**!).
2. **Sub-Threshold Regime on 150-bp Oligo Pools (`Homo4+GG`, $L = 150$):** For all $k \in \{6, 7, 8, 9, 10\}$ under `Homo4+GG` at $L = 150$, $\lceil M_{\mathcal{F}}(k)/W \rceil < N_0(\mathcal{F}, k)$, so our exact Blossom flow bound strictly exceeds the counting bound (proving $+1, +1, +7, +21, +104$ unavoidable extra 150-bp probes over $\lceil M_{\mathcal{F}}(k)/W \rceil$).

---

## 5. Reproducibility & File Manifest

All code runs natively in standard sandboxed C++20 and Python 3 stdlib:

```bash
# 1. Compile and run the exact C++20 constructive solver (~55s total):
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra multiprobe_solver.cpp -o /tmp/multiprobe_solver
/tmp/multiprobe_solver && rm -f /tmp/multiprobe_solver

# 2. Run the independent zero-code-reuse pure-Python verifier (~8.5s total):
/opt/homebrew/bin/python3 verify_multiprobe.py
```

* `multiprobe_solver.cpp` — Self-contained C++20 solver implementing `MCMF`, simultaneous-tree primal-dual `WeightedBlossom` with global LP dual certification, generalized fixed-vertex `SymmetricHalver`, modulo-$W$ / max-$W$ $\operatorname{rc}$-Eulerian trail crossover, and FIPS 180-4 SHA-256.
* `verify_multiprobe.py` — Independent zero-code-reuse Python stdlib verifier checking $I_q(2m) = q^m - q$, 100% $k$-mer coverage, probe length $\le L$, zero forbidden motifs on both strands, SHA-256 digests, and exact degree-deficit/flow lower bounds across all exported sequence files.
* `MultiProbeHalving.lean` — Staged and audited zero-Mathlib Lean 4 (v4.33.1 `Init`) formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`) proving fixed-point-free vertex parity on $\Sigma^{2m-1}$, $\operatorname{in}_{\mathcal{P}} \cap \operatorname{out}_{\mathcal{P}} = \{a\bar{a}\cdots a : a \in \Sigma\}$, $I_q(2m) = q^m - q$, $2 N_0 = q^m - q$, and the unified multi-probe + fixed-vertex $L^1$ flow lower bound $2 M + I + F_{\mathrm{odd}} \le 2 N (W + 1)$.
* `DEAD_ENDS.md` — Detailed ledger of all five falsified shortcuts and combinatorial obstructions.
* `output/` — JSON summary certificates (`unconstrained_summary.json`, `small_N_transition.json`, `constrained_summary.json`) and 138 verified sequence files (`77` unconstrained bounded-length + `21` small-$N$ witnesses + `40` constrained circular/bounded), including flagship universal 10-mer Agilent PBM probe libraries `agilent_pbm_k10_L36_probes.txt` ($19{,}438$ probes) and `agilent_pbm_k10_L35_probes.txt` ($20{,}185$ probes).
