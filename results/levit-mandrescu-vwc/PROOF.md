# Smaller, Bipartite, and Lean 4-Verified Counterexamples to the Levit–Mandrescu Conjectures for Very Well-Covered Graphs

**Priority & Status:** Both the strong (log-concavity) and weak (unimodality) forms of the Levit–Mandrescu conjectures for very well-covered (VWC) graphs and corona graphs $H \circ K_1$ — posed in Levit & Mandrescu (*Congr. Numer.* 165, 2003, Conj. 3.3 for $H \circ K_1$ unimodality; *Carpathian J. Math.* 20, 2004, `arXiv:math/0411239` for VWC log-concavity; `arXiv:math/0406623`, *Proc. 1st Int. Conf. Algebraic Informatics* 2005, and *Graph Theory in Paris* 2007 for general VWC unimodality & log-concavity, restricting Brown–Dilcher–Nowakowski 2000 after its general refutation by Michael–Traves 2003 and Levit–Mandrescu 2006; still open in Hoang–Levit–Mandrescu–Pham `arXiv:2409.00827`, rev. Sep 2025) — were **first publicly refuted in July 2026 by Lucas Baker** (LinkedIn announcement `https://www.linkedin.com/posts/tesuji_levit-mandrescu-counterexample-activity-7487528446403768320-b1pc`, tracked on `aiproofwatch.com` and `vibemathed.com`) via the $4{,}074$-vertex connected corona graph $((39 K_{11} \cup 85 K_{12}) \vee \overline{K_{588}}) \circ K_1$ ($\alpha = 2037$, strict peaks $\{1086, 1101\}$, strict dip $1095$).

Building upon this breakthrough, we establish five distinct complementary advances:
1. **Smaller connected bipartite VWC (Ravindra) counterexamples** nearly $3\times$ smaller than Baker's corona, together with **smaller connected corona counterexamples**:
   - Connected bipartite VWC log-concavity witness: $\alpha = \mathbf{694},\; |V| = \mathbf{1388}$ via $(122 K_{4,4}) \vee_X (206 K_2)$;
   - Connected bipartite VWC unimodality (& LC) witness: $\alpha = \mathbf{704},\; |V| = \mathbf{1408}$ via $(125 K_{4,4}) \vee_X (204 K_2)$;
   - Connected corona $H \circ K_1$ log-concavity witness: $\alpha = \mathbf{1721},\; |V| = \mathbf{3442}$ via $((86 K_{14}) \vee \overline{K_{517}}) \circ K_1$;
   - Connected corona $H \circ K_1$ unimodality (& LC) witness: $\alpha = \mathbf{1973},\; |V| = \mathbf{3946}$ via $((126 K_{10} \cup 10 K_{11}) \vee \overline{K_{603}}) \circ K_1$ (improving Baker's $4{,}074$-vertex corona by $64$ in $\alpha$ and $128$ in $|V|$; we also retain the uniform-clique witness $((143 K_{10}) \vee \overline{K_{632}}) \circ K_1$ at $\alpha = 2062,\; |V| = 4124$).
2. **First End-to-End Pure Lean 4.27.0 Formalization (`VWCDisproof.lean`):** A self-contained, zero-Mathlib (`Init` only), `sorry`-free, `axiom`-free, `native_decide`-free Lean 4 formalization (**kernel-verified under `leanprover/lean4:v4.27.0`, `exit 0`, 0 errors, 0 warnings, ~19s, 0 escape tokens**) proving both bipartite VWC disproofs directly from `SimpleGraph`: `¬ IsLogConcave` at $\alpha = 694$ ($k = 351$) and `¬ IsUnimodal ∧ ¬ IsLogConcave` at $\alpha = 704$ (via the strict interior dip $s_{373} > s_{374} < s_{375}$ and LC failure at $k = 372$), with standard axioms only (`[propext, Classical.choice, Quot.sound]` on main theorems; **no axioms** on the numerical witness inequalities).
3. **Universal VWC Independence Polynomial Theorem (Theorem 1.3):** We prove that **every** independence polynomial of **any** very well-covered graph on $2m$ vertices equals $(1+x)^m \sum_{U \in \mathcal{I}(W)} \prod_{i \in U} (1 - (1+x)^{-c_i})$ for a simple graph $W$ and positive integer weights $c_i$ summing to $m$ (and conversely), connecting Favaron's matching characterization with related semidirected-graph / acyclic-matching precedents in commutative algebra (Kimura–Terai–Yassemi, *Nagoya Math. J.* 230, 2018, `doi:10.1017/nmj.2017.7`; Brennan–Morey, *J. Algebraic Combin.* 63, 2026, `arXiv:2412.10335`).
4. **Arbitrarily Many Strict Interior Modes (Theorem 3.1):** Using preorder chains (and multipartite corona joins) augmented by a two-chain Ferrers tie-breaking poset layer, we prove that for every $L \ge 1$ there exist connected bipartite VWC graphs and connected corona graphs whose independence polynomials have at least $L$ **strict** interior local maxima ($s_{k-1} < s_k > s_{k+1}$) separated by $L - 1$ **strict** interior local minima ($s_{\ell-1} > s_\ell < s_{\ell+1}$), witnessed explicitly at $L = 3$ by a verified strict **trimodal** connected bipartite VWC graph at $\alpha = 7602,\; |V| = 15204$.
5. **Exact Exhaustive Strict Log-Concavity Frontier Extended to $\alpha \le 7$ ($|V| \le 14$):** While VWC **unimodality** was already proved for $\alpha(G) \le 9$ by Levit & Mandrescu (`arXiv:math/0406623`; *Graph Theory in Paris*, 2007, Thm. 2.4(v)) — and corona $H \circ K_1$ unimodality was proved under bounds on the **skeleton** $H$ ($\alpha(H) \le 4$ by Levit–Mandrescu 2003 and $5 \le \alpha(H) \le 8$ by Chen–Wang 2010, with unrestricted $\alpha(H \circ K_1) = |V(H)|$; and forest coronas $F \circ K_1$ strictly log-concave by Levit `arXiv:2610.41102`, Oct 2026) — general VWC **log-concavity** was previously established only for $\alpha(G) \le 5$ (Levit–Mandrescu 2007; Hoang–Levit–Mandrescu–Pham `arXiv:2409.00827`, Cor. 3.6). We advance the positive strict log-concavity frontier to $\alpha \le 7$, certifying all $3{,}104{,}967$ canonical $(D, H)$ representations across all $4{,}535$ unlabeled preorders (OEIS A001930) at $\alpha = 7$ in zero-float `__int128` arithmetic with zero strict-LC failures and exact sharp minimum LC ratios.

---

## 1. Structural Characterization & Universal VWC Polynomial Theorem

Let $G = (V, E)$ be a finite simple graph with no isolated vertices. $G$ is **very well-covered (VWC)** with $\alpha(G) = m$ (so $|V(G)| = 2m$) if every maximal independent set of $G$ has cardinality exactly $m$. For bipartite graphs without isolated vertices, every well-covered graph is automatically very well-covered and was characterized by Ravindra (*J. Combin. Inform. System Sci.* 2(1), 1977, 20–21) via the induced-$C_4$ condition on a perfect matching; Favaron (*Discrete Math.* 42, 1982, 177–187) extended this matching characterization to all VWC graphs. (For broader context on unimodality embeddings in VWC graphs, Brown & Cameron, *Discrete Math.* 341(4), 2018, `arXiv:1709.08236`, showed that every finite graph is an induced subgraph of a VWC graph with unimodal independence polynomial.)

### Theorem 1.1 (Ravindra 1977; Favaron 1982 & Canonical $(D, H)$ Characterization)
A graph $G$ with no isolated vertices and $|V(G)| = 2m$ is very well-covered with $\alpha(G) = m$ if and only if $G$ has a perfect matching $M = \{x_1 y_1, \dots, x_m y_m\}$ satisfying:
- **(P1)** $N(x_i) \cap N(y_i) = \emptyset$ for all $1 \le i \le m$;
- **(P2)** for all $1 \le i \le m$, every $u \in N(x_i) \setminus \{y_i\}$ is adjacent to every $v \in N(y_i) \setminus \{x_i\}$.

*Proof of ($\Leftarrow$):* Every independent set $S$ satisfies $|S \cap \{x_i, y_i\}| \le 1$, so $|S| \le m$. If $|S| < m$, some matching edge $x_i y_i \in M$ is disjoint from $S$. If $S$ were maximal, then $x_i$ has a neighbor $u \in S$ and $y_i$ has a neighbor $v \in S$. By (P1), $u \neq v$; by (P2), $uv \in E(G)$, contradicting independence of $S$. Hence every maximal independent set has size exactly $m$. $\square$

**Canonical $(D, H)$ representation.** Choosing any maximal independent set $Y$ (which meets each edge of $M$ once) and labeling $y_i \in Y$, $x_i \in X := V \setminus Y$:
- $Y$ is independent;
- $D := \{(i, j) : i \neq j,\, y_i x_j \in E(G)\}$ makes $D \cup \mathrm{id}$ a **preorder** (transitive);
- $H := G[X]$ satisfies:
  - **(A)** $(i, j) \in D \implies ij \notin E(H)$;
  - **(B)** $ki \in E(H)$ and $(i, j) \in D \implies kj \in E(H)$.

Conversely, every valid $(m, D, H)$ defines a VWC graph $G(D, H)$ on $2m$ vertices. Closely related semidirected-graph and matching reductions for edge ideals and Hilbert series of very well-covered graphs appear in commutative algebra (Kimura–Terai–Yassemi 2018; Brennan–Morey `arXiv:2412.10335`).

### Theorem 1.2 (Master Formula)
For every VWC graph $G = G(D, H)$ on $2m$ vertices,
$$I(G(D, H); x) = \sum_{S \in \mathcal{I}(H)} x^{|S|} (1 + x)^{m - |D^-[S]|},$$
where $D^-[S] := \{i \in [m] : i \in S \text{ or } \exists j \in S \text{ with } (i, j) \in D\}$.

*Proof.* Every independent set of $G$ decomposes uniquely as $S \cup T$ with $S \in \mathcal{I}(H)$ and $T \subseteq Y \setminus \{y_i : i \in D^-[S]\}$; summing over all subsets $T$ of the $m - |D^-[S]|$ available $Y$-vertices yields $(1 + x)^{m - |D^-[S]|}$. $\square$

### Theorem 1.3 (Universal VWC Independence Polynomial Representation)
A polynomial $P(x)$ of degree $m$ is the independence polynomial of **some** very well-covered graph $G$ on $2m$ vertices **if and only if** there exist a finite simple graph $W$ on $r$ vertices and positive integer weights $c_1, \dots, c_r \ge 1$ with $\sum_{i=1}^r c_i = m$ such that
$$P(x) = (1 + x)^m \sum_{U \in \mathcal{I}(W)} \prod_{i \in U} \bigl(1 - (1 + x)^{-c_i}\bigr).$$

*Proof.*
- **($\Rightarrow$)** Let $G = G(D, H)$, let $C_1, \dots, C_r$ be the equivalence (twin) classes of the preorder $D \cup \mathrm{id}$ with sizes $c_i = |C_i|$, let $P = D/\!\sim$ be the quotient strict partial order on $[r]$, and let $\overline{H}$ be the quotient graph induced by $H$ on $[r]$ (well-defined because by (A) each $C_i$ is independent in $H$, and by (B) twin vertices have identical $H$-neighborhoods). Define $W := \overline{H} \cup \operatorname{comp}(P)$. Partition $\mathcal{I}(H)$ by the set $U \subseteq [r]$ of $P$-maximal classes touched by $S$. Clearly $U \in \mathcal{I}(W)$. For every class $k$ strictly below $U$ in $P$, conditions (A) and (B) force $k$ to have no $\overline{H}$-edges to $U$ or to any other class below $U$ (if $k_1 k_2 \in E(\overline{H})$ with $k_1 <_P i_1 \in U, k_2 <_P i_2 \in U$, two applications of (B) give $i_1 i_2 \in E(\overline{H})$ or $k_1 i_1 \in E(\overline{H})$, contradicting $U \in \mathcal{I}(\overline{H})$ or (A)). Thus $S \cap C_k$ ranges freely over all $2^{c_k}$ subsets of $C_k$ (contributing $(1+x)^{c_k}$), while $Y_{C_k}$ is forbidden; for $i \in U$, $S \cap C_i$ ranges over all $2^{c_i} - 1$ non-empty subsets (contributing $(1+x)^{c_i} - 1 = (1+x)^{c_i}(1 - (1+x)^{-c_i})$); and for $k \notin P^-[U]$, $Y_{C_k}$ ranges freely (contributing $(1+x)^{c_k}$). Multiplying over all $k \in [r]$ yields the stated identity.
- **($\Leftarrow$)** Given any $(W, c_1, \dots, c_r)$, take $D$ to consist of $r$ incomparable twin classes of sizes $c_1, \dots, c_r$ ($P = \emptyset$) and $\overline{H} = W$. Conditions (A) and (B) hold automatically, producing a valid VWC graph realizing $P(x)$. $\square$

In particular, every VWC graph with an acyclic preorder ($c_i = 1$ for all $i$) has the exact same independence polynomial as the corona graph $W \circ K_1$. Theorem 1.3 was also computationally cross-checked on $2{,}100$ random $(D, H)$ graphs ($m = 2 \dots 8$) with $100\%$ exact match.

### Corollary 1.4 (Bipartite $X$-Join, Preorder Chains, and Corona Graphs)
1. **Bipartite $X$-Join ($G_A \vee_X G_B$):** Joining $X_A$ and $X_B$ completely between any two bipartite VWC graphs $G_A = G(D_A, \emptyset)$ and $G_B = G(D_B, \emptyset)$ ($m_A, m_B \ge 1$) produces a connected **bipartite** VWC graph with bipartition $(X_A \cup Y_B,\; Y_A \cup X_B)$ and
   $$I(G_A \vee_X G_B; x) = (1+x)^{m_B} I(G_A; x) + (1+x)^{m_A} I(G_B; x) - (1+x)^{m_A + m_B}.$$
2. **Bipartite $L$-Layer Preorder Chain ($G_1 \to \cdots \to G_L$):** For $L \ge 2$, connecting $L$ bipartite VWC graphs $G_j = G(D_j, \emptyset)$ ($m_j \ge 1$) with $H = \emptyset$ and all arcs $Y_i \to X_j$ ($i < j$) produces a connected **bipartite** VWC graph with bipartition $(X, Y)$ and
   $$I(G; x) = (1+x)^m \left[ 1 - L + \sum_{j=1}^L \frac{I(G_j; x)}{(1+x)^{m_j}} \right].$$
3. **Corona Graphs ($H \circ K_1$):** Taking $D = \emptyset$ gives $I(H \circ K_1; x) = (1+x)^m I\!\left(H; \frac{x}{1+x}\right)$.

---

## 2. Main Disproofs, Asymptotic Separation Analysis & Verified Counterexamples

### Mechanism & Search Analysis
For $K_{c, c}$ (a single twin class of size $c$), $I(K_{c, c}; x) = 2(1+x)^c - 1$, giving normalized value $V_{K_{c,c}}(1) = 2 - 2^{-c}$ and mean shift $\delta_{K_{c,c}}(1) = \frac{c}{2^{c+2} - 2}$ (exponentially small in $c$). By contrast, $K_2$ achieves the maximum possible mean shift $\delta_{K_2}(1) = \frac{1}{6}$ with $V_{K_2}(1) = \frac{3}{2}$.

Comparing single-block bipartite $X$-joins $G(a, c, b) = (a K_{c,c}) \vee_X (b K_2)$ via the Gaussian separation heuristic $m_{\text{crit}}(c) \approx \frac{4 \bar{\sigma}^2}{\Delta^2} \bigl(c + \frac{\ln V_{K_{c,c}}(1)}{\ln(3/2)}\bigr)$ identifies **$c = 4$ ($K_{4,4}$)** as the most efficient block size among $K_{c,c}$ ($m_{\text{est}} \approx 699.2$, versus $750.8$ for $K_{5,5}$ and $769.8$ for $K_{3,3}$). Scanning $G(a, 4, b)$ yields our explicit connected bipartite VWC witnesses `G_bip_lc` = $(122 K_{4,4}) \vee_X (206 K_2)$ ($\alpha = 694, |V| = 1388$) and `G_bip_uni` = $(125 K_{4,4}) \vee_X (204 K_2)$ ($\alpha = 704, |V| = 1408$) — nearly $3\times$ smaller than the smallest known corona counterexamples. Determining the exact global minimum $\alpha$ over all VWC graphs (or all bipartite VWC graphs) remains open.

For **corona graphs** $H \circ K_1$ ($c_i \equiv 1$), any nonempty component $C$ satisfies $\delta_{C \circ K_1}(1) = \frac{1}{2} \frac{t I'(C; t)}{I(C; t)}\big|_{t=1/2} \ge \frac{1}{2}(1 - 1/I(C; 1/2))$ with equality iff $C = K_d$ is a clique. Baker's July 2026 counterexample uses $H = (39 K_{11} \cup 85 K_{12}) \vee \overline{K_{588}}$ ($\alpha = 2037, |V| = 4074$). Using adjacent clique sizes $K_{10}$ and $K_{11}$ yields a smaller connected corona unimodality witness at **$\alpha = 1973$** ($|V| = 3946$, via $126 K_{10} \cup 10 K_{11}$ joined with $\overline{K_{603}}$, improving Baker by $64$ in $\alpha$ and $128$ in $|V|$), and uniform $K_{14}$ yields a connected corona log-concavity witness at **$\alpha = 1721$** ($|V| = 3442$, via $86 K_{14}$ joined with $\overline{K_{517}}$).

### Table of Verified Explicit Counterexamples

All six counterexamples constructed here are explicitly materialized as adjacency bitsets and verified from scratch by [`verify_counterexamples.py`](verify_counterexamples.py) (simple, connected, no isolated vertices, full symmetry, Favaron (P1)+(P2) on all $m$ matching edges, explicit bipartiteness/corona checks, $s_0=1, s_1=n, s_2=\binom{n}{2}-|E(G)|$, and 100% exact arbitrary-precision integer arithmetic, calibrated against $2^n$ brute-force enumeration on 11 small explicit graphs up to $n = 18$), shown alongside Baker's July 2026 corona for comparison:

| Witness | Class | Construction | $\alpha = m$ | $\|V\| = 2m$ | $\|E(G)\|$ | Violates | Exact Witness Indices & Values |
| :--- | :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| `G_bip_lc` | Connected Bipartite VWC | $(122 K_{4,4}) \vee_X (206 K_2)$ | **694** | **1,388** | 102,686 | **Log-Concavity** | $k = 351$: $s_{351}^2 < s_{350} s_{352}$ (ratio $\approx 0.999989786589$) |
| `G_bip_uni` | Connected Bipartite VWC | $(125 K_{4,4}) \vee_X (204 K_2)$ | **704** | **1,408** | 104,204 | **Unimodality & LC** | **Dip $k = 374$**: $s_{373}/s_{374} \approx 1.00003995$, $s_{375}/s_{374} \approx 1.00000399$; global peaks $\{370, 375\}$; LC fails $\{372,373,374\}$ |
| `G_cor_lc` | Connected Corona $H \circ K_1$ | $((86 K_{14}) \vee \overline{K_{517}}) \circ K_1$ | **1,721** | **3,442** | 632,015 | **Log-Concavity** | $k = 645$: $s_{645}^2 < s_{644} s_{646}$ (ratio $\approx 0.999999072495$) |
| `G_cor_uni` | Connected Corona $H \circ K_1$ | $((126 K_{10} \cup 10 K_{11}) \vee \overline{K_{603}}) \circ K_1$ | **1,973** | **3,946** | 834,303 | **Unimodality & LC** | Peaks $\{1061, 1069\}$; **Dip $k = 1066$**: $s_{1065}/s_{1066} \approx 1.00000080$, $s_{1067}/s_{1066} \approx 1.00002462$; LC fails $[1063, 1067]$ |
| Baker (Jul 2026) | Connected Corona $H \circ K_1$ | $((39 K_{11} \cup 85 K_{12}) \vee \overline{K_{588}}) \circ K_1$ | 2,037 | 4,074 | 861,804 | Unimodality & LC | Peaks $\{1086, 1101\}$; Dip $k = 1095$ *(prior public announcement)* |
| `G_cor_uni_pure` | Connected Pure-Clique Corona | $((143 K_{10}) \vee \overline{K_{632}}) \circ K_1$ | **2,062** | **4,124** | 912,257 | **Unimodality & LC** | Peaks $\{1107, 1124\}$; **Dip $k = 1110$**: $s_{1109}/s_{1110} \approx 1.00000919$, $s_{1111}/s_{1110} \approx 1.00005822$; LC fails $[1109, 1118]$ |
| `G_bip_tri` | Connected Bipartite VWC | $(900 K_{4,4}) \to (450 K_{4,4} \cup 734 K_2) \to (1468 K_2)$ | **7,602** | **15,204** | 18,150,914 | **Trimodal (3 peaks, 2 dips)** | Peaks $\{3874, 3952, 4027\}$; **Dips $\{3906, 4005\}$** (2,545-digit exact integers) |

---

## 3. Theorem: Arbitrarily Many Strict Interior Modes ($L$-Modality)

### Lemma 3.0 (Two-Chain Ferrers Tie-Breaking Poset)
For any positive integers $d_1, d_2$ and any integer $t \in \{0, 1, \dots, d_1 d_2\}$, there exists a strict partial order $P_t$ on $r = d_1 + d_2$ elements whose comparability graph $W_t = \operatorname{comp}(P_t)$ satisfies $I(W_t; u) = 1 + r u + t u^2$, so that $H_t = G(P_t, \emptyset)$ and $W_t \circ K_1$ both have independence polynomial
$$I(H_t; x) = I(W_t \circ K_1; x) = (1+x)^r + r x (1+x)^{r-1} + t x^2 (1+x)^{r-2}.$$

*Proof.* Partition $[r]$ into two chains $C_1 = \{u_1 < \dots < u_{d_1}\}$ and $C_2 = \{v_1 < \dots < v_{d_2}\}$, order $[d_1] \times [d_2]$ lexicographically by increasing $(i, d_2 + 1 - j)$, and add the cross-arc $u_i <_{P_t} v_j$ for the first $d_1 d_2 - t$ pairs. Every cross-arc is directed from $C_1$ to $C_2$ and closed under $i' \le i, j \le j'$, so $P_t$ is a strict partial order. Because $P_t$ is covered by two chains, every antichain has size $\le 2$, with exactly $t$ antichains of size $2$. Corollary 1.4 / Theorem 1.3 gives the polynomial. $\square$

### Theorem 3.1
For every integer $L \ge 1$, there exists a **connected bipartite very well-covered graph** $G_L$ (and also a **connected corona graph** $H_L \circ K_1$) whose independence polynomial has at least $L$ **strict** interior local maxima ($s_{k-1} < s_k > s_{k+1}$) separated by $L - 1$ **strict** interior local minima ($s_{\ell-1} > s_\ell < s_{\ell+1}$).

*Proof.* For $L = 1$, $P_4 = K_2 \circ K_1$ is both connected bipartite VWC and a connected corona with $I(P_4; x) = 1 + 4x + 3x^2$ ($1 < 4 > 3$). For $L \ge 2$, fix $\gamma = \frac{\ln(31/16)}{\ln(3/2)} \approx 1.63121$ and $N$ divisible by $L - 1$, set $G_j = p_j K_{4,4} \cup q_j K_2$ with $p_j = \frac{L - j}{L - 1} N$, $q_j = \lfloor \frac{j - 1}{L - 1} \gamma N \rfloor$, and $m = \sum_{j=1}^L (4 p_j + q_j) = \Theta(L N)$. Choose $s = \lceil \sqrt{m} \rceil$, $d_1 = s + 2$, and $d_2 \in \{d_1, d_1 + 1\}$ so that $m' = m + r$ ($r = d_1 + d_2 = O(\sqrt{L N})$) is **even**; then $M = m' - 2$ is even and $d_1 d_2 \ge (s + 2)^2 > m'$. Form the $(L+1)$-layer connected bipartite VWC chain $G'_L(N, t) = G_1 \to \cdots \to G_L \to H_t$, whose independence polynomial is
$$I(G'_L(N, t); x) = \sum_{j=1}^L \widetilde{T}_j(x) - (L - 1)(1+x)^{m'} + r x (1+x)^{m'-1} + t x^2 (1+x)^M.$$
Writing $s_k(t) = A_k + t B_k$ with $B_k = \binom{M}{k-2}$, we have $s_0(t) = 1 < 2m' = s_1(t)$ and $B_k - B_{k-1} \neq 0$ for every $2 \le k \le m'$ (since $M$ is even, $\binom{M}{j} \neq \binom{M}{j-1}$ for all $1 \le j \le M$). By the pigeonhole principle ($d_1 d_2 + 1 > m'$), there exists $t^* \in \{0, \dots, d_1 d_2\}$ with $s_k(t^*) \neq s_{k-1}(t^*)$ for all $1 \le k \le m'$. Simultaneously, for $N \gg L^3 \ln L$, each $\widetilde{T}_j(x) = (1+x)^{m'-4p_j-q_j}(2(1+x)^4-1)^{p_j}(1+2x)^{q_j}$ has mass $\Theta(2^{m'}(31/16)^N)$, variance $\Theta(L N)$, and adjacent mean separation $\approx 0.20735\, N/(L-1)$; by the local CLT and Hoeffding's inequality (noting the baseline and Ferrers terms have magnitude $O(L N \cdot 2^{m'})$, and $s_{m'}(t^*) = O(L \cdot 2^{\gamma N} + L N)$, all exponentially smaller than $2^{m'}(31/16)^N/\sqrt{L N}$), we obtain $0 = b_0 < a_1 < b_1 < \dots < a_L < b_L = m'$ with $s_{a_j}(t^*) > \max(s_{b_{j-1}}(t^*), s_{b_j}(t^*))$ for all $1 \le j \le L$. Absence of adjacent ties guarantees an interior strict local maximum in each $(b_{j-1}, b_j)$ and an interior strict local minimum between each consecutive pair of maxima. Taking $H'_L(N, t) = \bigl(\bigvee_{j=1}^L (p_j K_{10} \cup \overline{K_{q_j}})\bigr) \vee W_t$ with $\gamma_{\mathrm{cor}} = \ln 6 / \ln(3/2) \approx 4.41902$ yields the identical result for connected corona graphs $H'_L(N, t^*) \circ K_1$. $\square$

---

## 4. Exhaustive Strict Log-Concavity Frontier Extension up to $\alpha = 7$ ($|V| \le 14$)

Prior positive thresholds in the literature established:
- **VWC unimodality** for all VWC graphs with **$\alpha(G) \le 9$** (Levit & Mandrescu, `arXiv:math/0406623`; *Graph Theory in Paris*, 2007, pp. 243–254, Theorem 2.4(v));
- **Corona $H \circ K_1$ unimodality** whenever the **skeleton $H$** satisfies **$\alpha(H) \le 4$** (Levit & Mandrescu 2003) or **$5 \le \alpha(H) \le 8$** (Chen & Wang, *Ars Combinatoria* 97A, 2010, pp. 509–529) — a bound on $\alpha(H)$, while $\alpha(H \circ K_1) = |V(H)|$ is unrestricted;
- **Forest corona strict log-concavity** for all forest coronas $F \circ K_1$ (Levit, `arXiv:2610.41102`, Oct 2026);
- **General VWC log-concavity** previously proved only for **$\alpha(G) \le 5$** (Levit & Mandrescu 2007; Hoang–Levit–Mandrescu–Pham `arXiv:2409.00827`, Cor. 3.6).

In [`exhaust_certify_m2_to_m7.cpp`](exhaust_certify_m2_to_m7.cpp), we first verified exact set equality of unlabeled VWC isomorphism classes and independence polynomials against brute-force enumeration of all $2^{\binom{2m}{2}}$ graphs at $m = 2, 3$, and then exhaustively certified all canonical $(D, H)$ representations across all unlabeled preorders (OEIS A001930) for $m = 2, \dots, 7$ in **zero-float exact `__int128` arithmetic**, rejecting equality ($s_k^2 \le s_{k-1} s_{k+1}$) and determining the exact reduced rational minimum LC ratios:

| $\alpha = m$ | $\|V\| = 2m$ | Unlabeled Preorders (OEIS A001930) | Total Canonical $(D, H)$ Checked | Strict LC Failures | Uni Failures | Exact $\min_k \frac{s_k^2}{s_{k-1} s_{k+1}}$ | Example Extremal Polynomial (Tied with $m K_2$) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 2 | 4 | 3 | 4 | **0** | **0** | $4/1$ | $[1, 4, 4]$ ($2K_2$) |
| 3 | 6 | 9 | 20 | **0** | **0** | $3/1$ | $[1, 6, 6, 2]$ ($K_{3,3}$, tied with $3K_2$) |
| 4 | 8 | 33 | 164 | **0** | **0** | $9/4$ | $[1, 8, 12, 8, 2]$ ($K_{4,4}$, tied with $4K_2$) |
| 5 | 10 | 139 | 2,260 | **0** | **0** | $2/1$ | $[1, 10, 20, 20, 10, 2]$ ($K_{5,5}$, tied with $5K_2$) |
| **6** | **12** | **718** | **59,113** | **0** | **0** | **$16/9$** | $[1, 12, 30, 40, 30, 12, 2]$ ($K_{6,6}$, tied with $6K_2$) |
| **7** | **14** | **4,535** | **3,104,967** | **0** | **0** | **$5/3$** | $[1, 14, 42, 70, 70, 42, 14, 2]$ ($K_{7,7}$, tied with $7K_2$) |

Thus **every very well-covered graph with $\alpha(G) \le 7$ ($|V(G)| \le 14$) has a strictly log-concave independence polynomial** (advancing the prior general VWC $\alpha \le 5$ log-concavity threshold by two orders), with sharp minimum log-concavity ratio equal to the binomial middle ratio $\frac{(\lfloor m/2 \rfloor + 1)(\lceil m/2 \rceil + 1)}{\lfloor m/2 \rfloor \lceil m/2 \rceil}$ achieved by $m K_2$ (and tied by $K_{m,m}$ for $3 \le m \le 7$).

---

## 5. Pure Lean 4 Formalization (`VWCDisproof.lean`)

[`VWCDisproof.lean`](VWCDisproof.lean) ($2{,}257$ lines) provides a complete, self-contained, zero-Mathlib (`Init` only), `sorry`-free, `axiom`-free, `native_decide`-free Lean 4 formalization establishing:
1. Favaron's (1982) Sufficiency Theorem (`favaron_no_isolated`, `favaron_maximal_hits_pair`) for general involution matchings;
2. Explicit connected bipartite VWC family `bipVWCGraph a c b` on `BVertex a c b` of cardinality `2 * (a * c + b)` (`cardBVertex_univ`, `bipVWCGraph_bipartite`, `bipVWCGraph_connected`, `bipVWCGraph_favaron`, `bipVWCGraph_vwc`);
3. Exact equivalence between the independence set generating function `indepPolyBVertex a c b` (summing $x^{|S|}$ over all independent sets $S$ of `bipVWCGraph a c b`, verified equivalent to `IsIndepSet` via `isIndepBVertex_iff`) and the closed-form formula (`indepPolyBVertex_eq_formula`), plus exact Vandermonde + alternating binomial reduction to a chunked linear-time GMP `Nat`/`Int` evaluator `coeffGFast` (`indepPolyBVertex_eq_coeffGFast`);
4. Kernel-decidable (`by decide`) exact evaluations of all 8 target coefficients (`val_694_350`..`val_694_352`, `val_704_371`..`val_704_375`) and both main disproofs `disproof_log_concavity_vwc` (`a=122, c=4, b=206`, $\alpha = 694, |V| = 1388$, proving `¬ IsLogConcave` via $s_{351}^2 < s_{350} s_{352}$) and `disproof_unimodality_vwc` (`a=125, c=4, b=204`, $\alpha = 704, |V| = 1408$, proving `¬ IsUnimodal` via the strict interior dip $s_{373} > s_{374} < s_{375}$ and `¬ IsLogConcave` via $s_{372}^2 < s_{371} s_{373}$).

**Kernel Verification (`leanprover/lean4:v4.27.0`):** Compiled cleanly (`exit 0`, **0 errors, 0 warnings**, ~19s). Escape-token audit (comments stripped): **0** matches for `sorry|admit|axiom|unsafe|implemented_by|native_decide|partial|skipKernelTC`. Exact `#print axioms` output:
- `VWCDisproof.disproof_log_concavity_vwc`: `[propext, Classical.choice, Quot.sound]`
- `VWCDisproof.disproof_unimodality_vwc`: `[propext, Classical.choice, Quot.sound]`
- `VWCDisproof.indepPolyBVertex_eq_formula`: `[propext, Classical.choice, Quot.sound]`
- `VWCDisproof.indepPolyFormula_eq_coeffGFast`: `[propext, Quot.sound]`
- `VWCDisproof.lc_witness_694`, `VWCDisproof.uni_dip_witness_704`, `VWCDisproof.uni_lc_witness_704`: **no axioms**

*Exact Verification Scope Boundary:* Lean 4 kernel-verifies both bipartite VWC disproofs (`¬ IsLogConcave` at $\alpha = 694$ and `¬ IsUnimodal ∧ ¬ IsLogConcave` via the strict interior dip at $\alpha = 704$) end-to-end from `SimpleGraph`. The exact global peak indices $\{370, 375\}$ of `G_bip_uni`, all corona $H \circ K_1$ counterexamples, the trimodal witness `G_bip_tri`, the computational cross-check of Theorem 1.3, and the exhaustive $\alpha \le 7$ strict-LC certification are verified by `verify_counterexamples.py` (Python 3.10+) and `exhaust_certify_m2_to_m7.cpp` (C++20 with `__int128`).

---

## 6. References

1. G. Ravindra, *"Well-covered graphs"*, J. Combin. Inform. System Sci. 2(1) (1977), 20–21.
2. O. Favaron, *"Very well covered graphs"*, Discrete Math. 42 (1982), 177–187.
3. J. I. Brown, K. Dilcher, & R. J. Nowakowski, *"Roots of independence polynomials of well covered graphs"*, J. Algebraic Combin. 11(3) (2000), 197–210.
4. T. S. Michael & W. N. Traves, *"Independence sequences of well-covered graphs: non-unimodality and the roller-coaster conjecture"*, Graphs Combin. 19 (2003), 403–411.
5. V. E. Levit & E. Mandrescu, *"A family of well-covered graphs with unimodal independence polynomials"*, Congr. Numer. 165 (2003), 195–207 (Conj. 3.3 on $H \circ K_1$ unimodality; proves unimodality for skeleton $\alpha(H) \le 4$).
6. V. E. Levit & E. Mandrescu, *"Very well-covered graphs and the unimodality conjecture"*, `arXiv:math/0406623` (2004).
7. V. E. Levit & E. Mandrescu, *"Very well-covered graphs with log-concave independence polynomials"*, Carpathian J. Math. 20 (2004), 73–80 (`arXiv:math/0411239`).
8. V. E. Levit & E. Mandrescu, *"The independence polynomial of a graph — a survey"*, Proc. 1st Int. Conf. Algebraic Informatics (2005), 233–254.
9. V. E. Levit & E. Mandrescu, *"Independence polynomials of well-covered graphs: generic counterexamples for the unimodality conjecture"*, Eur. J. Combin. 27 (2006), 931–939.
10. V. E. Levit & E. Mandrescu, *"Independence polynomials and the unimodality conjecture for very well-covered, quasi-regularizable, and perfect graphs"*, in *Graph Theory in Paris*, Trends in Mathematics, Birkhäuser (2007), 243–254 (Thm. 2.4(v): VWC unimodality for $\alpha(G) \le 9$, VWC log-concavity for $\alpha(G) \le 5$).
11. S.-Y. Chen & H.-J. Wang, *"Unimodality of independence polynomials of very well-covered graphs"*, Ars Combinatoria 97A (2010), 509–529 (proves $H \circ K_1$ unimodality for skeleton $5 \le \alpha(H) \le 8$).
12. K. Kimura, N. Terai, & S. Yassemi, *"The projective dimension of the edge ideal of a very well-covered graph"*, Nagoya Math. J. 230 (2018), 160–179 (`doi:10.1017/nmj.2017.7`).
13. J. I. Brown & B. Cameron, *"On the unimodality of independence polynomials of very well-covered graphs"*, Discrete Math. 341(4) (2018), 1138–1143 (`arXiv:1709.08236`).
14. D. T. Hoang, V. E. Levit, E. Mandrescu, & M. H. Pham, *"Log-concavity of the independence polynomials of $\mathbf{W}_p$ graphs"*, `arXiv:2409.00827` (rev. Sep 2025).
15. O. Kadrawi & V. E. Levit, *"The independence polynomial of trees is not always log-concave starting from order 26"*, Ars Math. Contemp. (2025), `doi:10.26493/1855-3974.3207.2ad`.
16. J. P. Brennan & S. Morey, *"Regular edges, matchings and Hilbert series"*, J. Algebraic Combin. 63 (2026), Paper No. 10 (`arXiv:2412.10335`).
17. L. Baker, *Counterexample to the Levit–Mandrescu conjecture for very well-covered graphs* (4,074-vertex connected corona graph), LinkedIn announcement (July 2026), `https://www.linkedin.com/posts/tesuji_levit-mandrescu-counterexample-activity-7487528446403768320-b1pc`; records at `https://aiproofwatch.com/problems/very-well-covered-independence-unimodality` and `https://vibemathed.com`.
18. V. E. Levit, *"Variance bounds and strict log-concavity for forest coronas"*, `arXiv:2610.41102` (Oct 2026).
19. D. Loader, J. Oppenheim, & T. J. Osborne, *"How to train your slop cannon: A short guide to using large language models for research in the natural sciences"*, Zenodo (2026), `doi:10.5281/zenodo.22670687`.
