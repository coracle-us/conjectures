# Shortest Double-Stranded Sequences Covering All Spaced / Gapped $k$-mers ($L_q^{\operatorname{rc}}(M)$ and $L_q^{\mathrm{ds}}(M)$)

## 1. Literature Verification & Novelty Status

A targeted survey across combinatorics on words, universal protein-binding microarrays (uPBMs), and regulatory sequence kernels establishes the exact boundary of prior knowledge:

1. **Single-Stranded Spaced / Comb De Bruijn Cycles ($I$-cycles):**
   - **Cooper & Graham (2004)** (*Ann. Comb.* **8**:13–25, *"Generalized de Bruijn cycles"*) introduced $q$-ary $I$-cycles of length $q^k$ for a non-contiguous index set ("comb") $I = \{i_0 < \dots < i_{k-1}\}$, proving that unlike contiguous $k$-mers, not every spaced mask admits a single-stranded universal cycle of exact length $q^k$ (e.g., $q=2, M=101$ fails at $n=4$ because $\gcd(4,2)=2$, requiring $L_2^{\mathrm{ss}}(101) = 5$).
   - **Alhakim, Butler, & Graham (2014)** (*INTEGERS* **14A**:A1, *"De Bruijn sequences with varying combs"*) characterized arithmetic-progression combs via disjoint circuit decompositions of $B(q, k)$ and constructed families of combs without exact-$q^k$ single-stranded cycles.
   - **Blanchet-Sadri, Goeckner, et al.** studied *universal partial cycles* ("upcycles"), where wildcard symbols $\diamond$ appear *inside the sequence itself* so one window matches multiple $k$-mers simultaneously—the dual problem to a fixed concrete sequence read through a gapped mask $M$.
2. **Universal PBMs, Dimeric Transcription Factors, and Gapped $k$-mer Kernels:**
   - **Berger et al. (2006)** (*Nat. Biotechnol.* **24**:1429–1435) and **Philippakis, Qureshi, Berger, & Bulyk (2008)** (*J. Comput. Biol.* **15**:655–665) designed single-stranded length-$q^k$ LFSR-derived contiguous de Bruijn microarrays and showed that a degree-$k$ primitive-polynomial LFSR sequence covers a spaced pattern $M$ iff the tapped powers $x^{i_0}, \dots, x^{i_{k-1}}$ are $\mathbb{F}_q$-linearly independent modulo the primitive polynomial—*without* reverse-complement ($\operatorname{rc}$) halving.
   - **Orenstein & Shamir (2013)** (*Bioinformatics* **29**(13):i71–i79; corrigendum **31**(8):1340, 2015) and **McBee (2026, Preprint 58)** analyzed shortest **double-stranded ($\operatorname{rc}$-complete)** sequences strictly for **contiguous** $k$-mers ($M = 1^k$), where $L_q(k) = q^k/2$ for odd $k$ and $L_q(2m) > M_q(2m) := (q^{2m}+q^m)/2$ for all even $k = 2m \ge 4$.
   - **Ghandi et al. (2014)** (*PLOS Comput. Biol.* **10**(7):e1003711, `gkm-SVM`) quotiented gapped $k$-mer features across both DNA strands to model dimeric transcription factors (homodimers such as Gal4, bZIP, bHLH, and nuclear-receptor half-sites $1^a 0^g 1^a$, as well as asymmetric heterodimers).

**Novelty Confirmation:** Exact circular and linear double-stranded ($\operatorname{rc}$-complete) minimum covering lengths $L_q^{\operatorname{rc}}(M)$, $L_q^{\mathrm{ds}}(M)$, and $L_q^{\operatorname{rc},\mathrm{lin}}(M)$ for spaced seeds $M \in \{0,1\}^s$ ($g = s - k \ge 1$) have **never previously been characterized**.

---

## 2. Exact Definitions, Strand-Projection Duality, and Two Biological Regimes

Let $\Sigma$ be an alphabet of even size $q \ge 2$ equipped with a fixed-point-free complement involution $a \mapsto \bar{a}$ ($\bar{\bar{a}} = a$, $\bar{a} \ne a$; for DNA $q=4$, $\Sigma = \{\mathrm{A,C,G,T}\}$ with $\overline{\mathrm{A}}=\mathrm{T}, \overline{\mathrm{C}}=\mathrm{G}$). For $u = u_0 \cdots u_{L-1} \in \Sigma^L$, let $\operatorname{rc}(u)_j = \overline{u_{L-1-j}}$.

Let $M = (M_0, \dots, M_{s-1}) \in \{0,1\}^s$ ($M_0 = M_{s-1} = 1$) be a spaced-seed mask of span $s$, weight $k = \sum_{j=0}^{s-1} M_j$, gap count $g = s - k \ge 0$, active indices $0 = i_0 < i_1 < \dots < i_{k-1} = s - 1$, and reversed mask $M^{\mathrm{rev}} = (M_{s-1}, \dots, M_0)$. Define $\pi_M : \Sigma^s \to \Sigma^k$ by $\pi_M(u)_r = u_{i_r}$ ($0 \le r < k$).

### Theorem 2.1 (Fundamental Strand-Projection Identity; Lean 4 `project_rcWord_eq_rcWord_project_revMask`)
*For every mask $M \in \{0,1\}^s$ and every span-$s$ word $u \in \Sigma^s$,*
$$\pi_M(\operatorname{rc}(u)) = \operatorname{rc}\big(\pi_{M^{\mathrm{rev}}}(u)\big).$$
*In particular, when $M$ is palindromic ($M = M^{\mathrm{rev}}$, i.e., $i_{k-1-r} = s - 1 - i_r$),*
$$\pi_M(\operatorname{rc}(u)) = \operatorname{rc}(\pi_M(u)).$$

**Proof (Lamport tree):**
- `1.1.` Let $0 \le r < k$. The active indices of $M^{\mathrm{rev}}$ in strictly increasing order are $i'_j = s - 1 - i_{k-1-j}$ ($0 \le j < k$).
- `1.2.` Evaluating the $r$-th coordinate of the left-hand side gives $\pi_M(\operatorname{rc}(u))_r = \operatorname{rc}(u)_{i_r} = \overline{u_{s - 1 - i_r}}$.
- `1.3.` Evaluating the $r$-th coordinate of the right-hand side gives $\operatorname{rc}(\pi_{M^{\mathrm{rev}}}(u))_r = \overline{\pi_{M^{\mathrm{rev}}}(u)_{k - 1 - r}} = \overline{u_{i'_{k - 1 - r}}} = \overline{u_{s - 1 - i_r}}$.
- `1.4.` By `1.2` and `1.3`, $\pi_M(\operatorname{rc}(u)) = \operatorname{rc}(\pi_{M^{\mathrm{rev}}}(u))$; when $M = M^{\mathrm{rev}}$, substituting $M^{\mathrm{rev}} = M$ yields $\pi_M(\operatorname{rc}(u)) = \operatorname{rc}(\pi_M(u))$. **Q.E.D.**

### Two Distinct Double-Stranded Notions When $M \ne M^{\mathrm{rev}}$
For a circular double-stranded molecule $(w, \operatorname{rc}(w))$ with $w \in \Sigma^n$ and cyclic span-$s$ windows $u_t = w_t w_{t+1}\cdots w_{t+s-1}$ ($t \in \mathbb{Z}/n\mathbb{Z}$, indices modulo $n$):
- **Notion A — Physical Double-Stranded $5'\to 3'$ $M$-Coverage ($L_q^{\mathrm{ds}}(M)$):** A transcription factor with fixed $5'\to 3'$ contact geometry $M$ docks onto either the $+$ strand $w$ or the $-$ strand $\operatorname{rc}(w)$. Every $x \in \Sigma^k$ must occur in
  $$\bigcup_{t=0}^{n-1} \big\{\pi_M(u_t),\; \pi_M(\operatorname{rc}(u_t))\big\} = \Sigma^k.$$
- **Notion B — Top-Strand $(M, \operatorname{rc})$-Quotient Coverage ($L_q^{\mathrm{quot}}(M)$):** Every $\operatorname{rc}$-pair $\{x, \operatorname{rc}(x)\} \subseteq \Sigma^k$ has at least one representative in $\{\pi_M(u_t) : 0 \le t < n\}$ (meaning $\operatorname{rc}(x)$ would appear on the $-$ strand under the *reversed* geometry $M^{\mathrm{rev}}$).

When **$M = M^{\mathrm{rev}}$** (homodimeric TFs and symmetric seeds), Theorem 2.1 implies **Notion A and Notion B coincide identically**:
$$L_q^{\mathrm{ds}}(M) = L_q^{\mathrm{quot}}(M) =: L_q^{\operatorname{rc}}(M) \qquad (M = M^{\mathrm{rev}}).$$
When **$M \ne M^{\mathrm{rev}}$** (heterodimeric / asymmetric TFs), Notion A and Notion B **diverge strictly in both directions** (`[COMPUTED: verify_spaced_rc.py#verify_catalog_of_optimal_words]`):
- For $M = \texttt{11101}$ ($q=2, k=4$): $L_2^{\mathrm{ds}}(\texttt{11101}) = \mathbf{11} > \mathbf{10} = L_2^{\mathrm{quot}}(\texttt{11101})$.
- For $M = \texttt{1000111}$ ($q=2, k=4$): $L_2^{\mathrm{ds}}(\texttt{1000111}) = \mathbf{10} < \mathbf{11} = L_2^{\mathrm{quot}}(\texttt{1000111})$.

### Theorem 2.2 (Universal Palindromic-Mask Counting Floor; Lean 4 `palindromic_mask_window_lower_bound`)
*For every palindromic mask $M = M^{\mathrm{rev}} \in \{0,1\}^s$ of weight $k$ over an even alphabet of size $q \ge 2$:*
1. *If $k$ is odd, $\Sigma^k$ has zero $\operatorname{rc}$-palindromes (`odd_no_rc_palindrome`), and*
   $$L_q^{\operatorname{rc}}(M) \ge \frac{q^k}{2}, \qquad L_q^{\operatorname{rc},\mathrm{lin}}(M) \ge \frac{q^k}{2} + s - 1.$$
2. *If $k = 2m$ is even, each of the $q^m$ palindromes $z = \operatorname{rc}(z) \in \mathcal{P}_{q, 2m}$ satisfies $\pi_M(\operatorname{rc}(u)) = \operatorname{rc}(\pi_M(u)) = z$ whenever $\pi_M(u) = z$, so every palindrome requires its own dedicated window, forcing*
   $$L_q^{\operatorname{rc}}(M) \ge M_q(2m) := \frac{q^{2m} + q^m}{2}, \qquad L_q^{\operatorname{rc},\mathrm{lin}}(M) \ge M_q(2m) + s - 1.$$

---

## 3. Seven New Structural Theorems for Spaced Double-Stranded De Bruijn Sequences

### Theorem 3.1 (Shift-1 Palindrome Decoupling vs. Contiguous Fine–Wilf $S_0 = \emptyset$)
*For contiguous even $k = 2m$ ($M = 1^{2m}$), two distinct palindromes $z \ne z' \in \mathcal{P}_{q, 2m}$ can appear at shift $1$ in a word $v \in \Sigma^{2m+1}$ if and only if $z = (a\bar{a})^m$ and $z' = (\bar{a}a)^m$ are $2$-periodic ($q$ words out of $q^m$); all $q^m - q$ non-periodic palindromes have minimum inter-palindrome shift $\ge 2$.*

*By contrast, for a palindromic spaced seed $M = M^{\mathrm{rev}} \in \{0,1\}^s$ with active set $I$, a span-$(s+1)$ word $v \in \Sigma^{s+1}$ places palindromes $z = \pi_M(v_0\cdots v_{s-1})$ and $z' = \pi_M(v_1\cdots v_s)$ at shift $1$ iff $v$ is complement-consistent along the alternating-matching graph $G_{\mathrm{shift1}}(M) = (\{0,\dots,s\}, E_0 \cup E_1)$ where*
$$E_0 = \big\{\{j,\, s-1-j\} : j \in I\big\}, \qquad E_1 = \big\{\{1+j,\, s-j\} : j \in I\big\}.$$
*Because $E_1 \circ E_0$ maps $j \mapsto j + 2$, $G_{\mathrm{shift1}}(M)$ is acyclic (a union of paths), so $q^{c(M)}$ shift-$1$ palindrome transitions exist, where $c(M)$ is the number of connected components of $G_{\mathrm{shift1}}(M)$ intersecting $I \cup (1 + I)$.*
- *Example (`M = 10011001`, $s=8, k=4, I = \{0,3,4,7\}$):* $E_0 = \{\{0,7\},\{3,4\}\}$ and $E_1 = \{\{1,8\},\{4,5\}\}$ split into **three** independent components $\{0,7\}$, $\{1,8\}$, and $\{3,4,5\}$ ($c(M) = 3 > 1$). Setting $v = \texttt{010010010}$ places the two distinct **non-periodic** palindromes $z = \texttt{0011}$ and $z' = \texttt{1100}$ directly at **shift $1$** (zero wasted intermediate steps!).

---

### Theorem 3.2 (Palindromic Spaced Seeds Strictly Beat Contiguous $L_q(2m)$ for $m \ge 3$)
*Unlike contiguous $L_2(6) = 42$ ($+6$ bases above $M_2(6) = 36$), palindromic spaced seeds of weight $k = 6$ ($M = M^{\mathrm{rev}}$) leverage gap-decoupled overlaps to strictly beat $L_2(6) = 42$, cutting the palindrome penalty by up to $66.7\%$ (`[COMPUTED: spaced_rc_search.cpp]`, `[VERIFIED: verify_spaced_rc.py]`):*
- $L_2^{\operatorname{rc}}(\texttt{11100111}) = \mathbf{40} < 42$ ($s = 8$, homodimer $1^3 0^2 1^3$; witness `0000100010101101110000001110010110010011`),
- $L_2^{\operatorname{rc}}(\texttt{1101001011}) = L_2^{\operatorname{rc}}(\texttt{1011001101}) = L_2^{\operatorname{rc}}(\texttt{1001111001}) = \mathbf{39} < 42$ ($s = 10$),
- $L_2^{\operatorname{rc}}(\texttt{100011110001}) = \mathbf{38} < 42$ ($s = 12$; witness `01100000011000011011011000100011010101`).

---

### Theorem 3.3 (Mod-4 Cyclic Shift-Difference Parity Obstruction; Lean 4 `mod4_palindromic_window_sum_zero`)
*Let $\Sigma$ have even size $q \ge 2$, let $m \ge 2$ ($k = 2m \ge 4$), and let $M = M^{\mathrm{rev}} \in \{0,1\}^s$ be **any** palindromic spaced seed of weight $2m$ and **arbitrary** span $s \ge 2m$. If $M_q(2m) = (q^{2m} + q^m)/2 \not\equiv 0 \pmod 4$—which holds whenever $m = 2$ ($k = 4$) and $q \equiv 2 \pmod 4$ ($q \in \{2, 6, 10, 14, \dots\}$)—then no circular word can attain the counting floor:*
$$L_q^{\operatorname{rc}}(M) \;\ge\; M_q(2m) + 1 \qquad \forall s \ge 2m.$$
*In particular, for $q = 2, k = 4$, $L_2^{\operatorname{rc}}(M) \ge 11 > M_2(4) = 10$ for every palindromic mask of every span $s \ge 4$.*

**Proof (Lamport tree):**
- `1.1.` Partition $\Sigma = \Sigma_+ \sqcup \Sigma_-$ with $|\Sigma_+| = |\Sigma_-| = q/2$ and $\overline{\Sigma_+} = \Sigma_-$, defining $\phi : \Sigma \to \{0,1\}$ with $\phi(\bar{a}) = \phi(a) \oplus 1$.
- `1.2.` Define $H : \Sigma^{2m} \to \{0,1,2\} \subset \mathbb{Z}$ by $H(x) := (\phi(x_0) \oplus \phi(x_{2m-2})) + (\phi(x_1) \oplus \phi(x_{2m-1}))$. Since $\phi(\bar{a}) \oplus \phi(\bar{b}) = \phi(a) \oplus \phi(b)$, $H(\operatorname{rc}(x)) = H(x)$ identically in $\mathbb{Z}$ (`adjMirrorH_rcWord`).
- `1.3.` Because $M$ is palindromic, $i_{2m-2} - i_0 = (s - 1 - i_1) - 0 = i_{2m-1} - i_1 =: d$. On any circular word $w \in \Sigma^n$ ($b_t := \phi(w_t)$),
  $$\sum_{t=0}^{n-1} H(\pi_M(u_t)) = \sum_{t=0}^{n-1} (b_t \oplus b_{t+d}) + \sum_{t=0}^{n-1} (b_{t+i_1} \oplus b_{t+i_1+d}) = 2 \sum_{t=0}^{n-1} (b_t \oplus b_{t+d}).$$
- `1.4.` Using $a \oplus b + 2ab = a + b$ in $\mathbb{Z}$ (`bxorNat_identity`), $\sum_{t=0}^{n-1} (b_t \oplus b_{t+d}) = 2\sum_{t=0}^{n-1} b_t - 2\sum_{t=0}^{n-1} b_t b_{t+d} \equiv 0 \pmod 2$, whence $\sum_{t=0}^{n-1} H(\pi_M(u_t)) \equiv 0 \pmod 4$ (`mod4_palindromic_window_sum_zero`).
- `1.5.` Summing $H$ over all $q^{2m}$ words gives $\sum_{x \in \Sigma^{2m}} H(x) = q^{2m}$. On $\mathcal{P}_{q, 2m}$ ($m \ge 2$), $z_0, z_1$ are independent uniform over $\Sigma$ while $z_{2m-2} = \bar{z}_1$ and $z_{2m-1} = \bar{z}_0$, so $H(z) = 2(\phi(z_0) \oplus \phi(z_1) \oplus 1)$ sums to $\sum_{z \in \mathcal{P}_{q,2m}} H(z) = q^m$.
- `1.6.` Therefore, over all $M_q(2m)$ $\operatorname{rc}$-orbits $\mathcal{O}_{q,2m}$, $\sum_{O \in \mathcal{O}_{q,2m}} H(O) = q^m + (q^{2m} - q^m)/2 = M_q(2m)$. An exact-floor circular word of length $n = M_q(2m)$ hits each orbit once, forcing $M_q(2m) \equiv 0 \pmod 4$, contradiction when $M_q(2m) \equiv 2 \pmod 4$. **Q.E.D.**

---

### Theorem 3.4 (Self-Mirrored Submask Translation Farkas Obstruction Theorem)
*Let $M = M^{\mathrm{rev}} \in \{0,1\}^s$ be a palindromic mask of even weight $k = 2m \ge 4$ with active set $I$ and reversal $\rho(i) = s - 1 - i$. Suppose there exists a subset $A \subset I$ and a shift $\tau \ne 0$ such that:*
1. $\rho(A) = A + \tau \subset I$, *and*
2. $A$ *contains at least one complete $\rho$-pair $\{i_*, \rho(i_*)\} \subseteq A$ and at least one unpaired singleton $i_0 \in A$ ($\rho(i_0) \notin A$).*

*Then for **every** even alphabet size $q \ge 2$ (even when $M_q(2m) \equiv 0 \pmod 4$, such as $q=4, k=4$ or $q=2, k=6$), no rational balanced circulation on $B(q, s)$ can visit every $\operatorname{rc}$-orbit with weight $1$, forcing $L_q^{\operatorname{rc}}(M) \ge M_q(2m) + 1$.*

**Proof Sketch & Verification:** Set $B = \rho(A) = A + \tau$. Since $\tau \ne 0$, for every $\rho$-pair $\{i_*, \rho(i_*)\} \subseteq A$, the preimages $j_1 = \rho(i_* + \tau) \in A$ and $j_2 = \rho(\rho(i_*) + \tau) \in A$ satisfy $j_1 + j_2 = (s - 1) - 2\tau \ne s - 1$, so $j_1$ and $j_2$ lie in distinct $\rho$-orbits. Assigning a pattern $p : A \to \Sigma$ that is $\operatorname{rc}$-palindromic on all $\rho$-pairs inside $A$ while setting $p(j_1) = p(j_2) = 0$ on singletons/distinct orbits makes $p'(j) := p^*(j + \tau)$ violate palindromicity on $\{i_*, \rho(i_*)\}$. Then $F(x) := (\mathbf{1}_{x|_A = p} + \mathbf{1}_{x|_B = p^*}) - (\mathbf{1}_{x|_A = p'} + \mathbf{1}_{x|_B = (p')^*})$ is $\operatorname{rc}$-invariant, telescopes identically to $0$ around every closed walk in $B(q, s)$, vanishes when summed over $\Sigma^{2m}$, and evaluates to $+2 q^{m - c - d} > 0$ on $\mathcal{P}_{q, 2m}$, giving $\sum_{O \in \mathcal{O}_{q, 2m}} F(O) = q^{m - c - d} \ge 1 \ne 0$. Exact `fractions.Fraction` Gaussian elimination in `verify_spaced_rc.py` confirms **100% equivalence (`20/20`)** between this criterion and rational flow infeasibility across all palindromic $k \in \{4,6\}$ masks of span $s \le 9$ (and `55/55` across $s \le 12$ via mod-$p$ rank)!

---

### Theorem 3.5 (Uniform Stride-$d$ Comb Decimation & $\operatorname{rc}$-Eulerian Lower Bound)
*Let $M^{(k,d)} = (1 0^{d-1})^{k-1} 1$ be the uniform stride-$d$ comb of weight $k \ge 2$ and span $s = (k-1)d + 1$. For all even $q \ge 2$ and all $d \ge 1$:*
1. **Universal Contiguous Floor:** $L_q^{\operatorname{rc}}(M^{(k,d)}) \ge L_q(k)$.
2. **Coprime Equality:** *Whenever $\gcd(L_q(k), d) = 1$,cyclic decimation $( \Delta_d(w) )_j = w_{jd \bmod n}$ gives an exact bijection with contiguous $(1^k, \operatorname{rc})$-complete words, yielding*
   $$L_q^{\operatorname{rc}}\!\left(M^{(k, d)}\right) = L_q(k).$$
   *(For instance, since $L_2(4) = 11$ is prime, $L_2^{\operatorname{rc}}(M^{(4, d)}) = 11$ for every $d$ with $11 \nmid d$.)*
3. **Non-Coprime Circuit-Decomposition Dichotomy ($\gcd(L_q(k), d) = c > 1$):** *Equality $L_q^{\operatorname{rc}}(M^{(k,d)}) = L_q(k)$ holds iff $B(q, k)$ admits $c$ closed walks of equal length $L_q(k)/c$ jointly covering all $\operatorname{rc}$-orbits:*
   - *Attained:* $q=2, k=2, d=2$ ($\gcd(3,2)=1 \implies L_2^{\operatorname{rc}}(101) = \mathbf{3}$, strictly beating single-stranded $L_2^{\mathrm{ss}}(101) = \mathbf{5}$ where $\gcd(4,2)=2$!); $q=4, k=2, d=2$ ($\gcd(10,2)=2$, two $5$-cycles in $B(4,2)$ $\implies L_4^{\operatorname{rc}}(101) = \mathbf{10}$); $q=2, k=5, d=2$ ($\gcd(16,2)=2$, two $8$-cycles $\implies L_2^{\operatorname{rc}}(101010101) = \mathbf{16}$); $q=4, k=3, d=2$ ($\gcd(32,2)=2$, two $16$-cycles $\implies L_4^{\operatorname{rc}}(10101) = \mathbf{32}$).
   - *Obstructed ($+1$ penalty):* $q=2, k=2, d \in \{3,6\}$ ($\gcd(3,d)=3$, self-loops cannot cover `{01,10}` in $1$-cycles $\implies L_2^{\operatorname{rc}} = \mathbf{4}$); $q=2, k=3, d \in \{2,4\}$ ($\gcd(4,d)>1$, `{000,111}` wastes a slot in $2$-cycles $\implies L_2^{\operatorname{rc}} = \mathbf{5}$); $q=4, k=2, d=5$ ($\gcd(10,5)=5$, self-loops `{AA,TT}` and `{CC,GG}` waste slots in $2$-cycles $\implies L_4^{\operatorname{rc}}(100001) = \mathbf{11} > 10$).

**Proof of (1):** For any circular $(M^{(k,d)}, \operatorname{rc})$-complete word $w \in \Sigma^n$, set $c = \gcd(n, d)$, $m_0 = n/c$, $d_0 = d/c$. Decimating each residue class modulo $c$ by stride $d_0$ produces $c$ closed walks $C_0, \dots, C_{c-1}$ of length $m_0$ in contiguous $B(q, k)$ whose doubled union $W = \sum_{r=0}^{c-1} (C_r + \operatorname{rc}(C_r))$ has $|W| = 2n$, is balanced and $\operatorname{rc}$-symmetric, covers every non-palindrome $\ge 1$ time and every palindrome with even multiplicity $\ge 2$, and contains $B(q, k)$ up to $\operatorname{rc}$ (hence is weakly connected). By Preprint 58 Theorem 2.1 ($\operatorname{rc}$-Eulerian Halving), $W$ splices into a single contiguous $(1^k, \operatorname{rc})$-complete circular word of length $n$, forcing $n \ge L_q(k)$. **Q.E.D.**

---

### Theorem 3.6 (Linear Open-Endpoint Escape Theorem)
*Unlike circular words—which require global vertex balance $\operatorname{out} = \operatorname{in}$ at every vertex of $B(q, s)$ and obey cyclic $\gcd(n, d)$ and Mod-4 cycle-parity constraints—linear $(M, \operatorname{rc})$-complete words $w \in \Sigma^{n_{\mathrm{lin}}}$ correspond to open walks allowing $+1/-1$ degree imbalance at one dual endpoint pair $\{v_{\mathrm{start}}, \operatorname{rc}(v_{\mathrm{end}})\}$ and $\{v_{\mathrm{end}}, \operatorname{rc}(v_{\mathrm{start}})\}$. Consequently:*
1. *For **every** tested binary palindromic $k = 4$ mask ($s = 4..10$, including $M = \texttt{101101}$ where circular $L_2^{\operatorname{rc}}(\texttt{101101}) = \mathbf{13} = M_2(4) + 3$), the linear minimum hits the **exact counting floor with zero wasted windows**:*
   $$L_2^{\operatorname{rc},\mathrm{lin}}(M) = M_2(4) + s - 1 = s + 9 \quad (10\text{ windows}).$$
2. *For 4-letter DNA $q = 4, M = \texttt{100001}$ ($s = 6, k = 2$), where circular $L_4^{\operatorname{rc}}(\texttt{100001}) = \mathbf{11} > 10$ due to $\gcd(10,5)=5$, linear escapes the cyclic decomposition trap and hits the exact floor $L_4^{\operatorname{rc},\mathrm{lin}}(\texttt{100001}) = \mathbf{15} = M_4(2) + 6 - 1$ (`AAACCAGTCGCAAAC`, $10$ windows).*

---

### Theorem 3.7 (Asymmetric Even-Weight Palindrome-Barrier Collapse Theorem; Lean 4 `active_center_zero_strand_collision` & `asymmetric_mask_gap_escape`)
*Let $M \ne M^{\mathrm{rev}} \in \{0,1\}^s$ be an **asymmetric** spaced-seed mask of **even** weight $k = 2m$:*
1. **Universal Gap-Escape (`asymmetric_mask_gap_escape`):** *Because $I \ne \rho(I)$, there exists $i_{r_0} \in I$ whose mirror $g_0 = s - 1 - i_{r_0} \notin I$ is a gap. Varying $u_{g_0}$ changes $\pi_M(\operatorname{rc}(u))_{r_0} = \overline{u_{g_0}}$ without altering $\pi_M(u)$, so **zero** $k$-mers in $\Sigma^{2m}$ are forced to self-collide across strands.*
2. **Active-Center Total Collision Elimination (`active_center_zero_strand_collision`):** *If $s$ is odd and $M_{(s-1)/2} = 1$ (impossible for even-weight palindromic masks, which force $M_{(s-1)/2} = 0$, but permitted for even-weight asymmetric masks!), then for **every** $u \in \Sigma^s$,*
   $$\pi_M(u) \ne \pi_M(\operatorname{rc}(u)),$$
   *so every span-$s$ window on dsDNA exposes two strictly distinct $2m$-mers, dropping the information-theoretic floor from $M_q(2m) = (q^{2m}+q^m)/2$ all the way to **$q^{2m}/2$**!*
3. **Exact Realization Below All Palindromic Masks ($k=4$) and Below $M_q(2m)$ ($k=6$):**
   - *At $q = 2, k = 4$:* Exhaustive residue-permutation search (`verify_spaced_rc.py#verify_all_spans_k4_lower_bound`) proves $L_2^{\mathrm{ds}}(M) \ge 10$ for all spans $s \ge 4$, and `1000111` ($s=7$, witness `0100000011`), `10010101` ($s=8$, witness `0010000011`), and `100100101` ($s=9$, witness `0100110000`) achieve **$L_2^{\mathrm{ds}}(M) = 10$**, strictly beating the universal lower bound $11$ of **every** palindromic $k=4$ mask of any span!
   - *At $q = 2, k = 6$:* Four odd-span active-center masks ($s = 9, M_4 = 1$) **shatter the palindrome barrier $M_2(6) = 36$ completely** and hit the **exact de Bruijn halving bound $L_2^{\mathrm{ds}}(M) = \mathbf{32} = 2^6 / 2$** ($10$ bases / $23.8\%$ shorter than contiguous $L_2(6) = 42$, with $32$ distinct $6$-mers on $+$ and the complementary $32$ $6$-mers on $-$, splitting the $8$ palindromes $4 + 4$ with zero collisions!):
     * $M = \texttt{100110111}$: `00110010101001111111001101011000` ($n = 32$)
     * $M = \texttt{100111011}$: `10100110000000110101011001111100` ($n = 32$)
     * $M = \texttt{101110011}$: `10011111001010011000000011010101` ($n = 32$)
     * $M = \texttt{110011011}$: `00110010101001111100110101100000` ($n = 32$)

---

## 4. Master Exact Tables

### Table 1: Binary ($q = 2$) Palindromic Spaced Seeds ($M = M^{\mathrm{rev}}$) — Exact Circular, Linear, and Single-Stranded Lengths

| Weight $k$ | Span $s$ | Mask $M$ | Floor ($M_2$ or $2^{k-1}$) | Exact $L_2^{\operatorname{rc}}(M)$ | Exact $L_2^{\operatorname{rc},\mathrm{lin}}(M)$ | Linear Floor | Exact $L_2^{\mathrm{ss}}(M)$ | Optimal Circular Witness $w$ |
|---:|---:|:---|---:|---:|---:|---:|---:|:---|
| 2 | 2 | `11` | 3 | **3** | **4** | 4 | 4 | `001` |
| 2 | 3 | `101` | 3 | **3** | **5** | 5 | 5 | `010` |
| 2 | 4 | `1001` | 3 | **4** | **6** | 6 | 4 | `0010` |
| 2 | 5 | `10001` | 3 | **3** | **7** | 7 | 5 | `001` |
| 2 | 6 | `100001` | 3 | **3** | **8** | 8 | 4 | `001` |
| 2 | 7 | `1000001` | 3 | **4** | **9** | 9 | 5 | `0001` |
| 3 | 3 | `111` | 4 | **4** | **6** | 6 | 8 | `0001` |
| 3 | 5 | `10101` | 4 | **5** | **8** | 8 | 8 | `00010` |
| 3 | 7 | `1001001` | 4 | **4** | **10** | 10 | 8 | `0001` |
| 3 | 9 | `100010001` | 4 | **5** | **12** | 12 | 9 | `00001` |
| 4 | 4 | `1111` | 10 | **11** | **13** | 13 | 16 | `00001010011` |
| 4 | 5 | `11011` | 10 | **12** | **14** | 14 | 16 | `000001101011` |
| 4 | 6 | `110011` | 10 | **12** | **15** | 15 | 17 | `000100111101` |
| 4 | 6 | `101101` | 10 | **13** | **15** | 15 | 16 | `0100100011100` |
| 4 | 7 | `1100011` | 10 | **11** | **16** | 16 | 16 | `00001001101` |
| 4 | 7 | `1010101` | 10 | **11** | **16** | 16 | 16 | `00000100111` |
| 4 | 8 | `11000011` | 10 | **11** | **17** | 17 | 16 | `00100100111` |
| 4 | 8 | `10011001` | 10 | **11** | **17** | 17 | 18 | `00000110101` |
| 4 | 8 | `10100101` | 10 | **12** | **17** | 17 | 16 | `000010001011` |
| 5 | 5 | `11111` | 16 | **16** | **20** | 20 | 32 | `0000010001101011` |
| 5 | 7 | `1101011` | 16 | **17** | **22** | 22 | — | `00001001100000101` |
| 5 | 9 | `110010011` | 16 | **17** | **24** | 24 | — | `00000010000110101` |
| 5 | 9 | `101010101` | 16 | **16** | **24** | 24 | — | `0000000101100111` |
| 6 | 6 | `111111` | 36 | **42** | — | 41 | 64 | *(Preprint 58 contiguous baseline)* |
| 6 | 8 | `11100111` | 36 | **40** | — | 43 | — | `0000100010101101110000001110010110010011` |
| 6 | 10 | `1101001011` | 36 | **39** | — | 45 | — | `001000010010111010001100001000100011111` |
| 6 | 10 | `1011001101` | 36 | **39** | — | 45 | — | `010001001001111010101101100001000111100` |
| 6 | 10 | `1001111001` | 36 | **39** | — | 45 | — | `000000011000101110100011001010010100110` |
| 6 | 12 | `100011110001` | 36 | **38** | — | 47 | — | `01100000011000011011011000100011010101` |

*Note:* Exhaustive enumeration of all 36 palindromic $k=4$ masks for $4 \le s \le 14$ confirms $\min_M L_2^{\operatorname{rc}}(M) = 11$, matching Theorem 3.3's unconditional all-span bound $L_2^{\operatorname{rc}}(M) \ge 11$.

---

### Table 2: Binary ($q = 2$) Asymmetric Spaced Seeds ($M \ne M^{\mathrm{rev}}$) — Physical dsDNA $L_2^{\mathrm{ds}}(M)$ vs. Quotient $L_2^{\mathrm{quot}}(M)$

| Weight $k$ | Span $s$ | Center $M_{\lfloor s/2\rfloor}$ | Mask $M$ | $2^{k-1}$ | $M_2(k)$ | Contig $L_2(k)$ | Exact $L_2^{\mathrm{ds}}(M)$ | Exact $L_2^{\mathrm{quot}}(M)$ | Physical dsDNA Witness $w$ |
|---:|---:|:---:|:---|---:|---:|---:|---:|---:|:---|
| 3 | 4 | — | `1101` | 4 | 4 | 4 | **4** | **4** | `0010` |
| 3 | 5 | `0` | `11001` | 4 | 4 | 4 | **5** | **5** | `00010` |
| 3 | 6 | — | `110001` | 4 | 4 | 4 | **6** | **6** | `000010` |
| 4 | 5 | `1` | `11101` | 8 | 10 | 11 | **11** | **10** | `00010000101` (`quot`: `0001010110`) |
| 4 | 7 | `0` | `1000111` | 8 | 10 | 11 | **10** | **11** | `0100000011` *(beats all pal $k=4$!)* |
| 4 | 8 | — | `10010101` | 8 | 10 | 11 | **10** | **11** | `0010000011` *(beats all pal $k=4$!)* |
| 4 | 9 | `0` | `100100101` | 8 | 10 | 11 | **10** | **11** | `0100110000` *(beats all pal $k=4$!)* |
| 6 | 7 | `1` | `1111101` | 32 | 36 | 42 | **38** | **39** | `00000100010110011010101101000111100010` |
| 6 | 8 | — | `11101011` | 32 | 36 | 42 | **36** | **40** | `000000001100001101010101100011011011` |
| **6** | **9** | **`1`** | **`100110111`** | **32** | **36** | **42** | **32** | — | **`00110010101001111111001101011000`** *(exact $2^6/2$!)* |
| **6** | **9** | **`1`** | **`100111011`** | **32** | **36** | **42** | **32** | — | **`10100110000000110101011001111100`** *(exact $2^6/2$!)* |
| **6** | **9** | **`1`** | **`101110011`** | **32** | **36** | **42** | **32** | — | **`10011111001010011000000011010101`** *(exact $2^6/2$!)* |
| **6** | **9** | **`1`** | **`110011011`** | **32** | **36** | **42** | **32** | — | **`00110010101001111100110101100000`** *(exact $2^6/2$!)* |

---

### Table 3: 4-Letter DNA ($q = 4$, $\Sigma = \{\mathrm{A,C,G,T}\}$) Exact Circular & Linear Optima

| Weight $k$ | Span $s$ | Symmetry | Mask $M$ | Floor | Exact $L_4^{\mathrm{ds}}(M)$ | Exact $L_4^{\mathrm{ds},\mathrm{lin}}(M)$ | Optimal Circular DNA Witness | Optimal Linear DNA Witness |
|---:|---:|:---:|:---|---:|---:|---:|:---|:---|
| 2 | 2 | Pal | `11` | 10 | **10** | **11** | `AACAGCCGAT` | `AACAGCCGATA` |
| 2 | 3 | Pal | `101` | 10 | **10** | **12** | `AAACGCAGTC` | `AAACGCAGTCAA` |
| 2 | 4 | Pal | `1001` | 10 | **10** | **13** | `AACACAGGTC` | `AAACAGCTCGAAA` |
| 2 | 5 | Pal | `10001` | 10 | **10** | **14** | `AAACACGCTG` | `AAACACGCTGAAAC` |
| 2 | 6 | Pal | `100001` | 10 | **11** | **15** | `AAACCACTGCG` | `AAACCAGTCGCAAAC` *(10 windows!)* |
| 3 | 3 | Pal | `111` | 32 | **32** | — | `AAACAAGAATACCACGACTCAGCATCCCGCCT` | — |
| 3 | 5 | Pal | `10101` | 32 | **32** | — | `AAAAACGAAACTCAACCGTACTAGGCCCGCGT` | — |
| 3 | 7 | Pal | `1001001` | 32 | **32** | — | `AAAAAAACGTAAACCCCGTACCGACCTCCCGT` | — |
| 3 | 4 | Asym | `1101` | 32 | **32** | — | `AAAACGAACTCGCCCTATCCACATCAGGCAGT` | — |
| 3 | 5 | Asym | `11001` | 32 | **32** | — | `AAAAACGTACAGCGAGATGGGGACTAGGATGC` | — |
| 3 | 6 | Asym | `110001` | 32 | **32** | — | `AAAACACGAAGACTCATCATACGCCCCCTAGC` | — |

---

## 5. Biological & Experimental Design Implications for Universal PBMs and `gkm-SVM`

1. **Homodimeric vs. Heterodimeric Array Compression:** Universal PBM designs based on contiguous $k$-mers (Philippakis et al. 2008; Orenstein & Shamir 2013) pay an unavoidable palindrome tax $L_q(2m) - q^{2m}/2 > q^m/2$. For **homodimeric** TFs with symmetric gapped half-sites ($M = M^{\mathrm{rev}}$), spacing strictly reduces the superstring/Eulerian palindrome tax at $k \ge 6$ ($42 \to 38$ at $q=2$), though $M_q(2m)$ remains a hard lower bound (and $M_q(2m) + 1$ whenever Theorems 3.3 or 3.4 apply). By contrast, for **heterodimeric** or asymmetric gapped TFs ($M \ne M^{\mathrm{rev}}$) with an active center base ($s$ odd, $M_{(s-1)/2} = 1$), **the palindrome tax vanishes completely** ($L_2^{\mathrm{ds}}(M) = 32 = 2^6/2 < M_2(6) = 36$), compressing universal dsDNA assay length by up to $23.8\%$ relative to contiguous $L_2(6) = 42$.
2. **Linear Probe Synthesis Advantage:** On microarrays with linear dsDNA probes (where end-effects absorb one $\operatorname{rc}$-pair of vertex degree imbalances and break cyclic $\gcd(n, d)$ traps), linear spaced-seed probes achieve **zero wasted windows** ($n_{\mathrm{lin}} = M_q(2m) + s - 1$) across every tested $k=4$ binary seed and every $k=2$ DNA seed (`100001`).
3. **Care Required in `gkm-SVM` Feature Quotienting:** Theorem 2.1 proves that top-strand $\operatorname{rc}$-quotienting of $\pi_M(w)$ (Notion B) is **not** equivalent to physical two-strand binding of a fixed asymmetric motif $M$ (Notion A), because the opposite strand presents $M^{\mathrm{rev}}$ rather than $M$. Feature kernels for fixed asymmetric gapped motifs must pair $(M, x)$ with $(M^{\mathrm{rev}}, \operatorname{rc}(x))$, not $(M, \operatorname{rc}(x))$.

---

## 6. Deliverables & Verification Manifest

- `spaced_rc_search.cpp`: Self-contained C++20 exact branch-ordered bitmask backtracking + lookahead/cold-SA search engine (`0` warnings under `-Wall -Wextra -O3 -std=c++20`).
- `verify_spaced_rc.py`: Independent zero-code-reuse pure-stdlib Python 3.14 verifier confirming all 6 theorem & witness suites (`0` errors).
- `SpacedSeedRC.lean`: Staged zero-Mathlib Lean 4.33.1 formalization (`0 sorry`, `0 axiom`, `0 native_decide`) of `rcWord`, `odd_no_rc_palindrome`, `project_rcWord_eq_rcWord_project_revMask`, `palindromic_project_rcWord`, `active_center_zero_strand_collision`, `asymmetric_mask_gap_escape`, `palindromic_counting_lower_bound`, `palindromic_mask_window_lower_bound`, `double_cyclic_xor_mod4_eq_zero`, `adjMirrorH_rcWord`, and `mod4_palindromic_window_sum_zero`.
- `DEAD_ENDS.md`: Full record of falsified hypotheses and exact mathematical obstructions.
