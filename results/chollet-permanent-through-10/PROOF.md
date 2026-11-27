# Proof of Chollet's Permanent Conjecture Through Order $n = 10$

## Main Theorem

**Theorem (Chollet's Permanent Conjecture Through Order $n = 10$).**
*For every integer $1 \le n \le 10$ and all $n \times n$ complex Hermitian positive semidefinite (PSD) matrices $A$ and $B$,*
$$\operatorname{per}(A \circ B) \;\le\; \operatorname{per}(A)\operatorname{per}(B),$$
*where $(A \circ B)_{ij} = A_{ij} B_{ij}$ denotes the Hadamard (entrywise) product and $\operatorname{per}(M) = \sum_{\sigma \in S_n} \prod_{i=1}^n M_{i,\sigma(i)}$.*

### Literature Context & Relation to Prior Work
The inequality $\operatorname{per}(A \circ B) \le \operatorname{per}(A)\operatorname{per}(B)$ for Hermitian PSD matrices was conjectured by J. Chollet (*Amer. Math. Monthly* 89 (1982), 57–58) and studied alongside the stronger Bapat–Sunder conjecture by R. B. Bapat and V. S. Sunder (*Linear Algebra Appl.* 72 (1985), 107–117). Prior unrestricted progress established:
- **$n \le 3$:** R. J. Gregorac and I. R. Hentzel (*Linear Algebra Appl.* 94 (1987), 109–112).
- **$n = 4$:** G. Hutchinson (*Special Matrices* 9 (2021), 83–102, `doi:10.1515/spma-2020-0126`, real PSD) and K. Rodtes (*Linear Multilinear Algebra* 72(16) (2024), 2633–2638, `arXiv:2211.02839`, complex PSD).
- **$1 \le n \le 6$ (prior unrestricted frontier):** **Q. Li, Q. Zhao, and W. Luo** (*"Chollet's Permanent Conjecture Through Order Six via Border Induction"*, Preprints.org, 31 August 2026, `doi:10.20944/preprints202608.2196.v1`, `https://www.preprints.org/manuscript/202608.2196`), who introduced single-border induction ($q \to q + 1$) through order $n = 6$.

Complementary restricted-class results include S. Sa-nguansin and K. Rodtes (*Linear Multilinear Algebra* 73(18) (Nov 2025), 4084–4096, `doi:10.1080/03081087.2025.2588584`, annulus-restricted off-diagonals), P. Pant and R. Singh (`arXiv:2604.24192v3`, 21 Nov 2026, bipartite-support symmetric $Z$-matrices and hereditary one-point sums), and Y. Ma (`arXiv:2609.37461`, 28 Sep 2026, quantitative bounds specifically for $\operatorname{rank}(A) \le 4$ at $n \ge 10$ and order-9 rank-4 tight frames).

Section 2 below provides a self-contained exposition of the Li–Zhao–Luo single-border induction for $1 \le n \le 6$ needed as our inductive base. Our **new contribution** (Sections 3–4) advances the unrestricted complex Hermitian PSD frontier by **four full orders** to **$n = 7, 8, 9, 10$** via Two-Parameter Double-Border Induction ($q \to q + 2$, Theorem 4.1) and the $3 \times 3$ Triangle-Packing Lieb + Okumura Traceless Cubic SOS small-entry bound (Theorem 3.2).

---

## 1. Preliminaries & Reductions

### Lemma 1.1 (Self-Conjugate Equivalence & Correlation Normalization)
For any $n \ge 1$ and any $n \times n$ complex Hermitian PSD matrices $A, B$:
1. $\operatorname{per}(A) \ge 0$, $\operatorname{per}(B) \ge 0$, and $\operatorname{per}(A \circ B) \ge 0$.
   *Proof:* Write $M = U^* U$ with columns $u_1, \dots, u_n \in \mathbb{C}^n$. In the $n$-th symmetric tensor power $\operatorname{Sym}^n(\mathbb{C}^n)$ endowed with inner product $\langle x_1 \vee \cdots \vee x_n, y_1 \vee \cdots \vee y_n \rangle = \operatorname{per}(\langle x_i, y_j \rangle)$ (linear in the first argument, conjugate-linear in the second), $\operatorname{per}(M) = \|u_1 \vee \cdots \vee u_n\|^2 \ge 0$. By Schur's product theorem, $A \circ B \succeq 0$. $\square$
2. $|\operatorname{per}(A \circ B)|^2 \le \operatorname{per}(A \circ \bar{A})\,\operatorname{per}(B \circ \bar{B})$.
   *Proof:* Setting $x_\sigma = \prod_{i=1}^n A_{i,\sigma(i)}$ and $y_\sigma = \prod_{i=1}^n B_{i,\sigma(i)}$, Cauchy–Schwarz on $\mathbb{C}^{n!}$ gives
   $$|\operatorname{per}(A \circ B)|^2 = \left|\sum_{\sigma \in S_n} x_\sigma y_\sigma\right|^2 \le \left(\sum_{\sigma \in S_n} |x_\sigma|^2\right)\left(\sum_{\sigma \in S_n} |y_\sigma|^2\right) = \operatorname{per}(A \circ \bar{A})\,\operatorname{per}(B \circ \bar{B}). \quad\square$$

Hence Chollet's conjecture at order $n$, denoted $\mathrm{Chollet}(n)$, holds for all Hermitian PSD pairs $(A, B)$ if and only if
$$\operatorname{per}(A \circ \bar{A}) \;\le\; \operatorname{per}(A)^2 \qquad \text{for every } n \times n \text{ Hermitian PSD } A.$$
If $A_{ii} = 0$ for any $i$, then row and column $i$ of $A$ vanish (since $A \succeq 0$) and both sides equal $0$. Otherwise, replacing $A$ by $D A D$ with $D = \operatorname{diag}(A_{11}^{-1/2}, \dots, A_{nn}^{-1/2})$ scales both sides by $\prod_{i=1}^n A_{ii}^{-2}$ and preserves Hermitian PSD; diagonal unitary conjugation $A \mapsto \Theta A \Theta^*$ ($|\Theta_{ii}| = 1$) leaves $\operatorname{per}(A)$ and $A \circ \bar{A}$ invariant; and simultaneous permutation $A \mapsto P A P^T$ leaves both sides invariant. Thus it suffices to prove $\operatorname{per}(A \circ \bar{A}) \le \operatorname{per}(A)^2$ for **correlation matrices** ($A \succeq 0$ Hermitian with $A_{ii} = 1$ for all $i$).

### Lemma 1.2 (Loewner Monotonicity of the Permanent on PSD Matrices)
If $X \succeq 0$ and $Z \succeq 0$ are $q \times q$ Hermitian PSD matrices, then $\operatorname{per}(X + Z) \ge \operatorname{per}(X)$.
*Proof:* Realize $X$ as the Gram matrix of $x_1, \dots, x_q \in \mathcal{H}_1$ and $Z$ as the Gram matrix of $z_1, \dots, z_q \in \mathcal{H}_2$ with $\mathcal{H}_1 \perp \mathcal{H}_2$. Then $X + Z$ is the Gram matrix of $x_i \oplus z_i \in \mathcal{H}_1 \oplus \mathcal{H}_2$. Decomposing $\bigvee_{i=1}^q (x_i \oplus z_i)$ into mutually orthogonal sectors $\operatorname{Sym}^{q-k}(\mathcal{H}_1) \otimes \operatorname{Sym}^k(\mathcal{H}_2)$ ($0 \le k \le q$) yields
$$\operatorname{per}(X + Z) = \|x_1 \vee \cdots \vee x_q\|^2 + \sum_{k=1}^q \|\text{degree-}k\text{ sector}\|^2 \ge \operatorname{per}(X). \quad\square$$

### Lemma 1.3 (Lieb's Permanental Inequality, 1966)
*(E. H. Lieb, J. Math. Mech. 16 (1966), 127–134, Theorem 1.)* If $A = \begin{pmatrix} A_{11} & A_{12} \\ A_{12}^* & A_{22} \end{pmatrix}$ is Hermitian PSD with square diagonal blocks $A_{11}, A_{22}$, then $\operatorname{per}(A) \ge \operatorname{per}(A_{11})\operatorname{per}(A_{22})$. By induction, for any partition $\{1, \dots, n\} = \bigsqcup_{r=1}^m B_r$, $\operatorname{per}(A) \ge \prod_{r=1}^m \operatorname{per}(A[B_r])$. $\square$

---

## 2. Orders $1 \le n \le 6$: Self-Contained Exposition of Single-Border Induction (Li–Zhao–Luo, Aug 2026)

### Proposition 2.1 ($\mathrm{Chollet}(n)$ for $1 \le n \le 6$, after Li–Zhao–Luo 2026)
*(The unrestricted resolution of $1 \le n \le 6$ via single-border induction is due to Q. Li, Q. Zhao, and W. Luo, Preprints.org, 31 Aug 2026, `doi:10.20944/preprints202608.2196.v1`; we include the concise proof here to keep our induction through $n = 10$ completely self-contained.)*
Base case $n = 1$: $\operatorname{per}([a \bar{a}]) = a^2 = \operatorname{per}([a])^2$.
For $1 \le q \le 5$, assume $\mathrm{Chollet}(q)$ and let $A = \begin{pmatrix} B & v \\ v^* & 1 \end{pmatrix}$ be a $(q+1) \times (q+1)$ correlation matrix. By Schur complement, $S := B - v v^* \succeq 0$. Realizing $S$ as the Gram matrix of $w_1, \dots, w_q \in \mathcal{H}_S$ and choosing a unit vector $e_1 \perp \mathcal{H}_S$, $A$ is the Gram matrix of $u_i = w_i + v_i e_1$ ($1 \le i \le q$) and $u_{q+1} = e_1$. Expanding $u_1 \vee \cdots \vee u_q = \sum_{k=0}^q \Phi_k \vee \frac{e_1^k}{\sqrt{k!}}$ ($\Phi_k \in \operatorname{Sym}^{q-k}(\mathcal{H}_S)$) and setting $p_k := \|\Phi_k\|^2 \ge 0$:
$$\operatorname{per}(S + t v v^*) = \sum_{k=0}^q p_k t^k \quad (t \ge 0), \qquad \operatorname{per}(A) = \sum_{k=0}^q (k+1) p_k.$$
Similarly, $A \circ \bar{A} = \begin{pmatrix} T + w w^T & w \\ w^T & 1 \end{pmatrix}$ where $w = v \circ \bar{v}$ and $T = (S \circ \bar{S}) + (S \circ \bar{v} v^T) + (\bar{S} \circ v v^*) \succeq 0$ (each summand is PSD by Schur's product theorem). Writing $\operatorname{per}(T + t w w^T) = \sum_{k=0}^q \tilde{p}_k t^k$ ($\tilde{p}_k \ge 0$) and defining $B(\sqrt{2}) := S + \sqrt{2}\, v v^* \succeq 0$:
$$B(\sqrt{2}) \circ \overline{B(\sqrt{2})} = (S \circ \bar{S}) + \sqrt{2}(S \circ \bar{v} v^T + \bar{S} \circ v v^*) + 2 w w^T \;\succeq\; T + 2 w w^T.$$
Since $k + 1 \le 2^k$ and $2^m \le (m + 1)^2$ for all $0 \le k, m \le 5$ ($1 \le 1, 2 \le 4, 4 \le 9, 8 \le 16, 16 \le 25, 32 \le 36$), Lemma 1.2 and $\mathrm{Chollet}(q)$ give:
$$\operatorname{per}(A \circ \bar{A}) = \sum_{k=0}^q (k+1)\tilde{p}_k \le \sum_{k=0}^q 2^k \tilde{p}_k = \operatorname{per}(T + 2 w w^T) \le \operatorname{per}\!\big(B(\sqrt{2}) \circ \overline{B(\sqrt{2})}\big) \le \operatorname{per}\!\big(B(\sqrt{2})\big)^2 \le \operatorname{per}(A)^2. \quad\square$$

*(Obstruction at $n = 7$:* Single-border fails at $q = 6$ because $2^6 = 64 > 49 = 7^2$. More generally, any positive measure $\nu$ on $[0, \infty)$ with moments $m_j = \int_0^\infty t^j\, d\nu(t)$ satisfying $k + 1 \le m_{2k}$ and $m_k \le k + 1$ ($0 \le k \le 6$) fails at $q = 6$ because $m_0 \le 1$ and $m_2 \ge 2$ force $m_6 \ge m_2^3 / m_0^2 \ge 8 > 7$ by Hölder's/Jensen's inequality; likewise, averaging $\operatorname{per}(B(t))^2$ directly requires $k + 1 \le m_{2k} \le (k+1)^2$, which fails via $m_{12} \ge m_2^6 / m_0^5 \ge 64 > 49$.)

---

## 3. Small Off-Diagonal Entry Regimes ($n = 8, 9, 10$)

### Proposition 3.1 ($2 \times 2$ Matching-Averaged Lieb Bound for $n = 8, 9$)
Let $A$ be an $n \times n$ correlation matrix with $\max_{i \ne j} |A_{ij}| \le \varepsilon$, and set $X_{ij} = |A_{ij}|^2 \in [0, \varepsilon^2]$ ($i \ne j$), $X_{ii} = 0$, $s = \sum_{1 \le i < j \le n} X_{ij}$, and $D_n = n - 1$ ($n$ even) or $D_n = n$ ($n$ odd).
1. **Lower bound:** For every matching $M$ of $\lfloor n/2 \rfloor$ disjoint pairs in $K_n$, Lemma 1.3 yields $\operatorname{per}(A) \ge \prod_{e \in M} (1 + X_e) \ge 1 + \sum_{e \in M} X_e$. By $S_n$-symmetry, each edge lies in a uniformly random matching with probability $\lfloor n/2 \rfloor / \binom{n}{2} = 1/D_n$, so averaging gives $\operatorname{per}(A) \ge 1 + s/D_n$ and hence
   $$\operatorname{per}(A)^2 \;\ge\; \left(1 + \frac{s}{D_n}\right)^2 \;\ge\; 1 + \frac{2}{D_n}\, s.$$
2. **Upper bound:** Expanding $\operatorname{per}(A \circ \bar{A}) = \operatorname{per}(I_n + X) = 1 + \sum_{m=2}^n T_m(X)$ by support size $m = |\operatorname{supp}(\sigma)|$: for every $\sigma$ with $|\operatorname{supp}(\sigma)| = m \ge 2$ and every $r \in \operatorname{supp}(\sigma)$, $\prod_{i \in \operatorname{supp}(\sigma)} X_{i, \sigma(i)} \le \varepsilon^{2(m-1)} X_{r, \sigma(r)}$. Averaging over $r \in \operatorname{supp}(\sigma)$ and summing over all $\binom{n}{m} d_m$ permutations moving $m$ elements ($d_m =$ derangements of $m$), each of the $n(n-1)$ directed edges appears $\frac{m \binom{n}{m} d_m}{n(n-1)}$ times, yielding
   $$T_m(X) \;\le\; \frac{2 \binom{n}{m} d_m}{n(n-1)}\, \varepsilon^{2(m-1)} s \qquad \Longrightarrow \qquad \operatorname{per}(A \circ \bar{A}) \;\le\; 1 + C_{aa}(n, \varepsilon)\, s,$$
   where $C_{aa}(n, \varepsilon) := \frac{2}{n(n-1)} \sum_{m=2}^n \binom{n}{m} d_m \varepsilon^{2(m-1)}$.
3. **Exact rational verification (`prove_chollet_through_10.py` & `CholletCertificates.lean`):**
   - **$n = 8,\, \varepsilon = \tfrac{7}{20} = 0.35$:** $C_{aa}(8, \tfrac{7}{20}) = \tfrac{1658204613950637431}{6553600000000000000} \approx 0.253022 < \tfrac{2}{7} \approx 0.285714$.
   - **$n = 9,\, \varepsilon = \tfrac{8}{25} = 0.32$:** $C_{aa}(9, \tfrac{8}{25}) = \tfrac{44355113516753224353344}{209547579288482666015625} \approx 0.211671 < \tfrac{2}{9} \approx 0.222222$.

Thus $\mathrm{Chollet}(8)$ holds whenever $\max_{i \ne j}|A_{ij}| \le \tfrac{7}{20}$ and $\mathrm{Chollet}(9)$ holds whenever $\max_{i \ne j}|A_{ij}| \le \tfrac{8}{25}$. $\square$

---

### Theorem 3.2 ($3 \times 3$ Triangle-Packing Lieb + Traceless Frobenius–Derangement Bound for $n = 10$)
*Let $A$ be a $10 \times 10$ complex Hermitian PSD correlation matrix with $\max_{i \ne j} |A_{ij}| \le \varepsilon := \frac{9}{25} = 0.36$. Then $\operatorname{per}(A \circ \bar{A}) \le \operatorname{per}(A)^2$.*

*Proof.* Set $E := \varepsilon^2 = \frac{81}{625}$, $X_{ij} := |A_{ij}|^2 \in [0, E]$ ($i \ne j$), $X_{ii} := 0$,
$$s := \sum_{1 \le i < j \le 10} X_{ij} \in [0, 45 E], \qquad N := \|X\|_F = \sqrt{2 \sum_{1 \le i < j \le 10} X_{ij}^2}, \qquad u := \sqrt{2 E s}.$$
Since $0 \le X_{ij} \le E$ implies $X_{ij}^2 \le E X_{ij}$, we have $N \le u$, $s = \frac{u^2}{2E}$, and $u \le \sqrt{90}\, E < \frac{19}{2} E =: u_{\max} = \frac{1539}{1250}$ (exact check: $19^2 = 361 > 360 = 90 \cdot 2^2$). If $u = 0$, then $A = I_{10}$ and $\operatorname{per}(A \circ \bar{A}) = 1 = \operatorname{per}(A)^2$. Assume $u \in (0, u_{\max}]$.

#### Step 1: $3 \times 3$ Triangle-Packing Lieb Lower Bounds ($R_1$ and $R_2$)
For any $3 \times 3$ principal block $C = \begin{pmatrix} 1 & a & b \\ \bar{a} & 1 & c \\ \bar{b} & \bar{c} & 1 \end{pmatrix}$ of $A$, we have $|a|, |b|, |c| \le \varepsilon$ and
$$\operatorname{per}(C) = 1 + |a|^2 + |b|^2 + |c|^2 + 2\operatorname{Re}(a c \bar{b}) \ge 1 + |a|^2 + |b|^2 + |c|^2 - 2|a||b||c|.$$
Using $2 x y \le x^2 + y^2$ symmetrically on each pair:
$$3|a||b||c| = |a|(|b||c|) + |b|(|c||a|) + |c|(|a||b|) \le \varepsilon\frac{|b|^2 + |c|^2}{2} + \varepsilon\frac{|c|^2 + |a|^2}{2} + \varepsilon\frac{|a|^2 + |b|^2}{2} = \varepsilon(|a|^2 + |b|^2 + |c|^2).$$
Setting $c_3 := 1 - \frac{2\varepsilon}{3} = \frac{19}{25}$ and $S_T := |a|^2 + |b|^2 + |c|^2 \in [0, 3E]$, we obtain
$$\operatorname{per}(C) \;\ge\; 1 + c_3 S_T.$$

Let $\mathcal{P}$ be the set of all partitions of $\{1, \dots, 10\}$ into three disjoint triangles $T_1, T_2, T_3$ and one singleton $\{v_0\}$. For every $P = (T_1, T_2, T_3, \{v_0\}) \in \mathcal{P}$, Lemma 1.3 gives
$$\operatorname{per}(A) \;\ge\; \prod_{r=1}^3 \operatorname{per}(A[T_r]) \cdot 1 \;\ge\; \prod_{r=1}^3 (1 + c_3 S_{T_r}).$$
Write $S_P := S_{T_1} + S_{T_2} + S_{T_3}$. By $S_{10}$-symmetry, each of the $45$ edges of $K_{10}$ appears in a uniformly random $P \in \mathcal{P}$ with probability $\frac{9}{45} = \frac{1}{5}$, so $\mathbb{E}_{P \in \mathcal{P}}[S_P] = \frac{1}{5} s$.

- **Polynomial Lower Bound ($R_1$):** Expanding $\prod_{r=1}^3 (1 + c_3 S_{T_r}) \ge 1 + c_3 S_P$ and averaging over $P \in \mathcal{P}$ yields $\operatorname{per}(A) \ge 1 + \frac{c_3}{5} s$, hence
  $$\operatorname{per}(A)^2 \;\ge\; \left(1 + \frac{c_3}{5} s\right)^2 = \left(1 + a_1 u^2\right)^2 =: R_1(u), \qquad a_1 := \frac{c_3}{10 E}.$$
- **Convex Exponential–Taylor Lower Bound ($R_2$):** Set $M := 3 c_3 E = \frac{4617}{15625} \in (0, 1)$. For all $y \in [0, M]$, concavity of $y \mapsto \log(1 + y)$ implies $\log(1 + y) \ge \frac{\log(1+M)}{M} y$. Since $M \in (0, 1)$, the alternating series $\frac{\log(1+M)}{M} = \sum_{k=1}^\infty \frac{(-1)^{k-1}}{k} M^{k-1}$ has terms strictly decreasing in magnitude, so its 6-term partial sum
  $$L_6(M) := 1 - \frac{M}{2} + \frac{M^2}{3} - \frac{M^3}{4} + \frac{M^4}{5} - \frac{M^5}{6} \;\in\; \left(0, \frac{\log(1+M)}{M}\right)$$
  is an exact rational lower bound. Since $c_3 S_{T_r} \in [0, M]$ for $r = 1, 2, 3$:
  $$\operatorname{per}(A) \;\ge\; \exp\!\left(\sum_{r=1}^3 \log(1 + c_3 S_{T_r})\right) \;\ge\; \exp\!\big(c_3 L_6(M)\, S_P\big).$$
  Averaging over $P \in \mathcal{P}$ and applying Jensen's inequality to convex $\exp$ gives $\operatorname{per}(A) \ge \exp\!\big(\frac{c_3 L_6(M)}{5} s\big)$; squaring and truncating $\exp(z) \ge \sum_{j=0}^6 \frac{z^j}{j!}$ ($z \ge 0$) yields
  $$\operatorname{per}(A)^2 \;\ge\; \exp\!\left(a_2 u^2\right) \;\ge\; \sum_{j=0}^6 \frac{(a_2 u^2)^j}{j!} =: R_2(u), \qquad a_2 := \frac{c_3 L_6(M)}{5 E}.$$

#### Step 2: Edge-Counting & Traceless Frobenius–Derangement Upper Bounds
Write $\operatorname{per}(A \circ \bar{A}) = \operatorname{per}(I_{10} + X) = 1 + \sum_{m=2}^{10} T_m(X)$.
1. **Edge-counting bound ($2 \le m \le 10$):** From Proposition 3.1(2) with $s = \frac{u^2}{2E}$,
   $$T_m(X) \;\le\; b_1(m)\, u^2, \qquad b_1(m) := \frac{\binom{10}{m} d_m}{90}\, E^{m-2} \quad (b_1(2) = \tfrac{1}{2}).$$
2. **Spectral bounds on traceless real symmetric $X$:** Let $\lambda_1, \dots, \lambda_{10} \in \mathbb{R}$ be the eigenvalues of $X$. Since $X$ is real symmetric with zero diagonal, $\sum_{i=1}^{10} \lambda_i = 0$ and $\sum_{i=1}^{10} \lambda_i^2 = N^2$. If $N > 0$, set $x_i := \lambda_i / N$ ($\sum x_i = 0$, $\sum x_i^2 = 1$).
   - **1-Line Cauchy–Schwarz Bound:** For every $i$,
     $$x_i^2 = \left(-\sum_{j \ne i} x_j\right)^2 \le 9 \sum_{j \ne i} x_j^2 = 9(1 - x_i^2) \;\Longrightarrow\; |x_i| \le \sqrt{\frac{9}{10}}.$$
     Hence for every $L \ge 2$, $\sum_{i=1}^{10} x_i^L \le \sum_{i=1}^{10} |x_i|^{L-2} x_i^2 \le \left(\frac{9}{10}\right)^{(L-2)/2}$.
   - **Okumura's Sharp Cubic Bound for $L = 3$ (2-Line SOS Proof):** The sharp bound $\sum_{i=1}^n x_i^3 \le \frac{n-2}{\sqrt{n(n-1)}}$ is due to M. Okumura (*Amer. J. Math.* 96 (1974), no. 1, 207–213). For $n = 10$, set $a := \frac{1}{\sqrt{90}}$ and $b := 9a = \sqrt{\frac{9}{10}}$. Since $x_i \le |x_i| \le b$ for every $i$, each term $(b - x_i)(x_i + a)^2 \ge 0$, so summing over $i = 1, \dots, 10$ using $\sum 1 = 10, \sum x_i = 0, \sum x_i^2 = 1$:
     $$0 \le \sum_{i=1}^{10} (b - x_i)(x_i + a)^2 = 10 b a^2 + (b - 2a) - \sum_{i=1}^{10} x_i^3 = a + 7a - \sum_{i=1}^{10} x_i^3 \;\Longrightarrow\; \sum_{i=1}^{10} x_i^3 \le \frac{8}{\sqrt{90}}.$$
   Defining the exact rational upper bounds
   $$\rho_2 := 1, \qquad \rho_3 := \frac{17}{20}, \qquad \rho_{2j} := \left(\frac{9}{10}\right)^{j-1}\ (j \ge 2), \qquad \rho_{2j+1} := \left(\frac{9}{10}\right)^{j-1}\!\frac{19}{20}\ (j \ge 2),$$
   exact integer checks ($17^2 \cdot 90 = 26010 > 25600 = 64 \cdot 20^2$ and $19^2 \cdot 10 = 3610 > 3600 = 9 \cdot 20^2$) yield $\operatorname{tr}(X^L) \le \rho_L N^L$ for all $2 \le L \le 10$ (trivially also for $N = 0$).
3. **Cycle-index exponential bound:** Let $W_L(X)$ be the sum of weights of all simple directed $L$-cycles in $K_{10}$. Since each simple directed $L$-cycle appears $L$ times in $\operatorname{tr}(X^L)$ (one per cyclic start) and all entries of $X$ are nonnegative, $W_L(X) \le \frac{1}{L}\operatorname{tr}(X^L) \le \frac{\rho_L}{L} N^L$. Decomposing every $\sigma \in S_{10}$ with $|\operatorname{supp}(\sigma)| = m$ into its disjoint directed cycles (having $c_L$ cycles of length $L$, $\sum L c_L = m$) and dropping vertex-disjointness (each unordered set of $c_L$ disjoint $L$-cycles occurs $c_L!$ times in $W_L(X)^{c_L}$):
   $$T_m(X) \;\le\; \sum_{\sum_{L \ge 2} L c_L = m} \prod_{L=2}^m \frac{W_L(X)^{c_L}}{c_L!} \;=\; [z^m] \exp\!\left(\sum_{L=2}^m W_L(X)\, z^L\right) \;\le\; [z^m] \exp\!\left(\sum_{L=2}^m \frac{\rho_L}{L} (N z)^L\right) =: P_m N^m \;\le\; P_m u^m,$$
   where $P_0 = 1$, $P_1 = 0$, and $P_m = \frac{1}{m} \sum_{L=2}^m \rho_L P_{m-L}$ ($2 \le m \le 10$).

#### Step 3: Exact Rational Piecewise Bernstein Certification
For any choice $R \in \{R_1, R_2\}$ and subset $F \subseteq \{3, \dots, 10\}$, $\operatorname{per}(A)^2 - \operatorname{per}(A \circ \bar{A}) \ge u^2 D_{R, F}(u)$ where
$$D_{R, F}(u) := \frac{R(u) - 1}{u^2} - b_1(2) - \sum_{m \in \{3..10\} \setminus F} b_1(m) - \sum_{m \in F} P_m u^{m-2} \;\in\; \mathbb{Q}[u].$$
Partitioning $[0, u_{\max}]$ into four exact contiguous subintervals:
1. $u \in [0, \tfrac{3}{5}]$: $R = R_1$, $F = \{3, 4, 5, 6, 7, 8, 9, 10\}$ ($\deg = 8$, 1 Bernstein interval),
2. $u \in [\tfrac{3}{5}, \tfrac{4}{5}]$: $R = R_1$, $F = \{3, 4, 5, 6, 7\}$ ($\deg = 5$, 1 Bernstein interval),
3. $u \in [\tfrac{4}{5}, 1]$: $R = R_2$, $F = \{3, 4, 5\}$ ($\deg = 10$, 1 Bernstein interval),
4. $u \in [1, \tfrac{1539}{1250}]$: $R = R_2$, $F = \emptyset$ ($\deg = 10$, 1 Bernstein interval),

every one of the four polynomials has **all strictly positive exact rational Bernstein coefficients on its interval with zero subdivision** (verified with independent monomial re-expansion in both `prove_chollet_through_10.py` and `CholletCertificates.lean`). Hence $D_{R, F}(u) > 0$ on all of $[0, u_{\max}]$, proving $\operatorname{per}(A \circ \bar{A}) \le \operatorname{per}(A)^2$. $\square$

---

## 4. Two-Parameter Double-Border Induction ($n = 7, 8, 9, 10$)

### Theorem 4.1 (Double-Border Step $q \to n = q + 2$)
Let $q \in \{5, 6, 7, 8\}$ ($n = q + 2 \in \{7, 8, 9, 10\}$), assume $\mathrm{Chollet}(q)$, and let $A$ be an $n \times n$ correlation matrix. Permute a pair $(i, j)$ achieving $r = \max_{a \ne b} |A_{ab}| \in [0, 1]$ to $(n-1, n)$ and phase-conjugate row/col $n$ so $A_{n-1, n} = r \in [0, 1]$.

#### Case 1: $r = 1$ (Equal Border Rows — Unified Pure-Rational Proof for $n = 7, 8, 9, 10$)
Since $A \succeq 0$ and $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \begin{pmatrix} 1 \\ -1 \end{pmatrix} = 0$, rows $n-1$ and $n$ coincide: $A = \begin{pmatrix} S + v v^* & v & v \\ v^* & 1 & 1 \\ v^* & 1 & 1 \end{pmatrix}$ with $S \succeq 0$ ($q \times q$). In $\operatorname{Sym}^{q+2}(\mathcal{H}_S \oplus \mathbb{C} e_1)$, $u_{n-1} \vee u_n = e_1^2$ multiplies the degree-$k$ sector norm squared by $(k+2)(k+1)$, so
$$\operatorname{per}(A) = \sum_{m=0}^q (m+2)(m+1) p_m, \qquad \operatorname{per}(A \circ \bar{A}) = \sum_{k=0}^q (k+2)(k+1) \tilde{p}_k.$$
Evaluating $B(t) := S + t v v^* \succeq 0$ at pure rational $t := \frac{5}{3}$ with $M := \frac{54}{25}$, we have $B(t) \circ \overline{B(t)} \succeq T + t^2 w w^T$ (since $t > 1$) and the exact rational inequalities
$$(k+2)(k+1) \;\le\; \frac{54}{25}\left(\frac{5}{3}\right)^{2k}, \qquad \frac{54}{25}\left(\frac{5}{3}\right)^{2m} \;\le\; \big((m+2)(m+1)\big)^2 \qquad \forall\, 0 \le k, m \le 8$$
(tightest: exact equality $6 = 6$ at $k = 1$; at $m = 8$, $\frac{54}{25}(\frac{5}{3})^{16} \approx 7656.56 < 8100 = 90^2$). By Lemma 1.2 and $\mathrm{Chollet}(q)$:
$$\operatorname{per}(A \circ \bar{A}) \;\le\; M \operatorname{per}(T + t^2 w w^T) \;\le\; M \operatorname{per}\!\big(B(t) \circ \overline{B(t)}\big) \;\le\; M \operatorname{per}(B(t))^2 \;\le\; \operatorname{per}(A)^2.$$

#### Case 2: $r \in [r_{\mathrm{lo}}, 1)$ (Two-Parameter Spectral Border Decomposition)
Partition $A = \begin{pmatrix} B & V \\ V^* & C \end{pmatrix}$ with $B \in \mathbb{C}^{q \times q}$, $V = [v_{n-1}, v_n] \in \mathbb{C}^{q \times 2}$, and $C = \begin{pmatrix} 1 & r \\ r & 1 \end{pmatrix} \succ 0$. Set
$$c := \frac{1+r}{2} \in \left[\frac{1}{2}, 1\right), \quad s := \frac{1-r}{2} \in \left(0, \frac{1}{2}\right], \quad c_2 := c^2 + s^2 = \frac{1+r^2}{2}, \quad s_2 := 2cs = \frac{1-r^2}{2} > 0,$$
$$x_+ := \frac{v_{n-1} + v_n}{2\sqrt{c}}, \qquad x_- := \frac{v_{n-1} - v_n}{2\sqrt{s}}, \qquad R_+ := x_+ x_+^*, \qquad R_- := x_- x_-^*,$$
so $V C^{-1} V^* = R_+ + R_-$ and $S := B - R_+ - R_- \succeq 0$. For parameters $t_1, t_2 > 1$, set $B(t_1, t_2) := S + t_1 R_+ + t_2 R_- \succeq 0$.

1. **Lower Spectral Bound on $\operatorname{per}(A)$:**
   Realizing $S$ as the Gram matrix of $w_1, \dots, w_q \in \mathcal{H}_S$ with orthonormal $e_1, e_2 \perp \mathcal{H}_S$, $A$ is the Gram matrix of $u_i = w_i + (x_+)_i e_1 + (x_-)_i e_2$ ($1 \le i \le q$), $u_{n-1} = \sqrt{c}\,e_1 + \sqrt{s}\,e_2$, and $u_n = \sqrt{c}\,e_1 - \sqrt{s}\,e_2$, so $u_{n-1} \vee u_n = c e_1^2 - s e_2^2$. Decomposing $u_1 \vee \cdots \vee u_q = \sum_{k=0}^q \Psi_k$ into orthogonal sectors $\Psi_k \in \operatorname{Sym}^{q-k}(\mathcal{H}_S) \otimes \operatorname{Sym}^k(\mathbb{C}^2)$:
   $$\operatorname{per}\!\big(B(t_1, t_2)\big) = \sum_{k=0}^q \|(I \otimes D_k(t_1, t_2)) \Psi_k\|^2, \qquad \operatorname{per}(A) = \sum_{k=0}^q \|(I \otimes L_{k, r}) \Psi_k\|^2,$$
   where in the orthonormal basis $\eta_a = \frac{e_1^a e_2^{k-a}}{\sqrt{a!(k-a)!}}$ ($0 \le a \le k$) of $\operatorname{Sym}^k(\mathbb{C}^2)$, $D_k(t_1, t_2) = \operatorname{diag}(t_1^{a/2} t_2^{(k-a)/2})$ and $L_{k, r}^* L_{k, r}$ is real symmetric with nonzero entries only at:
   $$(L_{k,r}^* L_{k,r})_{a,a} = c^2(a+2)(a+1) + s^2(k-a+2)(k-a+1), \qquad (L_{k,r}^* L_{k,r})_{a,a+2} = -cs\sqrt{(a+2)(a+1)(k-a)(k-a-1)}.$$
   Therefore, if $L_{k,r}^* L_{k,r} - \mu(r) D_k(t_1, t_2)^2 \succeq 0$ for all $0 \le k \le q$, then $\operatorname{per}(A) \ge \mu(r)\operatorname{per}(B(t_1, t_2))$.

2. **Exact Loewner Decomposition of $A \circ \bar{A}$:**
   In $A \circ \bar{A}$, $C \circ \bar{C} = \begin{pmatrix} 1 & r^2 \\ r^2 & 1 \end{pmatrix} \succ 0$ has weights $(c_2, s_2)$. Setting $a := |x_+|^2$, $b := |x_-|^2 \in \mathbb{R}_{\ge 0}^q$, $u := x_+ \circ \bar{x}_- \in \mathbb{C}^q$, $y_+ := \frac{c a + s b}{\sqrt{c_2}}$, $y_- := \sqrt{2}\operatorname{Re}(u)$, $R_2^+ := y_+ y_+^T$, $R_2^- := y_- y_-^T$, we have the exact PSD identities
   $$E_+ := a a^T + b b^T - R_2^+ = \frac{1}{c_2}(s a - c b)(s a - c b)^T \succeq 0, \qquad E_- := (u u^* + \bar{u}\bar{u}^*) - R_2^- = 2\operatorname{Im}(u)\operatorname{Im}(u)^T \succeq 0,$$
   so the Schur complement $T_0 := (S \circ \bar{S}) + M_{S+} + M_{S-} + E_+ + E_- \succeq 0$ (where $M_{S\pm} = 2\operatorname{Re}(S \circ \bar{R}_\pm) \succeq 0$). Setting
   $$w_2 := t_1 t_2, \qquad w_1 := \frac{\detD_{\mathrm{num}}}{\mathrm{quad}_{\mathrm{num}}} := \frac{c_2 t_1^2 t_2^2 - c^2 t_1^2 - s^2 t_2^2}{c^2 t_2^2 + s^2 t_1^2 - c_2},$$
   whenever $d_{00,\mathrm{num}} := c_2 t_1^2 - s^2 > 0$, $\detD_{\mathrm{num}} > 0$, $\mathrm{quad}_{\mathrm{num}} > 0$, and $\operatorname{tr}(\Lambda) > 0$, the $2 \times 2$ matrix
   $$\Lambda := \begin{pmatrix} t_1^2 & 0 \\ 0 & t_2^2 \end{pmatrix} - \frac{1}{c_2}\begin{pmatrix} s \\ -c \end{pmatrix}\begin{pmatrix} s & -c \end{pmatrix} - \frac{w_1}{c_2}\begin{pmatrix} c \\ s \end{pmatrix}\begin{pmatrix} c & s \end{pmatrix}$$
   satisfies $\det(\Lambda) \equiv 0$ identically and $\operatorname{tr}(\Lambda) > 0$, hence $\Lambda \succeq 0$, giving the Loewner domination:
   $$B(t_1, t_2) \circ \overline{B(t_1, t_2)} - (T_0 + w_1 R_2^+ + w_2 R_2^-) = (t_1 - 1) M_{S+} + (t_2 - 1) M_{S-} + [a\; b]\Lambda[a\; b]^T + (t_1 t_2 - 1) E_- \;\succeq\; 0.$$

3. **Upper Spectral Bound & Inductive Closure:**
   By the same symmetric-tensor decomposition on $A \circ \bar{A}$ (with $r \mapsto r^2$, $c \mapsto c_2$, $s \mapsto s_2$), if $\mu(r)^2 D_k(w_1, w_2)^2 - L_{k, r^2}^* L_{k, r^2} \succeq 0$ for every $0 \le k \le q$, then Lemma 1.2, $\mathrm{Chollet}(q)$, and Step 1 give:
   $$\operatorname{per}(A \circ \bar{A}) \;\le\; \mu(r)^2 \operatorname{per}(T_0 + w_1 R_2^+ + w_2 R_2^-) \;\le\; \mu(r)^2 \operatorname{per}\!\big(B(t_1, t_2) \circ \overline{B(t_1, t_2)}\big) \;\le\; \mu(r)^2 \operatorname{per}\!\big(B(t_1, t_2)\big)^2 \;\le\; \operatorname{per}(A)^2. \quad\square$$

### Exact Rational Schedules & Certified Sylvester Minors ($n = 7, 8, 9, 10$)
Because $L_{k,\rho}^* L_{k,\rho}$ couples only $a$ with $a \pm 2$, both $L_{k,r}^* L_{k,r} - \mu D_k(t_1, t_2)^2$ and (after positive diagonal congruence by $\operatorname{diag}(\mathrm{quad}_{\mathrm{num}}^{a/2})$) $\mu^2 D_k(w_1, w_2)^2 - L_{k,r^2}^* L_{k,r^2}$ split into even-$a$ and odd-$a$ symmetric tridiagonal blocks (size $\le 5 \times 5$) whose leading principal minors are pure univariate polynomials in $\mathbb{Q}[r]$ (zero square roots).

| Order $n$ | Interval | $t_1(r)$ | $t_2(r)$ | $\mu(r)$ | Minors | Max Deg | Max Sub |
|---:|:---:|:---|:---|:---|---:|---:|---:|
| **$7$** | $[0, 1]$ | $\tfrac{71}{50} + \tfrac{4}{5}r - \tfrac{9}{20}r^2$ | $\tfrac{71}{50} - \tfrac{3}{5}r + \tfrac{11}{50}r^2$ | $1 + \tfrac{1}{2}r^2$ | **47** (+ $k=0$) | $126$ | $3$ |
| **$8$** | $[\tfrac{3}{10}, 1]$ | $\tfrac{69}{50} + \tfrac{13}{20}r - \tfrac{7}{25}r^2$ | $\tfrac{7}{5} - \tfrac{3}{5}r + \tfrac{11}{50}r^2$ | $1 + \tfrac{3}{5}r^2$ | **63** | $184$ | $1$ |
| **$9$** | $[\tfrac{8}{25}, 1]$ | $\tfrac{34}{25} + \tfrac{29}{50}r - \tfrac{13}{50}r^2$ | $\tfrac{34}{25} - \tfrac{14}{25}r + \tfrac{11}{50}r^2$ | $\tfrac{103}{100} + \tfrac{11}{20}r^2$ | **79** | $224$ | $1$ |
| **$10$ (P1)** | $[\tfrac{9}{25}, \tfrac{1}{2}]$ | $\tfrac{3}{2}$ *(constant)* | $\tfrac{117}{100}$ *(constant)* | $\tfrac{519}{500} + \tfrac{1}{4}r$ | **97** | **$60$** | **$1$** |
| **$10$ (P2)** | $[\tfrac{1}{2}, \tfrac{7}{10}]$ | $\tfrac{159}{100}$ *(constant)* | $\tfrac{11}{10}$ *(constant)* | $\tfrac{9}{10} + \tfrac{3}{5}r$ | **97** | **$60$** | **$1$** |
| **$10$ (P3)** | $[\tfrac{7}{10}, 1]$ | $\tfrac{161}{100}$ *(constant)* | $\tfrac{103}{100}$ *(constant)* | $\tfrac{21}{20} + \tfrac{1}{2}r$ | **97** | **$60$** | $4$ |

All **480** exact rational double-border checks (**438** Sylvester minors plus **42** scalar Schur/Loewner parameter checks), all **4** $n=10$ small-entry Bernstein polynomials, and all exact rational Lieb/$r=1$/single-border checks are verified in 6.00 s by `prove_chollet_through_10.py` (with independent Bernstein-to-monomial re-expansion assertions on every certificate) and independently re-verified via pure-integer Möbius–Descartes & Sturm audits. In addition, `CholletCertificates.lean` kernel-verifies under `leanprover/lean4:v4.27.0` (`exit 0`, 0 errors/warnings/escapes; across all 49 named theorems incl. private helper lemmas, 23 use zero axioms and 26 depend only on `[propext]`) the standalone rational positivity lemma `bernsteinSum_pos`, all prerequisite/small-entry certificates ($n = 1..6$, $r = 1$ for $n = 7..10$, $n = 8, 9$ Lieb, all 4 $n = 10$ small-entry Bernstein pieces, $n = 7, k = 0$), and **207/480** exact rational/integer double-border checks (all 42 Schur/Loewner scalar parameter checks, all 135 $n = 10$ Lower minors, and 30 $n = 10$ Upper minors for $k = 0..3$), while encoding the remaining 273/480 double-border checks (the remaining 273 of 438 Sylvester minors, including 105 $n = 10$ Upper minors of degree $\le 60$) in the unproved executable Boolean `verifyAllDoubleBorderThrough10 : Bool`. Neither `bernsteinSum_pos` nor `verifyAllDoubleBorderThrough10` is formally linked inside Lean to real-interval positivity of `IPoly.certifyPositive` or to complex matrix permanents. This completes the proof of Chollet's Permanent Conjecture for all $1 \le n \le 10$. $\blacksquare$

---

## 5. Observed Schedule-Search Limits at Orders $n = 11, 12$

While the single-rank $r = 1$ bound still succeeds at $n = 11$ ($t = 1.56$) and $n = 12$ ($t = 1.52$), our numerical schedule search encounters an uncertified intermediate off-diagonal gap at $n = 11$ and $n = 12$:

- **$n = 10$:** Certified closed at the exact seam $\frac{9}{25} = 0.360$ (our initial search reached $\varepsilon \approx 0.3612$ for $3 \times 3$ Lieb + SOS and $r \approx 0.3573$ for double-border, with further refinement extending double-border down to $r = 0.356$).
- **$n = 11$:** Our initial search reached $\varepsilon \approx 0.3445$ ($[3, 3, 3, 2]$ block-Lieb + Okumura SOS) and $r \approx 0.4181$ ($9 \to 11$ double-border). Targeted rational schedule refinement improves both bounds — $[3, 3, 3, 2]$ triangle-packing reaches $\varepsilon = \frac{69}{200} = 0.345$ and rational double-border schedules extend down to $r = 0.417$ — narrowing the uncertified gap to a subset of $(0.345, 0.417)$ (width $\le 0.072$) while still leaving $n = 11$ open.
- **$n = 12$:** Our initial search reached $\varepsilon \approx 0.3326$ ($[3, 3, 3, 3]$ block-Lieb + Okumura SOS) and $r \approx 0.4585$ ($10 \to 12$ double-border), with refined rational double-border schedules extending down to $r = 0.457$; an appreciable intermediate gap persists.

We stress that these numbers reflect the observed reach of our particular schedule searches rather than proved lower bounds over all admissible two-parameter double-border schedules or block-Lieb refinements. Closing $n \ge 11$ naturally points toward anisotropic $3$-parameter triple-border induction ($q \to q + 3$, bordering by a $3 \times 3$ principal block) or sharper multi-cycle permanental upper bounds.
