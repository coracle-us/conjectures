# Dead Ends, Falsified Hypotheses, and Algorithmic Obstructions

Following the `structured-math-research` protocol, we record every falsified conjecture and ruled-out algorithmic route encountered during the investigation, together with its exact mathematical obstruction.

---

## 1. Falsified Mathematical Hypotheses

### Dead End 1.1: "Palindromic spaced seeds $M = 1^a 0^g 1^a$ can attain the exact counting floor $M_q(2a) = (q^{2a} + q^a)/2$ at $q = 2, a = 2$ ($k = 4$) once $g \ge 1$ decouples Fine–Wilf overlaps"
- **Hypothesis:** Since $M = \texttt{10011001}$ and $M = \texttt{1100011}$ decouple consecutive coordinates and allow distinct non-periodic $4$-mer palindromes (`0011` and `1100`) to sit directly at shift $1$, some palindromic $k = 4$ spaced seed should achieve $L_2^{\operatorname{rc}}(M) = M_2(4) = 10$ (beating contiguous $L_2(4) = 11$).
- **Falsification:** Exhaustive C++20 backtracking across all 36 palindromic weight-$4$ masks of span $4 \le s \le 14$ gave $\min_M L_2^{\operatorname{rc}}(M) = 11$ (with $g = 1, 2$ strictly *worse* at $12$, and `101101` at $13$).
- **Exact Obstruction (Turned into Theorem 3.3):** The $\operatorname{rc}$-invariant adjacent-mirror XOR functional $H(x) = (\phi(x_0) \oplus \phi(x_{2m-2})) + (\phi(x_1) \oplus \phi(x_{2m-1}))$ satisfies $\sum_{t=0}^{n-1} H(\pi_M(u_t)) = 2 \sum_{t=0}^{n-1} (b_t \oplus b_{t+d}) \equiv 0 \pmod 4$ on **every** circular word and **every** palindromic mask of arbitrary span $s \ge 4$, whereas summing over all $\operatorname{rc}$-orbits gives $\sum_O H(O) = M_q(2m)$. Because $M_2(4) = 10 \equiv 2 \not\equiv 0 \pmod 4$ (and more generally $M_q(4) \equiv 2 \pmod 4$ whenever $q \equiv 2 \pmod 4$), $L_q^{\operatorname{rc}}(M) = M_q(4)$ is **universally impossible for all spans $s \ge 4$**.

---

### Dead End 1.2: "Even when $M_q(2m) \equiv 0 \pmod 4$ (e.g., $q = 2, k = 6$, $M_2(6) = 36$), homodimeric masks $M = 1^3 0^g 1^3$ or $M = \texttt{100011110001}$ can hit $M_2(6) = 36$"
- **Hypothesis:** Since $M_2(6) = 36 \equiv 0 \pmod 4$, the Mod-4 obstruction vanishes at $k = 6$, so $1^3 0^g 1^3$ or `100011110001` might hit $36$.
- **Falsification:** Exact C++20 backtracking proved $L_2^{\operatorname{rc}}(\texttt{11100111}) = 40$ and $L_2^{\operatorname{rc}}(\texttt{100011110001}) = 38 > 36$, and exact `fractions.Fraction` Gaussian elimination showed **no rational balanced flow** on $B(2, s)$ projects to $\mathbf{1}_{36}$ for these masks (`feasible_Q = False`).
- **Exact Obstruction (Turned into Theorem 3.4):** Whenever a subset $A \subset I$ satisfies $\rho(A) = A + \tau \subset I$ ($\tau \ne 0$) and contains both a complete $\rho$-pair and an unpaired singleton (e.g., $A = \{0, 1, 2\} \to \{5, 6, 7\}$ in `11100111`, or $A = \{4, 5, 6\} \to \{5, 6, 7\}$ in `100011110001`), an explicit linear Farkas potential vanishes on all closed walks in $B(q, s)$ while summing to $q^{m - c - d} \ge 1$ across $\mathcal{O}_{q, 2m}$, obstructing $n = M_q(2m)$ over $\mathbb{Q}$ for **every** even $q \ge 2$. Even for the first `Q-obs = 0` masks at $s = 11, 12$ (`11010001011`, etc.), span-$s$ vertex routing inflation keeps $L_2^{\operatorname{rc}}(M) \ge 39$ for $s \le 16$.

---

### Dead End 1.3: "Asymmetric even-weight masks $M \ne M^{\mathrm{rev}}$ can hit $q^{2m}/2 = 8$ already at $q = 2, k = 4$"
- **Hypothesis:** Since $M = \texttt{11101}$ ($s = 5, k = 4, M_2 = 1$) has zero cross-strand self-collisions ($\pi_M(u) \ne \pi_M(\operatorname{rc}(u))$ for all $u \in \{0,1\}^5$), $L_2^{\mathrm{ds}}(M)$ might drop all the way to $2^4 / 2 = 8$ at $k = 4$.
- **Falsification:** Exhaustive residue-class enumeration over all $\binom{8}{4} = 70$ subsets of $\mathbb{Z}/8\mathbb{Z}$ and $\binom{9}{4} = 126$ subsets of $\mathbb{Z}/9\mathbb{Z}$ proved **unconditionally for all spans $s \ge 4$** that no binary circular word of length $8$ or $9$ covers $\{0,1\}^4$ on both strands ($L_2^{\mathrm{ds}}(M) \ge 10$, attained by `1000111` at $n = 10 < 11$).
- **Resolution at $k = 6$ (Turned into Theorem 3.7):** Small-cycle wrap-around collisions at $n = 8, 9$ prevent $2^4/2 = 8$ at $k = 4$, whereas at **$k = 6$** ($2^6/2 = 32$), four odd-span active-center masks (`100110111`, `100111011`, `101110011`, `110011011` at $s = 9, M_4 = 1$) **do achieve the exact zero-slack bound $L_2^{\mathrm{ds}}(M) = 32 = 2^6 / 2 < M_2(6) = 36$**!

---

## 2. Ruled-Out Algorithmic & Algebraic Construction Routes

### Dead End 2.1: CRT Product-Alphabet Lift $\Sigma_{2r} = \{0,1\} \times \mathbb{Z}_r$ for Asymmetric Masks via Dual $(M, M^{\mathrm{rev}})$ Single-Stranded Coverage
- **Attempt:** Writing $\Sigma_{2r} = \{0,1\} \times \mathbb{Z}_r$ with fixed-point-free involution $\overline{(b, c)} = (1 - b, c)$ yields $\operatorname{rc}(u, v) = (\operatorname{rc}(u), v^{\mathrm{rev}})$. Pairing our optimal $n_1 = 32$ binary dsDNA witness $w^*_{32}$ for $M = \texttt{100110111}$ via CRT with a coprime-length $r$-ary word $v \in \mathbb{Z}_r^{n_2}$ ($\gcd(32, n_2) = 1$, e.g. $r = 2, n_2 = 65 \implies N = 2080 < L_4(6) = 2140$, or $r = 3, n_2 = 729 \implies N = 23{,}328 = 6^6/2 < M_6(6) = 23{,}436$) would work **if** a single circular word $v$ of length $n_2 \approx r^6$ could simultaneously cover $\mathbb{Z}_r^6$ under **both** $\pi_M$ and $\pi_{M^{\mathrm{rev}}}$.
- **Obstruction:** Because $M = \texttt{100110111}$ (`{0,3,4,6,7,8}`) and $M^{\mathrm{rev}} = \texttt{111011001}$ (`{0,1,2,4,5,8}`) jointly constrain all $9$ positions of every span-$9$ window, requiring $65$ cyclic windows in $B(2, 9)$ (or $729$ in $B(3, 9)$) to simultaneously avoid collisions across *two distinct* projection maps is over-constrained and fails to cover both projections without substantial extra slack.

### Dead End 2.2: High-Temperature Random-Start Simulated Annealing on Large-$q$ Spaced Seeds
- **Attempt:** Running standard geometric-cooling SA (`T_0 = 0.75 -> 0.18`) from uniform random initial strings on $q = 4, k \in \{4, 6\}$ or $q = 2, k = 8$.
- **Obstruction:** In a nearly complete de Bruijn-like covering walk of length $N$, a single character mutation perturbs $s$ windows (and up to $2k$ strand projections); $>95\%$ of random mutations have $\Delta\text{cov} \le -1$. At $T \ge 0.45$, $\exp(-1/T) > 0.10$ melts the walk back to random birthday-coupon coverage ($\approx 1 - e^{-1} \approx 63\%$–$85\%$), whereas starting from a depth-$d$ greedy lookahead walk at cold temperatures ($T \in [0.04, 0.22]$) preserves $>97\%$ crystalline coverage and immediately discovered all four $n = 32$ ($k=6$) zero-slack witnesses and exact $L_4(4) = 142$.
