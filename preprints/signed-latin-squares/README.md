# Determinant content and signed Latin squares

This supplement gives formal proofs for four results. At order 124 the proofs bound the prime powers that must divide the signed sum and reduce further questions to finite tests. **Whether the sum is nonzero at order 124 remains open in this work.**

Jon McBee directed the investigation. OpenAI Codex contributed extensively to the mathematics, Lean proofs, checks and writing. The text is primarily AI-generated. No human verification, peer review or priority determination is claimed.

## Results and entry points

For $n>0$, use Latin squares on $0,\ldots,n-1$ with the first row in order and every diagonal entry zero. The weight of a square is the product of the signs of all rows and all columns. Let $AT(n)$ be the sum of the weights.

| Question | Statement | Proof |
|---|---|---|
| How large is the common divisor of the factorial-weighted coefficients of a determinant power? | [Ladder](lean/Ladder/Statement.lean) | [All widths and packed digits](lean/Ladder/Result.lean) |
| Can one boundary pattern recover the first candidate digit at $2p+2$? | [Pivot](lean/Pivot/Statement.lean) and [Crossing](lean/Crossing/Statement.lean) | [Vanishing and the mixed count](lean/Crossing/Result.lean) |
| What divisibility is forced at each order? | [Universal](lean/Universal/Statement.lean) | [All orders](lean/Universal/Result.lean) |
| How many more digits can a short Taylor interval recover? | [Crest](lean/Crest/Statement.lean) | [Recovery](lean/Crest/Result.lean) and [order 124](lean/Crest/Sample.lean) |

### Determinant content

Let $X$ be a generic square matrix of size $m>0$, and $r\ge 0$. For each exponent table $D$, multiply the coefficient of $X^D$ in $\det(X)^r$ by $\prod_{i,j}D_{ij}!$. The gcd of all the resulting integers equals

$$
\gcd_{\substack{a_0+\cdots+a_m=r\\a_j\ge0}}
\prod_{j=0}^{m-1}(a_j!)^{m-j}
\frac{(r+j)!}{(a_0+\cdots+a_j+j)!}.
$$

For any prime $p$ it suffices to test powers of $p$ on tuples with $a_0=0$ and the following digit rule. At every base-$p$ position, a nonzero digit of $a_{j+1}$ requires the digit of $a_j$ in that position to be $p-1$ whenever $1\le j<m$. This controls the whole coefficient family. An individual coefficient can vanish.

### A mixed boundary at order $2p+2$

Take a prime $p\ge5$. In a square labelled $0,\ldots,2p$, place $p-2$ marks in every row and column. Add four ordered, pairwise disjoint perfect matchings between the nonzero row and column labels, avoiding all the marks. A filling contributes the product of the matching signs.

Leave $(0,0)$ and $(0,1)$ blank, mark $(1,0)$ and put a matching edge at $(1,1)$. In row 1 beyond column 1, put the remaining matching cells first, in any color order, then marks, then blanks. Impose the same order in column 1 below row 1. Call the signed count $U$. The alternative count with $(0,1)$ marked vanishes modulo $p$. For the specified blank cell,

$$
p^3\mid AT(2p+2),\qquad U\equiv-18\,\frac{AT(2p+2)}{p^3}\pmod p.
$$

The case $p=61$ gives a test at order 124. The proof does not evaluate that count.

### The all-order bound and further digits

Fix a prime $p\ge 5$ and a positive order $n$. For $1\le w<n$, put

$$
h_w=\min(w,\max(0,n-1-(p-1)w)),\quad
H=\sum_w h_w,\quad B=\sum_w h_w v_p(w).
$$

The loss $\ell$ is 2 at $n=2p,3p$, 1 at $n=p,p+1,2p+1,4p$, and 0 elsewhere. Then $p^{\max(0,H+B+v_p(n)-\ell)}$ divides $AT(n)$.

Let $j_n(T)$ be the generating polynomial for permutations of the arcs of the complete loopless directed graph on $n$ labels which send each arc to an arc starting where it ends. Each permutation contributes $T$ raised to its number of cycles. Let $c_i$ be the coefficient of $Y^i$ in $j_n(1-n+Y)$ and $V=v_p(n!)$. Put

$$
P(W)=\prod_w(W-w)^{h_w},\qquad
A(W)=\sum_{i=H}^{H+t-1}p^i c_i W^i.
$$

Let $R$ be the polynomial quotient of $A$ by the monic polynomial $P$, discarding the remainder. For positive $t$ satisfying the [admissibility condition](lean/Crest/Statement.lean), the recovery congruence is

$$
(n-1)!(-1)^{\binom n2}AT(n)\equiv P(0)R(0)\pmod{p^{V+H+B+t}}.
$$

One sufficient condition is $n>4p$ and $p(t+9)<2n$. A second test admits $p=5,n=124,t=59$. Here $H=378$, $B=99$ and $V=28$. Thus $5^{477}$ divides $AT(124)$, and coefficients of degrees 378 through 436 give the next 59 digits after that forced factor is removed.

For context see [Goel, Theorem C](https://hexagonmath.org/pdf/2611.01164v1#page=4), [Juenemann on circuit polynomials](https://hexagonmath.org/pdf/2611.01286v1#page=9), [Juenemann on rotations](https://hexagonmath.org/pdf/2612.00953v1#page=3) and [Ercan, Proposition 7.1](https://arxiv.org/pdf/2612.11180v1#page=34).

## Reproduce the checks

From this directory, with Lean 4.34.0 and Lake installed, run the following in a fresh checkout. Dependency retrieval requires network access or a populated package cache. The two full kernel replays can take substantial time.

~~~sh
set -eu
cd lean
export LEAN_NUM_THREADS=3
lake exe cache get
lake build Crest Crossing
lake env lean CheckCrest.lean
lake env lean CheckCrossing.lean
lake env leanchecker -v --fresh Crest
lake env leanchecker -v --fresh Crossing
~~~

The original projects were built and replayed independently. Their reports cover 1,144 and 556 axiom checks respectively, with overlaps. Every reported dependency belongs to the set of propext, Classical.choice and Quot.sound. This supplement shares identical dependencies, combines the two Lake configurations, renames the two axiom-report files and edits one heading comment. No mathematical declaration was changed. The combined directory was checked against the original sources. The separate project replays provide the verification evidence.

See [licenses](LICENSES.md) and [upstream attribution](lean/NOTICE).
