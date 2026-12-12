# Order four · proof and verification map

[Article](main.pdf) · [LaTeX](main.tex) · [Zenodo version](https://doi.org/10.5281/zenodo.25108864)

**Claim.** For nonnegative real $4\times4$ matrices $A$ with line sums one, put $J=\mathbf1\mathbf1^T/4$, $X_t=J+t(A-J)$, $f(t)=\operatorname{per}X_t$ and $D(A)=16\operatorname{per}A-\sigma_3(A)$. Here $\sigma_k$ is the sum of all order-$k$ subpermanents. Then $D(A)\ge0$. It vanishes exactly at $J$ and the 72 midpoints of permutation matrices differing by a four-cycle. Every nonconstant $f$ increases strictly on $[0,1]$.

## 1. Reduction to finitely many cones

**1.1. Homogenization.** On the nonnegative cone with common line sum $w$, set $H(X)=16\operatorname{per}X-w\sigma_3(X)$. If $w=0$ then $X=0$. Otherwise $H(X)=w^4D(X/w)$.

**1.2. Admissibility.** A nonempty set of positions $F$ is admissible if it is the union of its supported permutations. A nonzero matrix in the cone has admissible support. By counting line sums, every set of rows has at least as many neighbors. Subtract a positive multiple of a supported perfect matching until one entry vanishes. Repeat to decompose the matrix. Conversely the sum $V_F$ of the supported permutations has support $F$ for every admissible mask.

**1.3. Cover.** Given $X$ with support $F$, subtract $V_F$ times the least ratio of corresponding positive entries. The remainder stays on the cone with smaller support. Induct and insert missing levels with coefficient zero. Thus every point belongs to the cone of some maximal flag of admissible supports. This uses 1.2.

**1.4. Symmetry.** Independent permutations of the row and column labels and transposition preserve $H$. Normalize the bottom matching to the identity. Its 48 symmetries act on immediate successors. Choosing the least mask at each step up to the symmetries fixing the entire prefix gives exactly one representative per orbit. Minimal supersets can be found either by testing inclusions or by adjoining a single new matching and taking minimal results. Every strictly larger admissible set contains such a matching.

## 2. A certificate on a single cone

**2.1. Expansion.** For a list of ten generating rays $v_i$, form
\[
 C_{abcd}=\sum_{E\subseteq[4]}(-1)^{4-|E|}H\!\left(\sum_{h\in E} v_{i_h}\right),
 \qquad (i_1,i_2,i_3,i_4)=(a,b,c,d).
\]
Inclusion and exclusion keep exactly the terms using all four labeled slots. Thus $C$ is symmetric multilinear in its arguments. In $H(\sum t_i v_i)$ each weakly increasing tuple of multiplicities $m_i$ has coefficient $C_{abcd}/\prod m_i!$ on $\prod t_i^{m_i}$.

**2.2. Terminal condition.** If all 715 entries are nonnegative, the whole cone is certified. At equality only zero diagonal rays can have positive multipliers. A strictly positive $C_{iijj}$ on each pair of distinct diagonal zeros forces at most one positive multiplier. Conversely a diagonal zero gives a zero ray, since $C_{iiii}=24H(v_i)$.

**2.3. Subdivision.** For a negative minimum select its first occurrence in lexicographic order. Use the least two distinct indices $i,j$ in that tuple. Replace either $v_i$ or $v_j$ by $v_i+v_j$ to give two children. A point belongs to the first child if $t_i\le t_j$ and to the second if $t_j\le t_i$. Expand each affected slot by multilinearity. Reject a negative diagonal or an unresolved cone at the prescribed depth.

## 3. Finite check of the hypotheses

**3.1. Enumeration.** Test the $2^{16}-1$ nonempty masks against all 24 permutation matrices. There are 7,443 admissible sets. Maximal chains have ten levels. There are 37,656,576 flags and 1,569,024 starting at the identity. The 32,688 representatives have trivial terminal stabilizer. In addition to the orbit count, the Python program marks every normalized flag by rank, rejecting duplicates and omissions.

**3.2. Subdivision.** For each representative run 2.1–2.3. Test each original ray for zero and track unchanged zero generators through the splits. At every terminal cone test exact agreement with the diagonal zeros and the mixed condition in 2.2. The numbers of splits at depths 0 through 5 are $(6744,3264,1512,624,168,0)$. The leaf counts are $(25944,10224,5016,2400,1080,336)$. There are 36,192 leaves with one zero and 8,808 with two. The least mixed entry for a pair of zeros is 4,608.

**3.3. Trust boundary.** [C++20](verify_flags.cpp) evaluates the differences by a two-row permanent expansion. Each initial entry has absolute bound $16\cdot480\cdot96^4<2^{40}$. Five update steps multiply the bound by at most $16^5$, giving a strict bound of $2^{60}$. [Python](audit/verify_flags.py) assigns labels directly to matchings and uses unbounded integers. [The sign check](audit/sign_crosscheck.py) shares the Python flag generation, compares all 714,411 initial entries after caching, and recomputes every child on the changed rays. See Section 5 of the article for the underlying identities.

**3.4. Conclusion.** By 1–3.3 the form $H$ is nonnegative. The zero rays are precisely the full-support ray and those with eight positions and two supported permutations. For the latter the relative permutation has no fixed point. Two disjoint transpositions would give four supported permutations. A four-cycle yields just two, by the alternating-cycle description. Thus the number of unordered pairs is $24\cdot6/2=72$. This proves Theorem 1, including the converse, after normalization by 1.1.

## 4. Strictness and equality

**4.1. Endpoints.** Differentiate the sum over matchings. At $t=1$ each matching contributes four times to the positive term. Each three-edge matching has one completion, weighted by $1/4$ in the negative term. Hence $4f'(1)=D(A)$. Moreover $4tf'(t)=D(X_t)$ by composition. For $0<t<1$ and $A\ne J$, $X_t$ is positive and nonuniform, so 3.4 gives strict positivity. The mean value theorem gives strict increase on the closed interval.

**4.2. Quantitative bound.** Let $S=\sum (A_{ij}-1/4)^2$ and $T=\sum (A_{ij}-1/4)^3$. Centering and canceling singleton blocks in the matching sum gives $f'(t)-t^3f'(1)=t(1-t)[(1+t)S/8+tT/2]$. The three-square identity in Section 2 of the article gives $T\ge-S/6$ and therefore
\[
 f'(t)\ \ge\ t^3D(A)/4+t(1-t)(3+t)S/24 .
\]
At interior $t$, equality in this last estimate is equivalent to equality row by row in the cubic bound. Every row is then uniform or has three entries $1/3$ and one zero. Column sums require that the number of uniform rows be divisible by four. This gives exactly $J$ and $(4J-P)/3$. This equality test concerns the estimate. The zero endpoint derivative in 4.1 has the separate classification in 3.4.

**4.3. Formal scope.** In the extracted archive, `formal/Conjectures/MincProblem8/FlagReduction.lean` proves the analytic reduction, the two-ray cover and abstract terminal criteria. The theorem `flag_order4_of_endpoint` explicitly assumes the endpoint inequality and classification. `Quantitative.lean` proves the expansion and derivative bound, a sharpness example and strict increase given the single endpoint inequality at $A$. The finite cover and table verification in Section 3, and the classification of every equality case in the quantitative bound, are established outside Lean.
