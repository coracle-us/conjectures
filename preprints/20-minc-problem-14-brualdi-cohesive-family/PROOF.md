# Proof map for Permanent minimization on Brualdi's family of faces

This numbered argument identifies the dependencies and the checks for [the full proof](main.pdf). Equation numbers refer to the article.

## 1. Statement and candidate

**1.1.** Fix \(n=m+1\ge4\). Write \(P=J_n/n,\ \alpha_n=n!/n^n\), and let \(d_j\) count derangements. Put
\[
 D=m d_m+(m-1)d_{m-1},\quad t=(m-1)d_{m-1}/D,\quad
 a=d_m/D,\quad b=(d_m+d_{m-1})/D,\qquad
 X_*=\begin{pmatrix}t&a\mathbf 1^T\\ a\mathbf 1&b(J_m-I_m)\end{pmatrix}.
\]
For every doubly stochastic \(X\) with \(X_{ii}=0\) for \(i=1,\ldots,m\), prove
\[
 \operatorname{per}X-d_m b^m\ \ge\
 \frac{\alpha_n}{50}\min\{\|X-X_*\|_F^2,1/(24m)\}.
\]

**1.2.** The line sums are one, and all allowed entries are positive by (1). On the invariant line \(X(u)\), count permutations fixing and moving 0 separately. Equation (4) gives the value \(p_*=d_m b^m\) at \(t\). Its derivative (5) vanishes there. The three orbits of allowed entries under the tail permutations and transposition give a zero first variation on the entire tangent space by the line sums. This last step is essential when competitors have no symmetry.

**1.3.** Set \(R_n,\widehat R_n\) as in (7). We have \(R_n\le\widehat R_n\). Steps 2–3 bound the exterior of the sphere of radius \(R_n\) about \(P\) on the full polytope. Step 4 bounds the portion of the prescribed face in the ball of radius \(\widehat R_n\).

## 2. From the sphere to the exterior

**2.1.** With two rows free, the permanent is a symmetric bilinear form \(B(x,y)\). For nonnegative rows and nonnegative fixed data, the Alexandrov–Fenchel inequality gives \(B(x,x)B(y,y)\le B(x,y)^2\) by Lemma 2.1. The Lean proof includes a quadratic-form induction and the positive equality case.

**2.2.** Suppose a strict lower bound on the sphere fails in its exterior. Compactness gives a minimizer closest to \(P\) among exterior minimizers. It lies strictly outside and hence is a local minimum on the entire polytope. Its value \(p\) is positive by Hall's theorem. Two rows from different support components would have zero repeated-row permanents, so mixing them by (8)–(9) would lower the value. Hence the support is connected.

**2.3.** For cofactors \(c_{ij}\), the perturbation \(V_{ij}=X_{ij}(c_{ij}-p)\) has zero margins. Both signs of a sufficiently small perturbation are feasible. Its first variation is a sum of nonnegative terms \(X_{ij}(c_{ij}-p)^2\), so every supported cofactor equals \(p\). Each missing edge closes an even cycle through the support. The one-sided variation along that cycle gives \(c_{ij}\ge p\).

**2.4.** Each repeated-row permanent is now at least \(p\). By 2.1 both equal \(p\). A sufficiently small mixing of two unequal rows preserves the permanent, stays outside the sphere, and decreases the squared radius by \(2h(1-h)\|x-y\|^2\). This contradicts 2.2 and proves Lemma 2.2.

**2.5.** The same argument at any local minimum makes small mixtures local minima. At a positive local minimum the equality case in 2.1 forces identical rows. At a boundary minimum successively mix a row containing a zero with a row positive in the same column. Taking small steps strictly below one half preserves a pair of unequal rows at each step and decreases the number of zeros. This would yield a positive nonuniform local minimum. Thus \(P\) is the sole local minimum.

**2.6.** A separation of a closed sublevel would give a local minimum in each compact part. Nested unions give the strict sublevels. For any \(X\ne P\), take a nearby point of smaller permanent on the same side of a prescribed intermediate continuous level. Its closed sublevel contains \(P\), so it meets the level. Apply this to the Frobenius distance at a minimizer on the larger sphere. This proves Corollary 2.4.

## 3. The sphere bound on the full polytope

**3.1.** For \(X=P+R_n Z\), the margins of \(Z\) vanish and \(\|Z\|_F=1\). Expand by matching degree as in (10). The two-value extremum argument, polarization and partition expansion in §3 give the tail bounds (11)–(12). The identities through degree four give (13). All comparisons in this step are for \(G=(\operatorname{per}X-p_*)/\alpha_n\).

**3.2.** For orders 4–21, take the integer weighted squares (17) with nonnegative weights from entries of \(X\). Apply Lemma 4.1, subtract the expanded squares, and bound every residual graph coefficient by its absolute value times the corresponding moment bound. Deduct the tail from degree seven onward. By (18) and Table 1 the lower bound exceeds \(1/2000\), sufficient because \(m\ge3\). The eighteen inputs are in [certs](certs/). [Signed permutations](verify/outer.py) and [set partitions](audit/independent_outer.py) implement the two independent calculations.

**3.3.** For orders 22–59, entrywise nonnegativity bounds the cubic loss in (14). Evaluate the tail by integer recurrence and rational upper square roots as in §4.1. The minimum lower bound exceeds \(45/10^6>1/(1200m)\).

**3.4.** For orders at least 60, Cauchy's estimate and (15) control degrees at least 20. The remaining losses per squared radius are bounded at order 60 in (16). The derangement ratio bound in §4.2 completes \(G>1/(1200m)\). This proves Proposition 1.2. By 2.4 the same bound holds throughout the exterior.

## 4. Inside the ball on the prescribed face

**4.1.** Project \(P\) orthogonally onto the affine hull of the face. Equations (19)–(20) bound \(s=\|X-X_*\|_F\) and the norm of \(X_*-P\). Expand in \(\Delta=X-X_*\) as in (21). The degree-one term vanishes by 1.2.

**4.2.** Through order 20, distinguish one tangent factor and project the other slots to the zero-sum subspace. The projected Gram matrix and the Frobenius bound (22)–(24) give degree-\(k\) losses \(M_k s^k\) for \(k\ge3\). Five edge relations determine each relevant quadratic form by (25)–(27). Equations (28)–(29) evaluate the five entries by complementary permanents and subset counts. The [orbit calculation](verify/inner_unified.py) and [incidence calculation](audit/verify_inner.py) give the comparisons in (30) and Table 1.

**4.3.** At order four, split at \(s=1/5\). For the larger range the projection forces the absolute component in the constant-tail unit direction to exceed \(7s/10\). Its better quadratic quotient absorbs the loss, as computed at the end of §5. This handles the case where the unrefined estimate would be insufficient.

**4.4.** From order 21 onward, \(X_*-P\) acts by two scalars on the zero-sum space. The projected tensors of §6 yield (31)–(34), a uniform summable bound for the higher terms. The retained quadratic is at least \(s^2/2\) in units of \(\alpha_n\) and the loss is less than \(12s^2/25\) for \(s>0\). Thus \(G\ge s^2/50\) throughout the ball, including \(s=0\). This proves Proposition 1.3.

## 5. Conclusion and verification boundary

**5.1.** Steps 1.3, 3.4 and 4.4 cover the face. Since \(1/1200=1/(50\cdot24)\), the claimed bound follows. Equality with the minimum requires \(X=X_*\). The entries in 1.2 prove cohesion.

**5.2.** The supplement's Lean development checks the structural steps including the single-sphere argument and sublevel results. Theorems `XStar_gain_of_single_sphere` and `XStar_unique_of_single_sphere_gain` take the two comparison estimates as hypotheses. Steps 3 and 4 require the written proofs and exact arithmetic. The older auxiliary result `min_x00_pos_of_conj44` has an additional hypothesis and is unused by this proof. See [the verification instructions](README.md).
