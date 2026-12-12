# Original question for an independent reader

Liam Jolliffe and Stuart Martin, [On the Schaper Numbers of Partitions](https://doi.org/10.1093/qmath/haab023), *Quarterly Journal of Mathematics* 73 (2022), 127–148. See Theorem 4.1 on p. 143, Conjecture 4.2 on p. 146 and the final remark on p. 148. The [authors' preprint](https://arxiv.org/pdf/2009.07617v1) labels these Theorem 17 and Conjecture 18. The odd-prime assumption governs Section 4.

## Exact published statement of Conjecture 4.2

> Let \(\lambda\vdash n\) satisfy one of the conditions of Theorem 4.1, then \(\nu_p(\lambda)\ge 3\).

## Hypotheses spelled out in equivalent notation

Take a prime \(p>2\) and a partition \(\lambda=(\lambda_1,\ldots,\lambda_h)\) of \(n\), with all parts positive in weakly decreasing order. Index intervals below are inclusive and lie in \([1,h]\). A run of length \(p\) means \(p\) consecutive equal parts, possibly within a longer run. The alternatives in the cited theorem are as follows.

1. Three pairwise disjoint runs of length \(p\) exist. Their values may agree.
2. A window \([i,i+2p-2]\) obeys \(\lambda_i-\lambda_{i+2p-2}\le1\) and \(\lambda_{i+p-1}\ge2\). A run of length \(p\) lies wholly outside the window.
3. Some part \(k\ge2\) occurs at least \(2p\) times.
4. A contiguous sublist is \((k^p,(k-1)^p)\) for \(k\ge3\).
5. Some window \([i,i+3p-3]\) obeys \(\lambda_i-\lambda_{i+3p-3}\le2\), \(\lambda_{i+2p-2}\ge2\), and contains a run of length \(p\) with value at least 3.

The last remark singles out \((5^a,4^b,3^c)\) with nonnegative \(a,b,c\), \(a+b+c=3p-2\), \(a,b<p\). Zero multiplicities are omitted. Ask for the same conclusion for this family separately.

## Meaning of the conclusion

Take the integral permutation lattice with row tabloids orthonormal. A tabloid forgets the order within each row, retaining the row of every label. For each tableau, sum its row tabloids under all permutations within columns, weighted by the sign. The integral Specht lattice \(S\) is the span of these polytabloids. Define
\[
S_i=\{x\in S:\langle x,y\rangle\in p^i\mathbb Z\text{ for all }y\in S\}.
\]
Write \(\bar S_i\) for the image under reduction modulo \(p\) in the tabloid space. The Schaper number is the least \(i\) with \(\bar S_i/\bar S_{i+1}\ne0\). The question asks for vanishing at \(i=0,1,2\). The direction from a Schaper number at least three to the five alternatives is the authors' Theorem 4.1 and is outside the question.

