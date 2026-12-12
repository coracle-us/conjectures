# Mathematical statement for independent review

This is a new question formulated here after E. Ercan, [Theorem 13](https://arxiv.org/pdf/2612.11136v1#page=14). The cited theorem establishes eventual constancy. The claims below are proposed refinements. No quotation of an open conjecture is intended.

What is the exact stable common divisor of the signed edge-coloring counts of labeled regular bipartite multigraphs, and at which width does it first occur?

Use the following arithmetic form. For \(r,m\ge0\), an \(m\times m\) table \(M\) of nonnegative integers, and a generic \(m\times m\) matrix \(X\), let
\[
 F_r(M)=\prod_{i,j}(M_{ij}!)\ \cdot [X^M]\det(X)^r,\qquad
 G_r(m)=\gcd_M |F_r(M)|.
\]
Take the empty determinant and empty products to equal 1. The normalized graph gcd is \(G_r(m)/r!\) at positive widths. Fix a prime \(p\), let \(e(r,m)=v_p(G_r(m))\), \(f(i)=v_p(i!)\), \(t=p-1\), \(x_+=\max(0,x)\), and define
\[
 R(n,k)=\sum_{j=0}^{k-1}v_p(n+j),\quad
 \mu(n,k)=\sum_{h=1}^{n}\big(\lfloor(n+k-1)/p^h\rfloor-(k-1)\big)_+
 \quad(n,k\ge1).
\]
Also \(R(n,0)=0\). Define
\[
 U_p(r)=\sum_{i=0}^{r-1} R(i+1,\lfloor i/t\rfloor),\quad
 W_p(i)=i+f(\lfloor i/t\rfloor).
\]
Check these claims.

1. For \(n\ge1,\ m\ge0\), \(e(n,m+1)\) is at least the minimum of \(R(n,m+1)+e(n-1,m+1)\) and the following numbers, one per \(1\le k\le m\),
   \[
     \mu(n,k)+\max\{e(n,m), R(n,k)+e(n-1,m)\}.
   \]
2. For \(m\ge1\), \(e(r,m)\ge\min\{U_p(r), f(r)+m-1\}\).
3. For \(m\ge1\) some table with every row and column sum \(r\) has \(p^{U_p(r)+1}\nmid F_r(M)\).
4. For \(m>(r-1)^2\), \(e(r,m)\ge U_p(r)\). At \(r=0\) read subtraction here as truncated.
5. \(U_p(r)\le\binom r2\), with equality at \(p=2\).
6. At all widths, \(e(r,m)\ge U_p(r)-\sum_{i=0}^{r-1}(W_p(i)-m)_+\).
7. For \(r,m\ge1\), equality \(e(r,m)=U_p(r)\) requires \(m\ge a+f(a)\), where \(a=\lfloor(r-1)/t\rfloor\).
8. For \(r,m\ge1\), one has
   \[
     G_r(m)=\prod_{p\ {\rm prime},\,p\le r}p^{U_p(r)}
       \quad\Longleftrightarrow\quad
     m\ge (r-1)+v_2((r-1)!).
   \]

For statement 8 the primewise formulation is equivalent since \(F_r(rI)=(r!)^m\) and \(U_p(r)=0\) for \(p>r\). No statement is made about a particular square Latin coefficient.

