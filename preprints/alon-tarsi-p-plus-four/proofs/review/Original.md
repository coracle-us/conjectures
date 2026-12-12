# The extended Alon–Tarsi question

## Original statement

Paolo Zappa proposed the extension in [Advances in Applied Mathematics 19 (1997), 31–44, Section 1.2](https://doi.org/10.1006/aama.1996.0522). The precise statement in [Arthur Drisko, Electronic Journal of Combinatorics 5 (1998), R28, Conjecture 2, p. 2](https://www.sfu.ca/~goddyn/Courses/800/Resources/Nullstellensatz/DriskoKnTwiceAPrime.pdf#page=2) reads

> For every positive integer \(n\), \(AT(n)\ne 0\).

This quotation is from Drisko’s restatement. [Nils Juenemann, Conjecture 1.1, p. 1](https://hexagonmath.org/pdf/2612.00953v1#page=1) gives the same statement. Only the conjecture and its normalization are relevant here. The validity of historical doubling arguments is a separate matter.

A Latin square \(L\) of order \(n\) has \(n\) rows, \(n\) columns and \(n\) symbols, each symbol appearing exactly once per row and once per column. Its sign is the product of the signs of the \(n\) rows and \(n\) columns, each read as a permutation. Even squares have sign \(+1\), odd squares have sign \(-1\).

Fix a single symbol. Let \(E_0(n)\) and \(O_0(n)\) count the even and odd squares, respectively, in which every diagonal entry equals that symbol. In Drisko’s equation (1),

\[
 AT(n)=\frac{E_0(n)-O_0(n)}{(n-1)!}.
\]

Equivalently, label the rows, columns and symbols by \(0,\ldots,n-1\), fix the diagonal to \(0\), require \(L(0,j)=j\) for every column, and sum signs. There is no first-column constraint.

## Scope for review

[Juenemann, Section 5.3, p. 11](https://hexagonmath.org/pdf/2612.00953v1#page=11) lists five odd composite orders below 100 outside the results discussed there. The question for this review is whether \(AT(n)\ne0\) at **each** of \(51,57,65,77,93\). No other order is part of the requested five-instance claim.

The classical even-order problem concerns all Latin squares at even orders. At odd orders above one, the signed sum over all Latin squares is zero.
