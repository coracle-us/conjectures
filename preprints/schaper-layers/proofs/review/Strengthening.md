# Separate question for blind review

Use the same lattices, forms and filtration as in Section 1 of [Jolliffe and Martin](https://doi.org/10.1093/qmath/haab023). Their last remark (p. 148) asks for a lower bound of three. The following exact threshold is an additional assertion of this draft.

For every odd prime \(p\), let \(a,b,c\) be nonnegative integers with \(a,b<p\) and \(a+b+c=3p-2\), and put \(\lambda=(5^a,4^b,3^c)\). Then \(c\ge p\). Define
\[
d = \begin{cases}3,&c<2p,\\4,&c\ge 2p.\end{cases}
\]
Prove or refute both assertions.

1. The largest \(h\) for which all integral polytabloid pairings are divisible by \(p^h\) equals \(d\).
2. The Schaper number \(\nu_p(\lambda)\) itself equals \(d\), using \(\bar S_i/\bar S_{i+1}\) to define the first nonzero layer.

The Lean sheet is `ExactQuestion.lean`. It extends `Question.lean` by definitions alone. The latter defines the filtration in the space of row records.
