# Consecutive powers of a signed word matrix

This question is independently formulated for this investigation. The notation and indexing are fixed here. The exterior-algebra questions are separate.

Fix a prime \(p\), integers \(a\ge2\), \(t\ge1\), and a finite set \(I\) of size \(t\binom{a+1}{2}\). Use the set of all words \(x:I\to\{0,\ldots,a-1\}\) in which \(i\) occurs \((a-i)t\) times. The rows and columns of a square integer matrix \(T\) are indexed by these words. Set
\[
 T_{xy} =
 \begin{cases}
 (-1)^{t\binom a2}, & y(s)=x(s)-1\text{ whenever } x(s)>0,\\
 0, &\text{otherwise}.
 \end{cases}
\]
The test is required at every position. The matrix is unweighted apart from its displayed sign. Powers act on column functions by multiplication on the left. Entrywise divisibility uses the whole labelled matrix.

Decide whether the following three conditions are equivalent for all such \(a,t,p\).

1. \(t+1\) is a power of \(p\).
2. For every integer \(m\ge0\), every entry of \(T^{m+1}-T^m\) is divisible by \(p^{\max(0,m+2-a)}\).
3. For every integer \(d\ge0\) there is at least one \(m\ge0\) for which every entry of \(T^{m+1}-T^m\) is divisible by \(p^d\).

When condition 1 holds, is it also true, allowing \(a=1\), that \(T^{m+1}\equiv T^m\pmod p\) if and only if \(m\ge a-1\)?

For condition 3 a single time suffices since further multiplication preserves divisibility. Thus it is equivalent to convergence of the powers over the \(p\)-adic integers.

## Blind review

First assess the mathematics. Separately inspect `Statement.lean` for mismatch in the rank range, normalization, truncation, quantifiers and state space. The Boolean comparisons are on natural numbers. `Fin a` uses symbols from 0 to \(a-1\). Decide whether extending functions by arbitrary values on invalid words changes the test. No assertion about classical Alon–Tarsi nonvanishing is included.
