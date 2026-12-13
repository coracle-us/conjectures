# A common divisor for integer matrices

These are newly formulated questions. Read the word definition in [Original.md](Original.md) independently of any solution. Use \(0^0=1\) for integer powers.

For integers \(t\ge0,\ u\ge1\), put
\[
 g(t,u)=\gcd_{1\le j\le u}\binom{t+j}{j}.
\]
Let \(K\) be the \((-1)^u\)-multiple of the adjacency matrix on the \(u\)-subsets of a set of size \(t+2u\), with an edge between two subsets exactly when they are disjoint. An entry is either 0 or \((-1)^u\). Does the gcd of all entries of \(K^{m+1}-K^m\) equal \(g(t,u)^m\) for every \(m\ge0\)?

For the signed word matrix \(T\) in [Original.md](Original.md), take \(t\ge1,\ a\ge2,\ m\ge0\). Let \(c_m\) be the gcd of all entries of \(T^{m+1}-T^m\). Decide both statements.

- \(g(t,t)^{\max(0,m+2-a)}\mid c_m\mid g(t,t)^m\).
- For every prime \(p\), \(p\mid c_m\) if and only if \(m+1\ge a\) and \(t+1\) is a power of \(p\).

## Translation check

In `ContentQuestion.lean` a subset is represented by its binary indicator. The letter 1 indicates membership. `rung D t r m` uses \(r\) for \(u\). Review universal divisibility through the action on arbitrary integer functions and the quantification over labelled sets of a given cardinality. For any finite integer matrix, stating that \(D\) divides all entries exactly when \(D\mid g^m\) for every integer \(D\) is an alternative definition of the claimed gcd. The signed word definitions are in `Statement.lean`. No exterior or irreducibility hypothesis is intended.
