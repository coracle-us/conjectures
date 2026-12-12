# Two pairings one can compute by hand

In both tests take \(p=3\) and fill \(s\) left to right by rows. Specify \(t\) by moving each label within its own row. Write \(M_{ij}\) for the number of labels that move from column \(i\) to column \(j\). The pairing equals the relative sign times \(\prod M_{ij}!\) times the corresponding coefficient of the product of leading determinants. The argument on page 2 of the paper verifies this rule.

## At the lower side

Use \((5,5,4,4,3,3,3)\) and reverse each row. The table consists of the three antidiagonals \(i+j=4,5,6\) with entries \(3,2,2\), respectively. For a 3-row permutation the sum of all \(i+j\) must be 12, so all three indices lie on \(i+j=4\). After exhausting this antidiagonal the same argument applies at widths 4 and 5. There is only one term. Its sign agrees with the reversal sign, giving
\[
  \langle e_s,e_t\rangle=6^3 2^9=110592=3^3\cdot2^{12}.
\]

## At the higher side

Use \((5,3,3,3,3,3,3)\). Leave the first row fixed. On the six smaller rows take the identity and both 3-cycles, each twice. The relative sign is positive. In the leading 3-by-3 block the diagonal entries are 3 and the off-diagonals are 2. The last two diagonal entries are 1, and all other entries are zero.

The long row must fix positions 4 and 5. We now choose seven permutations of three letters. Comparing the two orientations at any off-diagonal pair forces the two 3-cycles to occur equally often. All transpositions must then occur equally often too. If each transposition occurs \(j\) times, the identity occurs \(3-j\) times and each cycle \(2-j\) times. The signed coefficient is
\[
 \sum_{j=0}^2\frac{(-1)^j 7!}{(3-j)!(2-j)!^2(j!)^3}
 = 210-2520+630=-1680 .
\]
Multiplying by \(6^3 2^6\) gives \(-23224320=-3^4\cdot286720\).

These pairings bound the respective integral depths from above. The universal lower bounds and the comparison with the reduced layers require separate arguments. The integer enumeration in `python3 -B experiments/pairs.py` checks both evaluations directly by consuming a target table row by row.

