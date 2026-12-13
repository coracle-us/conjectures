import CutFour.Sos
import CutFour.Example
import CutFour.ContactSharp
import CutFour.FlatHomogeneous
import CutFour.Disks
import CutFour.Three
import CutFour.Box

/-!
# The continuous complex cut body on four labels

* CutFour.conjecture_one and CutFour.lift_iff give the equality in the
  six-monomial order of Sinjorgo, Sotirov and Anjos, equation (38).
* CutFour.minimum_sos gives sparse dual optimality in the paired order.
* CutExample.rank_four_extreme and CutExample.different_lifts separate
  the lift from its projection.
* CutFlat.counterexample, CutFlat.least_length and CutFlat.least_extension_rank
  give a rank-three example with cost four in both phase count and extension rank.
* CutTorus.membership eliminates all auxiliary variables by one real inequality.
* CutTorus.four_iff gives four terms. Theorems rank_three_test and
  length_three_iff decide rank-three membership and length via residual signs.
* CutTorus.exact_interval proves the sharp universal visibility sqrt(3)/2.
  Theorems tetra_equiv, classified and sharp_pair_iff give input and
  support rigidity. CutTorus.optimal_domination proves the hollow ratio.
* CutTorus.half_completion, half_mem, product_mem and sharp_box give
  the exact entrywise threshold and the Hadamard-product condition.
-/

