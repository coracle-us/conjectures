import Pencils.Toeplitz
import Pencils.RealThreshold

/-!
# Multilevel Toeplitz matrices below the Qian–Zhang threshold

With r = Matrix.rank T, Below m r means
r < 2(m_i + m_j) - 2 on all pairs of degrees at least two,
and r < 2(m_i + m_j + m_k) - 2 on all triples.
The conclusion has exactly rank many positive weighted projectors.
-/
noncomputable section
namespace Pencils
open scoped ComplexOrder

/-- Positive Vandermonde decomposition up to the first obstructed rank. -/
theorem toeplitz_threshold {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (T : Matrix (Grid m) (Grid m) ℂ)
    (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hr : Below m T.rank) :
    CircleAtoms m T :=
  toeplitz_of_real real_threshold m T hm hp ht hr

end Pencils
#print Pencils.Below
#print Pencils.MatrixToeplitz
#print Pencils.CircleAtoms
#print axioms Pencils.toeplitz_threshold
