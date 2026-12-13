import Pencils.ToeplitzAtoms

/-!
# From the real multihankel theorem to the complex multilevel Toeplitz theorem

The lift, rank preservation and transfer of atoms hold with zero degrees
as well. The final positive-degree hypothesis comes from the supplied
real theorem.
-/
noncomputable section
namespace Pencils
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem toeplitz_of_real
    (hreal : ∀ (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ),
      (∀ i, 1 ≤ m i) → M.PosSemidef → MatrixHankel m M → Below m M.rank → RealAtoms m M)
    (m : ι → ℕ) (T : Matrix (Grid m) (Grid m) ℂ)
    (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hr : Below m T.rank) :
    CircleAtoms m T := by
  obtain ⟨R,hp',hh,he,hT⟩ := Cayley.pullback ht hp
  exact Cayley.transfer_atoms hT he (hreal m R hm hp' hh (he.symm ▸ hr))

end Pencils
