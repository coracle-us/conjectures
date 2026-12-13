import Pencils.SubtractTransfer
import Pencils.SubtractThreshold

/-! Lower bounds on the number of summands in every positive representation. -/
noncomputable section
namespace Pencils
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ} {n : ℕ}

theorem CircleTerms.rank_le (h : CircleTerms m T n) : T.rank ≤ n := by
  obtain ⟨_,_,_,_,he⟩ := h
  exact minimum_length he

theorem RealTerms.rank_le (h : RealTerms m R n) : R.rank ≤ n := by
  rw [← Cayley.forward_rank R]
  exact (Cayley.forward_terms h).rank_le

end Pencils
