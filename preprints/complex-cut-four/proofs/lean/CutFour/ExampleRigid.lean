import CutFour.ExampleRows
import Mathlib.Tactic.Linarith

/-! The remaining pairing constraints fix all eight real parameters. -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

set_option maxHeartbeats 750000 in
/-- Two same-block equalities, the last cross-diagonal equality and two
unit-diagonal conditions give eight real linear equations. -/
theorem form_rigid (x y z w : ℂ) (hp : Paired (A * form x y z w * Aᴴ)) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have h1 := hp.2.1 0 2
  have h2 := hp.2.1 1 2
  have h3 := hp.2.2 2 0
  have h4 := hp.1 (false,2)
  have h5 := hp.1 (true,2)
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] at h1 h2 h3 h4 h5
  norm_num [A, H, form, Complex.star_def, Complex.real_smul, Complex.conj_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2 h3 h4 h5
  norm_num [Complex.ext_iff] at h1 h2 h3 h4 h5 ⊢
  ring_nf at h1 h2 h3 h4 h5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h5.1]

/-- The identity is the only supported feasible coefficient matrix. -/
theorem supported_unique (X : Four) (hh : X.IsHermitian) (hp : Paired (A * X * Aᴴ)) :
    X = 1 := by
  have he := supported_form X hh hp
  rw [he] at hp
  obtain ⟨hx, hy, hz, hw⟩ := form_rigid _ _ _ _ hp
  exact he.trans (by rw [hx, hy, hz, hw, form_zero])

end
end CutExample
