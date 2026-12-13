import CutFour.ExampleModel

/-! Four explicit unit-phase projectors average to the projected block. -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

def sign (b : Bool) : ℂ := if b then 1 else -1

/-- Two independently chosen signs yield the four phase vectors. -/
def vertex (r : Bool × Bool) : Fin 4 → ℂ :=
  let p := sign r.1
  let q := sign r.2
  ![1, p, (1 + p + q - p * q) / 2, Complex.I * q]

def projector (r : Bool × Bool) : Four := Matrix.vecMulVec (vertex r) (star (vertex r))

theorem vertex_unit (r : Bool × Bool) (i : Fin 4) : ‖vertex r i‖ = 1 := by
  rcases r with ⟨p,q⟩
  cases p <;> cases q <;> fin_cases i <;>
    norm_num [vertex, sign, Matrix.cons_val_two, Matrix.cons_val_three, Complex.norm_I]

theorem projector_mem (r : Bool × Bool) : projector r ∈ ordinaryAtoms 4 :=
  ⟨vertex r, vertex_unit r, rfl⟩

set_option maxHeartbeats 500000 in
/-- All entries of the mixture are verified in exact complex arithmetic. -/
theorem projection_mix : projection = ∑ r : Bool × Bool, (1 / 4 : ℝ) • projector r := by
  ext i j : 1
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
    projector, Matrix.vecMulVec_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [projection, pick, T_formula, Matrix.mul_apply, H, Fin.sum_univ_four, Complex.star_def,
      Complex.real_smul, Complex.I_mul_I, Complex.conj_ofNat, Matrix.cons_val_two,
      Matrix.cons_val_three, vertex, sign] <;> ring

theorem projection_mem : projection ∈ convexHull ℝ (ordinaryAtoms 4) := by
  refine mem_convexHull_of_exists_fintype (fun _ : Bool × Bool ↦ (1 / 4 : ℝ)) projector
    (fun _ ↦ by norm_num) ?_ projector_mem projection_mix.symm
  norm_num

end
end CutExample
