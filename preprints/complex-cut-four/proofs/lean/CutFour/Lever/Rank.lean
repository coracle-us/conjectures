import CutFour.Lever.Subtraction

/-! The same linear solver works after a maximal rank-one subtraction. -/

open Matrix
open scoped ComplexOrder

namespace CutLever

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sub_solver (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) :
    let R := C - (cost C x)⁻¹ • vecMulVec x (star x)
    ∀ y : ι → ℂ, R *ᵥ solver C *ᵥ R *ᵥ y = R *ᵥ y := by
  intro R y
  have hp : R.PosSemidef := sub_psd C x hC hx hm
  obtain ⟨u,hu⟩ := hm
  have hin : ∃ v, C *ᵥ v = R *ᵥ y := by
    refine ⟨y - (cost C x)⁻¹ • ((star x ⬝ᵥ y) • u), ?_⟩
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hu]
    dsimp only [R]
    rw [sub_mulVec, smul_mulVec, outer_vec]
  have hs := solve_on_range C (R *ᵥ y) hin
  have hz : star x ⬝ᵥ solver C *ᵥ R *ᵥ y = 0 := by
    have hdot := dot_swap hC.isHermitian u (solver C *ᵥ R *ᵥ y)
    rw [hu, hs, ← dot_swap hp.isHermitian u y] at hdot
    have hr : R *ᵥ u = 0 := sub_annihilates C x hC hx hu
    rw [hdot, hr, star_zero, zero_dotProduct]
  have hr (v : ι → ℂ) : R *ᵥ v = C *ᵥ v - (cost C x)⁻¹ • ((star x ⬝ᵥ v) • x) := by
    dsimp only [R]
    rw [sub_mulVec, smul_mulVec, outer_vec]
  rw [hr (solver C *ᵥ R *ᵥ y), hs, hz, zero_smul, smul_zero, sub_zero]

/-- Rank identity in additive form for use even at rank one. -/
theorem sub_rank_add_one (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) :
    C.rank = (C - (cost C x)⁻¹ • vecMulVec x (star x)).rank + 1 := by
  have hp := cost_pos C x hC hx hm
  have htrace := trace_solver (C - (cost C x)⁻¹ • vecMulVec x (star x)) (solver C)
    (sub_solver C x hC hx hm)
  rw [Matrix.mul_sub, Matrix.trace_sub, trace_solver C (solver C) (solver_apply C),
    Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, cost_dot C x hC (solve_on_range C x hm), Complex.real_smul,
    Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')] at htrace
  exact_mod_cast (sub_eq_iff_eq_add.mp htrace)

theorem sub_rank (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) :
    (C - (cost C x)⁻¹ • vecMulVec x (star x)).rank = C.rank - 1 := by
  rw [sub_rank_add_one C x hC hx hm, Nat.add_sub_cancel]

end CutLever
