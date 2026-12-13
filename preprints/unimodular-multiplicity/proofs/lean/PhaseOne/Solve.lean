import PhaseOne.Adjustment

/-! # A fixed point and its exact binomial moments -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def restricted (m n : ℕ) (x : space m n) : space m n :=
  ⟨step m x.val,(space m n).sub_mem x.property (proj_mem _ _)⟩

open scoped NNReal

theorem solve (hn : Long m n) :
    ∃ w ∈ space m n, ‖w‖ ≤ 2/3 ∧ proj m n (phase w) = 0 := by
  let B := Metric.closedBall (0 : space m n) (2/3)
  have hcl : IsComplete B := Metric.isClosed_closedBall.isComplete
  have hmem (x : space m n) : x ∈ B ↔ ‖x.val‖ ≤ 2/3 := by
    change x ∈ Metric.closedBall (0 : space m n) (2/3) ↔ _
    rw [Metric.mem_closedBall,dist_zero_right]
    rfl
  have ht : Set.MapsTo (restricted m n) B B := by
    intro x hx
    apply (hmem _).mpr
    exact (step_le hn x.property ((hmem _).mp hx)).trans (by norm_num)
  have hc : ContractingWith (11/12 : ℝ≥0) (ht.restrict (restricted m n) B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simp only [NNReal.coe_div, NNReal.coe_ofNat]
    change dist (step m x.val.val) (step m y.val.val) ≤
      11/12 * dist x.val.val y.val.val
    rw [dist_eq_norm,dist_eq_norm]
    exact step_lip hn x.val.property ((hmem _).mp x.property)
      y.val.property ((hmem _).mp y.property)
  have hz : (0 : space m n) ∈ B := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' hcl ht hc hz (edist_ne_top _ _)
  refine ⟨x.val,x.property,(hmem _).mp hx,?_⟩
  have h : x.val - proj m n (phase x.val) = x.val := congrArg Subtype.val he
  exact sub_eq_self.mp h

theorem moment_zero {w : Vec n} (hz : proj m n w = 0) {k : ℕ} (hk : k < m) :
    ∑ j : Fin n, w j * (j.val.choose k : ℂ) = 0 := by
  have hx := ((low_choose k).mono hk).mem n
  have he := (proj_inner hx w).symm
  rw [hz,inner_zero_right,PiLp.inner_apply] at he
  simpa [RCLike.inner_apply] using he

theorem binomial_solution (hn : Long m n) :
    ∃ w : Vec n, (∀ j, ‖w j‖ = 1) ∧
      (∀ j, ‖w j - Complex.I^j.val‖ ≤ 1/3) ∧
      ∀ k < m, ∑ j : Fin n, w j * (j.val.choose k : ℂ) = 0 := by
  obtain ⟨v,hv,hr,hz⟩ := solve hn
  refine ⟨phase v,fun j ↦ turn_unit (quarter_unit j) _,?_,fun k hk ↦ moment_zero hz hk⟩
  intro j
  refine (turn_close (quarter_unit j) (v j)).trans ?_
  linarith [point_small hn hv hr j]

end PhaseOne
