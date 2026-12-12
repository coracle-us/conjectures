import PhysicalWitness

/-! # The section of centered moments at local dimension n−1 -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Physical

variable {α β J : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {M : Mat α}

omit [DecidableEq α] [DecidableEq β] in
theorem nonzero_scalar (hd : Fintype.card α - 1 ≤ Fintype.card β) : scalar α β ≠ 0 := by
  have hn : 0 < (Fintype.card β).descFactorial (Fintype.card α - 1) :=
    Nat.descFactorial_pos.mpr hd
  have h : (Fintype.card β:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card β)
  exact mul_ne_zero h (by unfold falling; exact_mod_cast hn.ne')

theorem inverse_moments (hd : Fintype.card α - 1 ≤ Fintype.card β) (hm : Centered M) :
    readings (E β M) = prescription M := by
  funext σ
  change trace (((scalar α β)⁻¹ • synthesis β (prescription M)) * P β σ) = _
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  change (scalar α β)⁻¹ * readings (synthesis β (prescription M)) σ = _
  rw [synthesis_scalar hm,inv_mul_cancel_left₀ (nonzero_scalar hd)]

theorem inverse (hd : Fintype.card α - 1 ≤ Fintype.card β) (hm : Centered M) :
    Y (E β M) = M := by
  ext i j
  rw [Y,Matrix.of_apply,inverse_moments hd hm]
  simp only [cancel_sign]
  have he : restricted i j (fun σ => WBDispersion.Permutations.factor α * picked M σ) =
      WBDispersion.Permutations.factor α * restricted i j (picked M) := by
    simp [restricted,Finset.mul_sum,mul_ite]
  rw [he,WBDispersion.Permutations.factor,div_mul_eq_mul_div,restricted_picked hm,
    mul_div_cancel_left₀ _ (factorial_ne _)]

theorem inverse_trace (hd : Fintype.card α - 1 ≤ Fintype.card β) (hm : Centered M) :
    trace (E β M) = WBDispersion.Permutations.factor α * trace M := by
  have he := congrFun (inverse_moments hd hm) 1
  rw [readings,P_one,mul_one,prescription,sgn_one,mul_one] at he
  exact he

omit [DecidableEq α] in
theorem gram_centered {v : α → J} (hv : ∑ i, v i = 0) : Centered (gramOf v) := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,gramOf,Matrix.of_apply,Complex.star_def,
      inner_conj_symm]
  ext i
  simp only [mulVec,dotProduct,gramOf,Matrix.of_apply,Pi.one_apply,mul_one,← inner_sum,
    hv,inner_zero_right,Pi.zero_apply]

def massSlope (v : α → J) : ℝ := ((Fintype.card α:ℝ)-1) / H α * signal v

theorem section_trace (hd : Fintype.card α - 1 ≤ Fintype.card β) {v : α → J}
    (hv : ∑ i, v i = 0) : trace (E β (gramOf v)) = (massSlope v : ℂ) := by
  rw [inverse_trace hd (gram_centered hv),gram_trace]
  unfold massSlope WBDispersion.Permutations.factor H factorial
  push_cast
  rfl

theorem section_path [Nonempty β] {r : ℕ} {C : ℝ} (c : Circuits α r C)
    (hd : Fintype.card α - 1 ≤ Fintype.card β) (q : α) {Z : Operator α β}
    (ht : Z.trace = 1) (hz : Y Z = 0) {v : α → J}
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0) :
    Path (observables β c) Z (E β (gramOf v)) (white α β) (massSlope v) (signal v) := by
  obtain ⟨hw,hwr,_⟩ := white_bounds (β:=β) c q
  have he := inverse hd (gram_centered hv)
  have hn : 1 ≤ (Fintype.card α:ℝ) :=
    by exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro q)
  have hm : 0 ≤ massSlope v := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hn) (H_pos _).le) hs.le
  refine ⟨?_,?_,hw,?_,?_,hwr,?_,?_,hm,hs⟩
  · rw [mass_apply,ht,Complex.one_re]
  · rw [mass_apply,section_trace hd hv,Complex.ofReal_re]
  · rw [R_apply,hz,trace_zero,Complex.zero_re]
  · rw [R_apply,he,gram_trace,Complex.ofReal_re]
  · rw [K_apply,hz,map_zero,Complex.zero_re]
  rw [K_apply,he,target_null c v hv hc,Complex.zero_re]

end WBBoundary.Physical
