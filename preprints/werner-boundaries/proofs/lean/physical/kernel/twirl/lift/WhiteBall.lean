import FourierBall

/-! # Fully separable perturbations of the uniform density -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace WBBoundary.Lift
variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
  {A : Matrix β α ℂ} {L : Set (Setoid ι)} {X : Operator ι β}

omit [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem tested_mono {K : Set (Setoid ι)} (hk : K ⊆ L) : tested β K ≤ tested β L := by
  apply Submodule.span_mono
  rintro _ ⟨π,hπ,hx⟩
  exact ⟨π,hk hπ,hx⟩

def whiteRad (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] : ℝ :=
  Polar.radius ι β / Fintype.card (Word ι β)

omit [DecidableEq β] in
theorem whiteRad_pos : 0 < whiteRad ι β := div_pos Polar.radius_pos (by positivity)

theorem white_ball (hL : L.Nonempty) (hh : X.IsHermitian) (hb : ‖X‖ ≤ whiteRad ι β) :
    white ι β + X ∈ tested β L := by
  obtain ⟨π,hπ⟩ := hL
  let n : ℝ := Fintype.card (Word ι β)
  have hn : 0 < n := by unfold n; positivity
  have hb' : ‖n • X‖ ≤ Polar.radius ι β := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn,mul_comm]
    exact (le_div_iff₀ hn).mp hb
  have h := Polar.ball_fixed π (hh.smul (by simp [IsSelfAdjoint])) hb'
  have h' := PointedCone.smul_mem _ (inv_nonneg.mpr hn.le) h
  rw [smul_add,inv_smul_smul₀ hn.ne'] at h'
  exact tested_mono (Set.singleton_subset_iff.mpr hπ) h'

theorem white_mem (hL : L.Nonempty) : white ι β ∈ tested β L := by
  simpa using white_ball (β:=β) hL PosSemidef.zero.isHermitian (by simpa using (whiteRad_pos (ι:=ι) (β:=β)).le)

theorem white_direction (hL : L.Nonempty) (hh : X.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ c • white ι β - X ∈ tested β L := by
  let c := (‖X‖+1)/whiteRad ι β
  have hδ := whiteRad_pos (ι:=ι) (β:=β)
  have hc : 0 < c := by unfold c; positivity
  have he : ‖-(c⁻¹ • X)‖ ≤ whiteRad ι β := by
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
    unfold c
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith
  have h := PointedCone.smul_mem _ hc.le
    (white_ball hL (hh.smul (by simp [IsSelfAdjoint])).neg he)
  rw [smul_add,smul_neg,smul_inv_smul₀ hc.ne'] at h
  exact ⟨c,hc,h⟩

omit [Nonempty β] in
theorem norm_le_trace (hx : X.PosSemidef) : ‖X‖ ≤ X.trace.re := by
  obtain ⟨v,rfl⟩ := positive_decomposition hx
  rw [trace_sum,Complex.re_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [proj_trace,← Complex.ofReal_pow,Complex.ofReal_re]
  refine (Matrix.norm_le_iff (sq_nonneg _)).mpr fun u w => ?_
  simp only [proj,Matrix.of_apply,norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _)
    (norm_nonneg _)

end WBBoundary.Lift
