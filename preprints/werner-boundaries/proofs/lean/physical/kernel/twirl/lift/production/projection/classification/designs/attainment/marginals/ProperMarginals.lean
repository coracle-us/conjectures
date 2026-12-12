import MarginalSign

/-! # Proper marginals lie in every product cone -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


open Filter Topology
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {w : ι → J}

omit [Nonempty α] in
theorem proper_decomposition (ha : Aᴴ * A = 1) (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hw : ∑ i, w i = 0) (hs : S ≠ univ) :
    ∃ R : Operator ↥S α, R.IsHermitian ∧ ∃ V : Operator ↥S β,
      (∀ L : Set (Setoid ↥S), L.Nonempty → V ∈ tested β L) ∧
      marginal S (E β (gramOf w)) = liftMap ↥S A R + V := by
  have hc : S.card < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact card_lt_card (lt_of_le_of_ne (subset_univ _) hs)
  have hS : Fintype.card ↥S = S.card := Fintype.card_coe _
  have he := marginal_hermitian S (E_hermitian (δ:=β) (gram_centered hw).hermitian)
  have hv := marginal_werner S (E_werner (δ:=β) (gramOf w))
  by_cases h : S.card ≤ Fintype.card α
  · obtain ⟨R,hR,hr⟩ := recover_small ha (by omega) hv he
    exact ⟨R,hR,0,fun _ _ => zero_mem _,by rw [hr,add_zero]⟩
  obtain ⟨j,hj⟩ := one_missing (show S.card = Fintype.card ι - 1 by omega) (by omega)
  apply recover_signed ha (by omega) (by omega) (by omega) hv he (sq_nonneg ‖w j‖)
  rw [marginal_anti hj,Physical.inverse hd (gram_centered hw),gramOf,Matrix.of_apply,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem marginal_line (ha : Aᴴ * A = 1) (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hw : ∑ i, w i = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ S : Finset ι, S ≠ univ →
      ∀ L : Set (Setoid ↥S), L.Nonempty →
        marginal S (line (base ι A) w t) ∈ tested β L := by
  have hn : 1 ≤ (Fintype.card ι:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have hμ : 0 ≤ massSlope w := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hn) (H_pos _).le) (signal_nonneg w)
  apply eventually_all.mpr
  intro S
  by_cases hs : S = univ
  · exact Eventually.of_forall fun _ h => False.elim (h hs)
  obtain ⟨R,hR,V,hV,he⟩ := proper_decomposition ha hm hd hw hs
  have hr := whiteRad_pos (ι:=↥S) (β:=α)
  apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
  refine ⟨whiteRad ↥S α / (‖R‖+1), div_pos hr (by positivity), fun t ht _ L hL => ?_⟩
  have ht' := ht.1
  have hb : ‖t • R‖ ≤ whiteRad ↥S α := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht'.le).trans
      ((le_div_iff₀ (by positivity : 0 < ‖R‖+1)).mp ht.2)
  have h := lift_tested (white_ball hL (hR.smul (by simp [IsSelfAdjoint])) hb) A
  rw [map_add,map_smul] at h
  rw [line,ray,map_smul,map_add,map_smul,marginal_base S ha,he,smul_add t,← add_assoc]
  exact PointedCone.smul_mem _ (by positivity)
    ((tested β L).add_mem h (PointedCone.smul_mem _ ht'.le (hV L hL)))

theorem marginal_mix (S : Finset ι) (X : Operator ι β) (z : ℝ) :
    marginal S (mix X (white ι β) z) = mix (marginal S X) (white ↥S β) z := by
  rw [mix,mix,map_add,map_smul,map_smul,marginal_white]

end WBBoundary.Marginals
