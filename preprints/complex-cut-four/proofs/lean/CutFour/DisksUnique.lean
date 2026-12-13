import CutFour.DisksRank

/-! # Uniqueness from the rank of the midpoint

The Gram matrix D + F has rank three because its half is another completion.
Use the direct sum of Gram representations of D and F. Agreement on the
common three-row block then extends to agreement on its three entire rows.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace
open Module (finrank)
noncomputable section

variable {C : Out} {D F : Five}

private theorem mean_completes (hd : Completes C D) (hf : Completes C F) :
    Completes C ((1/2 : ℝ) • (D + F)) := by
  have he {i j : Fin 5} {z : ℂ} (h₁ : D i j = z) (h₂ : F i j = z) :
      ((1/2 : ℝ) • (D + F)) i j = z := by
    rw [Matrix.smul_apply,Matrix.add_apply,h₁,h₂,← two_smul ℝ,smul_smul]
    norm_num
  exact ⟨(hd.psd.add hf.psd).smul (by norm_num : (0 : ℝ) ≤ 1/2),
    fun i ↦ he (hd.diag i) (hf.diag i),he hd.e02 hf.e02,he hd.e03 hf.e03,
    he hd.e04 hf.e04,he hd.e12 hf.e12,he hd.e13 hf.e13,he hd.e14 hf.e14,
    he hd.e24 hf.e24,he hd.e34 hf.e34⟩

private theorem sum_rank (hp : C.PosDef) (hc : ∀ i, C i i = 1)
    (hn : ¬ ∃ D, Completes C D ∧ D.PosDef) (hd : Completes C D) (hf : Completes C F) :
    (D + F).rank = 3 := by
  have hm := boundary_rank hp hc hn (mean_completes hd hf)
  have he : (2 : ℂ) • ((1/2 : ℝ) • (D + F)) = D + F := by
    rw [two_smul,← add_smul]
    norm_num
  exact (congrArg Matrix.rank he).symm.trans
    ((Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr
      (by norm_num : (2 : ℂ) ≠ 0))).trans hm)

private theorem extend_agreement {r : Fin 3 → Fin 5} (hd : D.PosSemidef) (hf : F.PosSemidef)
    (hr : (D + F).rank = 3) (hp : ((D + F).submatrix r r).PosDef)
    {i : Fin 5} (hi : ∀ j, D i (r j) = F i (r j)) (k : Fin 5) : D i k = F i k := by
  obtain ⟨U,u,_,hu⟩ := CutShort.gram_space D hd
  obtain ⟨V,v,_,hv⟩ := CutShort.gram_space F hf
  let H := WithLp 2 (U × V)
  let w (j : Fin 5) : H := WithLp.toLp 2 (u j,v j)
  let y : H := WithLp.toLp 2 (u i,-v i)
  have hw (a b) : ⟪w a,w b⟫_ℂ = (D + F) a b := by
    rw [WithLp.prod_inner_apply (𝕜 := ℂ) (w a) (w b)]
    exact congrArg₂ (· + ·) (hu _ _) (hv _ _)
  have hy (j) : ⟪y,w j⟫_ℂ = D i j - F i j := by
    rw [WithLp.prod_inner_apply (𝕜 := ℂ) y (w j)]
    change ⟪u i,u j⟫_ℂ + ⟪-v i,v j⟫_ℂ = _
    rw [hu,inner_neg_left,hv,sub_eq_add_neg]
  have hs : Submodule.span ℂ (Set.range (w ∘ r)) = Submodule.span ℂ (Set.range w) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.range_comp_subset_range _ _))
    rw [CutShort.gram_rank w _ hw,hr,CutShort.gram_rank (w ∘ r) ((D + F).submatrix r r)
      (fun a b ↦ hw (r a) (r b)),Matrix.rank_of_isUnit _ hp.isUnit,Fintype.card_fin]
  have hk : w k ∈ Submodule.span ℂ (Set.range (w ∘ r)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self k)
  rw [← sub_eq_zero,← hy]
  apply Submodule.span_induction (p := fun x _ ↦ ⟪y,x⟫_ℂ = 0) _ _ _ _ hk
  · rintro _ ⟨j,rfl⟩
    rw [Function.comp_apply,hy,hi,sub_self]
  · exact inner_zero_right _
  · intro a b _ _ ha hb
    rw [inner_add_right,ha,hb,add_zero]
  · intro a x _ hx
    exact (inner_smul_right y x a).trans (by rw [hx,mul_zero])

theorem boundary_unique (hp : C.PosDef) (hc : ∀ i, C i i = 1)
    (hn : ¬ ∃ D, Completes C D ∧ D.PosDef) (hd : Completes C D) (hf : Completes C F) :
    D = F := by
  have hcore : ((D + F).submatrix (core false false) (core false false)).PosDef := by
    rw [Matrix.submatrix_add]
    exact (core_pd hp hc hd false false).add (core_pd hp hc hf false false)
  have he : ∀ j, D 0 (core false false j) = F 0 (core false false j) := by
    intro j
    fin_cases j
    · exact (hd.diag 0).trans (hf.diag 0).symm
    · exact hd.e02.trans hf.e02.symm
    · exact hd.e04.trans hf.e04.symm
  have he' : ∀ j, D 2 (core false false j) = F 2 (core false false j) := by
    intro j
    fin_cases j
    · exact (reverse_entry hp.isHermitian hd.psd.isHermitian hd.e02).trans
        (reverse_entry hp.isHermitian hf.psd.isHermitian hf.e02).symm
    · exact (hd.diag 2).trans (hf.diag 2).symm
    · exact hd.e24.trans hf.e24.symm
  have hr := sum_rank hp hc hn hd hf
  have h₁ := extend_agreement hd.psd hf.psd hr hcore he 1
  have h₂ := extend_agreement hd.psd hf.psd hr hcore he' 3
  exact (raw_unique hp.isHermitian hd).trans ((congrArg₂ (raw C) h₁ h₂).trans
    (raw_unique hp.isHermitian hf).symm)

end
end CutDisks
