import CutFour.DisksPerturb

/-! # Gluing two principal blocks

The common Gram vectors are matched by a single isometry of a finite ambient
space. The construction does not invert the overlap. For strict positivity
we subtract a common small scalar identity first and add it back afterwards.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace
open Topology
noncomputable section

variable {α β σ : Type}

private theorem merge {E : Type} [Zero E] {a : α → σ} {b : β → σ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (u : α → E) (v : β → E) (h : ∀ i j, a i = b j → u i = v j) :
    ∃ w : σ → E, (∀ i, w (a i) = u i) ∧ ∀ j, w (b j) = v j := by
  classical
  let w (x : σ) := if hx : ∃ i, a i = x then u hx.choose else Function.extend b v 0 x
  refine ⟨w,?_,?_⟩
  · intro i
    have he : ∃ j, a j = a i := ⟨i,rfl⟩
    unfold w; rw [dif_pos he,ha he.choose_spec]
  · intro j
    by_cases he : ∃ i, a i = b j
    · unfold w; rw [dif_pos he]
      exact h _ _ he.choose_spec
    · unfold w; rw [dif_neg he,hb.extend_apply]

variable [Fintype α] [Fintype β] [Fintype σ]

theorem glue {a : α → σ} {b : β → σ} (ha : Function.Injective a) (hb : Function.Injective b)
    {X : Matrix α α ℂ} {Y : Matrix β β ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : ∀ i j k l, a i = b k → a j = b l → X i j = Y k l) :
    ∃ W : Matrix σ σ ℂ, W.PosSemidef ∧ W.submatrix a a = X ∧ W.submatrix b b = Y := by
  classical
  obtain ⟨U,u,_,hu⟩ := CutShort.gram_space X hx
  obtain ⟨V,v,_,hv⟩ := CutShort.gram_space Y hy
  let E := WithLp 2 (U × V)
  let u' (i : α) : E := WithLp.toLp 2 (u i,0)
  let v' (j : β) : E := WithLp.toLp 2 (0,v j)
  have hu' (i j) : ⟪u' i,u' j⟫_ℂ = X i j := by
    rw [WithLp.prod_inner_apply (𝕜 := ℂ) (u' i) (u' j)]
    change ⟪u i,u j⟫_ℂ + ⟪(0 : V),0⟫_ℂ = _
    rw [hu,inner_zero_left,add_zero]
  have hv' (i j) : ⟪v' i,v' j⟫_ℂ = Y i j := by
    rw [WithLp.prod_inner_apply (𝕜 := ℂ) (v' i) (v' j)]
    change ⟪(0 : U),0⟫_ℂ + ⟪v i,v j⟫_ℂ = _
    rw [hv,inner_zero_left,zero_add]
  let R := {p : α × β // a p.1 = b p.2}
  obtain ⟨T,hT⟩ := CutShort.extend_gram (fun r : R ↦ u' r.val.1) (fun r ↦ v' r.val.2)
    (by intro r s; rw [hu',hv']; exact he _ _ _ _ r.property s.property)
  obtain ⟨w,hwa,hwb⟩ := merge ha hb (fun i ↦ T (u' i)) v' (fun i j h ↦ hT ⟨(i,j),h⟩)
  refine ⟨Matrix.gram ℂ w, Matrix.posSemidef_gram _ _, ?_, ?_⟩
  · ext i j
    rw [Matrix.submatrix_apply, Matrix.gram_apply, hwa, hwa, T.inner_map_map, hu']
  · ext i j
    rw [Matrix.submatrix_apply, Matrix.gram_apply, hwb, hwb, hv']

theorem glue_on {γ : Type} {a : α → σ} {b : β → σ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (r : γ → α) (s : γ → β)
    (hi : ∀ i j, a i = b j → ∃ k, r k = i ∧ s k = j)
    {X : Matrix α α ℂ} {Y : Matrix β β ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : ∀ i j, X (r i) (r j) = Y (s i) (s j)) :
    ∃ W : Matrix σ σ ℂ, W.PosSemidef ∧ W.submatrix a a = X ∧ W.submatrix b b = Y := by
  apply glue ha hb hx hy
  intro i j k l hik hjl
  obtain ⟨m,rfl,rfl⟩ := hi i k hik
  obtain ⟨n,rfl,rfl⟩ := hi j l hjl
  exact he m n

theorem glue_pd {a : α → σ} {b : β → σ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    {X : Matrix α α ℂ} {Y : Matrix β β ℂ} (hx : X.PosDef) (hy : Y.PosDef)
    (he : ∀ i j k l, a i = b k → a j = b l → X i j = Y k l) :
    ∃ W : Matrix σ σ ℂ, W.PosDef ∧ W.submatrix a a = X ∧ W.submatrix b b = Y := by
  classical
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htx,hty⟩ := (hp.and (((subtract_small X 1 hx Matrix.isHermitian_one).and
    (subtract_small Y 1 hy Matrix.isHermitian_one)).filter_mono nhdsWithin_le_nhds)).exists
  have he' (i j k l) (hik : a i = b k) (hjl : a j = b l) :
      (X - t • (1 : Matrix α α ℂ)) i j = (Y - t • (1 : Matrix β β ℂ)) k l := by
    have h : i = j ↔ k = l := by rw [← ha.eq_iff,← hb.eq_iff,hik,hjl]
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,he i j k l hik hjl,h]
  obtain ⟨W,hw,hwa,hwb⟩ := glue ha hb htx.posSemidef hty.posSemidef he'
  refine ⟨t • (1 : Matrix σ σ ℂ) + W, (Matrix.PosDef.one.smul ht).add_posSemidef hw, ?_, ?_⟩
  · change t • ((1 : Matrix σ σ ℂ).submatrix a a) + W.submatrix a a = X
    rw [Matrix.submatrix_one a ha,hwa,add_sub_cancel]
  · change t • ((1 : Matrix σ σ ℂ).submatrix b b) + W.submatrix b b = Y
    rw [Matrix.submatrix_one b hb,hwb,add_sub_cancel]

end
end CutDisks
