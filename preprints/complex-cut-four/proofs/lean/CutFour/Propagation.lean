import CutFour.Strict

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


theorem extends_combo {X Y : Out} (hx : Extends X) (hy : mix vis Y ∈ cut)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Extends (a • X + b • Y) := by
  obtain ⟨t,ht,hc⟩ := hx
  have ht' := vis_pos.trans ht
  let z := a * vis + b * t
  have hz : 0 < z := add_pos_of_pos_of_nonneg (mul_pos ha vis_pos) (mul_nonneg hb ht'.le)
  have hzlt : z < t := by
    unfold z
    nlinarith only [mul_lt_mul_of_pos_left ht ha,congrArg (· * t) hab]
  let u := a * vis / z
  let v := b * t / z
  let s := t * vis / z
  have hu : 0 < u := div_pos (mul_pos ha vis_pos) hz
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hb ht'.le) hz.le
  have ht₀ : u+v=1 := by unfold u v;rw [← add_div];exact div_self hz.ne'
  have hs : vis < s := (lt_div_iff₀ hz).mpr (by nlinarith [vis_pos])
  refine ⟨s,hs,?_⟩
  have he : mix s (a • X + b • Y) = u • mix t X + v • mix vis Y := by
    have hx' : s*a=u*t := by unfold s u;ring
    have hy' : s*b=v*vis := by unfold s v;ring
    simp only [mixed,smul_add,smul_smul]
    rw [hx',hy',show 1-s=u*(1-t)+v*(1-vis) by
      linarith only [hx',hy',ht₀,show s*a+s*b=s by rw [← mul_add,hab,mul_one]]]
    module
  rw [he]
  exact cut_convex hc hy hu.le hv ht₀

private theorem towards_end {X Y : Out} {a b q : ℝ}
    (h : Extends ((1-q) • X + q • Y)) (hx : mix vis X ∈ cut)
    (hab : a+b=1) (hb : 0 < b) (hq : b ≤ q) :
    Extends (a • X + b • Y) := by
  have hp := hb.trans_le hq
  have ht : 0 < b/q := div_pos hb hp
  have hu : 0 ≤ 1-b/q := sub_nonneg.mpr ((div_le_one hp).mpr hq)
  have he : a • X + b • Y = (b/q) • ((1-q) • X + q • Y) + (1-b/q) • X := by
    rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hp.ne',
      show b/q*(1-q)=b/q-b by rw [mul_sub,mul_one,div_mul_cancel₀ _ hp.ne'],
      show a=1-b by linarith]
    module
  rw [he]
  exact extends_combo h hx ht hu (add_sub_cancel _ _)

theorem extends_interior {X Y : Out} {a b q : ℝ}
    (h : Extends ((1-q) • X + q • Y)) (hx : mix vis X ∈ cut) (hy : mix vis Y ∈ cut)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    Extends (a • X + b • Y) := by
  rcases le_total b q with hq|hq
  · exact towards_end h hx hab hb hq
  · rw [add_comm]
    have hm : Extends ((1-(1-q)) • Y + (1-q) • X) := by rwa [sub_sub_cancel,add_comm]
    exact towards_end hm hy (by linarith) ha (by linarith)

def Good (C : Out) : Prop :=
  C ∈ elliptope (Fin 4) ∧ (Extends C ∨ (C.rank ≤ 2 ∧ equi C))

theorem convex_good : Convex ℝ {C : Out | Good C} := by
  rintro X ⟨hx,hx'⟩ Y ⟨hy,hy'⟩ a b ha hb hab
  have hm := convex_elliptope _ hx hy ha hb hab
  rcases ha.eq_or_lt with h|ha
  · simpa [← h,show b=1 by linarith] using (show Good Y from ⟨hy,hy'⟩)
  rcases hb.eq_or_lt with h|hb
  · simpa [← h,show a=1 by linarith] using (show Good X from ⟨hx,hx'⟩)
  have hu : mix vis X ∈ cut := universal hx.1 hx.2
  have hv : mix vis Y ∈ cut := universal hy.1 hy.2
  by_cases heq : Y=X
  · rw [heq,← add_smul,hab,one_smul]
    exact ⟨hx,hx'⟩
  refine ⟨hm,Or.inl ?_⟩
  rcases hx' with h|⟨hr,he⟩
  · exact extends_combo h hv ha hb.le hab
  rcases hy' with h|⟨_,hf⟩
  · rw [add_comm]
    exact extends_combo h hu hb ha.le (by linarith)
  obtain ⟨q,hq,hne⟩ := CutSic.nonzero_segment hx.1 hx.2 hr he hy.1.1 hy.2
    (fun i j hij => (hf i j hij).le) heq
  have hz := convex_elliptope _ hx hy (sub_nonneg.mpr hq.2.le) hq.1.le (sub_add_cancel _ _)
  exact extends_interior (q := q) (nonzero_extends hz.1 hz.2 hne) hu hv ha hb hab

theorem rigidity {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hn : ¬Extends C) : C.rank ≤ 2 ∧ equi C := by
  have hs : low ⊆ {C : Out | Good C} := by
    rintro X ⟨⟨hx,hx'⟩,hr⟩
    refine ⟨⟨hx,hx'⟩,?_⟩
    by_cases he : equi X
    · exact Or.inr ⟨hr,he⟩
    · exact Or.inl (strict_extends hx hx' (strict_low hx hx' hr he))
  have h : Good C := convexHull_min hs convex_good
    (low_hull (show C ∈ elliptope (Fin 4) from ⟨hp,hd⟩))
  exact h.2.resolve_left hn

end CutTorus
