import Pencils.Transfer
import Pencils.Narrow
import Pencils.Swap

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


def Moving (A : Module.End ℝ H) : Prop := ¬ ∃ c : ℝ, A = c • (1 : Module.End ℝ H)

variable {m : ι → ℕ} {g : (ι → ℕ) → H} {A : ι → Module.End ℝ H}

omit [FiniteDimensional ℝ H] in
private theorem trivial_span (h : Shifts m g A) (hA : ∀ i, ¬ Moving (A i))
    (x : ι → ℕ) (hx : x ≤ m) :
    g x ∈ Submodule.span ℝ {g 0} := by
  classical
  by_cases h0 : x = 0
  · rw [h0]
    exact Submodule.subset_span (Set.mem_singleton _)
  have : ∃ i, x i ≠ 0 := by
    by_contra! hs
    exact h0 (funext hs)
  obtain ⟨i,hi⟩ := this
  let y := Function.update x i (x i - 1)
  have hy : y ≤ x := by
    intro j
    by_cases he : j = i
    · subst j; simp [y]
    · simp [y,he]
  have hl : y i < x i := by simp only [y,Function.update_self]; omega
  have hs : Short m i y := ⟨hy.trans hx,hl.trans_le (hx i)⟩
  have hinc : inc i y = x := by
    simp only [inc,y,Function.update_self,Function.update_idem]
    rw [show x i - 1 + 1 = x i by omega, Function.update_eq_self]
  have hh := trivial_span h hA y hs.1
  have hun : ∃ c : ℝ, A i = c • (1 : Module.End ℝ H) := not_not.mp (hA i)
  obtain ⟨c,hc⟩ := hun
  rw [← hinc, ← (h i).2 y hs,hc,LinearMap.smul_apply,Module.End.one_apply]
  exact Submodule.smul_mem _ _ hh
termination_by ∑ i, x i
decreasing_by
  exact Finset.sum_lt_sum (fun j _ => hy j) ⟨i,Finset.mem_univ _,hl⟩

omit [FiniteDimensional ℝ H] in
theorem moving_exists (h : Shifts m g A) (hf : Full m g) (hr : 2 ≤ finrank ℝ H) :
    ∃ i, Moving (A i) := by
  by_contra! hA
  have hle : (⊤ : Submodule ℝ H) ≤ Submodule.span ℝ {g 0} := by
    rw [← show Submodule.span ℝ (g '' Set.Iic m) = ⊤ from hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact trivial_span h hA x hx
  have hl := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g 0} : Set H))
  simp at hl
  omega

/-- Choose a moving repeated axis with largest domain, or a moving singleton
when there are no moving repeated axes. At most one unverified axis remains. -/
theorem choose_filter (h : Shifts m g A) (hf : Full m g)
    (hm : ∀ i, 1 ≤ m i) (hb : Below m (finrank ℝ H)) (hr : 2 ≤ finrank ℝ H) :
    ∃ i, Moving (A i) ∧ ∀ T : Module.End ℝ H, FilterOf (A i) T → Hankel m g T := by
  classical
  have hbest : ∃ i, Moving (A i) ∧ ∀ j, Moving (A j) → 2 ≤ m j →
      2 ≤ m i ∧ finrank ℝ (domain m g j) ≤ finrank ℝ (domain m g i) := by
    by_cases he : ∃ j, Moving (A j) ∧ 2 ≤ m j
    · let S := Finset.univ.filter fun j => Moving (A j) ∧ 2 ≤ m j
      obtain ⟨j,hj⟩ := he
      have hne : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      obtain ⟨i,hi,hb'⟩ := Finset.exists_max_image S (fun t => finrank ℝ (domain m g t)) hne
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hi
      exact ⟨i,h1,fun k hk hmk => ⟨h2,hb' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hmk⟩)⟩⟩
    · obtain ⟨i,hi⟩ := moving_exists h hf hr
      exact ⟨i,hi,fun j hj hq => False.elim (he ⟨j,hj,hq⟩)⟩
  obtain ⟨i,hi,hbest⟩ := hbest
  refine ⟨i,hi,?_⟩
  intro T ht
  have good : ∀ j, j = i ∨ 2 ≤ m j → Along m g T j := by
    intro j hj
    by_cases e : j = i
    · subst j; exact ht.own h
    by_cases hmov : Moving (A j)
    · have hj2 := hj.resolve_left e
      obtain ⟨hi2,hmax⟩ := hbest j hmov hj2
      exact ht.transfer h (Ne.symm e)
        (narrow_pair h (Ne.symm e) hi2 hj2 (hb.1 _ _ (Ne.symm e) hi2 hj2) hmax)
    · have hn : ∃ c : ℝ, A j = c • (1 : Module.End ℝ H) := not_not.mp hmov
      obtain ⟨c,hc⟩ := hn
      intro x y hx hy
      rw [← (h j).2 x hx, ← (h j).2 y hy, hc]
      simp only [LinearMap.smul_apply, Module.End.one_apply,map_smul,
        real_inner_smul_left,real_inner_smul_right]
  intro j
  by_cases ej : j = i ∨ 2 ≤ m j
  · exact good j ej
  obtain ⟨hji,hj⟩ := not_or.mp ej
  have h1 : m j = 1 := by have := hm j; omega
  apply last_along (ht.symm (h i).1) h1
  intro k hkj
  by_cases ek : k = i ∨ 2 ≤ m k
  · exact good k ek
  obtain ⟨hki,hk⟩ := not_or.mp ek
  have bound := hb.2 i j k (Ne.symm hji) (Ne.symm hkj) (Ne.symm hki)
  exact ht.transfer h (Ne.symm hki) (narrow_single_core h (Ne.symm hki) (by omega))

end Pencils
