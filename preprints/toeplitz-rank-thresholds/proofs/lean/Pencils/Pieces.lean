import Pencils.Projection
import Pencils.Factors

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


variable {m : ι → ℕ} {g : (ι → ℕ) → H} {T : Module.End ℝ H}

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ H] in
theorem full_project (hf : Full m g) (T : Module.End ℝ H) :
    Full m (T.rangeRestrict ∘ g) := by
  unfold Full at *
  rw [Set.image_comp,← Submodule.map_span,hf,Submodule.map_top,LinearMap.range_rangeRestrict]

omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem Cuts.pair (ht : Cuts m g T) (x y : H) :
    ⟪T.rangeRestrict x,T.rangeRestrict y⟫ = ⟪T x,y⟫ := by
  change ⟪T x,T y⟫ = _
  rw [← ht.1 (T x) y]
  change ⟪(T*T) x,y⟫ = _
  rw [ht.2.1]

omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem Cuts.residual (ht : Cuts m g T) : Hankel m (T.rangeRestrict ∘ g) 1 := by
  intro i x y hx hy
  simp only [Module.End.one_apply,Function.comp_apply,ht.pair]
  exact ht.2.2 i x y hx hy

omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem Cuts.compl (ht : Cuts m g T) (hg : Hankel m g 1) : Cuts m g (1-T) := by
  refine ⟨LinearMap.IsSymmetric.one.sub ht.1,?_,?_⟩
  · rw [sub_mul,one_mul,mul_sub,mul_one,ht.2.1,sub_self,sub_zero]
  · intro i x y hx hy
    simp only [LinearMap.sub_apply,inner_sub_left,ht.2.2 i x y hx hy,hg i x y hx hy]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ H] in
theorem complement_range (ht : T*T=T) : LinearMap.range (1-T) = LinearMap.ker T := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    rw [LinearMap.sub_apply,Module.End.one_apply,map_sub]
    change T y - (T*T) y = 0
    rw [ht,sub_self]
  · intro hz
    exact ⟨x,by rw [LinearMap.sub_apply,Module.End.one_apply,hz,sub_zero]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem cut_dimension (ht : T*T=T) :
    finrank ℝ (LinearMap.range T) + finrank ℝ (LinearMap.range (1-T)) = finrank ℝ H := by
  rw [complement_range ht,T.finrank_range_add_finrank_ker]

omit [Fintype ι] [DecidableEq ι] in
theorem image_pos (hz : T ≠ 0) : 0 < finrank ℝ (LinearMap.range T) := by
  apply Module.finrank_pos_iff.mpr
  have h : LinearMap.range T ≠ ⊥ := mt LinearMap.range_eq_bot.mp hz
  exact Submodule.nontrivial_iff_ne_bot.mpr h

omit [Fintype ι] [FiniteDimensional ℝ H] in
private theorem join_factors {s t r : ℕ} (hr : s+t=r)
    (f f₁ f₂ : (ι → ℕ) → (ι → ℕ) → ℝ)
    (he : ∀ x y, f x y = f₁ x y + f₂ x y)
    (u : Fin s → (ι → ℕ) → ℝ) (v : Fin t → (ι → ℕ) → ℝ)
    (hu : ∀ i, OneRow m (u i)) (hv : ∀ i, OneRow m (v i))
    (eu : ∀ x y, x ≤ m → y ≤ m → f₁ x y = ∑ i, u i x*u i y)
    (ev : ∀ x y, x ≤ m → y ≤ m → f₂ x y = ∑ i, v i x*v i y) :
    ∃ w : Fin r → (ι → ℕ) → ℝ, (∀ i, OneRow m (w i)) ∧
      ∀ x y, x ≤ m → y ≤ m → f x y = ∑ i, w i x*w i y := by
  subst r
  refine ⟨Fin.append u v,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hu j
    | right j => rw [Fin.append_right]; exact hv j
  · intro x y hx hy
    rw [Fin.sum_univ_add, he,eu x y hx hy,ev x y hx hy]
    simp only [Fin.append_left,Fin.append_right]

omit [Fintype ι] in
theorem Cuts.join (ht : Cuts m g T) (hu : Cuts m g (1-T))
    (f : Factors m (T.rangeRestrict ∘ g))
    (k : Factors m ((1-T).rangeRestrict ∘ g)) : Factors m g := by
  obtain ⟨u,hu',eu⟩ := f
  obtain ⟨v,hv',ev⟩ := k
  refine join_factors (cut_dimension ht.2.1) (fun x y => ⟪g x,g y⟫)
    (fun x y => ⟪T.rangeRestrict (g x),T.rangeRestrict (g y)⟫)
    (fun x y => ⟪(1-T).rangeRestrict (g x),(1-T).rangeRestrict (g y)⟫)
    ?_ u v hu' hv' eu ev
  intro x y
  rw [ht.pair,hu.pair,LinearMap.sub_apply,Module.End.one_apply,inner_sub_left,
    add_sub_cancel]

end Pencils
