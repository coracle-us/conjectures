import Bicommutant

/-!
# Finite interpolation for entrywise functions

A complex linear space containing the constant one and closed under
pointwise multiplication consists of every function which is constant
on the classes that the space cannot distinguish.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace WBBoundary.Collective

variable {ι : Type}

theorem local_selector (V : Submodule ℂ (ι → ℂ)) (ho : 1 ∈ V)
    (hm : ∀ f ∈ V, ∀ g ∈ V, f*g ∈ V) (x : ι) (s : Finset ι)
    (hs : ∀ y ∈ s, ∃ g ∈ V, g x ≠ g y) :
    ∃ f ∈ V, f x = 1 ∧ ∀ y ∈ s, f y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,ho,rfl,by simp⟩
  | @insert y s hy ih =>
    obtain ⟨f,hf,hx,hz⟩ := ih fun z h => hs _ (mem_insert_of_mem h)
    obtain ⟨g,hg,hne⟩ := hs y (mem_insert_self _ _)
    let u := (g x - g y)⁻¹ • (g - g y • (1 : ι → ℂ))
    have hu : u ∈ V := V.smul_mem _ (V.sub_mem hg (V.smul_mem _ ho))
    have hux : u x = 1 := by simp [u,sub_ne_zero.mpr hne]
    have huy : u y = 0 := by simp [u]
    refine ⟨f*u,hm _ hf _ hu, by simp [hx,hux],?_⟩
    intro z hz'
    rcases mem_insert.mp hz' with rfl|h
    · simp [huy]
    · simp [hz _ h]

theorem finite_interpolation [Fintype ι] (V : Submodule ℂ (ι → ℂ)) (ho : 1 ∈ V)
    (hm : ∀ f ∈ V, ∀ g ∈ V, f*g ∈ V) (F : ι → ℂ)
    (hc : ∀ x y, (∀ g ∈ V, g x = g y) → F x = F y) : F ∈ V := by
  classical
  have h (s : Finset ι) : ∃ f ∈ V, ∀ y ∈ s, f y = F y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,V.zero_mem,by simp⟩
    | @insert x s hx ih =>
      obtain ⟨f,hf,he⟩ := ih
      by_cases hs : ∀ y ∈ s, ∃ g ∈ V, g x ≠ g y
      · obtain ⟨g,hg,h₁,h₀⟩ := local_selector V ho hm x s hs
        refine ⟨f + (F x - f x) • g, V.add_mem hf (V.smul_mem _ hg),?_⟩
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · simp [h₁]
        · simp [h₀ _ h,he _ h]
      · push Not at hs
        obtain ⟨y,hy,hg⟩ := hs
        refine ⟨f,hf,?_⟩
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · exact (hg _ hf).trans ((he _ hy).trans (hc _ _ hg).symm)
        · exact he _ h
  obtain ⟨f,hf,he⟩ := h univ
  exact (funext fun y => he y (mem_univ _)) ▸ hf

theorem span_pointwise_closed {β : Type} (F : β → ι → ℂ)
    (hm : ∀ A B, ∃ C, F C = F A * F B)
    (f : ι → ℂ) (hf : f ∈ Submodule.span ℂ (Set.range F))
    (g : ι → ℂ) (hg : g ∈ Submodule.span ℂ (Set.range F)) :
    f*g ∈ Submodule.span ℂ (Set.range F) := by
  let V := Submodule.span ℂ (Set.range F)
  have hleft (A : β) : F A * g ∈ V := by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨B,rfl⟩ := h
      exact Submodule.subset_span (hm A B)
    | zero => rw [mul_zero]; exact V.zero_mem
    | add f g _ _ ih ik => rw [mul_add]; exact V.add_mem ih ik
    | smul z f _ ih => rw [mul_smul_comm]; exact V.smul_mem _ ih
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨A,rfl⟩ := h
    exact hleft A
  | zero => rw [zero_mul]; exact V.zero_mem
  | add f g _ _ ih ik => rw [add_mul]; exact V.add_mem ih ik
  | smul z f _ ih => rw [smul_mul_assoc]; exact V.smul_mem _ ih

end WBBoundary.Collective
