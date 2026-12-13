import Tilt.Words
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


def twist (e : Slot I a t) (u v : I) (σ : Rot a t) :=
  Function.update σ (e u).1 (σ (e u).1 * Equiv.swap (e u).2 (e v).2)

omit [Fintype I] [DecidableEq I] in
lemma twist_twice (e : Slot I a t) (u v : I) (σ : Rot a t) :
    twist e u v (twist e u v σ) = σ := by
  simp [twist,mul_assoc]

omit [Fintype I] in
lemma paint_twist (e : Slot I a t) {u v : I} (h : (e u).1 = (e v).1)
    (σ : Rot a t) (z : I) :
    paint e (twist e u v σ) z = paint e σ (Equiv.swap u v z) := by
  unfold paint twist
  by_cases hu : z=u
  · subst z
    simp [h]
  by_cases hv : z=v
  · subst z
    simp [h]
  rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  by_cases hz : (e z).1 = (e u).1
  · have hu' : (e z).2 ≠ (e u).2 := fun g => hu (e.injective (Prod.ext hz g))
    have hv' : (e z).2 ≠ (e v).2 := fun g => hv (e.injective (Prod.ext (hz.trans h) g))
    rw [hz, Function.update_self, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu' hv']
  · rw [Function.update_of_ne hz]

lemma vol_rule (p : ℕ) (e : Slot I a t) : rule p t (vol e) := by
  constructor
  · intro x hx
    obtain ⟨σ,rfl⟩ := vol_supported _ hx
    exact paint_bal e σ
  intro U hU i j _ w
  have lt : #(univ : Finset (Fin t)) < #U := by simp [hU]
  obtain ⟨u,hu,v,hv,ne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
    (f:=fun z => (e z).1) (fun _ _ => mem_univ _)
  have uv : (e u).2 ≠ (e v).2 := fun he => ne (e.injective (Prod.ext h he))
  have side (σ : Rot a t) (hs : paint e σ ∈ slab U i j w) :
      paint e (twist e u v σ) ∈ slab U i j w := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro z hz
      rw [paint_twist e h,Equiv.swap_apply_of_ne_of_ne (fun eq : z=u => hz (eq.symm ▸ hu))
        (fun eq : z=v => hz (eq.symm ▸ hv))]
      exact h₁ z hz
    · intro z hz
      rw [paint_twist e h]
      apply h₂
      by_cases he : z=u
      · simp [he,hv]
      by_cases he' : z=v
      · simp [he',hu]
      rw [Equiv.swap_apply_of_ne_of_ne he he']
      exact hz
  simp only [vol]
  rw [sum_comm]
  simp only [sum_ite_eq]
  suffices he : ∑ σ, (if paint e σ ∈ slab U i j w then eps σ else 0) = 0 by
    rw [he]
    exact dvd_zero _
  refine sum_involution (fun σ _ => twist e u v σ) ?_ ?_ (fun _ _ => mem_univ _)
    (fun σ _ => twist_twice e u v σ)
  · intro σ _
    have iff : paint e (twist e u v σ) ∈ slab U i j w ↔ paint e σ ∈ slab U i j w :=
      ⟨fun g => by simpa [twist_twice] using side _ g,side σ⟩
    simp only [iff,show eps (twist e u v σ) = -eps σ from swap_sum _ _ _ _ uv]
    split <;> simp
  · intro σ _ _ eq
    have he : σ (e u).1 * Equiv.swap (e u).2 (e v).2 = σ (e u).1 := by
      simpa only [twist,Function.update_self] using congrFun eq (e u).1
    have hq := DFunLike.congr_fun he (e u).2
    rw [Perm.mul_apply,Equiv.swap_apply_left] at hq
    exact uv ((σ _).injective hq).symm
end Tilt
