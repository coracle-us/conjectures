import Rotation.Affine
/-!
# Weighted stabilizers without a division

Weights may vary on each orbit. Summing the weights of all translates
once per orbit gives the sum of the fixed weights over group elements.
-/

set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Polynomial

variable {G S : Type} [AddGroup G] [Fintype G] [Fintype S]

open Classical in
def fixedSum (s : Finset S) (a : G → S → S) (w : S → ℤ[X]) (h : G) : ℤ[X] :=
  ∑ x ∈ s, if a h x = x then w x else 0

theorem total_fixed (s : Finset S) (a : G → S → S)
    (law : ∀ g h x, a (g+h) x = a g (a h x)) (unit : ∀ x, a 0 x = x)
    (stable : ∀ x ∈ s, ∀ g, a g x ∈ s) (w : S → ℤ[X]) (I : Ideal ℤ[X])
    (hv : ∀ x ∈ s, ∑ g, w (a g x) ∈ I) :
    ∑ h, fixedSum s a w h ∈ I := by
  classical
  let key (x : S) := univ.image (fun g : G => a g x)
  have mem (x : S) : x ∈ key x := mem_image.mpr ⟨0,mem_univ _,unit x⟩
  have same (x : S) (g : G) : key (a g x) = key x := by
    ext y
    simp only [key,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h+g,law _ _ _⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h-g, by rw [← law,sub_add_cancel]⟩
  let W (y : S) : ℤ[X] := ∑ h, if a h y = y then w y else 0
  have calcW (x : S) (y : S) (hy : key y = key x) :
      W y = ∑ h, if a h x = y then w y else 0 := by
    have hy' := mem y
    rw [hy] at hy'
    obtain ⟨g,_,eg⟩ := mem_image.mp hy'
    rw [← Equiv.sum_comp (Equiv.addRight g)]
    change W y = ∑ h, if a (h + g) x = y then w y else 0
    simp only [law,eg,W]
  unfold fixedSum
  rw [sum_comm, ← sum_fiberwise s key]
  apply I.sum_mem
  intro K _
  by_cases hn : (s.filter (key · = K)).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hxs,hxk⟩ := mem_filter.mp hx
    have he : (∑ y ∈ s with key y = K, W y) = ∑ h, w (a h x) := by
      calc
        _ = ∑ y ∈ s with key y = K, ∑ h, if a h x = y then w y else 0 :=
          sum_congr rfl fun y hy => calcW x y ((mem_filter.mp hy).2.trans hxk.symm)
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_ite_eq]
          simp [stable _ hxs h,same,hxk]
    exact he ▸ hv x hxs
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact I.zero_mem

theorem sum_mem_of_fixed (s : Finset S) (a : G → S → S)
    (law : ∀ g h x, a (g+h) x = a g (a h x)) (unit : ∀ x, a 0 x = x)
    (stable : ∀ x ∈ s, ∀ g, a g x ∈ s) (w : S → ℤ[X]) (I : Ideal ℤ[X])
    (hv : ∀ x ∈ s, ∑ g, w (a g x) ∈ I)
    (hf : ∀ h ≠ 0, fixedSum s a w h ∈ I) :
    ∑ x ∈ s, w x ∈ I := by
  classical
  have ht := total_fixed s a law unit stable w I hv
  have he : ∑ h ∈ univ.erase (0:G), fixedSum s a w h ∈ I :=
    I.sum_mem fun h hh => hf h (mem_erase.mp hh).1
  rw [← add_sum_erase _ _ (mem_univ 0)] at ht
  simpa only [fixedSum,unit,ite_true] using (I.add_mem_iff_left he).mp ht

end Rotation
