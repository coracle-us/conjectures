import Tilt.Antisym
import Tilt.Ballot
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [LinearOrder I] {a t p : ℕ}


lemma reduce_rule {F : Word I a → ℤ} (h : rule p t F) (e : Slot I a t) (c : ℤ) :
    rule p t (fun x => F x - c * vol e x) := by
  constructor
  · intro x nz
    by_cases hx : F x=0
    · exact (vol_rule p e).1 x (fun he => nz (by simp [hx,he]))
    exact h.1 x hx
  · intro U hU i j ij w
    rw [sum_sub_distrib,←mul_sum]
    exact dvd_sub (h.2 _ hU _ _ ij w)
      (dvd_mul_of_dvd_right ((vol_rule p e).2 _ hU _ _ ij w) _)

lemma eliminate (D : ℤ) (G : Word I a → ℤ)
    (base : ∀ x, balanced t x → D ∣ G x)
    (alt : ∀ e : Slot I a t, D*p ∣ ∑ σ, eps σ * G (paint e σ))
    (S : Finset (Word I a)) (F : Word I a → ℤ) (h : rule p t F)
    (sub : ∀ x, ¬ (p:ℤ) ∣ F x → x ∈ S)
    (up : ∀ x ∈ S, ∀ y, toLex x < toLex y → y ∈ S) :
    D*p ∣ ∑ x, F x * G x := by
  classical
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    by_cases hem : S.Nonempty
    case neg =>
      apply dvd_sum
      intro x _
      by_cases hx : F x=0
      · simp [hx]
      have hv : (p:ℤ) ∣ F x := by
        by_contra hq
        exact hem ⟨x,sub _ hq⟩
      rw [mul_comm (F x)]
      exact mul_dvd_mul (base x (h.1 x hx)) hv
    obtain ⟨w,hw,hwmin⟩ := exists_min_image S toLex hem
    have uper : ∀ x ∈ S.erase w, ∀ y, toLex x < toLex y → y ∈ S.erase w := by
      intro x hx y g
      have hs := (mem_erase.mp hx).2
      refine mem_erase.mpr ⟨?_,up _ hs _ g⟩
      rintro rfl
      exact g.not_ge (hwmin _ hs)
    by_cases nz : (p:ℤ) ∣ F w
    · exact ih (S.erase w) (erase_ssubset hw) F h (fun x hx =>
        mem_erase.mpr ⟨fun e => hx (e.symm ▸ nz),sub _ hx⟩) uper
    have bw := h.1 w (fun e => nz (by rw [e]; exact dvd_zero _))
    have first : ∀ x, toLex x < toLex w → (p:ℤ) ∣ F x := by
      intro x lt
      by_contra n
      exact lt.not_ge (hwmin _ (sub _ n))
    have b := locate h bw nz first
    have hs : ∀ x, ¬(p:ℤ) ∣ F x - F w * vol (layout bw) x → x ∈ S := by
      intro x nx
      by_cases g : toLex x < toLex w
      · exact (nx (by rw [minimal b g,mul_zero,sub_zero]; exact first x g)).elim
      by_cases hwt : x=w
      · subst x; exact hw
      exact up w hw x (lt_of_le_of_ne (le_of_not_gt g) (fun e => hwt (toLex.injective e.symm)))
    have hh := ih (S.erase w) (erase_ssubset (sub _ nz)) _ (reduce_rule h (layout bw) (F w))
      (by
        intro x nx
        refine mem_erase.mpr ⟨?_,hs x nx⟩
        rintro rfl
        exact nx (by rw [normal]; simp)) uper
    simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,vol_sum] at hh
    exact (dvd_sub_left (dvd_mul_of_dvd_right (alt (layout bw)) (F w))).mp hh
theorem lift (D : ℤ) (hp : p.Prime) {s : ℕ} (pow : t+1=p^s) (G : Word I a → ℤ)
    (base : ∀ x, balanced t x → D ∣ G x)
    (alt : ∀ e : Slot I a t, D*p ∣ ∑ σ, eps σ * G (paint e σ)) :
    D*p ∣ ∑ x ∈ univ.filter (balanced t), G x := by
  have hv := eliminate D G base alt univ _ (uniform_rule a t hp pow)
    (fun _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
  simpa only [uniform,ite_mul,one_mul,zero_mul,sum_filter] using hv
end Tilt
