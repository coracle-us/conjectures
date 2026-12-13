import Tilt.Rungs
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


omit [DecidableEq I] [Fintype I] in
lemma bit {i : Fin 2} : i≠1 → i=0 := by fin_cases i <;> decide

omit [DecidableEq I] in
lemma align_iff (x y : Bin I) : align x y ↔ fiber y 1 ⊆ fiber x 0 := by
  constructor
  · intro h s hs
    have hx := h s
    rw [mem_fiber.mp hs] at hx
    exact mem_fiber.mpr (Fin.ext (by simp at hx; omega))
  · intro h s
    by_cases hs : y s=1
    · exact Or.inl (congrArg Fin.val (mem_fiber.mp (h (mem_fiber.mpr hs))))
    rw [bit hs]; simp; omega

lemma outgoing (x : Bin I) :
    #(univ.filter (any r x)) = (fiber x 0).card.choose r := by
  rw [←card_powersetCard]
  refine card_bij (fun y _ => fiber y 1) ?_ ?_ ?_
  · intro y hy
    have h := (mem_filter.mp hy).2
    exact mem_powersetCard.mpr ⟨(align_iff _ _).mp h.2,h.1⟩
  · intro y _ z _ eq
    funext i
    have h : y i=1 ↔ z i=1 := by rw [←mem_fiber,eq,mem_fiber]
    by_cases hy : y i=1
    · rw [hy,h.mp hy]
    · rw [bit hy,bit (mt h.mpr hy)]
  · intro A hA
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hA
    let y : Bin I := fun i => if i∈A then 1 else 0
    have e : fiber y 1=A := by
      ext i
      simp [y]
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [any,e,hc,align_iff,e]; exact ⟨rfl,sub⟩⟩,e⟩

def eigen (t r : ℕ) : ℤ := (-1:ℤ)^r * (t+r).choose r

lemma constant_walk (n : Fintype.card I=t+2*r) (x : Bin I) (hx : #(fiber x 1)=r) :
    walk r (fun _ => 1) m x = (eigen t r)^m := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk,move,←sum_filter]
    have hs : #(fiber x 0) = t+r := by have := partition x; omega
    rw [sum_congr rfl (g:=fun _ => (eigen t r)^m)
      (fun y hy => ih y (mem_filter.mp hy).2.1),sum_const,outgoing,hs,nsmul_eq_mul,
      ←mul_assoc,pow_succ']
    rfl

theorem consequence {D : ℤ} (h : divides D 2 t m) (hr : r ≤ t) :
    D ∣ (eigen t r)^m * (eigen t r-1) := by
  let J := Fin r ⊕ Fin (t+r)
  let x : Bin J := Sum.elim (fun _ => 1) (fun _ => 0)
  have hx : #(fiber x 1) = r := by
    unfold fiber
    rw [card_filter,Fintype.sum_sum_type]
    simp [x]
  have n : Fintype.card J=t+2*r := by simp only [J,Fintype.card_sum,Fintype.card_fin]; omega
  have he := lower_to h hr _ n (fun _ => 1) x hx
  rwa [constant_walk n x hx,constant_walk n x hx,pow_succ,←mul_sub_one] at he
end Tilt.Kneser

