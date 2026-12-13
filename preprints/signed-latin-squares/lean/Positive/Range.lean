import Rotation.TwoPlus
/-! Ranges where all the positive multiplicity is available. -/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

variable {a m p : ℕ}

lemma space (hp : 5 ≤ p) (ha : a < p) : 2*a + tri a ≤ a*p := by
  have h := Nat.mul_le_mul_left a (show a+5 ≤ 2*p by omega)
  rw [mul_add,mul_comm a 5,mul_left_comm] at h
  unfold tri
  rw [add_mul,one_mul]
  omega

lemma ordinary (hp : 5 ≤ p) (hl : 1 ≤ a) (ha : a < p) (hm : 1 ≤ m) (hu : m ≤ p)
    (he : 3 ≤ a ∨ 2 ≤ m) :
    (a+m-p)+(a+(tri a+(a+m-p)))+0 ≤ a*p+m ∧
    a+(tri a+(a+m-p)) ≤ order p a m := by
  have hs := space hp ha
  refine ⟨by omega,?_⟩
  by_cases h : a+m ≤ p
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact level hl ha hm he
  have h1 : (a-1)*p+p = a*p := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hl]
  have h2 := Nat.mul_le_mul_right (a+m-p) hl
  rw [one_mul] at h2
  have h3 : a*(a-1+m)+a = a*p + a*(a+m-p) := by
    rw [← mul_add,← Nat.mul_succ]
    congr 1
    omega
  unfold order
  omega

lemma multiple (ha : 4 ≤ a) (h : a < p) :
    a+(a+1+(tri a+a))+0 ≤ a*p+p ∧
    a+1+(tri a+a) ≤ order p (a+1) 0 := by
  have h1 := Nat.mul_le_mul_left a (show a+1 ≤ p by omega)
  have h2 := Nat.mul_le_mul_left a (show 4 ≤ a by omega)
  rw [mul_add,mul_one] at h1
  unfold order tri
  simp only [Nat.add_sub_cancel,add_mul,one_mul,add_zero]
  omega

lemma beyond (hp : 7 ≤ p) (hm : 1 ≤ m) (hu : m ≤ p) :
    p+(p+(tri p+m))+m ≤ p*p+m ∧ p+(tri p+m) ≤ order p p m := by
  have h1 := Nat.mul_le_mul_right p hp
  have h2 : (p-1)*p+p = p*p := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 := Nat.mul_le_mul_left p (show p ≤ p-1+m by omega)
  unfold order tri
  rw [add_mul,one_mul]
  omega

end Positive
