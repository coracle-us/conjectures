import Bridge.Jump
import Positive.Review
/-!
# Separating the last two possible jumps
-/
set_option autoImplicit false
noncomputable section
namespace Bridge
open Finset Carry
open scoped Nat

variable {p a m r i : ℕ} [hp : Fact p.Prime]

lemma h_full (hm : 1 ≤ m) (hi : i < a) :
    h p (a*p+m-1) (i+1) = i+1 := by
  have h1 := Nat.mul_le_mul_right p (show i+1 ≤ a from hi)
  have h2 : (i+1)*(p-1)+(i+1)=(i+1)*p := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (pp p)]
  unfold h
  omega

lemma h_next (_hm : 1 ≤ m) (hu : m ≤ p) (a : ℕ) :
    h p (a*p+m-1) (a+1) = a+m-p := by
  have h1 : (a+1)*(p-1)+(a+1)=a*p+p := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (pp p),add_mul,one_mul]
  unfold h
  omega

lemma h_zero (hi : a+1 ≤ i) (ha : a+m < 2*p) :
    h p (a*p+m-1) (i+1) = 0 := by
  have h1 := Nat.mul_le_mul_right (p-1) (show a+2 ≤ i+1 by omega)
  have h2 : (a+2)*(p-1)+(a+2)=a*p+2*p := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (pp p),add_mul]
  unfold h
  omega

omit hp in
lemma short (hr : r < p) : profile p r = 0 := by
  apply sum_eq_zero
  intro i _
  have := Nat.mul_le_mul_right (p-1) (show 1 ≤ i+1 by omega)
  rw [one_mul] at this
  simp only [h,show r-(i+1)*(p-1)=0 by omega, _root_.min_zero,zero_mul]

lemma sum_weighted (ha : a ≤ p) :
    ∑ i ∈ range a, (i+1)*weight p (i+1) =
      SpinSheet.L a + if a=p then p else 0 := by
  have hw (i : ℕ) (hi : i ∈ range a) :
      (i+1)*weight p (i+1) = i+1 + (if i=p-1 then p else 0) := by
    have hi' := mem_range.mp hi
    have hp1 := hp.out.pos
    split
    next h =>
      rw [show i+1=p by omega,weight,padicValNat.self hp.out.one_lt]
      ring
    next h =>
      have h1 := Nat.not_dvd_of_pos_of_lt (show 0 < i+1 by omega) (show i+1 < p by omega)
      simp [weight,padicValNat.eq_zero_of_not_dvd h1]
  rw [sum_congr rfl hw,sum_add_distrib,sum_ite_eq']
  simp only [mem_range,show (p-1 < a) ↔ (a=p) by have := hp.out.pos;omega]
  congr 1
  have h := sum_range_id (a+1)
  rw [sum_range_succ] at h
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact h

lemma next_weight (ha : a ≤ p) (k : ℕ) :
    k*weight p (a+1) = k + Positive.bonus p a k := by
  unfold Positive.bonus
  split
  next ht => rw [ht,weight,padicValNat.self hp.out.one_lt];ring
  next ht =>
    have h : ¬ p ∣ a+1 := by
      rcases ha.eq_or_lt with he|h
      · subst a
        intro hh
        exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hh)
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp [weight,padicValNat.eq_zero_of_not_dvd h]

lemma split_cost (hl : 1 ≤ a) (ha : a ≤ p) (hm : 1 ≤ m) (hu : m ≤ p)
    (hh : a+m < 2*p) :
    profile p (a*p+m-1) = PositiveSheet.e p a m + if a=p then p else 0 := by
  have hr : a+1 ≤ a*p+m-1 := by
    have h := Nat.mul_le_mul_left a hp.out.two_le
    omega
  change ∑ i ∈ range (a*p+m-1), h p (a*p+m-1) (i+1) * weight p (i+1) = _
  rw [← sum_subset (range_mono hr) (fun i _ hi => by
    rw [h_zero (by have := mt mem_range.mpr hi;omega : a+1 ≤ i) hh,zero_mul]),
    sum_range_succ,h_next hm hu,next_weight ha,
    sum_congr rfl (fun i hi => congrArg (· * weight p (i+1))
      (h_full (p:=p) hm (mem_range.mp hi))),sum_weighted ha]
  unfold PositiveSheet.e Positive.bonus
  omega

end Bridge
