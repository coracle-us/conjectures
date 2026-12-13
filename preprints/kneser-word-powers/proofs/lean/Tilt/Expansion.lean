import Tilt.Indicator
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


def coeff (t r j : ℕ) : ℤ := (-1:ℤ)^r * (t+(r-j)).choose (r-j)

lemma inc_move (n : Fintype.card I=t+2*r) (x : Bin I) (hx : #(fiber x 1)=r)
    (R : Finset I) (hr : R.card ≤ r) :
    move r (inc R) x = coeff t r R.card *
      ∑ Q ∈ R.powerset, (-1)^#Q * inc Q x := by
  rw [move,←sum_filter,←inclusion]
  by_cases hs : R ⊆ fiber x 0
  · have hz := partition x
    have he : #(fiber x 0)-#R=t+(r-#R) := by omega
    unfold inc coeff
    rw [←sum_filter,sum_const,count_restricted x hr hs,nsmul_eq_mul,he,ite_eq_left hs]
    simp
  rw [ite_eq_right hs,mul_zero]
  have h : ∑ y ∈ univ.filter (any r x), inc R y = 0 := by
    apply sum_eq_zero
    intro y hy
    exact ite_eq_right (fun g => hs (Subset.trans g ((align_iff _ _).mp (mem_filter.mp hy).2.2)))
  rw [h,mul_zero]

lemma inc_walk (n : Fintype.card I=t+2*r) (x : Bin I) (hx : #(fiber x 1)=r)
    (R : Finset I) (hr : R.card ≤ r) :
    walk r (inc R) (m+1) x = coeff t r R.card *
      ∑ Q ∈ R.powerset, (-1)^#Q * walk r (inc Q) m x := by
  induction m generalizing x with
  | zero => exact inc_move n x hx R hr
  | succ m ih =>
    rw [walk,move,←sum_filter]
    rw [sum_congr rfl (fun y hy => ih y (mem_filter.mp hy).2.1)]
    simp only [walk,move,←sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro Q _
    apply sum_congr rfl
    intro y _
    ring

lemma column (n : Fintype.card I=t+2*r) (x : Bin I) (hx : #(fiber x 1)=r)
    (R : Finset I) (hr : R.card = r) :
    walk r (inc R) (m+1) x - walk r (inc R) m x =
      (-1:ℤ)^r * ∑ Q ∈ R.powerset.erase R, (-1)^#Q * walk r (inc Q) m x := by
  rw [inc_walk n x hx R hr.le, ←sum_erase_add _ _ (show R ∈ R.powerset by simp)]
  simp only [coeff,hr,Nat.sub_self,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    mul_add,←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,add_sub_cancel_right]

lemma columns (x : Bin I) (hx : #(fiber x 1) = r) (F : Bin I → ℤ) :
    walk r F m x = ∑ y ∈ univ.filter (fun y : Bin I => #(fiber y 1)=r),
      F y * walk r (inc (fiber y 1)) m x := by
  induction m generalizing x with
  | zero =>
    rw [sum_eq_single x]
    · rw [walk,walk,at_size hx hx,ite_eq_left rfl,mul_one]
    · intro y hy h
      rw [walk,at_size hx (mem_filter.mp hy).2,ite_eq_right h,mul_zero]
    · simp [hx]
  | succ m ih =>
    rw [walk,move,←sum_filter,sum_congr rfl (fun y hy => ih y (mem_filter.mp hy).2.1)]
    simp only [walk,move,←sum_filter,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)
end Tilt.Kneser

