import Summit.Parameters
/-! The unweighted root budget and its differences at intervals of length p. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

def floors (d r : ℕ) := ∑ i ∈ range r, i/d
def rise (p x : ℕ) := if x=0 then 0 else (x-1)/(p-1)+1
def surplus (p a x : ℕ) := ∑ j ∈ range a, (x+j - rise p (x+j))

variable {p x d r a : ℕ}

lemma floors_eq (hd : 0 < d) (r : ℕ) :
    floors d r = ∑ j ∈ range r, (r-(j+1)*d) := by
  have ht (i) (hi : i ∈ range r) :
      i/d = ∑ j ∈ range r, if (j+1)*d ≤ i then 1 else 0 := by
    rw [← sum_filter,show (range r).filter (fun j => (j+1)*d ≤ i)=range (i/d) by
      ext j
      rw [mem_filter,mem_range,mem_range,← Nat.le_div_iff_mul_le hd]
      have := Nat.div_le_self i d
      rw [mem_range] at hi
      omega]
    simp
  rw [floors,sum_congr rfl ht,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,show (range r).filter (fun i => (j+1)*d ≤ i)=Ico ((j+1)*d) r by
    ext; simp [and_comm]]
  simp

lemma power_sum (hp : 2 ≤ p) (n : ℕ) :
    power p n + floors p (n-1) = floors (p-1) (n-1) := by
  rw [power,floors_eq (show 0 < p by omega),floors_eq (show 0 < p-1 by omega),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : (j+1)*(p-1)+(j+1)=(j+1)*p := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  unfold Bridge.h
  omega

lemma floors_top (r : ℕ) : floors r r = 0 := by
  exact sum_eq_zero fun i hi => Nat.div_eq_of_lt (mem_range.mp hi)

lemma floors_step (hd : 0 < d) (r : ℕ) : floors d (r+d) = floors d r + r := by
  induction r with
  | zero => simp [floors_top,show floors d 0=0 by simp [floors]]
  | succ r ih =>
    rw [Nat.succ_add]
    unfold floors at *
    rw [sum_range_succ,ih,sum_range_succ _ r,Nat.add_div_right _ hd]
    omega

lemma power_jump (hp : 2 ≤ p) (x : ℕ) :
    power p (x+p) = power p x + rise p x := by
  have h1 := power_sum hp (x+p)
  have h2 := power_sum hp x
  cases x with
  | zero =>
    rw [zero_add,floors_top] at h1
    rw [zero_add,show power p 0 = 0 by simp [power],rise,ite_eq_left rfl]
    omega
  | succ x =>
    rw [show x.succ+p-1=x+p by omega,floors_step (by omega),
      show x+p=x+(p-1)+1 by omega,
      show floors (p-1) (x+(p-1)+1) = floors (p-1) (x+(p-1))+(x+(p-1))/(p-1)
      from sum_range_succ _ _,floors_step (by omega),Nat.add_div_right _ (by omega)] at h1
    rw [Nat.succ_sub_one] at h2
    simp only [rise,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    omega

lemma rise_le (p x : ℕ) : rise p x ≤ x := by
  unfold rise
  have := Nat.div_le_self (x-1) (p-1)
  split <;> omega

lemma rise_add (hp : 2 ≤ p) (a x : ℕ) :
    rise p (x+p*a) = a + rise p (x+a) := by
  by_cases h : x+a=0
  · rw [show x=0 by omega,show a=0 by omega]
    simp
  have h1 : x+p*a-1=(x+a-1)+(p-1)*a := by
    have he : (p-1)*a+a=p*a := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega
  have h2 : x+p*a≠0 := by
    have := Nat.le_mul_of_pos_left a (show 0 < p by omega)
    omega
  rw [rise,rise,ite_eq_right h2,ite_eq_right h,h1,Nat.add_mul_div_left _ _ (by omega)]
  omega

lemma surplus_eq (hp : 2 ≤ p) (a x : ℕ) :
    power p (x+p*a)+surplus p a x=power p x+a*(a-1+x) := by
  induction a with
  | zero => simp [surplus]
  | succ a ih =>
    have e : a*(a-1+x)+(x+a+a)=a.succ*(a.succ-1+x) := by
      rw [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_add a a]
      have : a ≤ a*a := Nat.le_self_pow (by decide) a |>.trans_eq (pow_two a)
      omega
    rw [← e,Nat.mul_succ,← add_assoc,power_jump hp,rise_add hp,surplus,sum_range_succ]
    unfold surplus at ih
    have h := rise_le p (x+a)
    omega

lemma easy (hp : 2 ≤ p) : Step p := by
  intro a x _
  have := surplus_eq hp a x
  omega
end Summit
