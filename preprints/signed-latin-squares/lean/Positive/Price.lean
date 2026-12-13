import Positive.Lift
/-! The loss at the last node and the price of the Latin normalization. -/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

variable {p a m k b t l : ℕ} [hp : Fact p.Prime]

lemma eval_one_shape (a : ℕ) :
    (shape ℤ a).eval 1 = ∏ i ∈ range a, (1+(i:ℤ))^(a-i) := by
  simp [shape,eval_prod]

lemma early (ha : a < p) (n : ℕ) :
    ¬ (p:ℤ) ∣ ∏ i ∈ range a, (1+(i:ℤ))^(n-i) := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rw [hp'.dvd_finsetProd_iff]
  rintro ⟨i,hi,h⟩
  have hi' := mem_range.mp hi
  have f := hp'.dvd_of_dvd_pow h
  apply Nat.not_dvd_of_pos_of_lt (show 0 < 1+i by omega) (show 1+i < p by omega)
  exact_mod_cast f

lemma unit_loss (ha : a < p) (k : ℕ) : ¬(p:ℤ)^(0+1) ∣ loss a k := by
  rw [loss,eval_one_shape,zero_add,pow_one]
  exact fun h => early ha a ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h)

lemma one_collision (p k : ℕ) [hp : Fact p.Prime] : ¬(p:ℤ)^(k+1) ∣ loss p k := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hh := hp.out.pos
  have he : (shape ℤ p).eval 1 =
      (∏ i ∈ range (p-1), (1+(i:ℤ))^(p-i)) * p := by
    rw [eval_one_shape,← show range (p-1+1)=range p by rw [Nat.sub_add_cancel hh],
      prod_range_succ,show p-(p-1)=1 by omega,pow_one,Nat.cast_sub hh]
    push_cast
    ring
  rw [loss,he,mul_pow,pow_succ,mul_comm _ ((p:ℤ)^k),mul_dvd_mul_iff_left
    (pow_ne_zero k hp'.ne_zero)]
  exact fun h => early (show p-1 < p by omega) p (hp'.dvd_of_dvd_pow h)

lemma zero_value (a k p : ℕ) : (p:ℤ)^0 ∣ value a k := by simp

omit hp in
lemma value_last {k : ℕ} (ha : a+1=p) : (p:ℤ)^k ∣ value a k := by
  rw [value]
  apply dvd_mul_of_dvd_right
  apply pow_dvd_pow_of_dvd
  rw [← ha,Nat.cast_add,Nat.cast_one,← neg_add',dvd_neg]

lemma value_more (a k : ℕ) (ha : 0 < a) : (a:ℤ)^a ∣ value a k := by
  unfold value Rotation.factor
  apply dvd_mul_of_dvd_left
  exact dvd_trans (by simp; exact pow_dvd_pow_of_dvd (by simp) _ : (a:ℤ)^a ∣ ((↑(0:ℕ):ℤ)-a)^(a-0))
    (dvd_prod_of_mem (fun j : ℕ => ((j:ℤ)-a)^(a-j)) (mem_range.mpr ha))

lemma price (hl : 1 ≤ m) (hm : m ≤ p) (a : ℕ) :
    padicValNat p (a*p+m-1)! = padicValNat p (a)! + a := by
  rw [Nat.add_sub_assoc hl,mul_comm a p,
    padicValNat_factorial_mul_add a (show m-1 < p by omega),padicValNat_factorial_mul]

lemma strip [NeZero (a*p+m)] (hl : 1 ≤ m) (hm : m ≤ p)
    (h : (p:ℤ)^(t+(padicValNat p (a)!+a)) ∣ (input p a m).eval (-(a:ℤ))) :
    (p:ℤ)^t ∣ unipotentSignedCount (a*p+m) := by
  rw [input_eval,← price hl hm] at h
  exact cancel_loss (l:=padicValNat p (a*p+m-1)!) (by
    exact_mod_cast pow_succ_padicValNat_not_dvd (p:=p) (Nat.factorial_ne_zero (a*p+m-1))) h

lemma price_zero (ha : a < p) : padicValNat p (a)! = 0 :=
  padicValNat.eq_zero_of_not_dvd (by rw [hp.out.dvd_factorial];omega)

lemma price_one (p : ℕ) [hp : Fact p.Prime] : padicValNat p (p)! = 1 := by
  simpa using (padicValNat_factorial_mul (p:=p) 1)

end Positive
