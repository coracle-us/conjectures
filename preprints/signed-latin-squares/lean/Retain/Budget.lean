import Retain.Loss
/-! A power of p times the scalar of any admissible flag is sufficiently precise. -/
set_option autoImplicit false
noncomputable section
namespace Retain
open Finset Polynomial Summit
open scoped Nat
variable {p n m k l r h d x w j u i : ℕ}

lemma whole (p n : ℕ) : chunk p (n-1) 0=layers p n*(p:ℤ[X])^power p n := by
  rw [layers,power,← prod_pow_eq_pow_sum,← prod_mul_distrib,chunk]
  refine prod_congr rfl fun i _ => ?_
  rw [kept,Nat.sub_zero,strand,mul_pow,mul_comm]

lemma chunk_content (p r l : ℕ) : (p:ℤ[X])^fee p r l (fun _ => 1) ∣ chunk p r l := by
  rw [fee,← prod_pow_eq_pow_sum,chunk]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [mul_one]
  exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _

lemma chunk_centre (p r l : ℕ) : (p:ℤ)^fee p r l (rate p) ∣ (chunk p r l).eval 0 := by
  rw [fee,← prod_pow_eq_pow_sum,chunk,eval_prod]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [mul_comm,pow_mul,eval_pow]
  apply pow_dvd_pow_of_dvd
  rw [rate,pow_add,pow_one,strand,eval_mul,eval_natCast,eval_sub,eval_X,eval_C,
    zero_sub]
  refine mul_dvd_mul (dvd_refl _) ?_
  rw [dvd_neg]
  exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=i+1))

lemma full_rate (p n : ℕ) : fee p (n-1) 0 (rate p)=power p n+tailCost p n := by
  rw [← Summit.energy]
  simp only [Bridge.profile,fee,kept,Nat.sub_zero,rate]

lemma full_size (p n : ℕ) : fee p (n-1) 0 (fun _ => 1)=power p n := by
  simp only [power,fee,kept,Nat.sub_zero,mul_one]

variable [Fact p.Prime]

lemma late (hp : 5 ≤ p) (hn : 0 < n) (hk : n ≤ k) :
    (p:ℤ[X])^k*chunk p (n-1) (k/n) ∈ errorIdeal p n := by
  rw [error_mem,eval_mul,eval_pow,eval_natCast]
  constructor
  · have hc := net hp hn hk (a:=fun _ => 1) (by simp)
    rw [full_size] at hc
    apply dvd_trans (pow_dvd_pow _ hc)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (chunk_content _ _ _)
  · have hc := net hp hn hk (a:=rate p) (by rw [sum_rate])
    rw [full_rate,← add_assoc] at hc
    apply dvd_trans (pow_dvd_pow _ hc)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (chunk_centre _ _ _)

theorem reach (hp : 5 ≤ p) (hn : 0 < n) (hd : d+p*k=n*(n-1)) :
    (p:ℤ[X])^k*price p (Ladder.width d n) (centre p (n-1)) ∈ precision p n := by
  obtain ⟨hr,hl⟩ := width_shift (by omega) hn hd
  obtain ⟨f,hf⟩ := root_dvd (by omega) hr hl
  rw [hf,← mul_assoc]
  apply Ideal.mul_mem_right
  by_cases hk : n ≤ k
  · exact (le_sup_right : errorIdeal p n ≤ precision p n) (late hp hn hk)
  · rw [Nat.div_eq_of_lt (by omega),whole]
    apply Ideal.mul_mem_left
    exact (le_sup_left : Ideal.span {layers p n * (p:ℤ[X])^power p n} ≤ precision p n)
      (Ideal.subset_span rfl)

end Retain
