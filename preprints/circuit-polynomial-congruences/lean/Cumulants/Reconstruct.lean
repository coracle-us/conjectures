import Cumulants.Series
/-! Recovering a sequence from its initial segment and recovering small cumulants. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]
open Ring (inverse)
variable {p : R} {f z K U : ℕ → R} {F : ℕ → ℕ → R}

lemma fd_factor (x : R) (f : ℕ → R) (n b : ℕ) :
    fd (fun i => x * f i) n b = x * fd f n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [fd_succ,fd_succ,ih,ih,mul_sub]

theorem small (hz : Law z K) (hu : ∀ i, IsUnit (z i))
    (hr : ∀ b, U b * z b = z (b+1)) (hf : ∀ i b, F i b * z (b+i) = z b)
    (hs : Smooth p 0 U) (n : ℕ) : p^n ∣ K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hall : Thru p n U := fun j _ b => by simpa only [zero_add] using hs j b
    have ht := hall n le_rfl 0
    rw [ratio_mix hz hu hr hf,mix_diff,cut_zero] at ht
    simp only [zero_add,fd_factor] at ht
    rw [cut,sum_range_succ,Nat.choose_self,Nat.cast_one,Nat.sub_self,one_mul,fd_zero] at ht
    have hl : p^n ∣ K n * F n 0 := by
      apply (dvd_add_right _).mp ht
      refine dvd_sum fun i hi => dvd_mul_of_dvd_right ?_ _
      have h := mem_range.mp hi
      have hv := mul_dvd_mul (ih i h)
        (inv_thru hu hr hf hall i (n-i) (Nat.sub_le ..) 0)
      rwa [← pow_add,Nat.add_sub_of_le h.le] at hv
    have he := dvd_mul_of_dvd_left hl (z (0+n))
    rwa [mul_assoc,hf,hz.1,mul_one] at he

theorem to_log {β : R} (hu : ∀ i, IsUnit (z i)) (hβ : IsUnit β)
    (hs : Smooth p 0 (next z β)) (n : ℕ) :
    p^n ∣ logD (normed z β) n := by
  let A := normed z β
  have h (i : ℕ) : IsUnit (A i) := norm_unit hu hβ i
  exact small (logD_law (norm_zero (hu 0) β)) h (norm_step hu β)
    (F:=fun i b => A b * inverse (A (b+i))) (fun i b => Ring.inverse_mul_cancel_right _ _ (h _)) hs n

def newtonAt (k : ℕ) (f : ℕ → R) (b : ℕ) : R :=
  ∑ i ∈ range k, (b.choose i:R) * fd f i 0

lemma newton_dvd (h : Smooth p 0 f) (k b : ℕ) : p^k ∣ f b - newtonAt k f b := by
  have he : f b = ∑ i ∈ range (b+1), (b.choose i:R) * fd f i 0 := by
    simpa only [zero_add,cut] using newton f 0 b
  unfold newtonAt
  rw [he]
  by_cases hk : k ≤ b+1
  · rw [← sum_sdiff_eq_sub (range_mono hk)]
    apply dvd_sum
    intro i hi
    have hx := not_lt.mp (mt mem_range.mpr (mem_sdiff.mp hi).2)
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p hx).trans (by simpa only [zero_add] using h i 0)) _
  · rw [sum_subset (range_mono (le_of_not_ge hk)) (by
          intro i _ hi
          rw [Nat.choose_eq_zero_of_lt (by have := mt mem_range.mpr hi;omega),Nat.cast_zero,zero_mul]),
        sub_self]
    exact dvd_zero _

lemma fd_agree {g : ℕ → R} {n b : ℕ} (he : ∀ i ≤ b+n, f i = g i) : fd f n b = fd g n b := by
  induction n generalizing b with
  | zero => exact he b le_rfl
  | succ n ih =>
    rw [fd_succ,fd_succ,ih (b:=b+1) (fun i hi => he i (by omega)),ih (fun i hi => he i (by omega))]

theorem newton_input {g : ℕ → R} {k : ℕ} (he : ∀ i < k, f i = g i) (b : ℕ) :
    newtonAt k f b = newtonAt k g b := by
  unfold newtonAt
  refine sum_congr rfl fun i hi => ?_
  have hx := mem_range.mp hi
  rw [fd_agree (n:=i) (b:=0) (g:=g) (fun j hj => he _ (by omega))]

def recover (A : ℕ → R) (β : R) (k a : ℕ) :=
  blockProd a (newtonAt k (next A β)) 0 * (A 0 * β^a.choose 2)

lemma combine_mod {a b c d t : R} (h : t ∣ a - b) (k : t ∣ c - d) : t ∣ a*c-b*d := by
  rw [show a*c-b*d=(a-b)*c + b*(c-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

theorem recover_dvd {β : R} (hu : ∀ i, IsUnit (z i)) (hβ : IsUnit β)
    (hs : Smooth p 0 (next z β)) (k a : ℕ) : p^k ∣ z a - recover z β k a := by
  have he : blockProd a (next z β) 0 * (z 0 * β^a.choose 2) = z a := by
    simpa only [zero_mul,zero_add] using telescope hu hβ a 0
  unfold recover
  rw [← he,← sub_mul]
  apply dvd_mul_of_dvd_left
  unfold blockProd
  clear he
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ,prod_range_succ]
    exact combine_mod ih (newton_dvd hs k _)

theorem recover_input {g : ℕ → R} (β : R) {k : ℕ}
    (he : ∀ i ≤ k, z i = g i) (a : ℕ) : recover z β k a = recover g β k a := by
  have hh : newtonAt k (next z β) = newtonAt k (next g β) := by
    funext b
    apply newton_input
    intro i hi
    rw [next,next,he (i+1) hi,he i hi.le]
  rw [recover,recover,hh,he 0 (Nat.zero_le k)]

lemma fd_mod {g : ℕ → R} {a : R} {n b : ℕ} (he : ∀ i ≤ b+n, a ∣ f i - g i) :
    a ∣ fd f n b - fd g n b := by
  induction n generalizing b with
  | zero => exact he b le_rfl
  | succ n ih =>
    rw [fd_succ,fd_succ,sub_sub_sub_comm]
    exact dvd_sub (ih (b:=b+1) (fun i hi => he i (by omega))) (ih (fun i hi => he i (by omega)))

theorem recover_mod {g : ℕ → R} (β : R) {k : ℕ} (hz : ∀ i, IsUnit (z i)) (hg : ∀ i, IsUnit (g i))
    (he : ∀ i ≤ k, p^k ∣ z i - g i) (a : ℕ) : p^k ∣ recover z β k a - recover g β k a := by
  have hnext (i : ℕ) (hi : i < k) : p^k ∣ next z β i - next g β i := by
    have hu : p^k ∣ inverse (z i) - inverse (g i) := by
      have ht := dvd_mul_of_dvd_right (dvd_neg.mpr (he i hi.le)) (inverse (z i) * inverse (g i))
      rw [neg_sub,mul_sub,mul_assoc,Ring.inverse_mul_cancel _ (hg i),mul_one,
          mul_comm (inverse (z i)),mul_assoc,Ring.inverse_mul_cancel _ (hz i),mul_one] at ht
      exact ht
    unfold next
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (combine_mod (he _ hi) hu) _
  have hh (b : ℕ) : p^k ∣ newtonAt k (next z β) b - newtonAt k (next g β) b := by
    unfold newtonAt
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i hi
    rw [← mul_sub]
    have hx := mem_range.mp hi
    exact dvd_mul_of_dvd_right (fd_mod (fun j hj => hnext j (by omega))) _
  unfold recover
  apply combine_mod _ (by rw [← sub_mul]; exact dvd_mul_of_dvd_left (he _ (Nat.zero_le k)) _)
  unfold blockProd
  induction a with
  | zero => simp
  | succ a ih => rw [prod_range_succ,prod_range_succ];exact combine_mod ih (hh _)

end Cumulants
