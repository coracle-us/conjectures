import Tilt.Converse
import Tilt.Exact
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


lemma base_dvd : baseGcd t t ∣ (Icc 1 (t+1-1)).gcd (t+1).choose := by
  apply Finset.dvd_gcd
  intro j hj
  obtain ⟨lo,up⟩ := mem_Icc.mp hj
  exact vandermonde gcd_good lo (by omega)

lemma base_prime_power (hp : p.Prime) (h : p ∣ baseGcd t t) : ∃ s : ℕ, t+1=p^s := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (Nat.succ_pos t) ?_⟩
  exact fun _ hi => Nat.modEq_zero_iff_dvd.mpr (dvd_trans h (dvd_trans base_dvd (gcd_dvd hi)))

lemma all_lower (ha : 2 ≤ a) (ht : 0<t) :
    divides ((baseGcd t t : ℤ)^(m+2-a)) a t m := by
  by_cases h : IsPrimePow (t+1)
  · have hg := base_dvd (t:=t)
    rw [Choose.gcd_choose_eq_minFac_of_isPrimePow h] at hg
    have hp := Nat.minFac_prime h.ne_one
    obtain ⟨q,k,hq,_,he⟩ := (isPrimePow_nat_iff _).mp h
    have hd : (t+1).minFac ∣ q^k := by rw [he]; exact Nat.minFac_dvd _
    have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
    rw [eq] at hg
    intro I _ _ F x hx
    exact dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hg) _)
      (rate_of_power (by omega : 1 ≤ a) hq he.symm m I F x hx)
  · have hg := base_dvd (t:=t)
    rw [Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) h] at hg
    intro I _ _ F x hx
    simp [Nat.eq_one_of_dvd_one hg]

lemma word_to_pair (ha : 2 ≤ a) {D : ℤ} (h : divides D a t m) : rung D t t m := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases e : a = 1
    · subst a; exact start h
    exact ih (by omega) (down h)

theorem sandwich : sandwichQuestion := by
  intro a t m ha ht
  exact ⟨all_lower ha ht,fun _ h => upper_content ht (word_to_pair ha h)⟩

theorem any_step : anyStepQuestion := by
  intro p a t m hp ha ht
  constructor
  · intro h
    have hd := (sandwich a t m ha ht).2 p h
    have hn : p ∣ (baseGcd t t)^m := by exact_mod_cast hd
    have pw := base_prime_power hp (hp.dvd_of_dvd_pow hn)
    exact ⟨(first_exact p a t m hp (by omega) ht pw).mp h,pw⟩
  · rintro ⟨hle,pw⟩
    exact (first_exact p a t m hp (by omega) ht pw).mpr hle
end Tilt.Kneser
