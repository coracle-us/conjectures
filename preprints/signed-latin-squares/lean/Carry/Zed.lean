import Carry.Clamping
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]
variable {S D : Finset ℤ} {u' v' y' x' : ℤ}

lemma zprod (p : ℕ) [Fact p.Prime] {ι : Type} (s : Finset ι) (g : ι → ℤ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValInt p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValInt p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, g j ≠ 0 := fun j hj => hg j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,padicValInt.mul (hg _ (mem_insert_self ..))
      (prod_ne_zero_iff.mpr hs),ih hs]

lemma hd_nonzero (r : ℕ) : denominator r ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

lemma hd_val (p r : ℕ) [Fact p.Prime] : padicValInt p (denominator r) = F p r := by
  rw [denominator,zprod _ _ _ (prod_ne_zero_iff.mp (hd_nonzero r))]
  simp only [padicValInt.of_nat,F,f]

lemma factor_ne (x' : ℤ) (S : Finset ℤ) :
    ∀ y ∈ S.filter (· < x'), x'-y ≠ 0 :=
  fun _ hy => sub_ne_zero.mpr (mem_filter.mp hy).2.ne'

lemma weighted_ne (m : ℕ) (hS : 0 ∉ S) : weighted m S ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (by rintro rfl;exact hS hi))
    (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr (factor_ne i S))

lemma weighted_zero (hm : 0 < m) (hS : 0 ∈ S) : weighted m S = 0 := by
  rw [weighted,prod_eq_zero (f:=fun x : ℤ => x^m) hS (zero_pow hm.ne'),zero_mul]

lemma weighted_val (p m : ℕ) [Fact p.Prime] (hS : 0 ∉ S) :
    padicValInt p (weighted m S) = ptcost p m S := by
  have ha (x : ℤ) (hx : x ∈ S) : x^m ≠ 0 := pow_ne_zero _ (by rintro rfl;exact hS hx)
  have hb (x : ℤ) (_ : x ∈ S) : ∏ y ∈ S with y < x, (x-y) ≠ 0 :=
    prod_ne_zero_iff.mpr (factor_ne x S)
  rw [weighted,padicValInt.mul (prod_ne_zero_iff.mpr ha) (prod_ne_zero_iff.mpr hb),
    zprod _ _ _ ha,zprod _ _ _ hb,ptcost,ppair,mul_sum]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [padicValInt,Int.natAbs_pow,padicValNat.pow]
    rfl
  exact sum_congr rfl fun x _ => by rw [zprod _ _ _ (factor_ne x S),sum_filter]

lemma weighted_all (hm : 0 < m) :
    (∀ S : Finset ℤ, S.card = r → (p:ℤ)^z ∣ weighted m S) ↔ z ≤ opt p m r := by
  constructor
  · intro h
    obtain ⟨S,hs,hz,ho⟩ := optimal p m r
    have he := ((padicValInt_dvd_iff _ _).mp (h S hs)).resolve_left (weighted_ne m hz)
    rwa [weighted_val _ _ hz,ho] at he
  intro h S hs
  by_cases hz : 0 ∈ S
  · rw [weighted_zero hm hz]
    exact dvd_zero _
  rw [padicValInt_dvd_iff,weighted_val p m hz]
  exact Or.inr (h.trans (opt_le p m hs hz))

lemma den_shift (p z r : ℕ) [Fact p.Prime] (x : ℤ) :
    (p:ℤ)^z ∣ x * denominator r ↔ (p:ℤ)^(z-F p r) ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [padicValInt_dvd_iff,padicValInt_dvd_iff,
    padicValInt.mul hx (hd_nonzero r),hd_val,or_iff_right (mul_ne_zero hx (hd_nonzero r)),
    or_iff_right hx]
  omega

lemma full_prime (p z r : ℕ) [Fact p.Prime] (hm : 0 < m) :
    (∀ M : ArrayExp m, (p:ℤ)^z ∣ signed r M * denominator r) ↔
      ∀ S : Finset ℤ, S.card = r → (p:ℤ)^z ∣ weighted m S := by
  have hl := (exact_opt (p:=p) (r:=r) (z:=0) hm).mp (by simp)
  simp only [den_shift]
  change (∀ M : Ladder.Board m, (p:ℤ)^(z-F p r) ∣ Ladder.divided r M) ↔ _
  rw [exact_opt hm,weighted_all hm]
  omega

lemma zall (a b : ℤ) :
    a ∣ b ↔ ∀ p z : ℕ, p.Prime → (p:ℤ)^z ∣ a → (p:ℤ)^z ∣ b := by
  rw [←Int.natAbs_dvd_natAbs,Nat.dvd_iff_prime_pow_dvd_dvd]
  simp only [←Int.natCast_pow,Int.natCast_dvd]

theorem fixed_divisor : FixedDivisor := by
  intro r m hm c
  constructor
  · intro h S hs
    rw [zall]
    intro p z hp hd
    have : Fact p.Prime := ⟨hp⟩
    exact (full_prime p z r hm).mp
      (fun M => hd.trans (mul_dvd_mul_right (h M) _)) S hs
  intro h M
  rw [←mul_dvd_mul_iff_right (hd_nonzero r),zall]
  intro p z hp hd
  have : Fact p.Prime := ⟨hp⟩
  exact (full_prime p z r hm).mpr (fun S hs => hd.trans (h S hs)) M

end Carry
