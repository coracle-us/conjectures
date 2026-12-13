import Ladder.Sync
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open scoped Nat
variable {F : R →ₗ[K] K} {S T : Rates m}
variable [Fact p.Prime]

def fee (p : ℕ) (A : Grid m) : ℕ := ∑ i, ∑ j, padicValNat p (A i j)!

lemma fee_add (p : ℕ) [Fact p.Prime] (A B : Grid m) :
    fee p A + fee p B ≤ fee p (A+B) := by
  unfold fee
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    ←padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
  exact pow_padicValNat_dvd.trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma fee_add_sm (p : ℕ) [Fact p.Prime] (A B : Grid m) (ha : ∀ i j, A i j < p) :
    fee p (A+p • B) = fee p B + area B := by
  unfold fee area
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_comm (A i j)]
  rw [padicValNat_factorial_mul_add _ (ha i j),padicValNat_factorial_mul]

lemma fee_smul (p : ℕ) [Fact p.Prime] (A : Grid m) :
    fee p (p • A) = fee p A + area A := by
  simpa only [zero_add] using fee_add_sm p 0 A
    (by intro i j; exact (Fact.out : p.Prime).pos)

lemma area_smul (x : ℕ) (A : Grid m) : area (x • A) = x * area A := by
  simp only [area,Pi.smul_apply,smul_eq_mul,mul_sum]

lemma value_scale (Y : Mat m R) (A : Grid m) (x : ℕ) :
    value Y (x • A) = value Y A ^ x := by
  simp only [value,Pi.smul_apply,smul_eq_mul,←prod_pow]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  rw [Nat.mul_comm,pow_mul]

lemma fee_strict (p : ℕ) [Fact p.Prime] (A : Grid m) {i j : Fin m} (h : p ≤ A i j) :
    0 < fee p A := by
  have hp := (Fact.out : p.Prime).pos
  have he : 1 ≤ padicValNat p (A i j)! := by
    rw [←padicValNat_dvd_iff_le (Nat.factorial_ne_zero _),pow_one]
    exact Nat.dvd_factorial hp h
  exact he.trans ((single_le_sum (f:=fun j => padicValNat p (A i j)!)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f:=fun i => ∑ j, padicValNat p (A i j)!)
        (fun _ _ => Nat.zero_le _) (mem_univ i)))

def low (p : ℕ) (A : Grid m) : Grid m := fun i j => A i j % p
def high (p : ℕ) (A : Grid m) : Grid m := fun i j => A i j / p

lemma split (p : ℕ) (A : Grid m) : low p A + p • high p A = A := by
  funext i j
  exact Nat.mod_add_div _ _

lemma low_lt (p : ℕ) [Fact p.Prime] (A : Grid m) (i j : Fin m) :
    low p A i j < p := Nat.mod_lt _ (Fact.out : p.Prime).pos

lemma fee_split (p : ℕ) [Fact p.Prime] (A : Grid m) :
    fee p A = fee p (high p A) + area (high p A) := by
  have h := fee_add_sm p _ (high p A) (low_lt p A)
  rwa [split] at h

lemma area_split (p : ℕ) (A : Grid m) :
    area A = area (low p A) + p*area (high p A) := by
  rw [←area_smul,←area_add,split]

lemma value_split (p : ℕ) (Y : Mat m R) (A : Grid m) :
    value Y A = value Y (low p A) * (value Y (high p A)) ^ p := by
  rw [←value_scale,←value_add,split]

end Ladder
