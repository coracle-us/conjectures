import Pivot.Partition
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

variable [Fact p.Prime]

lemma prod_leftover (hp : 5 ≤ p) {n : ℕ} (hn : n ≤ 3) :
   -((n:ZMod p)) * ((p-(n+1))! : ZMod p) = ((p-n)! : ZMod p) := by
  have e := Nat.mul_factorial_pred (show p-n ≠ 0 by omega)
  rw [show p-(n+1)=p-n-1 by omega]
  have hh := congrArg (fun x : ℕ => (x:ZMod p)) e
  simpa only [Nat.cast_mul,Nat.cast_sub (show n ≤ p by omega),ZMod.natCast_self,zero_sub] using hh

def coef (z : Fin 3) : ℤ := if z=2 then 16 else if z=1 then 9 else 1

lemma small_ne (hp : 5 ≤ p) {n : ℕ} (hn : n < 5) (hz : 0 < n) :
    (n:ZMod p) ≠ 0 := by
  have hu : ¬(p:ℤ) ∣ ((n:ℕ):ℤ) := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt hz (show n < p by omega)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
  simpa only [Int.cast_natCast] using hu

lemma price_mod (hp : 5 ≤ p) :
    ((charge p 0 : ℤ) : ZMod p) = -12 ∧
    ((charge p 1 : ℤ) : ZMod p) = -4 ∧
    ((charge p 2 : ℤ) : ZMod p) = 3 := by
  have h1 := ZMod.wilsons_lemma p
  have h2 := prod_leftover hp (n:=1) (by decide)
  have h3 := prod_leftover hp (n:=2) (by decide)
  have h4 := prod_leftover hp (n:=3) (by decide)
  norm_num at h2 h3 h4
  have ha : ((p-2)! : ZMod p) = 1 := h2
  have hb : (2:ZMod p) * ((p-3)! : ZMod p) = -1 := by linear_combination -h3 - ha
  have hc : (6:ZMod p) * ((p-4)! : ZMod p) = 1 := by linear_combination -2*h4 - hb
  norm_num [charge,h1,ha]
  constructor
  · linear_combination 12*hb
  constructor
  · linear_combination 4*hc
  · linear_combination -3*hb

lemma prices_times (hp : 5 ≤ p) (z : Fin 3) :
    (coef z : ZMod p) * (charge p z : ZMod p)^2 = 144 := by
  obtain ⟨u,v,w⟩ := price_mod hp
  fin_cases z <;> norm_num [u,v,w,coef]

lemma four_ne (hp : 5 ≤ p) : (4:ZMod p) ≠ 0 := by
  simpa using small_ne hp (n:=4) (by decide) (by decide)

lemma price_coprime (hp : 5 ≤ p) (z : Fin 3) : IsCoprime (p:ℤ) (charge p z) := by
  rw [(Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro e
  have hc := prices_times hp z
  rw [e,zero_pow (by decide : 2≠0),mul_zero] at hc
  have h3 : (3:ZMod p) ≠ 0 := by simpa using small_ne hp (n:=3) (by decide) (by decide)
  apply pow_ne_zero 2 (mul_ne_zero (four_ne hp) h3)
  rw [hc]
  norm_num

end Pivot
