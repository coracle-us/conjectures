import Pivot.Wilson
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

variable [Fact p.Prime]

lemma one_value (hp : 5 ≤ p) (a : Fin 2) (z : Fin 3) :
    ∃ u : ℤ, crossSum p a z = (p:ℤ)^4 * u ∧
       (36:ZMod p)*u = (coef z : ZMod p) * D p a z := by
  obtain ⟨v,e,hv⟩ := Rotation.split_factorial p 2 0
  rw [Nat.add_zero] at e
  norm_num [Rotation.unit] at hv
  have eq := ratio p a z hp
  rw [e,Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,mul_assoc] at eq
  have hd : (p:ℤ)^4 ∣ crossSum p a z :=
    (price_coprime hp z).pow.dvd_of_dvd_mul_right ⟨_,eq⟩
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,hu,?_⟩
  rw [hu,mul_assoc] at eq
  have h := mul_left_cancel₀ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega)) eq
  have he := congrArg (fun x : ℤ => (x:ZMod p)) h
  push_cast at he
  rw [hv] at he
  apply mul_left_cancel₀ (four_ne hp)
  calc
    _ = (144:ZMod p)*u := by ring
    _ = (coef z : ZMod p) * ((u : ZMod p) * (charge p z : ZMod p)^2) := by
      rw [←prices_times hp z]
      ring
    _ = _ := by rw [he]; ring

lemma other_coprime (hp : 5 ≤ p) (a : Fin 2) :
    IsCoprime (p:ℤ) ((p-2-a.val : ℕ) : ℤ) := by
  rw [(Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd]
  exact_mod_cast Nat.not_dvd_of_pos_of_lt (show 0 < p-2-a.val by omega)
    (show p-2-a.val < p by omega)

lemma together (hp : 5 ≤ p) (a : Fin 2) :
    ∃ w : ℤ, smallK p a = (p:ℤ)^4 * w ∧
       (36:ZMod p)*(2+(a.val:ZMod p))^2*w = E p a := by
  obtain ⟨u,x,hx⟩ := one_value hp a 0
  obtain ⟨v,y,hy⟩ := one_value hp a 1
  obtain ⟨s,z,hz⟩ := one_value hp a 2
  have eq := (sum_cross p a).symm
  rw [Fin.sum_univ_three,x,y,z,←mul_add,←mul_add] at eq
  obtain ⟨w,hw⟩ := (other_coprime hp a).pow.dvd_of_dvd_mul_right
    (show (p:ℤ)^4 ∣ smallK p a * ((p-2-a.val:ℕ):ℤ)^2 from ⟨_,eq⟩)
  refine ⟨w,hw,?_⟩
  rw [hw,mul_assoc] at eq
  have h := mul_left_cancel₀ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega)) eq
  have he := congrArg (fun t : ℤ => (t:ZMod p)) h
  push_cast at he
  rw [Nat.cast_sub (show a.val ≤ p-2 by omega),Nat.cast_sub (by omega : 2 ≤ p),
     ZMod.natCast_self] at he
  norm_num [coef] at hx hy hz
  unfold E
  push_cast
  norm_num at he
  linear_combination 36*he + hx + hy + hz

end Pivot
