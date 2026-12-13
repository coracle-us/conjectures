import Crossing.Sort
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Pivot
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

open CrossingSheet

lemma scale [Fact p.Prime] (hp : 5 ≤ p) : (basic p : ZMod p) = 6 := by
  have h1 := ZMod.wilsons_lemma p
  have h2 := prod_leftover hp (n:=1) (by decide)
  norm_num at h2
  have he : ((p-2)! : ZMod p) = 1 := h2
  simp [basic,he]

theorem vanish : Vanish := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := vanishing h
  obtain ⟨v,e,hv⟩ := Rotation.split_factorial p 2 0
  rw [Nat.add_zero] at e
  norm_num [Rotation.unit] at hv
  have eq := Pivot.ratio p 0 2 h
  rw [hw,pow_succ] at eq
  rw [e,Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,
      mul_assoc,mul_assoc,mul_assoc ((p:ℤ)^4)] at eq
  have hc := mul_left_cancel₀ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega)) eq
  have hf := congrArg (fun t : ℤ => (t : ZMod p)) hc
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast at hf ⊢
  simp only [hv,ZMod.natCast_self,zero_mul] at hf
  apply mul_left_cancel₀ (four_ne h)
  rw [mul_zero]
  linear_combination -hf

lemma double_digit [Fact p.Prime] (h : 5 ≤ p) {u : ℤ} (hu : smallK p 0 = (p:ℤ)^4*u) :
  ((AT (2*p+2) / (p:ℤ)^3 : ℤ) : ZMod p) = 2 * u := by
  have hp := (Fact.out : p.Prime)
  have hc := (Migrate.moment p hp h).2.2
  have hh := (reduction p hp h).2.2
  obtain ⟨v,hv,_⟩ := together h 1
  have hn := pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega)
  rw [Migrate.bit_eq,←smallK_sum,hu,hv,←mul_add,mul_left_comm,mul_left_comm ((p:ℤ)-2),pow_succ] at hc
  have hf := Int.ModEq.mul_left_cancel' hn hc
  rw [←smallK_sum,hu,hv,←mul_add,Int.mul_ediv_cancel_left _ hn] at hh
  simp only [←ZMod.intCast_eq_intCast_iff] at hf hh
  push_cast at hf hh
  simp only [ZMod.natCast_self] at hf
  linear_combination hh + 2*hf

theorem one_count : OneCount := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨(reduction p hp h).2.1,?_⟩
  obtain ⟨w,hw⟩ := vanishing h
  obtain ⟨v,e,hv⟩ := Rotation.split_factorial p 2 0
  obtain ⟨u,hu,_⟩ := together h 0
  rw [Nat.add_zero] at e
  norm_num [Rotation.unit] at hv
  have hc : before p = (p:ℤ)^4 * (u * ((p:ℤ)-2) * 4 - p*w) := by
    have he := sum_before p
    rw [hw,hu,Nat.cast_sub (show 2 ≤ p by omega)] at he
    norm_num at he
    linear_combination he
  have eq := mixed_ratio p h
  rw [hc,e,Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul,mul_assoc,mul_assoc ((p:ℤ)^4)] at eq
  have hy := mul_left_cancel₀ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega)) eq
  have hf := congrArg (fun t : ℤ => (t : ZMod p)) hy
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast at hf ⊢
  rw [hv,scale h,(price_mod h).2.2,ZMod.natCast_self] at hf
  rw [double_digit h hu]
  apply mul_left_cancel₀ (four_ne h)
  linear_combination -hf

end Crossing
