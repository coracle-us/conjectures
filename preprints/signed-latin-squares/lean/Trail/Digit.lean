import Trail.Derivative
import Trail.Stabilizers
import Trail.Columns
/-! # The first possible digit as a signed sum of four disjoint matchings -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

lemma aggregate_fin (hp : 3 ≤ p) :
    (p:ℤ)^4 ∣ ∑ a ∈ legal (Fin (2*p+1)), err p a := by
  let e : Fin (2*p+1) ≃ Nodes p := (Fintype.equivFinOfCardEq size).symm
  have he : ∑ a ∈ legal (Fin (2*p+1)), err p a = ∑ a ∈ legal (Nodes p), err p a := by
    rw [legal,legal,sum_filter,sum_filter]
    exact Fintype.sum_equiv (move e) _ _ fun a => by rw [good_move,err_move]
  rw [he]; exact aggregate hp

lemma prime_lead (hp : 5 ≤ p) :
    (p:ℤ)*primeTerm p ≡ lead p (Fin (2*p+1)) [ZMOD (p:ℤ)^4] := by
  symm
  rw [Int.modEq_iff_dvd,primeTerm,marked_formula (2*p+1)]
  simpa only [err,sum_sub_distrib,← mul_sum,total,lead,legal] using
    aggregate_fin (p:=p) (by omega)

theorem fixed_digit (hp : 5 ≤ p) :
    unipotentSignedCount (2*p+2) ≡ 2 * lead p (Fin (2*p+1)) [ZMOD (p:ℤ)^4] :=
  (derivative_digit hp).trans ((prime_lead hp).mul_left _)

lemma lead_three (hp : 5 ≤ p) : (p:ℤ)^3 ∣ lead p (Fin (2*p+1)) := by
  have h := (prime_lead hp).symm.of_dvd (pow_dvd_pow (p:ℤ) (show 3 ≤ 4 by decide))
  exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr
    (by rw [pow_succ'];exact mul_dvd_mul dvd_rfl (prime_two hp))))

lemma twoblock : ∃ u : ℕ,
    (((2*p+1)!:ℕ):ℤ) = (p:ℤ)^2 * (u:ℤ) ∧ (p:ℤ) ∣ ((u:ℤ)-2) := by
  obtain ⟨u,e,v⟩ := Rotation.split_factorial p 2 1
  refine ⟨u,by rw [e,Nat.cast_mul,Nat.cast_pow],?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [v,Rotation.unit]
  norm_num

def F (p : ℕ) := four (Fin (2*p+1)) (p-2)

theorem matchings (hp : 5 ≤ p) :
    (p:ℤ)^5 ∣ F p ∧
    (p:ℤ)^2 * unipotentSignedCount (2*p+2) ≡ F p [ZMOD (p:ℤ)^6] := by
  obtain ⟨u,e,du⟩ := twoblock (p:=p)
  have ef : F p = (p:ℤ)^2 * ((u:ℤ) * lead p (Fin (2*p+1))) := by
    rw [F,four_formula (V:=Fin (2*p+1)) (p:=p) (Fintype.card_fin _) (by omega),e,mul_assoc]
    rfl
  rw [ef]
  have dl := lead_three hp
  constructor
  · rw [show 5=2+3 by decide,pow_add]
    exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right dl _)
  · rw [Int.modEq_iff_dvd,← mul_sub,show 6=2+4 by decide,pow_add]
    apply mul_dvd_mul dvd_rfl
    rw [← Int.modEq_iff_dvd]
    apply (fixed_digit hp).trans
    rw [Int.modEq_iff_dvd,← sub_mul,pow_succ' _ 3]
    exact mul_dvd_mul du dl

end Trail
