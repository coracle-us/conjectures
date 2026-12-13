import Onset.Repeated
set_option autoImplicit false
noncomputable section
namespace Onset
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
variable {p r m n k a b d s t z : ℕ}


lemma ann_reduce [hp : Fact p.Prime] {K : Ideal (ZPoly m)}
    (hpK : (p:ZPoly m) ∈ K)
    (hm : Socle.Generic.minors ℤ m m k ≤ K)
    (hd : Socle.entries (Socle.Generic.matrix ℤ m m) p ^ (m*d+1) ≤ K) :
    Socle.entries (Socle.Generic.matrix ℤ m m) 1 ^ (m*k*(p-1)+p*(m*d)+1) ≤ K := by
  by_cases ht : K = ⊤
  · rw [ht]
    exact le_top
  have : Nontrivial (ZPoly m ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr ht
  have : CharP (ZPoly m ⧸ K) p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [←map_natCast (Ideal.Quotient.mk K),Ideal.Quotient.eq_zero_iff_mem]
    exact hpK
  have he := Socle.first_step (p:=p) (Socle.Generic.minors_kill ℤ m m k K hm) (m*d)
  rw [←Socle.map_zero_criterion,Ideal.map_pow,Socle.entries_map] at hd ⊢
  exact bot_unique (he.trans_eq hd)

/-- The p-saturated induction uses only ideal powers, without lifting bases. -/
theorem bridge [Fact p.Prime]
    (hw : ∀ M : Table m, (p:ℤ)^a ∣ signed (r+1) M)
    (hg : ∀ M : Table (m+1), (p:ℤ)^b ∣ signed r M)
    (hz : z ≤ a+d+1) (hk : z ≤ b + risingVal p (r+1) (k+1))
    (hl : k*(p-1) + p*d < r+1) :
    ∀ M : Table (m+1), (p:ℤ)^z ∣ signed (r+1) M := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hh := ann_reduce (one_more (ih (by omega) (by omega)))
      (incl_minor _ k hg hk) (in_power d hw hz)
    intro M
    by_cases h : (detX (m+1) ^ (r+1)).coeff M = 0
    · simp [signed,h]
    apply take_mono
    refine by_degree (le_trans (Ideal.pow_le_pow_right ?_) hh) M h
    have he := Nat.mul_lt_mul_of_pos_left hl (Nat.succ_pos m)
    rw [mul_add,←mul_assoc,mul_left_comm (m+1) p d] at he
    exact he
end Onset
