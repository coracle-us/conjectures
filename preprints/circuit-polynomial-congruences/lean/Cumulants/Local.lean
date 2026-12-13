import Cumulants.Scales
import Terraces.Endpoint
/-! Integral descent from the localization at the coefficient prime. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
open Polynomial AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime]

def coeffIdeal (p : ℕ) : Ideal ℤ[X] := Ideal.span {(p : ℤ[X])}
lemma coeff_prime (p : ℕ) [Fact p.Prime] : Prime (p:ℤ[X]) := by
  rw [← C_eq_natCast,Polynomial.prime_C_iff]
  exact Nat.prime_iff_prime_int.mp Fact.out

instance coeff_isPrime (p : ℕ) [Fact p.Prime] : (coeffIdeal p).IsPrime :=
  (Ideal.span_singleton_prime (coeff_prime p).ne_zero).mpr (coeff_prime p)

abbrev Loc (p : ℕ) [Fact p.Prime] := Localization.AtPrime (coeffIdeal p)
abbrev loc (p : ℕ) [Fact p.Prime] : ℤ[X] →+* Loc p := algebraMap _ _

lemma loc_unit (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (h : ¬(p:ℤ[X]) ∣ f) :
    IsUnit (loc p f) :=
  IsLocalization.map_units (Loc p) (⟨f,Ideal.mem_primeCompl_iff.mpr
    (fun e => h (Ideal.mem_span_singleton.mp e))⟩ : (coeffIdeal p).primeCompl)

lemma descend {k : ℕ} {f : ℤ[X]} (h : (p:Loc p)^k ∣ loc p f) :
    (p:ℤ[X])^k ∣ f := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (coeffIdeal p).primeCompl y
  have hn : ¬ (p:ℤ[X]) ∣ b.val := fun h => (Ideal.mem_primeCompl_iff.mp b.property)
    (Ideal.mem_span_singleton.mpr h)
  apply (coeff_prime p).pow_dvd_of_dvd_mul_right k hn
  refine ⟨a,IsLocalization.injective (Loc p) (coeffIdeal p).primeCompl_le_nonZeroDivisors ?_⟩
  change loc p (f*b.val) = loc p ((p:ℤ[X])^k*a)
  rw [_root_.map_mul,hy,mul_assoc,show y*loc p b.val=loc p a from he,
    _root_.map_mul,_root_.map_pow,_root_.map_natCast]

lemma unit_map (p : ℕ) [Fact p.Prime] (f : ℤ[X])
    (h : f.map (Int.castRingHom (ZMod p)) ≠ 0) : IsUnit (loc p f) := by
  apply loc_unit
  rintro ⟨y,rfl⟩
  apply h
  rw [Polynomial.map_mul,Polynomial.map_natCast,← C_eq_natCast,ZMod.natCast_self,
    _root_.map_zero,zero_mul]

lemma defect_ne (p : ℕ) [Fact p.Prime] : (X^p-X:(ZMod p)[X]) ≠ 0 := by
  intro h
  have he := congrArg (fun f : (ZMod p)[X] => f.coeff p) (sub_eq_zero.mp h)
  exact (Fact.out : p.Prime).ne_one (by simpa [coeff_X,eq_comm] using he)

lemma defect_unit (p : ℕ) [Fact p.Prime] : IsUnit (loc p (X^p-X)) := by
  apply unit_map
  simpa using defect_ne p

open Terraces (modJ)
lemma small_nonzero (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≤ p) :
    eval 1 (modJ p n) ≠ 0 := by
  let h := Int.castRingHom (ZMod p)
  rw [modJ,show (1:ZMod p) = h 1 by simp,Polynomial.eval_map_apply,
    circuitPolyStar_eval_one,_root_.map_pow,_root_.map_natCast]
  apply pow_ne_zero
  rw [Ne,ZMod.natCast_eq_zero_iff,(Fact.out : p.Prime).dvd_factorial]
  have := (Fact.out : p.Prime).pos
  omega

theorem star_nonzero (p : ℕ) [Fact p.Prime] (n : ℕ) : modJ p n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ p
    · exact fun he => small_nonzero p n hn (by rw [he,eval_zero])
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    have hp := (Fact.out : p.Prime).pos
    rw [hm,Terraces.lucas]
    refine mul_ne_zero (mul_ne_zero ?_ (ih m (by omega))) (pow_ne_zero _ (defect_ne p))
    intro he
    have hh := congrArg (eval (1-(m:ZMod p))) he
    rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,eval_zero] at hh
    exact small_nonzero p p le_rfl hh

theorem star_unit (p : ℕ) [Fact p.Prime] (n : ℕ) : IsUnit (loc p (circuitPolyStar n)) :=
  unit_map p _ (star_nonzero p n)

end Cumulants
