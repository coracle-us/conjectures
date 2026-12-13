import Rotation.Normalize
/-!
# Integer monic interpolation with loss allowed
We retain the contribution of the evaluation of the monic divisor
even when it vanishes at the requested residue.
-/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

lemma add_node {R : Type} [CommRing R] {F A : R[X]} {w : R} {k : ℕ}
    (ha : A ∣ F) (hb : (X-C w)^k ∣ F) :
    A * (X-C w)^k ∣ C (A.eval w ^ k) * F := by
  let Y := C (A.eval w)
  rw [map_pow]
  have hd : A ∣ Y^k - (Y-A)^k := by
    have h : A ∣ Y - (Y-A) := by simp
    exact h.trans (sub_dvd_pow_sub_pow _ _ k)
  have hm : X-C w ∣ Y-A := by
    simp [dvd_iff_isRoot,IsRoot.def,Y]
  have hx := dvd_add (mul_dvd_mul hd hb) (mul_dvd_mul ha (pow_dvd_pow_of_dvd hm k))
  rw [mul_comm F,← add_mul,sub_add_cancel] at hx
  exact hx

variable {p r : ℕ} {F P : ℤ[X]}

lemma remainder (hP : P.Monic) (c : ℤ)
    (hd : reduce p r P ∣ reduce p r (C c * F)) (x : ℤ) :
    (p:ℤ)^r ∣ c * (F %ₘ P).eval x := by
  have h : reduce p r (C c * (F %ₘ P)) = reduce p r 0 := by
    rw [← smul_eq_C_mul,← smul_modByMonic,smul_eq_C_mul]
    unfold reduce
    rw [Polynomial.map_modByMonic _ hP,Polynomial.map_zero]
    exact (modByMonic_eq_zero_iff_dvd (hP.map _)).mpr hd
  have e := collapsed_coeff p r h x
  rw [eval_mul,eval_C,eval_zero] at e
  exact Int.modEq_zero_iff_dvd.mp e

lemma small_quotient [hp : Fact p.Prime] (hP : P.Monic)
    (higher : ∀ i, P.natDegree ≤ i → (p:ℤ)^r ∣ F.coeff i) (x : ℤ) :
    (p:ℤ)^r ∣ (F /ₘ P).eval x := by
  by_cases hr : r = 0
  · simp [hr]
  let _ : Fact (1 < p^r) := ⟨one_lt_pow₀ hp.out.one_lt hr⟩
  have h : reduce p r (F /ₘ P) = reduce p r 0 := by
    unfold reduce
    rw [Polynomial.map_divByMonic _ hP,Polynomial.map_zero,
      divByMonic_eq_zero_iff (hP.map _),
      degree_eq_natDegree (hP.map _).ne_zero,hP.natDegree_map,degree_lt_iff_coeff_zero]
    exact fun i hi => reduced_coeff.mpr (higher i hi)
  have e := collapsed_coeff p r h x
  rw [eval_zero] at e
  exact Int.modEq_zero_iff_dvd.mp e

lemma constant_quotient [Fact p.Prime] (hP : P.Monic)
    (higher : ∀ i, P.natDegree < i → (p:ℤ)^r ∣ F.coeff i) (x : ℤ) :
    (F /ₘ P).eval x ≡ F.coeff P.natDegree [ZMOD (p:ℤ)^r] := by
  have h : (p:ℤ)^r ∣ ((F-P*C (F.coeff P.natDegree)) /ₘ P).eval x := by
    apply small_quotient hP
    intro i hi
    rw [coeff_sub,coeff_mul_C]
    rcases hi.eq_or_lt with he|hl
    · subst i
      rw [hP.coeff_natDegree,one_mul,sub_self]
      exact dvd_zero _
    · rw [coeff_eq_zero_of_natDegree_lt hl,zero_mul,sub_zero]
      exact higher i hl
  rw [sub_divByMonic,mul_divByMonic_cancel_left _ hP,eval_sub,eval_C] at h
  exact (Int.modEq_iff_dvd.mpr h).symm

end Positive
