/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
The adjointness proof adapts fis_mul_detC in AlonTarsiConstants/Cayley.lean
by Nils Juenemann (Apache 2.0) to a partial determinant.
-/
import Rect.Routes
import Rect.Content

/-!
# Alternating sums inside a routing

Every choice of k entries yields a k-minor. Repeated labels give zero.
Otherwise row and column permutations reduce to a leading principal minor.
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {k m n r : ℕ} {z : ℤ}

def testDet (v u : Fin k → Fin m) :=
  ((Matrix.mvPolynomialX (Fin m) (Fin m) ℂ).submatrix v u).det

def testSum (r : ℕ) (B : Table m) (v u : Fin k → Fin m) : ℤ :=
  ∑ π : Perm (Fin k), sgn π * signed r (B + links v u π)

lemma test_expand (v u : Fin k → Fin m) :
    testDet v u = ∑ π : Perm (Fin k), monomial (links v u π) (sgn π : ℂ) := by
  rw [testDet,←Matrix.det_transpose, Matrix.det_apply]
  refine sum_congr rfl fun π _ => ?_
  rw [links,arm,monomial_sum_index,Units.smul_def,zsmul_eq_mul]
  simp [Matrix.mvPolynomialX,X,sgn,map_intCast]

lemma test_fis (r : ℕ) (B : Table m) (v u : Fin k → Fin m) :
    (testSum r B v u : ℂ) =
      fis (monomial B 1 * testDet v u) (detC m ^ r) := by
  rw [test_expand,mul_sum,fis_sum_left]
  simp only [testSum,signed, Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  refine sum_congr rfl fun π _ => ?_
  rw [monomial_mul_monomial,fis_monomial,coeff_detC_pow]
  ring

lemma test_inj (B : Table m) {v u : Fin k → Fin m} (h : testSum r B v u ≠ 0) :
    Function.Injective v ∧ Function.Injective u := by
  have hn : testDet v u ≠ 0 := by
    intro he
    have H := test_fis r B v u
    rw [he,mul_zero,fis_zero_left] at H
    exact h (by exact_mod_cast H)
  constructor
  · intro a b hab
    by_contra hne
    apply hn
    apply Matrix.det_zero_of_row_eq hne
    funext j
    simp [hab]
  · intro a b hab
    by_contra hne
    apply hn
    apply Matrix.det_zero_of_column_eq hne
    intro j
    simp [hab]

lemma fis_subdet (f : Fin k → Fin m) (q P : MatPoly m) :
    fis (q * subdet f) P = fis q (minorOp f P) := by
  rw [subdet_sum,mul_sum,fis_sum_left,minorOp,fis_sum_right]
  refine sum_congr rfl fun π _ => ?_
  let l := (List.ofFn fun i => (π i,i)).map (embed f)
  have hx : (l.map X).prod = monomial (termExp f π) (1 : ℂ) := by
    unfold l
    rw [List.map_ofFn,List.map_ofFn,List.prod_ofFn,termExp,monomial_sum_one]
    rfl
  have h : q * monomial (termExp f π) (sgn π : ℂ) = C (sgn π : ℂ) * (q * (l.map X).prod) := by
    rw [hx,←mul_assoc,mul_comm (C _) q,mul_assoc,C_mul_monomial,mul_one]
  rw [h,fis_C_mul_left,fis_mul_prod_X, fis_C_mul_right]

lemma subdet_map (f : Fin k → Fin m) :
    subdet f = MvPolynomial.map (Int.castRingHom ℂ)
      (((Matrix.mvPolynomialX (Fin m) (Fin m) ℤ).submatrix f f).det) := by
  rw [subdet,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

theorem test_principal (e : Fin k ⊕ Fin n ≃ Fin m) (hk : 0 < k)
    (hd : ∀ d : Table m, z ∣ signed r d) (B : Table m) :
    (rising (r+1) k : ℤ) * z ∣ testSum (r+1) B (left e) (left e) := by
  let Q := ((Matrix.mvPolynomialX (Fin m) (Fin m) ℤ).submatrix (right e) (right e)).det
  have hdiv : Divided univ z (detX m ^ r) := by
    intro d
    simpa only [signed,mfact,Nat.cast_prod] using hd d
  have H : z ∣ (mfact B : ℤ) * (detX m ^ r * Q).coeff B := by
    simpa only [mfact,Nat.cast_prod,mul_one] using
      (hdiv.mul (Divided.one_left Q)) B
  suffices heq : (rising (r+1) k : ℤ) * ((mfact B : ℤ) * (detX m ^ r * Q).coeff B) =
      testSum (r+1) B (left e) (left e) from
    heq ▸ mul_dvd_mul_left (rising (r+1) k : ℤ) H
  apply Int.cast_injective (α := ℂ)
  rw [test_fis, show testDet (left e) (left e) = subdet (left e) from rfl,
    fis_subdet,cayley_minor _ hk, mul_assoc,fis_C_mul_right,fis_monomial,mul_one]
  have he : detC m ^ r * subdet (right e) =
      MvPolynomial.map (Int.castRingHom ℂ) (detX m ^ r * Q) := by
    rw [detC_eq_map,subdet_map,map_mul,map_pow]
  rw [he,coeff_map, Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rfl

end Rect
end
