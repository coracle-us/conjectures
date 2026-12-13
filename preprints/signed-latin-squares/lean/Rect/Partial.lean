/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Diagonal

/-!
# Partial determinants and integrality
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat

noncomputable section
namespace Rect

abbrev Cell (m : ℕ) := Fin m × Fin m

variable {m k : ℕ}

def subdet (f : Fin k → Fin m) : MatPoly m :=
  ((Matrix.mvPolynomialX (Fin m) (Fin m) ℂ).submatrix f f).det

def embed (f : Fin k → Fin m) (i : Cell k) : Cell m := (f i.1, f i.2)

/-- Principal minor of the matrix of partial derivatives. -/
def minorOp (f : Fin k → Fin m) (P : MatPoly m) : MatPoly m :=
  ∑ σ : Perm (Fin k), C (sgn σ : ℂ) *
    pderivList ((List.ofFn fun i => (σ i, i)).map (embed f)) P

/-- Divisibility with a witness in ℤ for every divided coefficient. -/
def Multiple (a : ℤ) (P : MatPoly m) : Prop :=
  ∀ d : Table m, ∃ z : ℤ, (mfact d : ℂ) * P.coeff d = (a : ℂ) * z

lemma Multiple.det {r : ℕ} {a : ℤ} (h : ∀ d : Table m, a ∣ signed r d) :
    Multiple a (detC m ^ r) := by
  intro d
  obtain ⟨z,hz⟩ := h d
  refine ⟨z, ?_⟩
  rw [coeff_detC_pow]
  unfold signed at hz
  exact_mod_cast hz

lemma Multiple.diff {a : ℤ} {P : MatPoly m} (h : Multiple a P) (v : Cell m) :
    Multiple a (pderiv v P) := by
  intro d
  obtain ⟨z,hz⟩ := h (d + Finsupp.single v 1)
  refine ⟨z, ?_⟩
  have h1 := fis_X_mul v (monomial d 1) P
  rw [mul_comm, X, monomial_mul_monomial, one_mul, fis_monomial, fis_monomial,
    mul_one, mul_one] at h1
  exact h1.symm.trans hz

lemma Multiple.list {a : ℤ} {P : MatPoly m} (h : Multiple a P) (l : List (Cell m)) :
    Multiple a (pderivList l P) := by
  induction l generalizing P with
  | nil => exact h
  | cons v l ih => exact ih (h.diff v)

lemma Multiple.minor {a : ℤ} {P : MatPoly m} (h : Multiple a P) (f : Fin k → Fin m) :
    Multiple a (minorOp f P) := by
  intro d
  let L := fun σ : Perm (Fin k) => (List.ofFn fun i => (σ i, i)).map (embed f)
  choose z hz using fun σ => h.list (L σ) d
  refine ⟨∑ σ, sgn σ * z σ, ?_⟩
  rw [minorOp, coeff_sum, mul_sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [coeff_C_mul, Int.cast_mul, mul_left_comm, hz σ, mul_left_comm]

lemma pderivList_mul_right (P Q : MatPoly m) (l : List (Cell m))
    (h : ∀ v ∈ l, pderiv v Q = 0) :
    pderivList l (P * Q) = pderivList l P * Q := by
  induction l generalizing P with
  | nil => rfl
  | cons v l ih =>
    rw [pderivList, pderivList, pderiv_mul, h v (by simp), mul_zero, add_zero]
    exact ih _ fun w hw => h w (by simp [hw])

lemma minorOp_mul_right (f : Fin k → Fin m) (P Q : MatPoly m)
    (h : ∀ i : Cell k, pderiv (embed f i) Q = 0) :
    minorOp f (P * Q) = minorOp f P * Q := by
  rw [minorOp, minorOp, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, pderivList_mul_right]
  intro v hv
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  exact h w

lemma omega_C_mul (c : ℂ) (P : MatPoly k) :
    omega (C c * P) = C c * omega P := by
  rw [mul_comm, mul_comm (C c), omega, omega, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, pderivList_mul_right _ _ _ (fun _ _ => pderiv_C)]

lemma pderiv_specialize (f : Fin k → Fin m) (a : Cell m → MatPoly k)
    (ha : ∀ (i : Cell k) (w : Cell m), pderiv i (a w) = if w = embed f i then 1 else 0)
    (i : Cell k) (P : MatPoly m) :
    aeval a (pderiv (embed f i) P) = pderiv i (aeval a P) := by
  induction P using MvPolynomial.induction_on with
  | C x => simp [algebraMap_eq]
  | add p q ih ih' => simp only [map_add, ih, ih']
  | mul_X p w ih =>
    rw [pderiv_mul, map_add, map_mul, map_mul, ih, map_mul, aeval_X, pderiv_mul, ha,
      pderiv_X, Pi.single_apply, apply_ite (aeval a), map_zero, map_one]

lemma specialize_minor (f : Fin k → Fin m) (a : Cell m → MatPoly k)
    (ha : ∀ (i : Cell k) (w : Cell m), pderiv i (a w) = if w = embed f i then 1 else 0)
    (P : MatPoly m) :
    aeval a (minorOp f P) = omega (aeval a P) := by
  have hL : ∀ (l : List (Cell k)) (Q : MatPoly m),
      aeval a (pderivList (l.map (embed f)) Q) = pderivList l (aeval a Q) := by
    intro l
    induction l with
    | nil => intro Q; rfl
    | cons v l ih =>
      intro Q
      rw [List.map_cons, pderivList, pderivList, ih, pderiv_specialize f a ha]
  rw [minorOp, omega, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, aeval_C, algebraMap_eq, hL]

end Rect
end
