import GaugeStrongExtension
import GaugeStrongTrace

/-! # Converting an extension to laboratory and Pauli test matrices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type}

def labSlot : Lab β →ₗ[ℝ] Space β ι where
  toFun A := test A 0
  map_add' A D := by simp [test]
  map_smul' r A := by simp [test]

variable [DecidableEq β]

def dualG (g : Space β ι →ₗ[ℝ] ℝ) : Lab β := representative (g.comp labSlot)

theorem dualG_herm (g : Space β ι →ₗ[ℝ] ℝ) : (dualG g).IsHermitian := representative_herm _

variable [Fintype ι] [DecidableEq ι]

def wordSlot (w : ι → Fin 3) : Lab β →ₗ[ℝ] Space β ι where
  toFun A := test 0 (Pi.single w A)
  map_add' A D := by simp [test,Pi.single_add]
  map_smul' r A := by simp [test,Pi.single_smul']

def dualY (g : Space β ι →ₗ[ℝ] ℝ) : Coeff β ι :=
  fun w => representative (g.comp (wordSlot w))

omit [DecidableEq ι] in
theorem dualY_herm (g : Space β ι →ₗ[ℝ] ℝ) (w : ι → Fin 3) :
    (dualY g w).IsHermitian := representative_herm _

omit [DecidableEq β] in
theorem slots (C : Coeff β ι) :
    ∑ w, wordSlot w (C w) = test 0 C := by
  have h : ∑ w, Pi.single w (C w) = C := by
    funext w
    simp [Finset.sum_apply,Pi.single_apply]
  apply Prod.ext
  · simp [Prod.fst_sum,wordSlot,test]
  apply Prod.ext
  · simp [Prod.snd_sum,Prod.fst_sum,wordSlot,test]
  simpa [Prod.snd_sum,wordSlot,test] using h

variable [Fintype β] {g : Space β ι →ₗ[ℝ] ℝ} {B : Coeff β ι}

omit [Fintype ι] [DecidableEq ι] in
theorem dualG_trace {A : Lab β} (ha : A.IsHermitian) :
    (A*dualG g).trace.re = g (test A 0) := representative_trace _ ha

theorem dualY_trace {C : Coeff β ι} (hc : ∀ w, (C w).IsHermitian) :
    ∑ w, (C w * dualY g w).trace.re = g (test 0 C) := by
  rw [← slots C,map_sum]
  exact sum_congr rfl (fun w _ => representative_trace _ (hc w))

theorem dualG_one (he : ∀ l t, g (axis l t) = l - t*mu B)
    (hg : ∀ x, Separable (realize B x) → 0 ≤ g x) : (dualG g).trace = 1 := by
  have h := (dualG_trace (g := g) isHermitian_one).trans (extension_identity he hg)
  rw [Matrix.one_mul] at h
  rw [← hermitian_trace (dualG_herm _),h,Complex.ofReal_one]

theorem dualY_objective (hb : ∀ w, (B w).IsHermitian)
    (he : ∀ l t, g (axis l t) = l - t*mu B)
    (hg : ∀ x, Separable (realize B x) → 0 ≤ g x) :
    ∑ w, (B w * dualY g w).trace.re = mu B :=
  (dualY_trace hb).trans (extension_objective hb he hg)

omit [DecidableEq β] [Fintype β] in
theorem eval_herm {Y : Coeff β ι} (hy : ∀ w, (Y w).IsHermitian)
    (v : ι → Fin 3 → ℝ) : (eval Y v).IsHermitian := by
  exact isSelfAdjoint_sum _ (fun w _ => (hy w).smul (show IsSelfAdjoint (factor v w) from rfl))

def bundle (v : ι → Fin 3 → ℝ) (C : Lab β) : Coeff β ι := fun w => factor v w • C

omit [DecidableEq β] [Fintype β] [DecidableEq ι] in
theorem bundle_herm {C : Lab β} (hc : C.IsHermitian) (v : ι → Fin 3 → ℝ) (w : ι → Fin 3) :
    (bundle v C w).IsHermitian := hc.smul (show IsSelfAdjoint (factor v w) from rfl)

theorem dual_pair {A C : Lab β} (ha : A.IsHermitian) (hc : C.IsHermitian)
    (v : ι → Fin 3 → ℝ) :
    g (test A (bundle v C)) =
      (A*dualG g).trace.re + (C*eval (dualY g) v).trace.re := by
  rw [show test A (bundle v C) = test A (0 : Coeff β ι) + test 0 (bundle v C) by
    simp [test],map_add,← dualG_trace ha,← dualY_trace (bundle_herm hc _)]
  simp only [eval,bundle,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,Complex.re_sum]

end Bell.Gauge
