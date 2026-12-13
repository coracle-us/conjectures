import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith

/-!
# The squared Frobenius norm and unitary conjugation

Conjugation acts by real-linear isometries. The parallelogram law
gives uniqueness of the minimum on a convex set.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped Matrix.Norms.Elementwise Kronecker

abbrev Sq (I : Type) := Matrix I I ℂ
abbrev Op (I : Type) := Sq (I × I)
abbrev Site (a b : ℕ) := Fin a × Fin b

variable {I J : Type} [Fintype I]

def energy (X : Sq I) : ℝ := (Xᴴ * X).trace.re

theorem tr_energy (X : Sq I) :
    (Xᴴ * X).trace = ((∑ j, ∑ i, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp [trace,mul_apply,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem energy_sum (X : Sq I) :
    energy X = ∑ j, ∑ i, Complex.normSq (X i j) := by
  rw [energy,tr_energy,Complex.ofReal_re]

theorem energy_cast (X : Sq I) : (energy X:ℂ) = (Xᴴ * X).trace := by
  rw [energy_sum,tr_energy]

theorem energy_nonneg (X : Sq I) : 0 ≤ energy X := by
  rw [energy_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_eq_zero {X : Sq I} (h : energy X = 0) : X = 0 := by
  rw [energy_sum] at h
  ext i j
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp h j (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp hh i (mem_univ _))

theorem energy_para (X Y : Sq I) :
    energy (X+Y) + energy (X-Y) = 2*energy X + 2*energy Y := by
  simp only [energy,conjTranspose_add,conjTranspose_sub,add_mul,mul_add,sub_mul,mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem energy_smul (c : ℝ) (X : Sq I) : energy (c • X) = c * (c * energy X) := by
  simp [energy,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul]

theorem energy_rigid {X Y : Sq I} (he : energy Y = energy X)
    (hm : energy X ≤ energy ((2:ℝ)⁻¹ • X + (2:ℝ)⁻¹ • Y)) : X = Y := by
  rw [←smul_add,energy_smul] at hm
  exact sub_eq_zero.mp (energy_eq_zero (by linarith [energy_nonneg (X-Y),energy_para X Y]))

theorem continuous_energy : Continuous (energy : Sq I → ℝ) :=
  Complex.continuous_re.comp (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace

def conjugate (U : Sq I) : Sq I →ₗ[ℝ] Sq I where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem conjugate_apply (U X : Sq I) : conjugate U X = U * X * Uᴴ := rfl

theorem conjugate_mul (U V X : Sq I) :
    conjugate (U*V) X = conjugate U (conjugate V X) := by
  simp only [conjugate_apply,conjTranspose_mul,Matrix.mul_assoc]

variable [DecidableEq I]

abbrev Unitary (U : Sq I) := U ∈ unitary (Sq I)

theorem Unitary.left {U : Sq I} (h : Unitary U) : Uᴴ * U = 1 := h.1
theorem Unitary.right {U : Sq I} (h : Unitary U) : U * Uᴴ = 1 := h.2

theorem Unitary.kron [Fintype J] [DecidableEq J] {U : Sq I} {V : Sq J}
    (h : Unitary U) (g : Unitary V) : Unitary (U ⊗ₖ V) :=
  Matrix.kronecker_mem_unitary h g

theorem Unitary.preserves_trace {U : Sq I} (h : Unitary U) (X : Sq I) :
    (conjugate U X).trace = X.trace := by
  rw [conjugate_apply,trace_mul_cycle,h.left,one_mul]

theorem Unitary.preserves_energy {U : Sq I} (h : Unitary U) (X : Sq I) :
    energy (conjugate U X) = energy X := by
  have he : (conjugate U X)ᴴ * conjugate U X = conjugate U (Xᴴ * X) := by
    simp only [conjugate_apply,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Uᴴ U,h.left,one_mul]
  rw [energy,he,h.preserves_trace]
  rfl

theorem compact_unitaries (I : Type) [Fintype I] [DecidableEq I] :
    IsCompact {U : Sq I | Unitary U} := by
  have hc : IsClosed {U : Sq I | Uᴴ * U = 1} :=
    isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
  have hd : IsClosed {U : Sq I | U * Uᴴ = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  refine (isCompact_closedBall (0 : Sq I) 1).of_isClosed_subset (hc.inter hd) ?_
  intro U hU
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary hU

end Schmidt
