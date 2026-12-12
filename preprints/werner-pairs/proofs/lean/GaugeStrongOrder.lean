import Gauge
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Cone.Extension

/-! # Majorization of arbitrary Hermitian parameters by an identity shift -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker Matrix.Norms.L2Operator MatrixOrder
namespace Bell.Gauge

variable {β ι : Type}

def herm : Lab β →ₗ[ℝ] Lab β where
  toFun M := (1/2:ℝ) • (M + Mᴴ)
  map_add' M N := by rw [conjTranspose_add,add_add_add_comm,smul_add]
  map_smul' r M := by rw [conjTranspose_smul,star_trivial,← smul_add,smul_comm]; rfl

theorem herm_self (A : Lab β) : (herm A).IsHermitian := by
  change ((1/2:ℝ) • (A+Aᴴ))ᴴ = _
  rw [conjTranspose_smul,star_trivial,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  rfl

theorem herm_eq {A : Lab β} (ha : A.IsHermitian) : herm A = A := by
  change (1/2:ℝ) • (A+Aᴴ) = _
  rw [ha.eq]
  module

theorem herm_swap (A : Lab β) : herm Aᴴ = herm A := by
  change (1/2:ℝ) • (Aᴴ+(Aᴴ)ᴴ) = _
  rw [conjTranspose_conjTranspose,add_comm]
  rfl

variable [Fintype β] [DecidableEq β]

theorem norm_minus {A : Lab β} (ha : A.IsHermitian) :
    (‖A‖ • (1 : Lab β) - A).PosSemidef := by
  have h : A ≤ algebraMap ℝ (Lab β) ‖A‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (show IsSelfAdjoint A from ha)
  rwa [Algebra.algebraMap_eq_smul_one,Matrix.le_iff] at h

theorem norm_plus {A : Lab β} (ha : A.IsHermitian) :
    (‖A‖ • (1 : Lab β) + A).PosSemidef := by
  simpa only [norm_neg,sub_neg_eq_add] using norm_minus ha.neg

variable [Fintype ι] [DecidableEq ι]

theorem feasible_upper {B : (ι → Fin 3) → Lab β} (hb : ∀ w, (B w).IsHermitian) :
    Separable (state (∑ w, ‖B w‖) B) := by
  apply primal (A := fun w => ‖B w‖ • (1 : Lab β)) (fun w => norm_plus (hb w))
    (fun w => norm_minus (hb w))
  rw [Finset.sum_smul,sub_self]
  exact PosSemidef.zero

omit [Fintype β] in
theorem nonnegative_budget [Nonempty β] [Nonempty ι]
    {B : (ι → Fin 3) → Lab β} {l : ℝ} (hs : Separable (state l B)) : 0 ≤ l := by
  obtain ⟨j⟩ := (inferInstance : Nonempty β)
  obtain ⟨κ,_,A,C,v,_,hp,hm,he,_⟩ := extract hs
  have ha (i : κ) : (A i).PosSemidef := by
    have hh := ((hp i).add (hm i)).smul (by norm_num : (0:ℝ) ≤ 1/2)
    rw [show (1/2:ℝ) • (A i + C i + (A i - C i)) = A i by module] at hh
    exact hh
  have hh := posSemidef_sum univ (fun i _ => ha i)
  rw [he] at hh
  simpa [Complex.real_smul] using (Complex.nonneg_iff.mp (hh.diag_nonneg (i := j))).1

end Bell.Gauge
