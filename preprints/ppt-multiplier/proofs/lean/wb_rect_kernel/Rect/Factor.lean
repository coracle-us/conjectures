import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Orthonormal coordinates on the image of a complex matrix

This works even for a nonnormal matrix. An idempotent splits into a
pair of rectangular inverses, and an Hermitian idempotent can be split
using the conjugate transpose of the same columns.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix WithLp

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

theorem image_frame (E : Matrix I I ℂ) (hr : E.rank = r) :
    ∃ U : Matrix I (Fin r) ℂ,
      Uᴴ * U = 1 ∧ U * (Uᴴ * E) = E ∧ (E * E = E → E * U = U) := by
  let W := LinearMap.range (toLpLin 2 2 E)
  have hW : Module.finrank ℂ W = r := by
    unfold W
    rw [toLpLin_eq_toLin,←rank_eq_finrank_range_toLin,hr]
  let B := (stdOrthonormalBasis ℂ W).reindex (finCongr hW)
  let U : Matrix I (Fin r) ℂ := Matrix.of fun i t => (B t).val i
  have hcol (j : I) : toLp 2 (E.col j) ∈ W := by
    refine ⟨toLp 2 (Pi.single j (1:ℂ)),?_⟩
    rw [toLpLin_toLp,toLin'_apply,mulVec_single_one]
  let v (j : I) : W := ⟨toLp 2 (E.col j),hcol j⟩
  have hcoord (t : Fin r) (j : I) :
      (B.repr (v j)) t = (Uᴴ * E) t j := by
    rw [B.repr_apply_apply,Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
    rfl
  refine ⟨U,?_,?_,?_⟩
  · ext s t
    have h := orthonormal_iff_ite.mp B.orthonormal s t
    rw [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
    rw [Matrix.one_apply]
    exact h
  · ext i j
    have h := congrArg (fun w : W => w.val i) (B.sum_repr (v j))
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,ofLp_sum,ofLp_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hcoord] at h
    rw [mul_apply]
    apply Eq.trans _ (show (∑ t, (Uᴴ * E) t j * U i t) = E i j from h)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro h
    ext i t
    obtain ⟨x,hx⟩ := (B t).property
    have hx' : E *ᵥ x.ofLp = (B t).val.ofLp := congrArg ofLp hx
    change (E *ᵥ (B t).val.ofLp) i = (B t).val.ofLp i
    rw [←hx',mulVec_mulVec,h]

theorem rank_factor (M : Matrix I I ℂ) (hr : M.rank = r) :
    ∃ U : Matrix I (Fin r) ℂ, ∃ V : Matrix (Fin r) I ℂ, U * V = M := by
  obtain ⟨U,_,he,_⟩ := image_frame M hr
  exact ⟨U,Uᴴ * M,he⟩

theorem split_idempotent {E : Matrix I I ℂ} (he : E * E = E) (hr : E.rank = r) :
    ∃ U : Matrix I (Fin r) ℂ, ∃ V : Matrix (Fin r) I ℂ,
      U * V = E ∧ V * U = 1 ∧ (Eᴴ = E → V = Uᴴ) := by
  obtain ⟨U,hu,hv,h⟩ := image_frame E hr
  refine ⟨U,Uᴴ * E,hv,?_,?_⟩
  · rw [Matrix.mul_assoc,h he,hu]
  · intro hh
    calc
      Uᴴ * E = (E * U)ᴴ := by rw [conjTranspose_mul,hh]
      _ = Uᴴ := by rw [h he]

theorem trace_idempotent {E : Matrix I I ℂ} (he : E * E = E) : E.trace = E.rank := by
  obtain ⟨U,V,hu,hv,_⟩ := split_idempotent he rfl
  calc
    E.trace = (U * V).trace := congrArg Matrix.trace hu.symm
    _ = E.rank := by rw [trace_mul_comm,hv,trace_one,Fintype.card_fin]

theorem split_by_trace {E : Matrix I I ℂ} (he : E * E = E) (hr : E.trace = r) :
    ∃ U : Matrix I (Fin r) ℂ, ∃ V : Matrix (Fin r) I ℂ,
      U * V = E ∧ V * U = 1 ∧ (Eᴴ = E → V = Uᴴ) := by
  rw [trace_idempotent he] at hr
  exact split_idempotent he (by exact_mod_cast hr)

end Rect
