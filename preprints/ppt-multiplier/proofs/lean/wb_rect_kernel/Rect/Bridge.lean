import Rect.Frame
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Relating the stacked equations to matrices on the tensor product

The two vectorizations are independent in the lower-bound direction.
The second marginal of their product is the ordinary transpose of D C.
Conjugate transposition enters only in the positive construction.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix Finset
open scoped ComplexOrder

abbrev Columns (a b r : ℕ) := Matrix (Fin a × Fin b) (Fin r) ℂ
abbrev Rows (a b r : ℕ) := Matrix (Fin r) (Fin a × Fin b) ℂ

variable {a b r : ℕ}

def flatten (C : Stack a b r) : Columns a b r := of fun ij t => C (t,ij.1) ij.2
def flattenD (D : Dual a b r) : Rows a b r := of fun t ij => D ij.2 (t,ij.1)

def pack (U : Columns a b r) : Stack a b r := of fun ti j => U (ti.2,j) ti.1
def packD (V : Rows a b r) : Dual a b r := of fun j ti => V ti.1 (ti.2,j)

theorem flatten_pack (U : Columns a b r) : flatten (pack U) = U := rfl
theorem flattenD_packD (V : Rows a b r) : flattenD (packD V) = V := rfl
theorem flatten_adjoint (C : Stack a b r) : flattenD Cᴴ = (flatten C)ᴴ := rfl

theorem first_product (C : Stack a b r) (D : Dual a b r) :
    firstMarginal (flatten C * flattenD D) = secondMarginal (C * D) := by
  ext i k
  simp only [firstMarginal,secondMarginal,mul_apply,flatten,flattenD,of_apply]
  rw [sum_comm]

theorem second_product (C : Stack a b r) (D : Dual a b r) :
    secondMarginal (flatten C * flattenD D) = (D * C)ᵀ := by
  ext j l
  simp only [secondMarginal,transpose_apply,mul_apply,Fintype.sum_prod_type,
    flatten,flattenD,of_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem Uniform.feasible {M : Bip a b} (h : Uniform M) (hb : 0 < b) :
    Feasible a b M.rank := by
  obtain ⟨U,V,he⟩ := rank_factor M rfl
  let C := pack U
  let D := packD V
  have hM : flatten C * flattenD D = M := he
  obtain ⟨h₁,h₂⟩ := h
  rw [←hM,first_product] at h₁
  rw [←hM,second_product] at h₂
  have hd := congrArg Matrix.transpose h₂
  rw [transpose_transpose,transpose_smul,transpose_one] at hd
  refine ⟨(b:ℂ) • C,D,⟨?_,?_⟩⟩
  · rw [Matrix.mul_smul,hd,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hb.ne'),one_smul]
  · rw [Matrix.smul_mul,second_smul,h₁,smul_smul,div_eq_mul_inv]

def build (C : Stack a b r) (D : Dual a b r) : Bip a b :=
  (b:ℂ)⁻¹ • (flatten C * flattenD D)

def State (M : Bip a b) : Prop := M.PosSemidef ∧ M.trace = 1

theorem Frame.uniform {C : Stack a b r} {D : Dual a b r} (h : Frame C D) (hb : 0 < b) :
    Uniform (build C D) := by
  unfold build
  constructor
  · rw [first_smul,first_product,h.left,smul_smul,div_eq_mul_inv,←mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hb.ne'),one_mul]
  · rw [second_smul,second_product,h.right,transpose_one]

theorem build_rank (C : Stack a b r) (D : Dual a b r) : (build C D).rank ≤ r := by
  rw [build,←Matrix.smul_mul]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _ |>.trans (Fintype.card_fin r).le)

theorem build_positive (C : Stack a b r) : (build C Cᴴ).PosSemidef := by
  rw [build,flatten_adjoint]
  exact (posSemidef_self_mul_conjTranspose _).smul (by positivity)

theorem Isometric.matrix (h : Isometric a b r) (ha : 0 < a) (hb : 0 < b) :
    ∃ M : Bip a b, Uniform M ∧ State M ∧ M.rank ≤ r := by
  obtain ⟨C,hc⟩ := h
  have hm := hc.uniform hb
  exact ⟨build C Cᴴ,hm,⟨build_positive C,hm.trace ha⟩,build_rank _ _⟩

end Rect
