import Rect.Frame
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Interchanging the two marginal dimensions

Exchange the two stacks and multiply both by the same real square root.
The construction applies without any adjoint assumption.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix

variable {a b r : ℕ}

def rootRatio (x y : ℕ) : ℂ := (Real.sqrt ((x:ℝ)/y) : ℂ)

theorem root_mul (x y : ℕ) : rootRatio x y * rootRatio x y = (x:ℂ)/y := by
  unfold rootRatio
  rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast]

@[simp] theorem star_root (x y : ℕ) : star (rootRatio x y) = rootRatio x y :=
  Complex.conj_ofReal _

@[simp] theorem root_zero (y : ℕ) : rootRatio 0 y = 0 := by simp [rootRatio]

def turn (D : Dual a b r) : Stack b a r := of fun tj i => D tj.2 (tj.1,i)
def turnBack (C : Stack a b r) : Dual b a r := of fun i tj => C (tj.1,i) tj.2

theorem turn_mul (C : Stack a b r) (D : Dual a b r) :
    turnBack C * turn D = secondMarginal (C * D) := by
  ext i k
  simp only [turnBack,turn,mul_apply,Fintype.sum_prod_type,secondMarginal,of_apply]

theorem turn_mul' (C : Stack a b r) (D : Dual a b r) :
    secondMarginal (turn D * turnBack C) = D * C := by
  ext j l
  simp only [turnBack,turn,mul_apply,Fintype.sum_prod_type,secondMarginal,of_apply]

theorem turn_adjoint (C : Stack a b r) : (turn Cᴴ)ᴴ = turnBack C := by
  ext i tj
  simp [turn,turnBack]

theorem Frame.swap {C : Stack a b r} {D : Dual a b r} (h : Frame C D)
    (ha : 0 < a) (hb : 0 < b) :
    Frame (rootRatio a b • turn D) (rootRatio a b • turnBack C) := by
  constructor
  · have hc : (a:ℂ) / b * ((b:ℂ) / a) = 1 := by
      have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      field_simp
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_mul,turn_mul,h.left,
      smul_smul,hc,one_smul]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_mul,second_smul,turn_mul',h.right]

theorem Feasible.swap (h : Feasible a b r) (ha : 0 < a) (hb : 0 < b) :
    Feasible b a r := by
  obtain ⟨_,_,hf⟩ := h
  exact ⟨_,_,hf.swap ha hb⟩

theorem Isometric.swap (h : Isometric a b r) (ha : 0 < a) (hb : 0 < b) :
    Isometric b a r := by
  obtain ⟨C,hf⟩ := h
  refine ⟨rootRatio a b • turn Cᴴ,?_⟩
  rw [conjTranspose_smul,star_root,turn_adjoint]
  exact hf.swap ha hb

end Rect
