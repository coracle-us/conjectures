import Rect.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Marginals and rectangular frames

A stack of r matrices C_t of shape a by b is represented by C with
rows (t,i) and columns j. The reverse stack D is unrestricted.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix Finset

abbrev Bip (a b : ℕ) := Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ
abbrev Stack (a b r : ℕ) := Matrix (Fin r × Fin a) (Fin b) ℂ
abbrev Dual (a b r : ℕ) := Matrix (Fin b) (Fin r × Fin a) ℂ

variable {a b r : ℕ}

def firstMarginal (M : Bip a b) : Matrix (Fin a) (Fin a) ℂ :=
  of fun i k => ∑ j, M (i,j) (k,j)

def secondMarginal (M : Bip a b) : Matrix (Fin b) (Fin b) ℂ :=
  of fun j l => ∑ i, M (i,j) (i,l)

def Uniform (M : Bip a b) : Prop :=
  firstMarginal M = (a:ℂ)⁻¹ • (1 : Matrix (Fin a) (Fin a) ℂ) ∧
  secondMarginal M = (b:ℂ)⁻¹ • (1 : Matrix (Fin b) (Fin b) ℂ)

theorem first_smul (z : ℂ) (M : Bip a b) :
    firstMarginal (z • M) = z • firstMarginal M := by
  ext i k
  simp [firstMarginal,mul_sum]

theorem second_smul (z : ℂ) (M : Bip a b) :
    secondMarginal (z • M) = z • secondMarginal M := by
  ext i k
  simp [secondMarginal,mul_sum]

theorem second_sub (M N : Bip a b) :
    secondMarginal (M-N) = secondMarginal M - secondMarginal N := by
  ext i k
  simp [secondMarginal,sum_sub_distrib]

theorem second_one : secondMarginal (1 : Bip a b) = (a:ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [secondMarginal,Matrix.one_apply,h]

theorem first_trace (M : Bip a b) : (firstMarginal M).trace = M.trace := by
  simp [Matrix.trace,firstMarginal,Fintype.sum_prod_type]

theorem Uniform.trace {M : Bip a b} (h : Uniform M) (ha : 0 < a) : M.trace = 1 := by
  rw [←first_trace,h.1,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,
    inv_mul_cancel₀ (by exact_mod_cast ha.ne')]

structure Frame (C : Stack a b r) (D : Dual a b r) : Prop where
  right : D * C = 1
  left : secondMarginal (C * D) = ((b:ℂ)/a) • 1

def Feasible (a b r : ℕ) : Prop :=
  ∃ C : Stack a b r, ∃ D : Dual a b r, Frame C D

def Isometric (a b r : ℕ) : Prop :=
  ∃ C : Stack a b r, Frame C Cᴴ

theorem Isometric.feasible (h : Isometric a b r) : Feasible a b r := by
  obtain ⟨C,hc⟩ := h
  exact ⟨C,Cᴴ,hc⟩

theorem Feasible.width (h : Feasible a b r) : b ≤ r*a := by
  obtain ⟨C,D,hc⟩ := h
  have he := (rank_mul_le_right D C).trans (rank_le_card_height C)
  rw [hc.right,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at he
  exact he

end Rect
