import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Pauli and quaternion conventions for two qubits -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

abbrev Coord := Fin 4 → ℝ
abbrev Small := Matrix (Fin 2) (Fin 2) ℂ
abbrev Site := Fin 2 × Fin 2
abbrev Op := Matrix Site Site ℂ

def X : Small := !![0,1;1,0]
def Y : Small := !![0,-Complex.I;Complex.I,0]
def Z : Small := !![1,0;0,-1]

def sigma : Fin 3 → Small := ![X,Y,Z]

def normSq (s : Coord) : ℝ := ∑ i, (s i)^2
def UnitCoord (s : Coord) : Prop := normSq s = 1
def basis (i : Fin 4) : Coord := Pi.single i 1

def U (s : Coord) : Small :=
  (s 0:ℂ) • (1:Small) + Complex.I • ∑ a : Fin 3, (s a.succ:ℂ) • sigma a

def QProduct (s t : Coord) : Coord :=
  ![s 0*t 0 - s 1*t 1 - s 2*t 2 - s 3*t 3,
    s 0*t 1 + s 1*t 0 - s 2*t 3 + s 3*t 2,
    s 0*t 2 + s 2*t 0 - s 3*t 1 + s 1*t 3,
    s 0*t 3 + s 3*t 0 - s 1*t 2 + s 2*t 1]

def F : Op := Matrix.of fun i j => if i.swap = j then 1 else 0
def P : Op := (1/2:ℂ) • (1-F)
def Q : Op := 1-P
def R (x y : ℝ) : Op := x • P + y • Q

def delta (s t : Coord) : ℂ := (U s * U t).trace / 2
def coeff (s t : Coord) (a b : Fin 3) : ℂ :=
  (sigma a * U s * sigma b * U t).trace / 2

def B (s t : Coord) : Op := ∑ a, ∑ b, coeff s t a b • (sigma a ⊗ₖ sigma b)
def C (s t : Coord) : Op := (1/2:ℂ) • (B s t + delta s t • (1:Op))
def W (s t : Coord) : Op := (U s ⊗ₖ U t) * F

theorem basis_unit (i : Fin 4) : UnitCoord (basis i) := by
  simp [UnitCoord,normSq,basis,Pi.single_apply]

theorem U_matrix (s : Coord) :
    U s = !![(s 0:ℂ) + Complex.I * s 3, (s 2:ℂ) + Complex.I * s 1;
      -(s 2:ℂ) + Complex.I * s 1, (s 0:ℂ) - Complex.I * s 3] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,Fin.sum_univ_three,sigma,X,Y,Z] <;>
    apply Complex.ext <;> simp

end Bell

#print axioms Bell.basis_unit
#print axioms Bell.U_matrix
