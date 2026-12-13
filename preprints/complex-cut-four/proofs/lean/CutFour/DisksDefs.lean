import CutFour.Basis

/-! # The five squarefree labels and disk data

Coordinates 0,1,2,3,4 represent 12,34,13,24,14, respectively. The only free
upper entries are (0,1) and (2,3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped ComplexOrder Matrix ComplexConjugate
noncomputable section

abbrev Five := Matrix (Fin 5) (Fin 5) ℂ

structure Completes (C : Out) (D : Five) : Prop where
  psd : D.PosSemidef
  diag : ∀ i, D i i = 1
  e02 : D 0 2 = C 1 2
  e03 : D 0 3 = C 0 3
  e04 : D 0 4 = C 1 3
  e12 : D 1 2 = C 3 0
  e13 : D 1 3 = C 2 1
  e14 : D 1 4 = C 2 0
  e24 : D 2 4 = C 2 3
  e34 : D 3 4 = C 1 0

def A (C : Out) : ℝ := 1 - ‖C 1 3‖ ^ 2
def E (C : Out) : ℝ := 1 - ‖C 0 2‖ ^ 2
def B (C : Out) : ℝ := 1 - ‖C 2 3‖ ^ 2
def D₀ (C : Out) : ℝ := 1 - ‖C 0 1‖ ^ 2

def g (C : Out) : ℂ := C 1 2 - C 1 3 * conj (C 2 3)
def h (C : Out) : ℂ := C 0 3 - C 2 3 * C 0 2
def k (C : Out) : ℂ := C 0 3 - C 1 3 * C 0 1
def l (C : Out) : ℂ := C 1 2 - conj (C 0 1) * C 0 2

def d₁ (C : Out) : ℝ := A C * B C - ‖g C‖ ^ 2
def d₂ (C : Out) : ℝ := B C * E C - ‖h C‖ ^ 2
def d₃ (C : Out) : ℝ := A C * D₀ C - ‖k C‖ ^ 2
def d₄ (C : Out) : ℝ := D₀ C * E C - ‖l C‖ ^ 2

end
end CutDisks
