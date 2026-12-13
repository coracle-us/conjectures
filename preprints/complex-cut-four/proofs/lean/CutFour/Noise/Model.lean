import CutFour.Pauli.Orientation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt

/-! # Scalar radius and the shifted principal minors on four labels -/

noncomputable section
namespace CutNoise

def lam : ℝ := 2 / Real.sqrt 3

def n (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := lam ^ 2 + lam - 2 + 2 * G.trace

def lhs (G : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  (lam - 1) ^ 2 * ((n G / 2 - t * G 0 1) ^ 2 -
    (G 0 2) ^ 2 - (G 1 2) ^ 2 - 2 * t * G 0 2 * G 1 2)

def minor (C : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : ℝ :=
  (C.submatrix i.succAbove i.succAbove).det.re

def shift (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  C + (lam - 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

end CutNoise
