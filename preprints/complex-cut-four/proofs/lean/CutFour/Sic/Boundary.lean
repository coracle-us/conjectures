import CutFour.Sic.General

/-! # The boundary polynomial and its four oriented triangle coordinates -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic

/-- Boundary polynomial in the four principal minors and squared orientation. -/
def F (A : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  let a := CutNoise.minor A 0
  let b := CutNoise.minor A 1
  let c := CutNoise.minor A 2
  let d := CutNoise.minor A 3
  (4 * (CutPauli.o A) ^ 2 - 2 * (a*b + a*c + a*d + b*c + b*d + c*d) +
    (a^2 + b^2 + c^2 + d^2)) ^ 2 - 64 * (a*b*c*d)

/-- Scale the off-diagonal part of the segment from C to Y by sqrt(3)/2. -/
def path (C Y : Matrix (Fin 4) (Fin 4) ℂ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  1 + (Real.sqrt 3 / 2) • (((1-t) • C + t • Y) - 1)

namespace Tangent

abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

def cyc (A : Four) (i j k : Fin 4) : ℂ := A i j * A j k * A k i

def face (A : Four) (i j k : Fin 4) : ℝ :=
  1 - (Complex.normSq (A i j) + Complex.normSq (A j k) + Complex.normSq (A k i)) +
    2 * (cyc A i j k).re

private theorem conj_herm {A : Four} (h : A.IsHermitian) (i j) :
    conj (A i j) = A j i := h.apply j i

private theorem prod_herm {A : Four} (h : A.IsHermitian) (i j) :
    A i j * A j i = (Complex.normSq (A i j) : ℂ) := by
  rw [← conj_herm h i j, Complex.mul_conj]

theorem minor_face {A : Four} (h : A.IsHermitian) (hd : ∀ i, A i i = 1) (l : Fin 4) :
    CutNoise.minor A l = face A (l.succAbove 0) (l.succAbove 1) (l.succAbove 2) := by
  let i := l.succAbove 0
  let j := l.succAbove 1
  let k := l.succAbove 2
  have hdet : (A.submatrix l.succAbove l.succAbove).det =
      1 - ((Complex.normSq (A i j) : ℂ) + ↑(Complex.normSq (A j k)) +
        ↑(Complex.normSq (A k i))) + (cyc A i j k + conj (cyc A i j k)) := by
    rw [Matrix.det_fin_three, ← prod_herm h i j, ← prod_herm h j k, ← prod_herm h k i]
    change A i i * A j j * A k k - A i i * A j k * A k j -
      A i j * A j i * A k k + A i j * A j k * A k i +
      A i k * A j i * A k j - A i k * A j j * A k i = _
    rw [hd, hd, hd, cyc, map_mul, map_mul, conj_herm h, conj_herm h, conj_herm h]
    ring
  rw [CutNoise.minor, hdet]
  change _ = face A i j k
  simp only [face, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.conj_re]
  ring

theorem orientation {A : Four} (h : A.IsHermitian) :
    CutPauli.o A = (cyc A 0 1 2).im - (cyc A 1 2 3).im +
      (cyc A 0 2 3).im - (cyc A 0 1 3).im := by
  have h1 : A 3 1 * A 1 2 * A 2 3 = cyc A 1 2 3 := by unfold cyc; ring
  have h2 : A 0 3 * A 3 2 * A 2 0 = conj (cyc A 0 2 3) := by
    rw [cyc, map_mul, map_mul, conj_herm h, conj_herm h, conj_herm h]
    ring
  rw [CutPauli.o, h1, h2, Complex.sub_im, Complex.sub_im, Complex.sub_im, Complex.conj_im,
    sub_neg_eq_add]
  rfl

theorem path_herm {C Y : Four} (hC : C.IsHermitian) (hY : Y.IsHermitian) (t : ℝ) :
    (path C Y t).IsHermitian := by
  have h := (hC.smul (show IsSelfAdjoint (1-t) from star_trivial _)).add
    (hY.smul (show IsSelfAdjoint t from star_trivial _))
  exact Matrix.isHermitian_one.add
    ((h.sub Matrix.isHermitian_one).smul (show IsSelfAdjoint (Real.sqrt 3 / 2) from star_trivial _))

theorem path_diag {C Y : Four} (hC : ∀ i, C i i = 1) (hY : ∀ i, Y i i = 1) (t : ℝ) (i) :
    path C Y t i i = 1 := by
  simp [path, hC, hY, Complex.real_smul]

theorem path_zero (C Y : Four) : path C Y 0 = 1 + (Real.sqrt 3 / 2) • (C - 1) := by
  simp [path]

theorem path_off {C Y : Four} {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    path C Y t i j = ↑(Real.sqrt 3 / 2 : ℝ) * ((1 - (t : ℂ)) * C i j + (t : ℂ) * Y i j) := by
  simp [path, h, Complex.real_smul, mul_add]

end Tangent
end CutSic
