import CutFour.Polynomial
import CutFour.Noise.Model

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour CutDisks
namespace CutTorus


open CutNoise (minor)
open CutPauli (o)

theorem lower {C : Out} (hh : C.IsHermitian) (i j : Fin 4) :
    C i j = conj (C j i) := (hh.apply i j).symm

theorem link_im {C : Out} (hh : C.IsHermitian) : (link C).im = -o C := by
  simp only [link, o, lower hh 2 0, lower hh 3 1, lower hh 3 2, lower hh 3 0]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem minor0 {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1) :
    minor C 0 = d₁ C := by
  simp only [minor, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (0 : Fin 4).succAbove 0 = 1 by rfl,
    show (0 : Fin 4).succAbove 1 = 2 by rfl,
    show (0 : Fin 4).succAbove 2 = 3 by rfl, hd, lower hh 2 1, lower hh 3 1, lower hh 3 2]
  simp only [d₁,A,B,g, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem minor1 {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1) :
    minor C 1 = d₂ C := by
  simp only [minor, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (1 : Fin 4).succAbove 0 = 0 by rfl,
    show (1 : Fin 4).succAbove 1 = 2 by rfl,
    show (1 : Fin 4).succAbove 2 = 3 by rfl, hd, lower hh 2 0, lower hh 3 0, lower hh 3 2]
  simp only [d₂,B,E,h, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem minor2 {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1) :
    minor C 2 = d₃ C := by
  simp only [minor, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (2 : Fin 4).succAbove 0 = 0 by rfl,
    show (2 : Fin 4).succAbove 1 = 1 by rfl,
    show (2 : Fin 4).succAbove 2 = 3 by rfl, hd, lower hh 1 0, lower hh 3 0, lower hh 3 1]
  simp only [d₃,A,D₀,k, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem minor3 {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1) :
    minor C 3 = d₄ C := by
  simp only [minor, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (3 : Fin 4).succAbove 0 = 0 by rfl,
    show (3 : Fin 4).succAbove 1 = 1 by rfl,
    show (3 : Fin 4).succAbove 2 = 2 by rfl, hd, lower hh 1 0, lower hh 2 0, lower hh 2 1]
  simp only [d₄,D₀,E,l, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem minor_nonneg {C : Out} (hp : C.PosSemidef) (i : Fin 4) : 0 ≤ minor C i :=
  (Complex.nonneg_iff.mp (hp.submatrix i.succAbove).det_nonneg).1

theorem link_modulus {C : Out} (hh : C.IsHermitian) :
    ‖link C‖ ^ 2 = ((d₁ C + d₂ C - d₃ C - d₄ C) / 2) ^ 2 + o C ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,quad,link_im hh]
  ring

end CutTorus
