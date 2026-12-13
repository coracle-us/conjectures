import CutFour.Sic.Stationary

/-! # The normal cone at the barycentre is a single ray in hollow coordinates -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic

namespace Normal
variable {G : Four}

/-- Three value differences and eight stationary rows determine eleven of
the twelve real coordinates. The remaining coordinate is the real part of
the entry in position (2,3). -/
theorem solve (hg : G.IsHermitian) (hd : ∀ i, G i i = 0)
    (he : ∀ a : Fin 4, (G * atom (vertex a)).trace.re = (G * atom (vertex 0)).trace.re)
    (hs : ∀ a i : Fin 4, ((G *ᵥ vertex a) i * conj (vertex a i)).im = 0) :
    G = (G 2 3).re • H := by
  have hc (i j : Fin 4) : G j i = conj (G i j) := (hg.apply j i).symm
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have s00 := hs 0 0
  have s01 := hs 0 1
  have s02 := hs 0 2
  have s10 := hs 1 0
  have s11 := hs 1 1
  have s12 := hs 1 2
  have s20 := hs 2 0
  have s22 := hs 2 2
  simp only [atom, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Pi.star_apply, Complex.star_def, hd, hc 0 1, hc 0 2, hc 0 3, hc 1 2,
    hc 1 3, hc 2 3] at e1 e2 e3 s00 s01 s02 s10 s11 s12 s20 s22
  simp [vertex, lift, Complex.mul_re, Complex.mul_im] at e1 e2 e3 s00 s01 s02 s10 s11 s12 s20 s22
  have hu : G 0 1 = -((G 2 3).re * I) ∧ G 0 2 = (G 2 3).re * I ∧
      G 0 3 = (G 2 3).re ∧ G 1 2 = -((G 2 3).re * I) ∧ G 1 3 = (G 2 3).re ∧
      G 2 3 = (G 2 3).re := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;>
      linarith only [e1, e2, e3, s00, s01, s02, s10, s11, s12, s20, s22]
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := hu
  have h23' : (G 2 3).im = 0 := congrArg Complex.im h23
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply, Complex.real_smul]
  fin_cases i <;> fin_cases j <;>
    simp [H, hd, hc 0 1, hc 0 2, hc 0 3, hc 1 2, hc 1 3, hc 2 3, h01, h02, h03, h12, h13]
  all_goals apply Complex.ext <;> simp [h23']

end Normal

open CutSic.Normal in
/-- Every hollow Hermitian support at the contact point is a nonnegative
multiple of H. This includes the zero direction. -/
theorem normal_ray_iff {G : Matrix (Fin 4) (Fin 4) ℂ} (hg : G.IsHermitian)
    (hd : ∀ i, G i i = 0) :
    (∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) → (G * atom x).trace.re ≤ (G * M (1/2)).trace.re) ↔
    ∃ t : ℝ, 0 ≤ t ∧ G = t • H := by
  have dem (t : ℝ) (X : Four) : (t • H * X).trace.re = t * score X := by
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, score]
  constructor
  · intro hm
    have hall := all_equal hm
    have hs (a : Fin 4) := stationary hg hd (vertex a) (vertex_norm a)
      (fun x hx => (hm x hx).trans_eq (hall a).symm)
    have h := solve hg hd (fun a => (hall a).trans (hall 0).symm) hs
    refine ⟨(G 2 3).re, ?_, h⟩
    let x := lift 1 (-1) (-1)
    have hx (i) : ‖x i‖ = 1 := by fin_cases i <;> simp [x, lift]
    have hscore : score (atom x) = -2 := by
      have e := support_sos 1 (-1) (-1) (by simp) (by simp) (by simp)
      change 6 - score (atom x) = _ at e
      norm_num only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im] at e
      linarith only [e]
    have hle := hm x hx
    rw [h, dem, dem, hscore, M_half_face.2] at hle
    linarith only [hle]
  · rintro ⟨t, ht, rfl⟩ x hx
    rw [dem, dem, M_half_face.2]
    exact mul_le_mul_of_nonneg_left (phase_bound x hx) ht

end CutSic
