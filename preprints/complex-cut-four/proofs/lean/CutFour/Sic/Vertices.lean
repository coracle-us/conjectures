import CutFour.Sic.Squares

/-! # Four phase projectors attain the tetrahedral supporting value -/

noncomputable section
open scoped Matrix ComplexConjugate
open Complex (I)
namespace CutSic

/-- One representative per projective contact. -/
def vertex (i : Fin 4) : Fin 4 → ℂ :=
  ![lift 1 1 1, lift 1 I I, lift (-I) 1 (-I), lift (-I) I (-1)] i

theorem vertex_norm (i j : Fin 4) : ‖vertex i j‖ = 1 := by
  fin_cases i <;> fin_cases j <;> simp [vertex, lift]

private theorem two_squares (u : ℂ) (h : ‖u‖ = 1) :
    (u.re - u.im) ^ 2 + (u.re + u.im) ^ 2 = 2 := by
  have h' : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  linarith only [h']

private def coord (a b : ℝ) : ℂ := ⟨(a + b)/2, (b - a)/2⟩

private theorem coord_eq (z : ℂ) : z = coord (z.re - z.im) (z.re + z.im) := by
  apply Complex.ext <;> simp only [coord] <;> ring

private theorem contacts (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ha : 0 ≤ u.re - u.im) (he : score (atom (lift u v w)) = 6) :
    ∃ i, lift u v w = vertex i := by
  have hs := support_sos u v w hu hv hw
  rw [he] at hs
  have hf : u.re - u.im = v.re + v.im ∧ u.re + u.im = w.re + w.im ∧
      v.re - v.im = w.re - w.im := by
    have h1 := sq_nonneg (u.re - u.im - (v.re + v.im))
    have h2 := sq_nonneg (u.re + u.im - (w.re + w.im))
    have h3 := sq_nonneg (v.re - v.im - (w.re - w.im))
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hs, h1, h2, h3]
  obtain ⟨h1, h2, h3⟩ := hf
  have hx := two_squares u hu
  have hy := two_squares v hv
  have hz := two_squares w hw
  rw [← h1] at hy
  rw [← h2, ← h3] at hz
  have a : u.re - u.im = 1 :=
    (sq_eq_sq₀ ha zero_le_one).mp (by linarith only [hx, hy, hz])
  have b : u.re + u.im = 1 ∨ u.re + u.im = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hx, hy, hz])
  have c : v.re - v.im = 1 ∨ v.re - v.im = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hx, hy, hz])
  have U := coord_eq u
  have V := coord_eq v
  have W := coord_eq w
  rw [a] at U
  rw [← h1, a] at V
  rw [← h2, ← h3] at W
  have c1 : coord 1 1 = 1 := by apply Complex.ext <;> norm_num [coord]
  have c2 : coord (-1) 1 = I := by apply Complex.ext <;> norm_num [coord]
  have c3 : coord 1 (-1) = -I := by apply Complex.ext <;> norm_num [coord]
  have c4 : coord (-1) (-1) = -1 := by apply Complex.ext <;> norm_num [coord]
  rcases b with b | b <;> rcases c with c | c
  all_goals
    rw [b] at U
    rw [c] at V
    rw [b, c] at W
    rw [U, V, W]
  · exact ⟨0, by rw [c1]; rfl⟩
  · exact ⟨1, by rw [c1, c2]; rfl⟩
  · exact ⟨2, by rw [c3, c1]; rfl⟩
  · exact ⟨3, by rw [c3, c2, c4]; rfl⟩

theorem vertex_score (i : Fin 4) : score (atom (vertex i)) = 6 := by
  have h (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
      (h1 : u.re - u.im = v.re + v.im) (h2 : u.re + u.im = w.re + w.im)
      (h3 : v.re - v.im = w.re - w.im) : score (atom (lift u v w)) = 6 := by
    have hs := support_sos u v w hu hv hw
    rw [h1, h2, h3] at hs
    linarith only [hs]
  fin_cases i <;> simp only [vertex] <;> apply h <;> simp

/-- The equality set consists exactly of the four phase projectors. -/
theorem phase_equality (x : Fin 4 → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    score (atom x) = 6 ↔ ∃ i, atom x = atom (vertex i) := by
  constructor
  · intro h
    obtain ⟨u, v, w, hu, hv, hw, ha, he⟩ := lift_exists x hx
    rw [he] at h
    obtain ⟨i, hi⟩ := contacts u v w hu hv hw ha h
    exact ⟨i, he.trans (congrArg atom hi)⟩
  · rintro ⟨i, hi⟩
    rw [hi, vertex_score]

theorem distinct_vertices : Function.Injective (fun i => atom (vertex i)) := by
  intro i j he
  have h0 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A 0 3).im) he
  have h1 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A 1 3).im) he
  simp only [atom, Matrix.vecMulVec_apply, Pi.star_apply] at h0 h1
  fin_cases i <;> fin_cases j <;>
    simp [vertex, lift] at h0 h1 ⊢

theorem vertex_average :
    M (1/2) = (1/4 : ℝ) • (atom (vertex 0) + atom (vertex 1) +
      atom (vertex 2) + atom (vertex 3)) := by
  apply Matrix.ext
  intro i j
  simp only [M, atom, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.real_smul]
  fin_cases i <;> fin_cases j <;>
    simp +decide [H, vertex, lift, Complex.I_mul_I] <;> ring

end CutSic
