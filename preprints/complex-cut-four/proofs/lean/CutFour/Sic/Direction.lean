import CutFour.Sic.Change
import CutFour.Sic.Classification

/-! # Classification of sharp hollow directions given an optimizing tetrahedron -/

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
namespace CutSic

private theorem threshold {G : Normal.Four} (hd : ∀ i, G i i = 0) :
    (Real.sqrt 3 / 2) * (G * M rad).trace.re = (G * M (1/2)).trace.re := by
  have hz : G.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, hd]
  have h : Real.sqrt 3 / 2 * rad = 1/2 := by
    rw [div_mul_eq_mul_div, mul_comm (Real.sqrt 3), rad_mul_sqrt]
  simp only [M, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, hz, zero_add,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← mul_assoc, h]

/-- Once a tetrahedral correlation C is given in standard coordinates,
the sharp support comparison for a nonzero hollow Hermitian objective G
is equivalent to G being a positive multiple of the corresponding
permuted and rephased hollow matrix. -/
theorem sharp_direction_iff {G C : Matrix (Fin 4) (Fin 4) ℂ} (hg : G.IsHermitian)
    (hd : ∀ i, G i i = 0) (hne : G ≠ 0) (π : Equiv.Perm (Fin 4))
    (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hc : ∀ i j, C i j = z i * M rad (π i) (π j) * conj (z j)) :
    (∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) →
      (G * atom x).trace.re ≤ (Real.sqrt 3 / 2) * (G * C).trace.re) ↔
    ∃ t : ℝ, 0 < t ∧ ∀ i j, G i j = t • (z i * H (π i) (π j) * conj (z j)) := by
  have hh := Normal.pull_hollow π z hd
  rw [Normal.bound_change π z hz, Normal.trace_change π z hc, threshold hh,
    normal_ray_iff (Normal.pull_hermitian π z hg) hh]
  constructor
  · rintro ⟨t, ht, he⟩
    have h := (Normal.pull_scale_iff π z hz t H).mp he
    refine ⟨t, lt_of_le_of_ne ht ?_, h⟩
    intro ht0
    apply hne
    apply Matrix.ext
    intro i j
    rw [h, ← ht0, zero_smul, Matrix.zero_apply]
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht.le, (Normal.pull_scale_iff π z hz t H).mpr he⟩

/-- Coordinate-free input hypothesis. The same permutation and phases
put the optimizing frame and the objective in their canonical forms. -/
theorem sharp_direction {G C : Matrix (Fin 4) (Fin 4) ℂ} (hg : G.IsHermitian)
    (hd : ∀ i, G i i = 0) (hne : G ≠ 0) (hp : C.PosSemidef) (hc : ∀ i, C i i = 1)
    (hr : C.rank ≤ 2) (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3)
    (hm : ∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) →
      (G * atom x).trace.re ≤ (Real.sqrt 3 / 2) * (G * C).trace.re) :
    ∃ (π : Equiv.Perm (Fin 4)) (z : Fin 4 → ℂ) (t : ℝ), (∀ i, ‖z i‖ = 1) ∧ 0 < t ∧
      (∀ i j, C i j = z i * M rad (π i) (π j) * conj (z j)) ∧
      ∀ i j, G i j = t • (z i * H (π i) (π j) * conj (z j)) := by
  obtain ⟨π,z,hz,h⟩ := classification hp hc hr he
  obtain ⟨t,ht,hg'⟩ := (sharp_direction_iff hg hd hne π z hz h).mp hm
  exact ⟨π, z, t, hz, ht, h, hg'⟩

end CutSic
