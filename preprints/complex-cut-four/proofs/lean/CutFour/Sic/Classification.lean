import CutFour.Sic.Signs

/-! # Uniqueness of the tetrahedral correlation up to phase and relabelling -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic

private theorem canonical_form {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.IsHermitian) (hd : ∀ i, B i i = 1) (hr : B.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖B i j‖ ^ 2 = 1/3) (hc : ∀ i, i ≠ 3 → B i 3 = ↑rad) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i j, B i j = M rad (π i) (π j) := by
  obtain ⟨a, ha, h01, h12, h02⟩ := cyclic_sign hB hd hr he hc
  have h10 : B 1 0 = -(↑a * I) := by rw [← hB.apply 1 0, h01]; simp
  have h21 : B 2 1 = -(↑a * I) := by rw [← hB.apply 2 1, h12]; simp
  have h20 : B 2 0 = ↑a * I := by rw [← hB.apply 2 0, h02]; simp
  have hrw := last_row hB hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h | h
  · subst a
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [hd, hc, hrw, h01, h02, h12, h10, h20, h21,
        Equiv.swap_apply_def, M, H, Complex.real_smul]
  · subst a
    refine ⟨Equiv.refl _, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [hd, hc, hrw, h01, h02, h12, h10, h20, h21, M, H, Complex.real_smul]

/-- All equiangular frames of four complex unit vectors in two dimensions
have the same Gram matrix up to relabelling and a diagonal phase action. -/
theorem classification {C : Matrix (Fin 4) (Fin 4) ℂ}
    (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) :
    ∃ (π : Equiv.Perm (Fin 4)) (z : Fin 4 → ℂ), (∀ i, ‖z i‖ = 1) ∧
      ∀ i j, C i j = z i * M rad (π i) (π j) * conj (z j) := by
  obtain ⟨z, B, hz, hB, hd', hr', he', hc, h⟩ := fix_last_column hp hd hr he
  obtain ⟨π, hπ⟩ := canonical_form hB hd' hr' he' hc
  exact ⟨π, z, hz, fun i j => by rw [h i j, hπ]⟩

end CutSic
