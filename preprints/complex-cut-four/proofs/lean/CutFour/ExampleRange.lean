import CutFour.ExampleExtreme

/-! The extreme range contains no feasible paired phase vector. -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

theorem phase_paired {s : ℂ} {u : Fin 3 → ℂ} (hs : ‖s‖ = 1) (hu : ∀ i, ‖u i‖ = 1) :
    Paired (Matrix.vecMulVec (phase s u) (star (phase s u))) := by
  have hunit (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hcross (i : Fin 3) : u i * star (s * u i) = star s := by
    rw [star_mul, ← mul_assoc, hunit _ (hu i), one_mul]
  refine ⟨?_, ?_, fun i j ↦ (hcross i).trans (hcross j).symm⟩
  · intro p
    apply hunit
    unfold phase
    split <;> simp only [norm_mul, hu, hs, one_mul]
  · intro i j
    change u i * star (u j) = s * u i * star (s * u j)
    rw [star_mul]
    calc
      u i * star (u j) = u i * star (u j) * (s * star s) := by rw [hunit _ hs, mul_one]
      _ = _ := by ring

/-- A paired vector in the range would supply a rank-one supported
coefficient matrix. Uniqueness instead forces the four-dimensional identity. -/
theorem no_phase_in_range (s : ℂ) (u : Fin 3 → ℂ) (hs : ‖s‖ = 1) (hu : ∀ i, ‖u i‖ = 1) :
    phase s u ∉ LinearMap.range T.mulVecLin := by
  rintro ⟨v, hv⟩
  let w := Aᴴ *ᵥ v
  have hw : A *ᵥ w = phase s u := by rw [show w = Aᴴ *ᵥ v from rfl, Matrix.mulVec_mulVec]; exact hv
  have hp : Paired (A * Matrix.vecMulVec w (star w) * Aᴴ) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hw]
    exact phase_paired hs hu
  have he := supported_unique _ (Matrix.posSemidef_vecMulVec_self_star w).isHermitian hp
  have hr := Matrix.rank_vecMulVec_le w (star w)
  rw [he, Matrix.rank_one, Fintype.card_fin] at hr
  omega

end
end CutExample
