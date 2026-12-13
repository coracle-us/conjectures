import Pencils.Exposed

/-! Hermitian trigonometric forms and finite squared-modulus representations
whose analytic factors are supported on the original grid. -/
noncomputable section
namespace Pencils
open Matrix Exposure
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def PhaseGram (m : ι → ℕ) (f : (ι → ℂ) → ℝ) (H : Matrix (Grid m) (Grid m) ℂ) : Prop :=
  ∀ ζ, (∀ i, ‖ζ i‖ = 1) → f ζ = pairing H (Cayley.outer (evalPhase m ζ))

def BoxGram (m : ι → ℕ) (f : (ι → ℂ) → ℝ) : Prop :=
  ∃ H, H.PosSemidef ∧ PhaseGram m f H

def BoxSOS (m : ι → ℕ) (f : (ι → ℂ) → ℝ) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Grid m → ℂ),
    ∀ ζ, (∀ i, ‖ζ i‖ = 1) →
      f ζ = ∑ t, ‖∑ y, C t y * ∏ i, ζ i ^ (y i).val‖ ^ 2

namespace NonSOS

variable {m : ι → ℕ} {f : (ι → ℂ) → ℝ}

theorem rectangular_gram {J L : Type} [Fintype J] [Fintype L]
    (C : Matrix L J ℂ) (w : J → ℂ) :
    pairing (Cᴴ * C) (Cayley.outer w) = ∑ t, ‖(C *ᵥ w) t‖ ^ 2 := by
  rw [pairing_apply,← Matrix.trace_mul_cycle C (Cayley.outer w) Cᴴ,Cayley.outer,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,star_star,
    Matrix.trace_vecMulVec,dotProduct,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply,RCLike.star_def,RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem gram_iff_sos : BoxGram m f ↔ BoxSOS m f := by
  constructor
  · rintro ⟨H,hp,he⟩
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    let e := (Fintype.equivFin (Grid m)).symm
    refine ⟨_,fun t ↦ B (e t),?_⟩
    intro ζ hz
    rw [he ζ hz,hB,rectangular_gram]
    exact (e.sum_comp (fun i ↦ ‖(B *ᵥ evalPhase m ζ) i‖ ^ 2)).symm
  · rintro ⟨n,c,he⟩
    let C : Matrix (Fin n) (Grid m) ℂ := Matrix.of c
    refine ⟨Cᴴ * C,Matrix.posSemidef_conjTranspose_mul_self C,?_⟩
    intro ζ hz
    rw [he ζ hz,rectangular_gram]
    rfl

end NonSOS
end Pencils
