import Pencils.NonSOSDual

/-! A small downward constant shift stays positive on the torus and is
strictly negative in the Toeplitz pairing. -/
noncomputable section
namespace Pencils.NonSOS
open Matrix Exposure
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {Q T : Matrix (Grid m) (Grid m) ℂ}

def shifted (Q : Matrix (Grid m) (Grid m) ℂ) (a : ℝ) :=
  Qᴴ * Q - (a / Fintype.card (Grid m)) • (1 : Matrix (Grid m) (Grid m) ℂ)

theorem shifted_hermitian (Q : Matrix (Grid m) (Grid m) ℂ) (a : ℝ) :
    (shifted Q a).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self Q).isHermitian.sub
    (Matrix.isHermitian_one.smul (star_trivial _))

theorem shifted_pairing (Q T : Matrix (Grid m) (Grid m) ℂ) (a : ℝ) :
    pairing (shifted Q a) T =
      pairing (Qᴴ * Q) T - (a / Fintype.card (Grid m)) * T.trace.re := by
  rw [pairing_apply,shifted,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,
    Matrix.trace_smul,map_sub]
  exact congrArg (fun t ↦ pairing (Qᴴ * Q) T - t) (Complex.smul_re _ _)

theorem grid_pos (m : ι → ℕ) : (0:ℝ) < Fintype.card (Grid m) := by
  exact_mod_cast (Fintype.card_pos (α := Grid m))

theorem phase_trace (m : ι → ℕ) {ζ : ι → ℂ} (hz : ∀ i, ‖ζ i‖ = 1) :
    (Cayley.outer (evalPhase m ζ)).trace = Fintype.card (Grid m) := by
  rw [Cayley.outer,Matrix.trace_vecMulVec,dotProduct]
  have he (x : Grid m) : evalPhase m ζ x * star (evalPhase m ζ x) = 1 := by
    apply Cayley.unit_cancel
    simp [evalPhase,norm_prod,norm_pow,hz]
  simp only [Pi.star_apply,he]
  simp

theorem shifted_phase (Q : Matrix (Grid m) (Grid m) ℂ) (a : ℝ) :
    PhaseGram m (fun ζ ↦ phaseSOS m Q ζ - a) (shifted Q a) := by
  intro ζ hz
  rw [shifted_pairing,phase_trace m hz,Complex.natCast_re,div_mul_cancel₀ _ (grid_pos m).ne',
    Cayley.outer,pairing_outer]
  rfl

theorem shifted_negative (hp : T.PosSemidef) (ht : T ≠ 0) (hq : Q * T = 0)
    {a : ℝ} (ha : 0 < a) : pairing (shifted Q a) T < 0 := by
  have htrace := lt_of_le_of_ne hp.trace_nonneg (Ne.symm (mt hp.trace_eq_zero_iff.mp ht))
  rw [shifted_pairing,(pairing_zero Q hp).mpr hq,zero_sub,neg_lt_zero]
  exact mul_pos (div_pos ha (grid_pos m)) (Complex.pos_iff.mp htrace).1

theorem margin (hq : Q.mulVecLin.ker = T.mulVecLin.range) (hn : ¬ CircleInRange m T) :
    ∃ a : ℝ, 0 < a ∧ ∀ ζ, (∀ i, ‖ζ i‖ = 1) → a ≤ phaseSOS m Q ζ - a := by
  have he (ζ : ι → ℂ) (hz : ∀ i, ‖ζ i‖ = 1) : 0 < phaseSOS m Q ζ := by
    change 0 < ∑ i, ‖(Q *ᵥ evalPhase m ζ) i‖ ^ 2
    rw [← pairing_outer]
    refine lt_of_le_of_ne (pairing_nonneg Q (Matrix.posSemidef_vecMulVec_self_star _)) ?_
    intro hh
    refine hn ⟨ζ,hz,?_⟩
    rw [← hq,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    exact (pairing_outer_zero Q _).mp hh.symm
  obtain ⟨δ,hd,hδ⟩ := phase_uniform he
  exact ⟨δ/2,half_pos hd,fun ζ hz ↦ by linarith [hδ ζ hz]⟩

end Pencils.NonSOS
