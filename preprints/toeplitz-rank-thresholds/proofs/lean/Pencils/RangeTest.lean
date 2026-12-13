import Pencils.Exact
import Pencils.Subtract

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


open scoped ComplexOrder
variable {m : ι → ℕ} {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ}

/-- Any representation up to and including the first critical rank admits
a representation with the least possible number of atoms. -/
theorem at_most_first (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) : CircleSum m T ↔ CircleAtoms m T :=
  circle_threshold_atoms real_threshold hp ht hm hr

theorem real_at_most_first (hm : ∀ i, 1 ≤ m i) (hp : R.PosSemidef) (hh : MatrixHankel m R)
    (hr : Below m (R.rank - 1)) : RealSum m R ↔ RealAtoms m R :=
  real_threshold_atoms real_threshold hp hh hm hr

/-- For nonzero matrices the existence of just one phase evaluation vector
in the column space decides representability up to the critical rank. -/
theorem range_test (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) (hne : T ≠ 0) :
    CircleSum m T ↔ ∃ ζ : ι → ℂ, (∀ i, ‖ζ i‖ = 1) ∧ evalPhase m ζ ∈ T.mulVecLin.range :=
  circle_threshold_range real_threshold hp ht hm hr hne

theorem real_range_test (hm : ∀ i, 1 ≤ m i) (hp : R.PosSemidef) (hh : MatrixHankel m R)
    (hr : Below m (R.rank - 1)) (hne : R ≠ 0) :
    RealSum m R ↔ RealInRange m R :=
  real_threshold_range real_threshold hp hh hm hr hne

theorem range_test_exact (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) (hne : T ≠ 0) :
    CircleInRange m T ↔
    ∃ (a : Fin T.rank → ℝ) (ζ : Fin T.rank → ι → ℂ),
      (∀ t, 0 < a t) ∧ (∀ t i, ‖ζ t i‖ = 1) ∧ Function.Injective ζ ∧
      LinearIndependent ℂ (fun t ↦ evalPhase m (ζ t)) ∧
      ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x *
        star (evalPhase m (ζ t) y) := by
  refine ⟨fun h ↦ ?_,?_⟩
  · exact ((circle_threshold_atoms_iff_range real_threshold hp ht hm hr hne).mpr h).distinct
  · rintro ⟨a,ζ,ha,hζ,_,_,he⟩
    exact (range_test hm hp ht hr hne).mp ⟨T.rank,a,ζ,ha,hζ,he⟩

end Pencils

