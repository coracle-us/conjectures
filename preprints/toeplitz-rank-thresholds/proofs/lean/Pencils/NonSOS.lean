import Pencils.NonSOSShift

/-! Strictly positive torus polynomials outside the cone of sums of squared
moduli with each analytic factor supported on the prescribed grid. -/
noncomputable section
namespace Pencils
open Matrix Exposure
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {Q T : Matrix (Grid m) (Grid m) ℂ}

namespace NonSOS

structure Certificate (m : ι → ℕ) (T Q : Matrix (Grid m) (Grid m) ℂ) (a : ℝ) : Prop where
  hermitian : Qᴴ = Q
  idempotent : Q * Q = Q
  annihilates : Q * T = 0
  kernel : Q.mulVecLin.ker = T.mulVecLin.range
  rank : Q.rank + T.rank = Fintype.card (Grid m)
  positive : 0 < a
  margin : ∀ ζ, (∀ i, ‖ζ i‖ = 1) → a ≤ phaseSOS m Q ζ - a
  form : PhaseGram m (fun ζ ↦ phaseSOS m Q ζ - a) (shifted Q a)
  form_hermitian : (shifted Q a).IsHermitian
  separates : pairing (shifted Q a) T < 0
  no_gram : ¬ BoxGram m (fun ζ ↦ phaseSOS m Q ζ - a)
  no_sos : ¬ BoxSOS m (fun ζ ↦ phaseSOS m Q ζ - a)

theorem any_shift (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hne : T ≠ 0)
    (hq : Q * T = 0) {a : ℝ} (ha : 0 < a) :
    ¬ BoxGram m (fun ζ ↦ phaseSOS m Q ζ - a) ∧ ¬ BoxSOS m (fun ζ ↦ phaseSOS m Q ζ - a) :=
  obstruction hp ht (shifted_hermitian Q a) (shifted_phase Q a)
    (shifted_negative hp hne hq ha)

theorem of_range (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hne : T ≠ 0)
    (hn : ¬ CircleInRange m T) : ∃ Q a, Certificate m T Q a := by
  obtain ⟨Q,hq,hi,hz,hk⟩ := projection T
  obtain ⟨a,ha,hm⟩ := margin hk hn
  obtain ⟨hg,hs⟩ := any_shift hp ht hne hz ha
  exact ⟨Q,a,hq,hi,hz,hk,projection_rank hk,ha,hm,shifted_phase Q a,shifted_hermitian Q a,
    shifted_negative hp hne hz ha,hg,hs⟩

theorem Certificate.strict {a : ℝ} (h : Certificate m T Q a) :
    ∀ ζ, (∀ i, ‖ζ i‖ = 1) → 0 < phaseSOS m Q ζ - a :=
  fun ζ hz ↦ h.positive.trans_le (h.margin ζ hz)

theorem Certificate.non_sos {a : ℝ} (h : Certificate m T Q a) :
    ∃ (f : (ι → ℂ) → ℝ) (H : Matrix (Grid m) (Grid m) ℂ),
      H.IsHermitian ∧ PhaseGram m f H ∧ pairing H T < 0 ∧
      (∀ ζ, (∀ i, ‖ζ i‖ = 1) → 0 < f ζ) ∧ ¬ BoxGram m f ∧ ¬ BoxSOS m f :=
  ⟨_,_,h.form_hermitian,h.form,h.separates,h.strict,h.no_gram,h.no_sos⟩

end NonSOS

theorem circle_nonsos
    (hreal : ∀ (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ),
      (∀ i, 1 ≤ m i) → M.PosSemidef → MatrixHankel m M → Below m M.rank → RealAtoms m M)
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hne : T ≠ 0) (hn : ¬ CircleSum m T) :
    ∃ Q a, NonSOS.Certificate m T Q a :=
  NonSOS.of_range hp ht hne (mt (circle_threshold_range hreal hp ht hm hr hne).mpr hn)

end Pencils
