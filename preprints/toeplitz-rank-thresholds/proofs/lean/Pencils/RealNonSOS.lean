import Pencils.RealNonSOSPolynomial
import Pencils.RealNonSOSPull

/-! Strictly positive real binary multiforms with no sum-of-squares
representation by factors of the specified half-multidegree. -/
noncomputable section
namespace Pencils
open Matrix Exposure Cayley
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {R H : Matrix (Grid m) (Grid m) ℝ}

namespace RealNonSOS

structure Certificate (m : ι → ℕ) (R H : Matrix (Grid m) (Grid m) ℝ) (a : ℝ) : Prop where
  hermitian : H.IsHermitian
  positive : 0 < a
  margin : ∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) →
    a * (∏ i, (u i ^ 2 + v i ^ 2) ^ m i) ≤ binaryValue m H u v
  separates : pairing H R < 0
  no_gram : ¬ BinaryGram m (binaryValue m H)
  no_sos : ¬ BinarySOS m (binaryValue m H)
  no_symbolic_sos : ¬ SupportedSOS m (polynomial m H)

theorem of_range (hp : R.PosSemidef) (hh : MatrixHankel m R) (hne : R ≠ 0)
    (hn : ¬ RealInRange m R) : ∃ H a, Certificate m R H a := by
  have ht : forward R ≠ 0 := by
    intro he
    apply hne
    apply forward_injective
    rw [he,forward,show extend (0 : Matrix (Grid m) (Grid m) ℝ) = 0 from by
      ext x y; simp [extend_apply],map_zero]
  obtain ⟨Q,a,hq⟩ := NonSOS.of_range (forward_pos hp) (forward_toeplitz hh) ht
    (mt forward_range_iff.mp hn)
  let H := pull m (NonSOS.shifted Q a)
  have hsep : pairing H R < 0 := (pull_pairing _ _).trans_lt hq.separates
  obtain ⟨hg,hs⟩ := obstruction hp hh hsep
  refine ⟨H,a,pull_hermitian hq.form_hermitian,hq.positive,?_,hsep,hg,hs,mt supported_to_binary hs⟩
  intro u v huv
  unfold H
  rw [pull_value _ huv,← hq.form _ (fun i ↦ unit_ratio (huv i)),mul_comm a]
  exact mul_le_mul_of_nonneg_left (hq.margin _ (fun i ↦ unit_ratio (huv i)))
    (radius_positive m huv).le

theorem Certificate.strict {a : ℝ} (h : Certificate m R H a)
    (u v : ι → ℝ) (huv : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    0 < binaryValue m H u v :=
  (mul_pos h.positive (radius_positive m huv)).trans_le (h.margin u v huv)

theorem Certificate.symbolic {a : ℝ} (h : Certificate m R H a) :
    ∃ p : MvPolynomial (ι × Bool) ℝ,
      (∀ u v, MvPolynomial.eval (coords u v) p = binaryValue m H u v) ∧
      (∀ u v r, MvPolynomial.eval (coords (r * u) (r * v)) p =
        (∏ i, r i ^ (2*m i)) * MvPolynomial.eval (coords u v) p) ∧
      (∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → 0 < MvPolynomial.eval (coords u v) p) ∧
      ¬ SupportedSOS m p := by
  refine ⟨polynomial m H,fun u v ↦ eval_polynomial u v H,
    fun u v r ↦ polynomial_scaled u v r H,?_,h.no_symbolic_sos⟩
  intro u v huv
  rw [eval_polynomial]
  exact h.strict u v huv

end RealNonSOS

theorem real_nonsos
    (hreal : ∀ (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ),
      (∀ i, 1 ≤ m i) → M.PosSemidef → MatrixHankel m M → Below m M.rank → RealAtoms m M)
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hne : R ≠ 0) (hn : ¬ RealSum m R) :
    ∃ H a, RealNonSOS.Certificate m R H a :=
  RealNonSOS.of_range hp hh hne (mt (real_threshold_range hreal hp hh hm hr hne).mpr hn)

end Pencils
