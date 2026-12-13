import Pencils.Unrestricted
import Pencils.Separation

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


open RealNonSOS Exposure
variable {m : ι → ℕ} {R H' : Matrix (Grid m) (Grid m) ℝ}

/-- The real analogue for an arbitrary first failure. The conclusion uses
Mathlib's IsSumSq predicate on the entire polynomial ring. -/
theorem real_positive_non_sos (hm : ∀ i, 1 ≤ m i)
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hr : Below m (R.rank - 1))
    (hgt : 1 < R.rank) (hn : ¬ RealSum m R) :
    ∃ (W : Matrix (Grid m) (Grid m) ℝ) (a : ℝ),
      RealNonSOS.Certificate m R W a ∧ ¬ IsSumSq (polynomial m W) := by
  obtain ⟨W,a,hw⟩ := real_nonsos real_threshold hp hh hm hr (Extreme.ne_zero_of_rank hgt) hn
  exact ⟨W,a,hw,hw.not_sum_sq⟩

/-- Sharp strict separation on the product of real projective lines.
No bound or support hypothesis is imposed on possible polynomial squares. -/
theorem positivstellensatz (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i)
    (hn : ¬ Below m r) (small : ∀ s, s < r → Below m s) :
    ∃ R W : Matrix (Grid m) (Grid m) ℝ, ∃ p : MvPolynomial (ι × Bool) ℝ, ∃ a : ℝ,
      R.PosSemidef ∧ MatrixHankel m R ∧ R.rank = r ∧
      Extreme.DecompositionRay (MatrixHankel m) R ∧
      W.IsHermitian ∧ pairing W R < 0 ∧ p = polynomial m W ∧ 0 < a ∧
      (∀ u v c, MvPolynomial.eval (coords (c*u) (c*v)) p =
        (∏ i, c i ^ (2*m i)) * MvPolynomial.eval (coords u v) p) ∧
      (∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) →
        a * (∏ i, (u i ^ 2 + v i ^ 2) ^ m i) ≤ MvPolynomial.eval (coords u v) p) ∧
      (∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → 0 < MvPolynomial.eval (coords u v) p) ∧
      ¬ IsSumSq p := by
  obtain ⟨R,hp,hh,hr,hno⟩ := real_first_failure m r hm hn small
  have hg : 3 < r := lt_of_not_ge fun hle ↦ hn (below_down (below_three hm) hle)
  have hgt : 1 < R.rank := by omega
  have hs : Below m (R.rank - 1) := small _ (by omega)
  obtain ⟨W,a,h,hn'⟩ := real_positive_non_sos hm hp hh hs hgt hno
  refine ⟨R,W,polynomial m W,a,hp,hh,hr,(real_extreme_iff_failure hm hp hh hs hgt).mpr hno,
    h.hermitian,h.separates,rfl,h.positive,fun u v c ↦ polynomial_scaled u v c W,?_,?_,hn'⟩
  · intro u v huv
    rw [eval_polynomial]
    exact h.margin u v huv
  · intro u v huv
    rw [eval_polynomial]
    exact h.strict u v huv

theorem binary_test_of_sum (ht : RealSum m R)
    (hw : ∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → 0 ≤ binaryValue m H' u v) :
    0 ≤ pairing H' R := by
  obtain ⟨n,a,u,v,ha,huv,he⟩ := ht
  have h : R = ∑ t, a t • Matrix.vecMulVec (evalReal m (u t) (v t)) (evalReal m (u t) (v t)) := by
    ext x y
    rw [he,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,mul_assoc]
  rw [h,map_sum]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (ha t).le (hw _ _ (huv t))

/-- Exactly the ranks up to which PSD Hankel pairings always preserve
strict positivity of multiforms as nonnegativity of the functional. -/
theorem exact_real_dual_threshold (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i) :
    Below m r ↔ ∀ R W : Matrix (Grid m) (Grid m) ℝ,
      R.PosSemidef → MatrixHankel m R → R.rank ≤ r → W.IsHermitian →
      (∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → 0 < MvPolynomial.eval (coords u v) (polynomial m W)) →
      0 ≤ pairing W R := by
  constructor
  · intro hb R W hp hh hl _ hw
    refine binary_test_of_sum ((exact_real_threshold m r hm).mp hb R hp hh hl) ?_
    intro u v huv
    rw [← eval_polynomial]
    exact (hw u v huv).le
  · intro h
    by_contra hn
    have hne : ∃ s, ¬ Below m s := ⟨r,hn⟩
    classical
    let s := Nat.find hne
    have hs : ¬ Below m s := Nat.find_spec hne
    have hs' : ∀ t, t < s → Below m t := fun t ht ↦ not_not.mp (Nat.find_min hne ht)
    have hl : s ≤ r := Nat.find_min' hne hn
    obtain ⟨R,W,p,_,hp,hh,hr,_,hw,hneg,he,_,_,_,hpos,_⟩ := positivstellensatz m s hm hs hs'
    exact hneg.not_ge (h R W hp hh (hr.le.trans hl) hw (by rw [← he]; exact hpos))

end Pencils

