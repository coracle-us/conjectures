import Pencils.Endpoint
import Pencils.NonSOS

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


open Exposure
open scoped ComplexOrder ComplexConjugate
variable {m : ι → ℕ} {T W : Matrix (Grid m) (Grid m) ℂ}

/-- Exposedness with a trigonometric sum of squared moduli that is
uniformly positive on the torus. -/
theorem first_exposed (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) (hn : ¬ CircleSum m T) :
    ∃ Q W : Matrix (Grid m) (Grid m) ℂ,
      Certificate (MatrixToeplitz m) T Q W ∧
      (∀ ζ, pairing W (Cayley.outer (evalPhase m ζ)) = phaseSOS m Q ζ) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ζ, (∀ i, ‖ζ i‖ = 1) → δ ≤ phaseSOS m Q ζ :=
  circle_exposed real_threshold hp ht hm hr hgt hn

theorem strict_non_sos (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) (hn : ¬ CircleSum m T) :
    ∃ Q a, NonSOS.Certificate m T Q a :=
  circle_nonsos real_threshold hp ht hm hr (Extreme.ne_zero_of_rank hgt) hn

/-- At the first excluded rank there is a strictly positive torus polynomial
separated from every same-box Gram representation by a Toeplitz test of
exactly that rank. -/
theorem first_separation (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i)
    (hn : ¬ Below m r) (small : ∀ s, s < r → Below m s) :
    ∃ T W : Matrix (Grid m) (Grid m) ℂ, ∃ f : (ι → ℂ) → ℝ,
      T.PosSemidef ∧ MatrixToeplitz m T ∧ T.rank = r ∧
      Extreme.DecompositionRay (MatrixToeplitz m) T ∧
      W.IsHermitian ∧ PhaseGram m f W ∧ pairing W T < 0 ∧
      (∀ ζ, (∀ i, ‖ζ i‖ = 1) → 0 < f ζ) ∧ ¬ BoxGram m f ∧ ¬ BoxSOS m f := by
  obtain ⟨T,hp,ht,hr,hno⟩ := first_failure m r hm hn small
  have hg : 3 < r := lt_of_not_ge fun hle ↦ hn (below_down (below_three hm) hle)
  have hgt : 1 < T.rank := by omega
  have hs : Below m (T.rank - 1) := small _ (by omega)
  obtain ⟨Q,a,h⟩ := strict_non_sos hm hp ht hs hgt hno
  obtain ⟨f,W,hW⟩ := h.non_sos
  exact ⟨T,W,f,hp,ht,hr,(extreme_iff_failure hm hp ht hs hgt).mpr hno,hW⟩

theorem phase_test_of_sum (ht : CircleSum m T)
    (hw : ∀ ζ, (∀ i, ‖ζ i‖ = 1) → 0 ≤ pairing W (Cayley.outer (evalPhase m ζ))) :
    0 ≤ pairing W T := by
  obtain ⟨n,a,ζ,ha,hζ,he⟩ := ht
  have h : T = ∑ t, a t • Cayley.outer (evalPhase m (ζ t)) := by
    ext x y
    rw [he,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.smul_apply,Cayley.outer_apply,Complex.real_smul,mul_assoc]
  rw [h,map_sum]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (ha t).le (hw _ (hζ t))

/-- The optimal rank up to which every PSD Toeplitz test is nonnegative
on every strictly positive torus polynomial in the indicated box. -/
theorem exact_dual_threshold (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i) :
    Below m r ↔ ∀ T W : Matrix (Grid m) (Grid m) ℂ,
      T.PosSemidef → MatrixToeplitz m T → T.rank ≤ r → W.IsHermitian →
      (∀ ζ, (∀ i, ‖ζ i‖ = 1) → 0 < pairing W (Cayley.outer (evalPhase m ζ))) →
      0 ≤ pairing W T := by
  constructor
  · intro Tlow T W hp ht hl _ hw
    exact phase_test_of_sum ((exact_threshold m r hm).mp Tlow T hp ht hl)
      (fun ζ hζ ↦ (hw ζ hζ).le)
  · intro h
    by_contra hn
    have hne : ∃ s, ¬ Below m s := ⟨r,hn⟩
    classical
    let s := Nat.find hne
    have hs : ¬ Below m s := Nat.find_spec hne
    have hs' : ∀ t, t < s → Below m t := fun t ht ↦ not_not.mp (Nat.find_min hne ht)
    have hl : s ≤ r := Nat.find_min' hne hn
    obtain ⟨T,W,f,hp,ht,hr,_,hw,hg,hneg,hpos,_⟩ := first_separation m s hm hs hs'
    refine hneg.not_ge (h T W hp ht (hr.le.trans hl) hw ?_)
    intro ζ hζ
    rw [← hg ζ hζ]
    exact hpos ζ hζ

end Pencils

