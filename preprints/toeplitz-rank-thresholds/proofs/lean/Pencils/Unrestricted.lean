import Mathlib.Algebra.Ring.SumsOfSquares
import Pencils.Weight

noncomputable section
namespace Pencils.RealNonSOS
open MvPolynomial Finset


/-- A finite list of squares, with no degree restriction. -/
theorem finite_squares {R : Type} [CommSemiring R] {s : R} (h : IsSumSq s) :
    ∃ n : ℕ, ∃ q : Fin n → R, s = ∑ t, (q t)^2 := by
  induction h with
  | zero => exact ⟨0,fun _ ↦ 0,by simp⟩
  | sq_add a _ ih =>
    obtain ⟨n,q,hq⟩ := ih
    exact ⟨n+1,Fin.cons a q,by simp [Fin.sum_univ_succ,hq,sq]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {H : Matrix (Grid m) (Grid m) ℝ}

/-- The weights of any possible squared factors are forced by the degrees
of the multiform. This theorem removes all support assumptions. -/
theorem unrestricted_iff : IsSumSq (polynomial m H) ↔ SupportedSOS m (polynomial m H) := by
  constructor
  · intro h
    obtain ⟨n,q,hq⟩ := finite_squares h
    have hw (i : ι) := half_weight (weight i) (weight_add i) q (m i)
      (by rw [← hq]; exact support_polynomial H i)
    choose b hb using fun t ↦ factor_of_weights (m:=m) (p:=q t) (fun i ↦ hw i t)
    refine ⟨n,b,hq.trans ?_⟩
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hb t]
  · rintro ⟨n,b,hb⟩
    rw [hb]
    exact IsSumSq.sum_sq _ _

theorem Certificate.not_sum_sq {R : Matrix (Grid m) (Grid m) ℝ} {a : ℝ}
    (h : Certificate m R H a) : ¬ IsSumSq (polynomial m H) :=
  fun hs ↦ h.no_symbolic_sos (unrestricted_iff.mp hs)

end Pencils.RealNonSOS

