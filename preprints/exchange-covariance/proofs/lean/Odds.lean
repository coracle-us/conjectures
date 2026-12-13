import Counts
/-! Exact odds for the two marked elements in every positive block rank. -/
noncomputable section
namespace Corr

def odds {α : Type*} [Fintype α] [DecidableEq α] (M : Matroid α) (e f : α) : ℝ :=
  ((cell M e f true true : ℝ)*cell M e f false false) /
    ((cell M e f true false : ℝ)*cell M e f false true)

namespace DW

def value (x : ℝ) := 4*x^2/(3*x^2+2*x+1)

lemma eval_ratio {x b a : ℝ} (hx : 0 < x) (hb : 0 < b) (h : a*(x+1) = b*x) :
    (2*b*a*(2*b*a))/((b^2+2*a*a)*b^2) = value x := by
  rw [show a=b*x/(x+1) by exact (eq_div_iff (by positivity)).mpr h]
  unfold value
  field_simp
  ring

theorem realize (K : Type*) [Field K] [Infinite K] (r : ℕ) (hr : 1 ≤ r) :
    ∃ (M : Matroid (Ground r)) (u : Ground r → (Space K r × K) →ₗ[K] K),
      Represents M u ∧ 0 < cell M (e r) (f r) true false ∧ 0 < cell M (e r) (f r) false true ∧
      odds M (e r) (f r) = value r := by
  obtain ⟨M,u,hu,h⟩ := exists_blocks K r
  have hp := Nat.choose_pos (show r ≤ 2*r by omega)
  have hs : (2*r).choose (r-1) = (2*r).choose (r+1) := by
    rw [← Nat.choose_symm (show r+1 ≤ 2*r by omega),show 2*r-(r+1)=r-1 by omega]
  refine ⟨M,u,hu,?_,?_,?_⟩
  · rw [c10 hr h]; positivity
  · rw [c01 h]; positivity
  rw [odds,c11 hr h,c00 h,c01 h,c10 hr h,hs]
  push_cast
  apply eval_ratio (by exact_mod_cast hr) (by exact_mod_cast hp)
  have he := Nat.choose_succ_right_eq (2*r) r
  rw [show 2*r-r=r by omega] at he
  exact_mod_cast he
end DW
end Corr
#print axioms Corr.DW.realize
