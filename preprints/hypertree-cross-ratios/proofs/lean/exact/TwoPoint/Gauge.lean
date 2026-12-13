import TwoPoint.Lattice

/-! Reading the edge ratios from the balanced monomial data. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


variable {I T : Type} [LinearOrder I] {f : T → Triple I} [Fintype I]

theorem monomial_nonzero (V : Configuration I) (u : Edge f → ℤ) :
    monomial V u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun e _ ↦ zpow_ne_zero _ (br_ne V e.lt.ne)

theorem monomial_atom (V : Configuration I) (e : Edge f) :
    monomial V (atom e) = br V e.left e.right := by
  classical
  unfold monomial
  rw [Finset.prod_eq_single e]
  · simp [atom]
  · intro t _ h
    simp [atom, h]
  · simp

theorem monomial_add (V : Configuration I) (u v : Edge f → ℤ) :
    monomial V (u + v) = monomial V u * monomial V v := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ zpow_add₀ (br_ne V e.lt.ne) _ _

theorem monomial_sub (V : Configuration I) (u v : Edge f → ℤ) :
    monomial V (u - v) = monomial V u / monomial V v := by
  rw [sub_eq_add_neg, monomial_add, div_eq_mul_inv]
  simp [monomial, zpow_neg, prod_inv_distrib]

def ratio (V W : Configuration I) (u : Edge f → ℤ) : ℂ :=
  monomial W u / monomial V u

theorem ratio_ne (V W : Configuration I) (u : Edge f → ℤ) :
    ratio V W u ≠ 0 := div_ne_zero (monomial_nonzero _ _) (monomial_nonzero _ _)

theorem ratio_add (V W : Configuration I) (u v : Edge f → ℤ) :
    ratio V W (u + v) = ratio V W u * ratio V W v := by
  simp only [ratio, monomial_add, div_mul_div_comm]

theorem ratio_eq {V W : Configuration I} (h : phi f (point V) = phi f (point W))
    {u v : Edge f → ℤ} (hinc : incidence u = incidence v) :
    ratio V W u = ratio V W v := by
  have hb : Balanced (u - v) := by unfold Balanced; rw [map_sub, hinc, sub_self]
  have he : monomial W (u - v) = monomial V (u - v) := congrFun h.symm ⟨u - v, hb⟩
  rw [monomial_sub, monomial_sub,
    div_eq_div_iff (monomial_nonzero _ _) (monomial_nonzero _ _)] at he
  unfold ratio
  rw [div_eq_div_iff (monomial_nonzero _ _) (monomial_nonzero _ _), he, mul_comm]

theorem Gauge.scalings {o : I} (g : Gauge f o) {V W : Configuration I}
    (h : phi f (point V) = phi f (point W)) :
    ∃ (δ : ℂ) (s : I → ℂ), δ ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
    ∀ e : Edge f, br W e.left e.right = δ * (s e.left * s e.right) * br V e.left e.right := by
  obtain ⟨u, v, hv⟩ := g.weights
  refine ⟨ratio V W u, fun i ↦ ratio V W (v i), ratio_ne _ _ _, fun _ ↦ ratio_ne _ _ _, ?_⟩
  intro e
  have he := ratio_eq h (hv e)
  rw [ratio_add, ratio_add] at he
  apply (div_eq_iff (br_ne V e.lt.ne)).mp
  simpa only [ratio, monomial_atom] using he

end TwoPoint
