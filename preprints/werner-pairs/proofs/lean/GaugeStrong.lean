import GaugeStrongNorm

/-! # Exact primal and dual formulas for the laboratory gauge

The laboratory and spectator sets are arbitrary finite nonempty types.
The minimum is attained by compactness, and a maximizing test comes from
a positive real-linear extension from the two-dimensional parameter plane.
The physical separability statement uses the cone of finite sums of
positive product matrices on the laboratory and the individual qubits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    [Nonempty β] [Nonempty ι] {B : Coeff β ι}

theorem strong_duality (hb : ∀ w, (B w).IsHermitian) :
    0 ≤ mu B ∧ mu (-B) = mu B ∧
    IsLeast {l : ℝ | Separable (state l B)} (mu B) ∧
    IsLeast (costs B) (mu B) ∧
    IsGreatest {s : ℝ | ∃ (G : Lab β) (Y : Coeff β ι), Feasible G Y ∧
      ∑ w, (B w * Y w).trace.re = s} (mu B) :=
  ⟨mu_nonnegative hb,mu_neg hb,minimum hb,least_cost hb,maximum hb⟩

theorem physical_iff_dual {l : ℝ} (hb : ∀ w, (B w).IsHermitian) :
    Separable (state l B) ↔
    ∀ (G : Lab β) (Y : Coeff β ι), Feasible G Y →
      |∑ w, (B w * Y w).trace.re| ≤ l := by
  refine ⟨fun hs _ _ h => dual hs h.2.2.1 h.2.2.2.1 h.2.2.2.2,?_⟩
  intro h
  obtain ⟨G,Y,hf,hs⟩ := witness_exists hb
  apply (mu_le hb).mpr
  rw [← hs]
  exact (le_abs_self _).trans (h G Y hf)

theorem physical_iff_general {l : ℝ} (hb : ∀ w, (B w).IsHermitian) :
    Separable (state l B) ↔
    ∀ (G : Lab β) (Y : Coeff β ι),
      (∀ v, UnitBloch v → (G + eval Y v).PosSemidef) →
      (∀ v, UnitBloch v → (G - eval Y v).PosSemidef) →
      |∑ w, (B w * Y w).trace.re| ≤ l * G.trace.re := by
  refine ⟨fun hs _ _ => dual_general hs,?_⟩
  intro h
  apply (physical_iff_dual hb).mpr
  rintro G Y ⟨_,_,ht,hp,hm⟩
  simpa only [ht,Complex.one_re,mul_one] using h G Y hp hm

theorem violation {l : ℝ} (hb : ∀ w, (B w).IsHermitian)
    (hn : ¬Separable (state l B)) :
    ∃ (G : Lab β) (Y : Coeff β ι), Feasible G Y ∧
      l < ∑ w, (B w * Y w).trace.re := by
  obtain ⟨G,Y,hf,hs⟩ := witness_exists hb
  exact ⟨G,Y,hf,by rw [hs]; exact lt_of_not_ge (fun h => hn ((mu_le hb).mpr h))⟩

end Bell.Gauge
