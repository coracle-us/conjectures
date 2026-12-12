import ThresholdJoint
import GaugeStrong
import GaugeDensity

/-! # One matrix, all choices of the two-qubit block, normalized product factors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Bell.Gauge
open scoped ComplexOrder
namespace Bell.Threshold

theorem singleton_normalized (m : ℕ) (t : ℝ) :
    SeparableState (singleState (m+2) t) ↔ |t| ≤ 1 := by
  rw [separableState_iff,and_iff_left (single_trace _),single_iff]

theorem prescribed_normalized {n g h : ℕ} (hn : 3 ≤ n) (e : g+h+2=n) (k : ℕ) (t : ℝ) :
    SeparableState ((singleState n t).submatrix (cutAt g h k e) (cutAt g h k e)) ↔
      |t| ≤ (N n:ℝ)/lambda g h := by
  rw [submatrix_eq,separableState_iff,and_iff_left (pair_trace (by omega) _),
     pair_iff (by omega),e]

theorem ultimate {n : ℕ} (hn : 3 ≤ n) :
    let ρ := singleState n (3/2)
    ρ.trace = 1 ∧ ρ.PosSemidef ∧ ¬ SeparableState ρ ∧
    ∀ g h k : ℕ, ∀ e : g+h+2=n, SeparableState (ρ.submatrix (cutAt g h k e) (cutAt g h k e)) := by
  obtain ⟨ht,hp,hf,hq⟩ := every_pair_signal hn
  refine ⟨ht,hp,fun h => hf (separableState_iff.mp h).1,?_⟩
  intro g h k e
  refine separableState_iff.mpr ⟨hq g h k e,?_⟩
  rw [submatrix_eq]
  exact pair_trace (by omega) _

end Bell.Threshold

#print axioms Bell.Gauge.strong_duality
#print axioms Bell.Gauge.physical_iff_general
#print axioms Bell.Gauge.least_cost
#print axioms Bell.Threshold.singleton_normalized
#print axioms Bell.Threshold.prescribed_normalized
#print axioms Bell.Threshold.ultimate
#print axioms Bell.Threshold.simultaneous
#print axioms Bell.Threshold.exact_adjacent
#print axioms Bell.Threshold.exact_minimum
#print axioms Bell.Threshold.rational
