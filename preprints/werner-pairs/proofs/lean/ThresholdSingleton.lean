import ThresholdDual

/-! # Singleton threshold in the same finite-product convention -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

open Bell.Gauge
variable {n : ℕ}

def scalar (n : ℕ) (w : Word n) : Lab Unit := s w • (1:Lab Unit)

def singleState (n : ℕ) (t : ℝ) : Full Unit (Fin n) :=
  (1/(2:ℝ)^n) • state 1 ((t/(N n:ℝ)) • scalar n)

theorem single_primal [NeZero n] : Separable (state (N n:ℝ) (scalar n)) := by
  apply primal (A := fun w => |s w| • (1:Lab Unit))
  · intro w
    rw [scalar,← add_smul]
    exact PosSemidef.one.smul (by linarith only [neg_le_abs (s w)])
  · intro w
    rw [scalar,← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr (le_abs_self _))
  · rw [← Finset.sum_smul,s_sum_abs,sub_self]
    exact PosSemidef.zero

theorem single_dual (v : Fin n → Vec) (hv : UnitBloch v) :
    ((1:Lab Unit)+eval (scalar n) v).PosSemidef ∧
    ((1:Lab Unit)-eval (scalar n) v).PosSemidef := by
  have ht : eval (scalar n) v =
      (∑ w : Word n, (∏ i, v i (w i))*s w) • (1:Lab Unit) := by
    simp only [eval,scalar,factor,smul_smul,Finset.sum_smul]
  obtain ⟨hp,hm⟩ := abs_le.mp (s_bound v hv)
  rw [ht]
  constructor
  · simpa only [add_smul,one_smul] using (PosSemidef.one : (1:Lab Unit).PosSemidef).smul
      (show 0 ≤ (1:ℝ) + ∑ w : Word n, (∏ i, v i (w i))*s w by linarith)
  · simpa only [sub_smul,one_smul] using (PosSemidef.one : (1:Lab Unit).PosSemidef).smul
      (sub_nonneg.mpr hm)

theorem unit_trace : (1:Lab Unit).trace.re = 1 := by simp

theorem single_reading (n : ℕ) :
    ∑ w, (scalar n w * scalar n w).trace.re = (N n:ℝ) := by
  rw [← s_sum_sq]
  apply Finset.sum_congr rfl
  intro w _
  rw [scalar,Matrix.smul_mul,Matrix.one_mul,smul_smul,← pow_two,trace_smul,
    Complex.real_smul,Matrix.trace_one]
  rw [Fintype.card_unit,Nat.cast_one,mul_one,Complex.ofReal_re]

theorem single_scale_iff [NeZero n] (l t : ℝ) :
    Separable (state l (t • scalar n)) ↔ |t| * (N n:ℝ) ≤ l :=
  matched (G := (1:Lab Unit)) (Y := scalar n) single_primal
    (by rw [unit_trace]; norm_num)
    (fun v h => (single_dual v h).1) (fun v h => (single_dual v h).2)
    (by rw [unit_trace,mul_one]; exact single_reading n)

theorem single_iff (m : ℕ) (t : ℝ) :
    Separable (singleState (m+2) t) ↔ |t| ≤ 1 := by
  have hn := normalizer_pos m
  rw [singleState,Separable.smul_iff (by positivity), single_scale_iff,abs_div,abs_of_pos hn,
    div_mul_cancel₀ _ hn.ne']

theorem single_trace [NeZero n] (t : ℝ) : (singleState n t).trace = 1 := by
  rw [singleState,Matrix.trace_smul,state_trace,Complex.real_smul]
  simp only [Fintype.card_fin,Fintype.card_unit]
  push_cast
  field_simp

theorem signal (m : ℕ) (hm : 0 < m) :
    ¬ Separable (singleState (m+2) (3/2)) ∧
    ∀ g h : ℕ, g+h=m → Separable (pairState g h (3/2)) := by
  refine ⟨by rw [single_iff]; norm_num,?_⟩
  intro g h he
  exact rational_pair (he.symm ▸ hm)

end Bell.Threshold
