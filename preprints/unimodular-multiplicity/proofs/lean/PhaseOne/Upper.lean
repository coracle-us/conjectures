import PhaseOne.Pulse

/-! # The uniform upper bound from a squared Fejér test -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

open Polynomial

lemma inverse_sum (d : ℕ) : (∑ j ∈ range d, (1:ℝ)/((j:ℝ)+1)^2) < 2 := by
  calc
    _ ≤ ∑ j ∈ range d, (2/((j:ℝ)+1)-2/((j+1:ℕ)+1:ℝ)) := by
      apply sum_le_sum
      intro j _
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    _ = 2/((0:ℕ)+1:ℝ)-2/((d:ℝ)+1) := sum_range_sub' (fun j ↦ 2/((j:ℝ)+1)) d
    _ < 2 := by push_cast; linarith [show (0:ℝ)<2/(d+1:ℝ) by positivity]

lemma cancel_test (F : ℂ[X]) {k : ℕ}
    (h : (X-1)^(k+k+1) ∣ F) :
    (∑ j ∈ range (F.natDegree+1),
      F.coeff j * (sample (F.natDegree+1) (k+1) j * sample (F.natDegree+1) (k+1) j)) = 0 := by
  have he := test_zero F h (pulse_square_low (F.natDegree+1) k)
  rwa [test_sum] at he

lemma pulse_obstruction (F : ℂ[X]) (hu : ∀ j ≤ F.natDegree, ‖F.coeff j‖ = 1)
    {k : ℕ} (h : (X-1)^(k+k+1) ∣ F) :
    ((k:ℝ)+1)^4 < 2*((F.natDegree:ℝ)+1)^2 := by
  let n := F.natDegree + 1
  let a (j : ℕ) := F.coeff j*(sample n (k+1) j*sample n (k+1) j)
  have hz : ∑ j ∈ range (F.natDegree+1), a j = 0 := cancel_test _ h
  rw [sum_range_succ'] at hz
  have h0 : ‖a 0‖ = ((k:ℝ)+1)^4 := by
    dsimp only [a]
    rw [norm_mul,hu 0 (Nat.zero_le _),one_mul,norm_mul]
    have he : sample n (k+1) 0 = (((k:ℝ)+1)^2:ℝ) := by simp [sample,lattice,pulse_peak]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    ring
  have h1 : ‖a 0‖ ≤ ∑ j ∈ range F.natDegree, ‖a (j+1)‖ := by
    rw [show a 0 = -(∑ j ∈ range F.natDegree, a (j+1)) from eq_neg_of_add_eq_zero_right hz,
        norm_neg]
    exact norm_sum_le _ _
  have h2 : ∀ j < F.natDegree, ‖a (j+1)‖ ≤ (n:ℝ)^2*(1/((j:ℝ)+1)^2) := by
    intro j hj
    dsimp only [a]
    rw [norm_mul,hu _ (Nat.succ_le_of_lt hj),one_mul,norm_mul]
    simp only [sample,Complex.norm_real,Real.norm_eq_abs,← sq,sq_abs]
    have he := pulse_decay (k+1) (Nat.succ_pos j) (show j+1 < n from Nat.succ_lt_succ hj)
    rw [Nat.cast_succ (n:=j)] at he
    simpa only [mul_one_div] using he
  rw [← h0]
  have hn : (0:ℝ) < n := by dsimp [n]; positivity
  refine h1.trans_lt ((sum_le_sum (fun j hj ↦ h2 j (mem_range.mp hj))).trans_lt ?_)
  rw [← mul_sum]
  have hh := mul_lt_mul_of_pos_left (inverse_sum F.natDegree) (pow_pos hn 2)
  simpa only [n,Nat.cast_succ,mul_comm] using hh

theorem upper_bound (F : ℂ[X]) (hu : ∀ j ≤ F.natDegree, ‖F.coeff j‖ = 1)
    (h : (X-1)^m ∣ F) : m^2 < 6*(F.natDegree+1) := by
  cases m with
  | zero => simp
  | succ m =>
    let k := m/2
    have hl : k+k+1 ≤ m+1 := by dsimp [k]; omega
    have hr : m+1 ≤ 2*(k+1) := by dsimp [k]; omega
    have hp := pulse_obstruction F hu ((pow_dvd_pow (X-1) hl).trans h)
    have ht : (2*((k:ℝ)+1))^2 < 6*((F.natDegree:ℝ)+1) := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      linarith [sq_nonneg ((F.natDegree:ℝ)+1)]
    have ht' : (2*(k+1))^2 < 6*(F.natDegree+1) := by exact_mod_cast ht
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hr 2) ht'

theorem multiplicity_upper (F : ℂ[X]) (hu : ∀ j ≤ F.natDegree, ‖F.coeff j‖ = 1) :
    (F.rootMultiplicity 1)^2 < 6*(F.natDegree+1) := by
  have hf : F ≠ 0 := by
    intro hf
    have hz := hu 0 (Nat.zero_le _)
    simp [hf] at hz
  apply upper_bound F hu
  simpa only [map_one] using (le_rootMultiplicity_iff (n:=F.rootMultiplicity 1) (a:=1) hf).mp le_rfl

end PhaseOne
