import PhaseOne.Test

/-! # An algebraic Fejér kernel and its discrete bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

/-- Unnormalized Fejér kernel as a polynomial in cos θ. -/
def pulse : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | k+2, x => 2 + 2*x*pulse (k+1) x - pulse k x

lemma pulse_peak (k : ℕ) : pulse k 1 = (k:ℝ)^2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [pulse]
  | one => simp [pulse]
  | more k h1 h2 => rw [pulse,h1,h2]; push_cast; ring

def osc (k : ℕ) (x : ℝ) := 1 - (1-x)*pulse k x

lemma osc_step (k : ℕ) (x : ℝ) : osc (k+2) x = 2*x*osc (k+1) x - osc k x := by
  unfold osc; rw [pulse]; ring

lemma osc_energy (k : ℕ) (x : ℝ) :
    (osc (k+1) x - x*osc k x)^2 + (1-x^2)*osc k x^2 = 1-x^2 := by
  induction k with
  | zero => norm_num [osc,pulse]
  | succ k ih =>
    rw [osc_step]
    linear_combination ih

lemma osc_bound (k : ℕ) {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : |osc k x| ≤ 1 := by
  have h : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr h2) (sub_pos.mpr h1)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  apply le_of_mul_le_mul_left _ h
  linarith [osc_energy k x,sq_nonneg (osc (k+1) x - x*osc k x)]

def lattice (n j : ℕ) : ℝ := 1 - 2*j/(n:ℝ)

lemma pulse_decay (k : ℕ) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    pulse k (lattice n j)^2 ≤ (n:ℝ)^2 / (j:ℝ)^2 := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hlt : (j:ℝ) < n := by exact_mod_cast hjn
  have hn : (0:ℝ) < n := by linarith
  have hl : -1 < lattice n j := by
    unfold lattice; field_simp; linarith
  have hu : lattice n j < 1 := by
    unfold lattice; linarith [show 0 < 2*(j:ℝ)/n by positivity]
  have ho := abs_le.mp (osc_bound k hl hu)
  have h : 0 ≤ pulse k (lattice n j) ∧ pulse k (lattice n j) ≤ (n:ℝ)/j := by
    set u := pulse k (lattice n j)
    change -1 ≤ 1 - (1 - (1-2*(j:ℝ)/n))*u ∧ 1 - (1-(1-2*(j:ℝ)/n))*u ≤ 1 at ho
    field_simp at ho
    constructor
    · apply nonneg_of_mul_nonneg_right _ hj0; linarith
    · apply (le_div_iff₀ hj0).mpr; linarith
  rw [← div_pow]
  exact pow_le_pow_left₀ h.1 h.2 2

def sample (n k : ℕ) : ℕ → ℂ := fun j ↦ pulse k (lattice n j)

lemma lattice_low (n : ℕ) : Low 2 (fun j ↦ (lattice n j : ℂ)) := by
  intro j
  simp [lattice,diff]
  ring

lemma sample_low (n k : ℕ) : Low k (sample n k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact fun j ↦ by simp [sample,pulse]
  | one => exact fun j ↦ by simp [sample,pulse,diff]
  | more k h1 h2 =>
    have he : sample n (k+2) =
        (fun _ ↦ (2:ℂ)) + (2:ℂ) • (sample n (k+1) * (fun j ↦ (lattice n j:ℂ))) -
          sample n k := by
      ext j; simp [sample,pulse]; ring
    rw [he]
    exact (((constant_low 2).mono (by omega)).add
      ((h2.prod (n:=1) (lattice_low n)).scale 2)).sub (h1.mono (by omega))

lemma pulse_square_low (n k : ℕ) : Low (k+k+1) (sample n (k+1) * sample n (k+1)) :=
  (sample_low n (k+1)).prod (sample_low n (k+1))

end PhaseOne
