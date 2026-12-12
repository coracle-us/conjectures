import WBRational

/-! # Open intervals between the sharp exponents -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
open WBBoundary.Rational Filter Topology
namespace WBBoundary.Intervals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


def between (k : ℕ) : ℝ := 1 + ((k:ℝ) + 1/2)⁻¹

def gate (k : ℕ) (t : ℝ) : ℝ := t ^ between k

theorem between_positive (k : ℕ) : 0 < between k := by unfold between; positivity

theorem exponent_larger {a k : ℕ} (ha : 0 < a) (hk : a ≤ k) : between k < exponent a := by
  have h : (a:ℝ) ≤ k := by exact_mod_cast hk
  rw [between,exponent,add_lt_add_iff_left,inv_lt_inv₀ (by positivity) (by positivity)]
  linarith

theorem exponent_smaller {a k : ℕ} (hk : k < a) : exponent a < between k := by
  have h : (k:ℝ) + 1 ≤ a := by exact_mod_cast hk
  have : 0 < (a:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [between,exponent,add_lt_add_iff_left,inv_lt_inv₀ this (by positivity)]
  linarith

theorem between_decreases {j k : ℕ} (hjk : j < k) : between k < between j := by
  rw [between,between,add_lt_add_iff_left,inv_lt_inv₀ (by positivity) (by positivity),
    add_lt_add_iff_right]
  exact_mod_cast hjk

theorem power_lt {a b u : ℝ} (hab : a < b) (hu : 0 < u) (l : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), l * t ^ b < u * t ^ a := by
  have hp := sub_pos.mpr hab
  have h : Tendsto (fun t : ℝ => l * t ^ (b-a)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (b-a) (Or.inr hp.le)).tendsto
    have hh := (hc.const_mul l).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    simpa [Real.zero_rpow hp.ne'] using hh
  filter_upwards [h.eventually_lt_const hu,self_mem_nhdsWithin] with t ht ht'
  rw [Real.rpow_sub ht',← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos ht' a)] at ht
  exact ht

theorem gate_range (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < gate k t ∧ gate k t < 2 * gate k t ∧ 2 * gate k t < 1 := by
  filter_upwards [power_lt (between_positive k) zero_lt_one 2,self_mem_nhdsWithin] with t h ht
  have hh := Real.rpow_pos_of_pos ht (between k)
  refine ⟨hh,by unfold gate; linarith,?_⟩
  simpa [gate] using h

theorem gate_order {j k : ℕ} (hjk : j < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 2 * gate j t < gate k t := by
  simpa [gate] using power_lt (between_decreases hjk) zero_lt_one 2

end WBBoundary.Intervals
