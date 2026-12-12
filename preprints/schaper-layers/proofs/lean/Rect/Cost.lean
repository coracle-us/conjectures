/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import AlonTarsiConstants.Transport

/-!
# Factorial costs in two directions

When the correction increases with the width, a zero entry costs an extra
factor. If the correction also increases with the degree, one factor in
Cayley's rising product is p², and its second p is unspent.
-/

open Finset AlonTarsiConstants
open scoped Nat

namespace Rect

def q (p r m : ℕ) := (r + m - 1) / p - (m - 1)
def cap (p r : ℕ) := min (p - 1) (r - p * (p - 1))
def extra (p r m : ℕ) := cap p r - q p r m
noncomputable def target (p r m : ℕ) := transportExp p r m + extra p r m
def risingVal (p r m : ℕ) := ∑ j ∈ range m, padicValNat p (r + j)

variable {p r k : ℕ} [hp : Fact p.Prime]

lemma extra_one (p r : ℕ) [Fact p.Prime] : extra p r 1 = 0 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  unfold extra q cap
  simp only [Nat.add_sub_cancel, Nat.sub_self, tsub_zero]
  by_cases h : r ≤ p * (p - 1)
  · simp [Nat.sub_eq_zero_of_le h]
  · have : p - 1 ≤ r / p := by
      rw [Nat.le_div_iff_mul_le hp0, mul_comm]
      omega
    omega

omit hp in
/-- Increasing the denominator parameter k by one cannot raise a summand. -/
lemma cost_width (k r h : ℕ) (hp : 1 < p) (hk : 0 < k) :
    fmTerm p r (k + 1) h ≤ fmTerm p r k h := by
  have hq : 0 < p ^ h := by positivity
  have h₁ := Nat.lt_mul_div_succ (r + k - 1) hq
  have h₂ : (r + (k + 1) - 1) / p ^ h < (r + k - 1) / p ^ h + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq, mul_comm, mul_add]
    rw [Nat.mul_succ] at h₁
    omega
  unfold fmTerm
  omega

lemma cost_drop (hk : 0 < k) (hr : 0 < r)
    (h : q p r (k + 1) < q p r k) :
    factorialMin p r (k + 1) < factorialMin p r k := by
  rw [factorialMin_eq (by omega), factorialMin_eq hk]
  refine sum_lt_sum (fun i _ => cost_width k r i hp.out.one_lt hk)
    ⟨1, mem_Ico.mpr (by omega), ?_⟩
  simpa only [fmTerm, pow_one, q] using h

/-- Comparison with the increase of the unclipped factorial valuation. -/
lemma compare_one (p r j h : ℕ) :
    fmTerm p (r + 1) (j + 1) h + (r + j) / p ^ h ≤
    fmTerm p r (j + 1) h + (r + 1 + j) / p ^ h := by
  have hm : (r + j) / p ^ h ≤ (r + 1 + j) / p ^ h := Nat.div_le_div_right (by omega)
  simp only [fmTerm, show r + 1 + (j + 1) - 1 = r + 1 + j by omega,
    show r + (j + 1) - 1 = r + j by omega, Nat.add_sub_cancel]
  omega

omit hp in
lemma unspent (hj : 0 < k) (he : r + 1 + k = p ^ 2) :
    fmTerm p (r + 1) (k + 1) 2 + (r + k) / p ^ 2 <
    fmTerm p r (k + 1) 2 + (r + 1 + k) / p ^ 2 := by
  have hd : (r + k) / p ^ 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hp2 : 0 < p ^ 2 := by omega
  simp only [fmTerm, show r + 1 + (k + 1) - 1 = r + 1 + k by omega,
    show r + (k + 1) - 1 = r + k by omega, Nat.add_sub_cancel,
    he, Nat.div_self hp2, hd]
  omega

lemma cost_degree (p r j : ℕ) [Fact p.Prime] :
    factorialMin p (r + 1) (j + 1) ≤ factorialMin p r (j + 1) + padicValNat p (r + 1 + j) ∧
    (0 < j → r + 1 + j = p ^ 2 →
      factorialMin p (r + 1) (j + 1) < factorialMin p r (j + 1) + padicValNat p (r + 1 + j)) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let b := r + j + 3
  let f := fun h => fmTerm p (r + 1) (j + 1) h + (r + j) / p ^ h
  let g := fun h => fmTerm p r (j + 1) h + (r + 1 + j) / p ^ h
  have h₁ : ∑ h ∈ Ico 1 b, f h =
      factorialMin p (r + 1) (j + 1) + padicValNat p (r + j)! := by
    unfold f
    rw [sum_add_distrib, factorialMin_eq (by omega),
      factorialMinFormula_eq_sum hp1 (by omega) (show r + 1 < b by unfold b; omega),
      padicValNat_factorial_sum (show r + j < b by unfold b; omega)]
  have h₂ : ∑ h ∈ Ico 1 b, g h =
      factorialMin p r (j + 1) + (padicValNat p (r + 1 + j) + padicValNat p (r + j)!) := by
    unfold g
    rw [sum_add_distrib, factorialMin_eq (by omega),
      factorialMinFormula_eq_sum hp1 (by omega) (show r < b by unfold b; omega),
      ← padicValNat_factorial_sum (show r + 1 + j < b by unfold b; omega),
      show r + 1 + j = r + j + 1 by omega, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
  have hle : ∀ h ∈ Ico 1 b, f h ≤ g h := fun h _ => compare_one p r j h
  constructor
  · have H := sum_le_sum hle
    omega
  · intro hj he
    have H := sum_lt_sum hle ⟨2, mem_Ico.mpr (by unfold b; omega), unspent hj he⟩
    omega

omit hp in
/-- Width gain leaves the first quotient unchanged across the degree step. -/
lemma quota_step (hk : 0 < k) (gain : extra p (r + 1) k < extra p (r + 1) (k + 1)) :
    q p (r + 1) (k + 1) < q p (r + 1) k ∧
    extra p (r + 1) (k + 1) = extra p (r + 1) k + 1 ∧
    q p r (k + 1) = q p (r + 1) (k + 1) := by
  have hm : (r + k) / p ≤ (r + 1 + k) / p := Nat.div_le_div_right (by omega)
  simp only [extra, q, show r + 1 + k - 1 = r + k by omega,
    show r + 1 + (k + 1) - 1 = r + 1 + k by omega, show r + (k + 1) - 1 = r + k by omega,
    Nat.add_sub_cancel] at gain ⊢
  omega

lemma crossing (hk : 0 < k) (gain : extra p (r + 1) k < extra p (r + 1) (k + 1))
    (hc : extra p r (k + 1) < extra p (r + 1) (k + 1)) :
    ∃ j ∈ range (k + 1), 0 < j ∧ r + 1 + j = p ^ 2 := by
  have hq := (quota_step hk gain).2.2
  unfold extra cap at hc
  rw [hq] at hc
  have hp0 := hp.out.pos
  have hm : p * (p - 1) + p = p ^ 2 := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega, pow_two]
  have hle : p - 1 ≤ (r + 1 + k) / p := by
    rw [Nat.le_div_iff_mul_le hp0, mul_comm]
    omega
  have hq' : q p (r + 1) (k + 1) = (r + 1 + k) / p - k := by rw [q, show r + 1 + (k + 1) - 1 = r + 1 + k by omega, Nat.add_sub_cancel]
  refine ⟨p ^ 2 - (r + 1), mem_range.mpr ?_, ?_, ?_⟩ <;> omega

omit hp in
lemma target_width (h : extra p r (k + 1) ≤ extra p r k) :
    target p r (k + 1) ≤ factorialMin p r (k + 1) + target p r k := by
  unfold target transportExp
  rw [sum_range_succ]
  omega

lemma target_boundary (hk : 0 < k) (gain : extra p (r + 1) k < extra p (r + 1) (k + 1)) :
    target p (r + 1) (k + 1) ≤ factorialMin p (r + 1) k + target p (r + 1) k := by
  obtain ⟨hq, hi, _⟩ := quota_step hk gain
  have hc := cost_drop hk (by omega) hq
  unfold target transportExp
  rw [sum_range_succ]
  omega

lemma target_deriv (hk : 0 < k) (gain : extra p (r + 1) k < extra p (r + 1) (k + 1)) :
    target p (r + 1) (k + 1) ≤ risingVal p (r + 1) (k + 1) + target p r (k + 1) := by
  have hq := (quota_step hk gain).2.2
  have hstep : extra p (r + 1) (k + 1) ≤ extra p r (k + 1) + 1 := by
    unfold extra cap
    rw [hq]
    omega
  have hle : ∀ j ∈ range (k + 1), factorialMin p (r + 1) (j + 1) ≤
      factorialMin p r (j + 1) + padicValNat p (r + 1 + j) :=
    fun j _ => (cost_degree p r j).1
  unfold target transportExp risingVal
  rcases le_or_gt (extra p (r + 1) (k + 1)) (extra p r (k + 1)) with h | h
  · have H := sum_le_sum hle
    rw [sum_add_distrib] at H
    omega
  · obtain ⟨j,hj,hpos,hj'⟩ := crossing hk gain h
    have H := sum_lt_sum hle ⟨j,hj,(cost_degree p r j).2 hpos hj'⟩
    rw [sum_add_distrib] at H
    omega

end Rect
