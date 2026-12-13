/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Eventual

/-!
# Uniform stability from the permanent recurrence

At a smaller alternating size at least one factorial factor is available.
Larger sizes cost at least the stable increment. A single derivative
separately supplies the entire degree factorial.
-/

open Finset AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {p r m a b k : ℕ} [hp : Fact p.Prime]

lemma positive_min (hk : 0 < k) (h : k ≤ r/(p-1)) :
    1 ≤ factorialMin p (r+1) k := by
  have hp1 := hp.out.one_lt
  have hq := (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp h
  have he := add_back p k
  have hd : k ≤ (r+1+k-1)/p := by
    rw [Nat.le_div_iff_mul_le hp.out.pos,Nat.mul_comm]
    omega
  rw [factorialMin_eq hk,factorialMinFormula]
  refine le_trans ?_ (single_le_sum (f := fmTerm p (r+1) k)
    (fun _ _ => Nat.zero_le _) (mem_Ico.mpr (by omega : 1 ≤ 1 ∧ 1 < r+1+1)))
  rw [fmTerm,pow_one]
  omega

omit hp in
lemma more_rising (p r : ℕ) (h : a ≤ b) : risingVal p r a ≤ risingVal p r b :=
  sum_le_sum_of_subset (range_mono h)

theorem stable_step
    (width : ∀ M : Table m, (p : ℤ)^a ∣ signed (r+1) M)
    (degree : ∀ M : Table m, (p : ℤ)^b ∣ signed r M)
    (M : Table (m+1)) :
    (p : ℤ) ^ min (a+1) (b + risingVal p (r+1) (r/(p-1))) ∣ signed (r+1) M := by
  rcases le_total (m+1) (r/(p-1)) with h | h
  · have hc := positive_min (by omega) h
    refine (pow_dvd_pow _ ((min_le_left _ _).trans
      (show a+1 ≤ factorialMin p (r+1) (m+1)+a by omega))).trans ?_
    rw [pow_add]
    exact contract width p M
  apply permanent_step width degree (preserve_width degree (by omega : m ≤ m+1)) _ _ M
  · intro k hk _
    rcases le_total k (r/(p-1)) with hk' | hk'
    · have hc := positive_min hk hk'
      omega
    · have hc := more_rising p (r+1) hk'
      omega
  · have hc := more_rising p (r+1) h
    omega

omit hp in
lemma first_derivative (hm : 0 < m)
    (degree : ∀ M : Table m, (p : ℤ)^a ∣ signed r M) (M : Table m) :
    (p : ℤ) ^ (a + padicValNat p (r+1)) ∣ signed (r+1) M := by
  by_cases hn : (detX m ^ (r+1)).coeff M = 0
  · simp [signed,hn]
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ j, M (i,j) ≠ 0 by rw [coeff_detX_pow_rowSum hn]; omega)
  have he : (Finsupp.single (i,j) 1 : Table m) ≤ M := by
    rw [Finsupp.le_def]
    intro w
    rw [Finsupp.single_apply]
    split
    · subst w; omega
    · omega
  let B := M - Finsupp.single (i,j) 1
  have hh : B + Finsupp.single (i,j) 1 = M := tsub_add_cancel_of_le he
  have H := test_any (k := 1) (by decide) degree B (fun _ => i) (fun _ => j)
  have hl : ∀ π : Equiv.Perm (Fin 1), π = 1 := fun π => Subsingleton.elim π 1
  have hs : testSum (r+1) B (fun _ : Fin 1 => i) (fun _ => j) = signed (r+1) M := by
    rw [testSum,sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [links,arm,sgn,hh]
    · intro π _ hne
      exact (hne (hl π)).elim
  rw [hs,rising,prod_range_one,Nat.add_zero] at H
  rw [pow_add,mul_comm]
  exact (mul_dvd_mul_right (by exact_mod_cast (pow_padicValNat_dvd (p := p) (n := r+1))) _).trans H

def progress (p r m : ℕ) := min (stable p r) (padicValNat p (r !) + (m-1))

/-- A linear-in-width guarantee up to the limiting value. -/
theorem stable_lower (p r : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) (M : Table m) :
    (p : ℤ)^progress p r m ∣ signed r M := by
  induction r generalizing m with
  | zero => simp [progress,stable]
  | succ r deg =>
    have hfac : padicValNat p (r+1)! = padicValNat p (r !) + padicValNat p (r+1) := by
      rw [Nat.factorial_succ,padicValNat.mul (by omega) (Nat.factorial_ne_zero _),add_comm]
    suffices main : ∀ m, ∀ M : Table (m+1), (p : ℤ)^progress p (r+1) (m+1) ∣
        signed (r+1) M by
      cases m with
      | zero => omega
      | succ m => exact main m M
    intro m
    induction m with
    | zero =>
      intro N
      refine (pow_dvd_pow _ (show progress p (r+1) 1 ≤ padicValNat p (r+1)! by
        simp [progress])).trans ?_
      have H : (p : ℤ) ^ padicValNat p (r+1)! ∣ ((r+1)! : ℤ) := by
        exact_mod_cast (pow_padicValNat_dvd (p := p) (n := (r+1)!))
      by_cases h : (detX 1 ^ (r+1)).coeff N = 0
      · simp [signed,h]
      have he := coeff_detX_pow_rowSum h 0
      simp at he
      simpa [signed,mfact,Fintype.prod_prod_type,he] using
        H.mul_right ((detX 1 ^ (r+1)).coeff N)
    | succ m wid =>
      intro N
      by_cases h : risingVal p (r+1) (r/(p-1)) ≤ padicValNat p (r+1)
      · refine (pow_dvd_pow _ ?_).trans (first_derivative (by omega) (deg (by omega)) N)
        simp only [progress,stable_succ,hfac]
        omega
      · refine (pow_dvd_pow _ ?_).trans (stable_step wid (deg (by omega)) N)
        simp only [progress,stable_succ,hfac]
        omega

end Rect
end
