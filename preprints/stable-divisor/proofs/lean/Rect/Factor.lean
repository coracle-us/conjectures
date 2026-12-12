/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Anti

/-!
# Disjoint factorial costs
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {m : ℕ}

lemma mfact_disjoint {d e : Table m} (h : ∀ w, d w ≠ 0 → e w = 0) :
    mfact (d + e) = mfact d * mfact e := by
  unfold mfact
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro w _
  by_cases hw : d w = 0
  · simp [hw]
  · simp [h w hw]

lemma mfact_on_family {ι : Type} (s : Finset ι) (f : ι → Table m)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ w, f i w ≠ 0 → f j w = 0) :
    mfact (∑ i ∈ s, f i) = ∏ i ∈ s, mfact (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mfact]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, mfact_disjoint, ih]
    · intro j hj k hk
      exact hd j (by simp [hj]) k (by simp [hk])
    · intro w hw
      rw [Finsupp.finsetSum_apply]
      exact sum_eq_zero fun j hj => hd i (by simp) j (by simp [hj])
        (by rintro rfl; exact hi hj) w hw

lemma scaled_single (w : Cell m) (n : ℕ) :
    mfact (n • (Finsupp.single w 1 : Table m)) = n ! := by
  unfold mfact
  rw [prod_eq_single_of_mem w (mem_univ _)]
  · simp
  · intro u _ hu
    simp [Finsupp.single_eq_of_ne hu]

lemma anti_factor (m j n : ℕ) :
    mfact (n • anti m j) = (n !) ^ (m-j) := by
  rw [anti, termExp, smul_sum, mfact_on_family]
  · simp only [scaled_single, prod_const, card_univ, Fintype.card_fin]
  · intro i _ l _ hil w hw
    by_cases hw' : w = (shift m j (Fin.revPerm i), shift m j i)
    · have h : w ≠ (shift m j (Fin.revPerm l), shift m j l) := by
        rw [hw']
        intro he
        have he' := congrArg (fun a : Cell m => a.2.val) he
        apply hil
        exact Fin.ext (Nat.add_left_cancel he')
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne h, smul_zero]
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hw', smul_zero] at hw
      exact (hw rfl).elim

lemma anti_support {j n : ℕ} {w : Cell m} (h : (n • anti m j) w ≠ 0) :
    (w.1.val : ℤ) + w.2.val = (m : ℤ) + j - 1 := by
  rw [anti, termExp, smul_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases he : w = (shift m j (Fin.revPerm i), shift m j i)
  · rw [he]
    exact shift_sum m j i
  · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne he, smul_zero] at hi
    exact (hi rfl).elim

def residue (m a : ℕ) (n : ℕ → ℕ) := ∏ j ∈ range a, tailDet m j ^ n j
def fees (m a : ℕ) (n : ℕ → ℕ) := ∏ j ∈ range a, (n j)! ^ (m-j)

theorem residual_factor {a : ℤ} {b l : ℕ} {n : ℕ → ℕ}
    (h : Multiple a (C (b : ℂ) * residue m l n)) :
    a ∣ ((b * fees m l n : ℕ) : ℤ) := by
  have hh := Initial.prod (range l) (fun j => tailDet m j ^ n j) (fun j => n j • anti m j)
    (fun j _ => (anti_initial m j).pow (n j))
  have H := Multiple.extract hh h
  rw [mfact_on_family] at H
  · simpa only [anti_factor, fees, Nat.cast_mul] using H
  · intro i _ j _ hij w hw
    by_contra hw'
    have hi := anti_support hw
    have hj := anti_support hw'
    omega

end Rect
end
