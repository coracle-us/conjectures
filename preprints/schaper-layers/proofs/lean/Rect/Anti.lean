/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Initial
import Rect.Minor

/-!
# The antidiagonal has strictly least weight
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat

noncomputable section
namespace Rect

variable {n m : ℕ}

/-- Put a permutation into a principal block. -/
def termExp (f : Fin n → Fin m) (σ : Perm (Fin n)) : Table m :=
  ∑ i, Finsupp.single (f (σ i), f i) 1

lemma subdet_sum (f : Fin n → Fin m) :
    subdet f = ∑ σ : Perm (Fin n), monomial (termExp f σ) (sgn σ : ℂ) := by
  rw [subdet, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [termExp, monomial_sum_index, Units.smul_def, zsmul_eq_mul]
  simp [Matrix.mvPolynomialX, X, sgn, map_intCast]

lemma weight_term (f : Fin n → Fin m) (σ : Perm (Fin n)) :
    weight (termExp f σ) = ∑ i, ((f (σ i)).val + ((f i).val : ℤ)) ^ 2 := by
  rw [weight, termExp, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  refine sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp

/-- Rows and columns j through m−1, in order. -/
def shift (m j : ℕ) (i : Fin (m-j)) : Fin m := ⟨j + i.val, by omega⟩
def tailDet (m j : ℕ) := subdet (shift m j)
def anti (m j : ℕ) := termExp (shift m j) Fin.revPerm

lemma tailDet_zero (m : ℕ) : tailDet m 0 = detC m := by
  unfold tailDet subdet detC
  congr 1
  ext i j
  have hz : ∀ a : Fin m, shift m 0 a = a := by intro a; ext; simp [shift]
  simp [hz]

lemma shift_sum (m j : ℕ) (i : Fin (m-j)) :
    ((shift m j (Fin.revPerm i)).val : ℤ) + (shift m j i).val = (m : ℤ) + j - 1 := by
  simp only [shift, Fin.revPerm_apply, Fin.val_rev]
  omega

lemma anti_strict (j : ℕ) {σ : Perm (Fin (m-j))} (hσ : σ ≠ Fin.revPerm) :
    weight (anti m j) < weight (termExp (shift m j) σ) := by
  let y : Fin (m-j) → ℤ := fun i => (shift m j i).val
  let c : ℤ := m + (j : ℤ) - 1
  have hc : ∀ i, y (Fin.revPerm i) + y i = c := shift_sum m j
  have he : ∑ i, (y (σ i) + y i) = ∑ _ : Fin (m-j), c := by
    rw [sum_add_distrib, Equiv.sum_comp σ y]
    have H := sum_congr (s₁ := univ) rfl (fun i _ => hc i)
    rw [sum_add_distrib, Equiv.sum_comp Fin.revPerm y] at H
    exact H
  have hex : ∃ i, y (σ i) + y i ≠ c := by
    by_contra! h
    apply hσ
    ext i
    have H := h i
    rw [← hc i] at H
    have hh := add_right_cancel H
    change ((j + (σ i).val : ℕ) : ℤ) = ((j + (Fin.revPerm i).val : ℕ) : ℤ) at hh
    exact Nat.add_left_cancel (Nat.cast_injective hh)
  obtain ⟨i,hi⟩ := hex
  have hpos : 0 < ∑ l, (y (σ l) + y l - c)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  simp_rw [sub_sq, show ∀ x : ℤ, 2*x*c = (2*c)*x by intro x; ring] at hpos
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, he] at hpos
  simp only [sum_const, nsmul_eq_mul] at hpos
  rw [anti, weight_term, weight_term]
  simp_rw [shift_sum]
  change (∑ _ : Fin (m-j), c ^ 2) < ∑ i, (y (σ i) + y i) ^ 2
  rw [sum_const, nsmul_eq_mul]
  linarith

theorem anti_initial (m j : ℕ) : Initial (tailDet m j) (anti m j) := by
  unfold tailDet
  rw [subdet_sum]
  constructor
  · refine ⟨Perm.sign (Fin.revPerm : Perm (Fin (m-j))), ?_⟩
    rw [coeff_sum, sum_eq_single_of_mem Fin.revPerm (mem_univ _)]
    · simp [coeff_monomial, anti, sgn]
    · intro σ _ hs
      have H := anti_strict j hs
      rw [coeff_monomial]
      split
      · rename_i he
        rw [he] at H
        exact (lt_irrefl _ H).elim
      · rfl
  · intro d hd
    rw [coeff_sum] at hd
    obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hd
    rw [coeff_monomial] at hσ
    split at hσ
    · rename_i he
      rw [← he]
      by_cases h : σ = Fin.revPerm
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (anti_strict j h)
    · contradiction

end Rect
end
