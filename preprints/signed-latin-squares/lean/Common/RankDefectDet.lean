/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.RankDefect
import Common.WeightedPermanent

/-!
# Rank defect of the determinant

For an integer `n × n` matrix `M` of rank `r` over `F_2`, `2 ^ (n - r)` divides `det M` (`rdd_rank_defect`), in
particular `2 ^ ⌈(n - r)/2⌉` (`rdd_rank_defect_half`, the form of `RankDefect.prd_rank_defect`).

Proof outline (as for the permanent, with a simpler base case):
1. Class bound (`rdd_class_bound`): if all columns lie in a set of `k < n` integer vectors, two columns are equal
   and the determinant vanishes.
2. Induction over the columns not yet expanded (`rdd_main`): if column `a` is congruent mod 2 to an integer
   combination `∑ c_l u_l` of vectors from `W`, it equals `∑ c_l u_l + 2 x`, and by linearity in column `a`
   (`WeightedPermanent.wper_col_split`) `det M = ∑ c_l det(M[a := u_l]) + 2 det(M[a := x])`.
3. Rank form: `W` = 0/1 lifts of a basis of the column space mod 2 (`|W| ≤ r`).
-/

namespace RankDefectDet

open Matrix Equiv Finset WeightedPermanent RankDefect

variable {n : ℕ}

/-- Class bound: if all columns of `N` lie in a set of at most `k` vectors, then `2 ^ (n - k)` divides the
determinant (for `k < n` it vanishes). -/
theorem rdd_class_bound (N : Matrix (Fin n) (Fin n) ℤ) (W : Finset (Fin n → ℤ)) (k : ℕ)
    (hW : W.card ≤ k) (hcol : ∀ j, (fun i => N i j) ∈ W) :
    (2 : ℤ) ^ (n - k) ∣ N.det := by
  by_cases hk : n ≤ k
  · simp [Nat.sub_eq_zero_of_le hk]
  · obtain ⟨j, j', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j => (⟨fun i => N i j, hcol j⟩ : W)) (by simp only [Fintype.card_coe, Fintype.card_fin]; omega)
    rw [det_zero_of_column_eq hne (fun i => congrFun (congrArg Subtype.val heq) i)]
    exact dvd_zero _

/-- Main induction over the columns `T` still to be expanded. -/
theorem rdd_main (T : Finset (Fin n)) : ∀ (M : Matrix (Fin n) (Fin n) ℤ)
    (W : Finset (Fin n → ℤ)) (k : ℕ), W.card ≤ k → (∀ j ∉ T, (fun i => M i j) ∈ W) →
    (∀ j ∈ T, ∃ (m : ℕ) (u : Fin m → Fin n → ℤ) (c : Fin m → ℤ),
      (∀ l, u l ∈ W) ∧ ∀ i, (2 : ℤ) ∣ M i j - ∑ l, c l * u l i) →
    (2 : ℤ) ^ (n - k) ∣ M.det := by
  induction T using Finset.induction_on with
  | empty =>
    intro M W k hW hout _
    exact rdd_class_bound M W k hW (fun j => hout j (notMem_empty j))
  | insert a T haT ih =>
    intro M W k hW hout hin
    obtain ⟨m, u, c, hu, hdvd⟩ := hin a (mem_insert_self a T)
    choose x hx using hdvd
    rw [← wper_sign, wper_col_split sgnW M a u c x (fun i => by linarith [hx i])]
    simp only [wper_sign]
    apply dvd_add
    · apply dvd_sum
      intro l _
      apply Dvd.dvd.mul_left
      apply ih _ W k hW
      · intro j hj
        by_cases hja : j = a
        · subst hja
          simpa [updateCol_self] using hu l
        · simpa [updateCol_ne hja] using hout j (by simp [hja, hj])
      · intro j hj
        have hja : j ≠ a := fun h => haT (h ▸ hj)
        obtain ⟨m', u', c', hu', hd'⟩ := hin j (mem_insert_of_mem hj)
        exact ⟨m', u', c', hu', fun i => by simpa [updateCol_ne hja] using hd' i⟩
    · have := ih (M.updateCol a x) (insert x W) (k + 1) ((card_insert_le x W).trans (by omega)) ?_ ?_
      · calc (2 : ℤ) ^ (n - k) ∣ 2 * 2 ^ (n - (k + 1)) := by
              rw [← pow_succ']; exact pow_dvd_pow 2 (by omega)
          _ ∣ 2 * (M.updateCol a x).det := mul_dvd_mul_left 2 this
      · intro j hj
        by_cases hja : j = a
        · subst hja
          simp [updateCol_self]
        · exact mem_insert_of_mem (by simpa [updateCol_ne hja] using hout j (by simp [hja, hj]))
      · intro j hj
        have hja : j ≠ a := fun h => haT (h ▸ hj)
        obtain ⟨m', u', c', hu', hd'⟩ := hin j (mem_insert_of_mem hj)
        exact ⟨m', u', c', fun l => mem_insert_of_mem (hu' l),
          fun i => by simpa [updateCol_ne hja] using hd' i⟩

/-- Rank defect of the determinant: if `r` is the rank of `M` mod 2, then `2 ^ (n - r)` divides `det M`. -/
theorem rdd_rank_defect (M : Matrix (Fin n) (Fin n) ℤ) :
    (2 : ℤ) ^ (n - (red2 M).rank) ∣ M.det := by
  set V := Submodule.span (ZMod 2) (Set.range (red2 M).col) with hV
  have hr : (red2 M).rank = Module.finrank (ZMod 2) V := Matrix.rank_eq_finrank_span_cols _
  set b := Module.finBasis (ZMod 2) V
  set W : Finset (Fin n → ℤ) := univ.image (fun l => lift2 (b l : Fin n → ZMod 2)) with hW
  apply rdd_main univ M W (red2 M).rank
  · rw [hr]
    exact card_image_le.trans (by simp)
  · intro j hj
    exact absurd (mem_univ j) hj
  · intro j _
    have hvj : (red2 M).col j ∈ V := Submodule.subset_span (Set.mem_range_self j)
    set v : V := ⟨(red2 M).col j, hvj⟩
    refine ⟨Module.finrank (ZMod 2) V, fun l => lift2 (b l : Fin n → ZMod 2),
      fun l => ((b.repr v l).val : ℤ), fun l => mem_image_of_mem _ (mem_univ l), fun i => ?_⟩
    have hs := congrArg (fun w : V => (w : Fin n → ZMod 2) i) (b.sum_repr v)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v, col_apply, red2] at hs
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    push_cast
    simp only [lift2_cast, ZMod.natCast_val, ZMod.cast_id', id]
    rw [hs, sub_self]

/-- Rank defect in the form of `RankDefect.prd_rank_defect`: `2 ^ ⌈(n - r)/2⌉` divides `det M`. -/
theorem rdd_rank_defect_half (M : Matrix (Fin n) (Fin n) ℤ) :
    (2 : ℤ) ^ ((n - (red2 M).rank + 1) / 2) ∣ M.det :=
  (pow_dvd_pow 2 (by omega)).trans (rdd_rank_defect M)

end RankDefectDet
