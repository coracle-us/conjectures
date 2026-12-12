/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Rank defect of the permanent (Lemma 3.2)

For an integer `n × n` matrix `M` of rank `r` over `F_2`, `2 ^ ⌈(n - r)/2⌉` divides `per M` (`prd_rank_defect`).

Proof outline:
1. Factorial lemma (`prd_factorial_dvd`): the column permutations fixing the column function act freely on
   `Perm (Fin n)` and fix every term of the permanent, so `∏_c m_c!` divides the permanent for classes of `m_c`
   equal columns. With `2 ^ ⌊m/2⌋ ∣ m!` this gives `prd_int_class_bound`: if all columns lie in a set of `k`
   integer vectors, then `2 ^ ⌈(n - k)/2⌉` divides the permanent.
2. Induction over the columns not yet expanded (`prd_main`): if column `a` is congruent mod 2 to an integer
   combination `∑ c_l u_l` of vectors from `W`, it equals `∑ c_l u_l + 2 x`, and
   `per M = ∑ c_l per(M[a := u_l]) + 2 per(M[a := x])` (`prd_col_split`). The first part stays within `W`, the
   second costs one new vector `x` and gains the factor 2.
3. Rank form: `W` = 0/1 lifts of a basis of the column space mod 2 (`|W| ≤ r`).
-/

namespace RankDefect

open Matrix Equiv Finset

variable {n : ℕ}

/-- Reduction mod 2 of an integer matrix. -/
def red2 (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => (M i j : ZMod 2)

/-- `2 ^ ⌊m/2⌋` divides `m!`. -/
theorem prd_two_pow_dvd_factorial : ∀ m : ℕ, 2 ^ (m / 2) ∣ m.factorial
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have h := prd_two_pow_dvd_factorial m
    have e : (m + 2) / 2 = m / 2 + 1 := by omega
    have h2 : 2 ∣ (m + 1) * (m + 1 + 1) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [e, pow_succ, Nat.factorial_succ, Nat.factorial_succ]
    calc 2 ^ (m / 2) * 2 ∣ m.factorial * ((m + 1) * (m + 1 + 1)) := mul_dvd_mul h h2
      _ = (m + 1 + 1) * ((m + 1) * m.factorial) := by ring

/-- Factorial lemma: the product of the factorials of the sizes of the classes of equal columns divides the
permanent. -/
theorem prd_factorial_dvd (N : Matrix (Fin n) (Fin n) ℤ) :
    ((∏ c ∈ univ.image (fun j : Fin n => fun i => N i j),
      (Fintype.card {a : Fin n // (fun i => N i a) = c}).factorial : ℕ) : ℤ) ∣ N.permanent := by
  set B : Fin n → (Fin n → ℤ) := fun j i => N i j with hB
  rw [← DomMulAct.stabilizer_card']
  set Φ : Perm (Fin n) → (Fin n → Fin n → ℤ) := fun σ r => B (σ.symm r) with hΦ
  have hF : ∀ σ : Perm (Fin n), ∏ i, N (σ i) i = ∏ r, Φ σ r r := by
    intro σ
    rw [← Equiv.prod_comp σ (fun r => Φ σ r r)]
    simp [Φ, B]
  unfold Matrix.permanent
  simp_rw [hF]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Φ) (t := univ.image Φ)
    (fun σ _ => mem_image_of_mem _ (mem_univ σ))]
  apply Finset.dvd_sum
  intro φ hφ
  obtain ⟨σ0, -, rfl⟩ := mem_image.mp hφ
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2]), Finset.sum_const,
    nsmul_eq_mul]
  apply Dvd.dvd.mul_right
  norm_cast
  apply dvd_of_eq
  rw [Fintype.card_subtype]
  apply Finset.card_nbij' (fun τ => σ0 * τ⁻¹) (fun σ => σ⁻¹ * σ0)
  · intro τ hτ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hτ ⊢
    funext r
    have := congrFun hτ (σ0.symm r)
    simp only [Function.comp_apply] at this
    simpa [Φ, Perm.mul_def, Perm.inv_def] using this
  · intro σ hσ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hσ ⊢
    funext a
    have := congrFun hσ (σ0 a)
    simp only [Φ, Equiv.symm_apply_apply] at this
    simpa [Perm.mul_def] using this
  · intro τ _
    simp
  · intro σ _
    simp

/-- Integer class bound: if all columns of `N` lie in a set of at most `k` vectors, then `2 ^ ⌈(n - k)/2⌉`
divides the permanent. -/
theorem prd_int_class_bound (N : Matrix (Fin n) (Fin n) ℤ) (W : Finset (Fin n → ℤ)) (k : ℕ)
    (hW : W.card ≤ k) (hcol : ∀ j, (fun i => N i j) ∈ W) :
    (2 : ℤ) ^ ((n - k + 1) / 2) ∣ N.permanent := by
  refine dvd_trans ?_ (prd_factorial_dvd N)
  set B : Fin n → (Fin n → ℤ) := fun j i => N i j with hB
  set I := univ.image B with hI
  have hIW : I.card ≤ k :=
    (card_le_card (by intro c hc; obtain ⟨j, -, rfl⟩ := mem_image.mp hc; exact hcol j)).trans hW
  have hsum : ∑ c ∈ I, Fintype.card {a // B a = c} = n := by
    simp_rw [Fintype.card_subtype]
    rw [← card_eq_sum_card_image B univ]
    simp
  have hdiv : 2 ^ (∑ c ∈ I, Fintype.card {a // B a = c} / 2) ∣
      ∏ c ∈ I, (Fintype.card {a // B a = c}).factorial := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun c _ => prd_two_pow_dvd_factorial _)
  have hle : (n - k + 1) / 2 ≤ ∑ c ∈ I, Fintype.card {a // B a = c} / 2 := by
    have h1 : ∑ c ∈ I, Fintype.card {a // B a = c} ≤
        ∑ c ∈ I, (2 * (Fintype.card {a // B a = c} / 2) + 1) :=
      sum_le_sum (fun c _ => by omega)
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one, hsum] at h1
    omega
  have := (pow_dvd_pow 2 hle).trans hdiv
  exact_mod_cast this

/-- Expansion of the permanent along column `a`. -/
theorem prd_perm_col_expand (M : Matrix (Fin n) (Fin n) ℤ) (a : Fin n) :
    M.permanent = ∑ σ : Perm (Fin n), M (σ a) a * ∏ i ∈ univ.erase a, M (σ i) i := by
  unfold Matrix.permanent
  refine sum_congr rfl (fun σ _ => ?_)
  exact (Finset.mul_prod_erase univ (fun i => M (σ i) i) (mem_univ a)).symm

/-- Linearity of the permanent in one column: if column `a` equals `∑ c_l u_l + 2 x`, the permanent splits
accordingly. -/
theorem prd_col_split (M : Matrix (Fin n) (Fin n) ℤ) (a : Fin n) {m : ℕ}
    (u : Fin m → Fin n → ℤ) (c : Fin m → ℤ) (x : Fin n → ℤ)
    (h : ∀ i, M i a = ∑ l, c l * u l i + 2 * x i) :
    M.permanent = ∑ l, c l * (M.updateCol a (u l)).permanent + 2 * (M.updateCol a x).permanent := by
  have key : ∀ v : Fin n → ℤ, (M.updateCol a v).permanent =
      ∑ σ : Perm (Fin n), v (σ a) * ∏ i ∈ univ.erase a, M (σ i) i := by
    intro v
    rw [prd_perm_col_expand]
    refine sum_congr rfl (fun σ _ => ?_)
    rw [updateCol_self]
    congr 1
    refine prod_congr rfl (fun i hi => ?_)
    rw [updateCol_ne (ne_of_mem_erase hi)]
  rw [prd_perm_col_expand M a]
  simp_rw [key, h, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Main induction over the columns `T` still to be expanded. -/
theorem prd_main (T : Finset (Fin n)) : ∀ (M : Matrix (Fin n) (Fin n) ℤ)
    (W : Finset (Fin n → ℤ)) (k : ℕ), W.card ≤ k → (∀ j ∉ T, (fun i => M i j) ∈ W) →
    (∀ j ∈ T, ∃ (m : ℕ) (u : Fin m → Fin n → ℤ) (c : Fin m → ℤ),
      (∀ l, u l ∈ W) ∧ ∀ i, (2 : ℤ) ∣ M i j - ∑ l, c l * u l i) →
    (2 : ℤ) ^ ((n - k + 1) / 2) ∣ M.permanent := by
  induction T using Finset.induction_on with
  | empty =>
    intro M W k hW hout _
    exact prd_int_class_bound M W k hW (fun j => hout j (notMem_empty j))
  | insert a T haT ih =>
    intro M W k hW hout hin
    obtain ⟨m, u, c, hu, hdvd⟩ := hin a (mem_insert_self a T)
    choose x hx using hdvd
    rw [prd_col_split M a u c x (fun i => by linarith [hx i])]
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
      · calc (2 : ℤ) ^ ((n - k + 1) / 2) ∣ 2 * 2 ^ ((n - (k + 1) + 1) / 2) := by
              rw [← pow_succ']; exact pow_dvd_pow 2 (by omega)
          _ ∣ 2 * (M.updateCol a x).permanent := mul_dvd_mul_left 2 this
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

/-- The 0/1 integer lift of a vector mod 2. -/
def lift2 (v : Fin n → ZMod 2) : Fin n → ℤ := fun i => ((v i).val : ℤ)

theorem lift2_cast (v : Fin n → ZMod 2) (i : Fin n) : ((lift2 v i : ℤ) : ZMod 2) = v i := by
  simp [lift2]

/-- Rank defect lemma: if `r` is the rank of `M` mod 2, then `2 ^ ⌈(n - r)/2⌉` divides the permanent of `M`. -/
theorem prd_rank_defect (M : Matrix (Fin n) (Fin n) ℤ) :
    (2 : ℤ) ^ ((n - (red2 M).rank + 1) / 2) ∣ M.permanent := by
  set V := Submodule.span (ZMod 2) (Set.range (red2 M).col) with hV
  have hr : (red2 M).rank = Module.finrank (ZMod 2) V := Matrix.rank_eq_finrank_span_cols _
  set b := Module.finBasis (ZMod 2) V
  set W : Finset (Fin n → ℤ) := univ.image (fun l => lift2 (b l : Fin n → ZMod 2)) with hW
  apply prd_main univ M W (red2 M).rank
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

end RankDefect
