import Conjectures.GyiresConjecture20.Defs

/-!
# Minc Problem 14 (Brualdi's Cohesive Matrix Family `C_n = J_n - I_n + E_{11}`): Core Definitions

This file defines:
- Derangement numbers `derangement k` and elementary recurrence/bound lemmas (`Lemma 1.1`),
- Brualdi's face `IsInBrualdiFace`, the zero-diagonal face `IsInZeroDiagFace`, and the
  `S_{n-1}`-invariant line `brualdiLine n t`,
- The exact rational stationary parameters `tStar`, `aStar`, `bStar` and matrix `XStar n`,
- Permanent cofactors `cofactor A i j`, second-order Hessian quadratic form `hessianQuad A V`,
  and the tangent space `TangentBrualdi n V`.
-/

open scoped Matrix BigOperators
open Matrix Finset Equiv

namespace MincProblem14

/-! ## Derangement Numbers and Elementary Bounds -/

/-- The number of derangements `d_k` of `k` elements (`d_0 = 1`, `d_1 = 0`,
`d_{k+2} = (k+1) * (d_{k+1} + d_k)`). -/
def derangement : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * (derangement (k + 1) + derangement k)

@[simp] lemma derangement_zero : derangement 0 = 1 := rfl
@[simp] lemma derangement_one : derangement 1 = 0 := rfl
@[simp] lemma derangement_two : derangement 2 = 1 := rfl
@[simp] lemma derangement_three : derangement 3 = 2 := rfl
@[simp] lemma derangement_four : derangement 4 = 9 := rfl
@[simp] lemma derangement_five : derangement 5 = 44 := rfl

lemma derangement_succ_succ (k : ℕ) :
    derangement (k + 2) = (k + 1) * (derangement (k + 1) + derangement k) := rfl

lemma derangement_add_prev (k : ℕ) (hk : 1 ≤ k) :
    k * (derangement k + derangement (k - 1)) = derangement (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rfl

lemma derangement_succ_mul (k : ℕ) (hk : 1 ≤ k) :
    (derangement k : ℤ) = (k : ℤ) * (derangement (k - 1) : ℤ) + (-1 : ℤ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hrec := ih (by omega)
      have hdef : (derangement (k + 2) : ℤ) =
          ((k : ℤ) + 1) * ((derangement (k + 1) : ℤ) + (derangement k : ℤ)) := by
        have hnat := derangement_succ_succ k
        zify at hnat ⊢
        simpa using hnat
      have hpow : (-1 : ℤ) ^ (k + 2) = -((-1 : ℤ) ^ (k + 1)) := by
        rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel] at hrec ⊢
      push_cast at hrec ⊢
      linarith

lemma derangement_pos (k : ℕ) (hk : k ≠ 1) : 0 < derangement k := by
  match k with
  | 0 => simp
  | 1 => exact (hk rfl).elim
  | 2 => simp
  | k + 3 =>
    have h1 : 0 < derangement (k + 2) := derangement_pos (k + 2) (by omega)
    rw [derangement_succ_succ]
    positivity

lemma derangement_ge_two_of_ge_three (k : ℕ) (hk : 3 ≤ k) : 2 ≤ derangement k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero => simp
  | succ m ihm =>
    have hm := ihm (by omega)
    have hstep : derangement (m + 4) = (m + 3) * (derangement (m + 3) + derangement (m + 2)) := rfl
    have h0 : 0 ≤ derangement (m + 2) := Nat.zero_le _
    nlinarith

lemma derangement_ge_mul (k : ℕ) (hk : 3 ≤ k) :
    (k - 1) * derangement (k - 1) ≤ derangement k := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · decide
  · have hm : 2 ≤ derangement (k - 1) := derangement_ge_two_of_ge_three (k - 1) (by omega)
    have hz := derangement_succ_mul k (by omega)
    have hpow : (-1 : ℤ) ≤ (-1 : ℤ) ^ k := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, ← two_mul, pow_mul]; norm_num
      · rw [hr, pow_add, pow_mul]; norm_num
    zify
    have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk_cast]
    nlinarith

lemma derangement_le_half_factorial (k : ℕ) (hk : 2 ≤ k) :
    2 * derangement k ≤ k.factorial := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.lt_trichotomy k 3 with hk2 | rfl | hk4
    · have : k = 2 := by omega
      subst this; decide
    · decide
    · have hkm1 := derangement_succ_mul (k - 1) (by omega)
      have hk_eq := derangement_succ_mul k (by omega)
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hpowk : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
        have hpowkm1 : (-1 : ℤ) ^ (k - 1) = -1 := by
          have h2 : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - 1) * (-1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          omega
        have ih2 : 2 * derangement (k - 2) ≤ (k - 2).factorial := ih (k - 2) (by omega) (by omega)
        have hfac : k.factorial = k * (k - 1) * (k - 2).factorial := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          simp [Nat.factorial_succ, mul_assoc]
        zify
        rw [hfac]
        push_cast
        have ih2z : 2 * (derangement (k - 2) : ℤ) ≤ ((k - 2).factorial : ℤ) := by exact_mod_cast ih2
        have hk1z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hkm2_sub : k - 1 - 1 = k - 2 := by omega
        rw [hkm2_sub, hk1z, hpowkm1] at hkm1
        rw [hpowk] at hk_eq
        have hkz : (4 : ℤ) ≤ k := by exact_mod_cast hk4
        have hmul : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
        have hbound : (k : ℤ) * ((k : ℤ) - 1) * (2 * (derangement (k - 2) : ℤ)) ≤
            (k : ℤ) * ((k : ℤ) - 1) * ((k - 2).factorial : ℤ) :=
          mul_le_mul_of_nonneg_left ih2z hmul
        rw [hk1z]
        nlinarith
      · have hpowk : (-1 : ℤ) ^ k = -1 := by
          rw [hr, pow_add, pow_mul]; norm_num
        have ih1 : 2 * derangement (k - 1) ≤ (k - 1).factorial := ih (k - 1) (by omega) (by omega)
        have hfac : k.factorial = k * (k - 1).factorial := by
          rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        zify
        rw [hfac]
        push_cast
        have ih1z : 2 * (derangement (k - 1) : ℤ) ≤ ((k - 1).factorial : ℤ) := by exact_mod_cast ih1
        have hkz : (4 : ℤ) ≤ k := by exact_mod_cast hk4
        have hbound : (k : ℤ) * (2 * (derangement (k - 1) : ℤ)) ≤ (k : ℤ) * ((k - 1).factorial : ℤ) :=
          mul_le_mul_of_nonneg_left ih1z (by linarith)
        rw [hpowk] at hk_eq
        nlinarith

/-! ## Brualdi's Face `Ω(C_n)` and the `S_{n-1}`-Invariant Line -/

/-- Brualdi's cohesive support matrix condition `A ∈ Ω(C_n)`: `A` is doubly stochastic and
vanishes on the diagonal entries `(i, i)` for `i ≥ 1` (0-indexed). -/
def IsInBrualdiFace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  GyiresConjecture20.IsDoublyStochastic A ∧ ∀ i : Fin n, i.val ≠ 0 → A i i = 0

/-- The zero-diagonal Birkhoff face `Ω(J_n - I_n)`: doubly stochastic matrices with all
diagonal entries zero. -/
def IsInZeroDiagFace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  GyiresConjecture20.IsDoublyStochastic A ∧ ∀ i : Fin n, A i i = 0

lemma IsInZeroDiagFace.isInBrualdiFace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsInZeroDiagFace A) : IsInBrualdiFace A :=
  ⟨hA.1, fun i _ => hA.2 i⟩

/-- First-row/column off-diagonal entry `a(t) = (1 - t) / (n - 1)` on the `S_{n-1}`-invariant line. -/
noncomputable def aLine (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t) / ((n - 1 : ℕ) : ℝ)

/-- Bottom-right off-diagonal entry `b(t) = (n - 2 + t) / ((n - 1)(n - 2))` on the `S_{n-1}`-invariant line. -/
noncomputable def bLine (n : ℕ) (t : ℝ) : ℝ :=
  (((n - 2 : ℕ) : ℝ) + t) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))

/-- The `S_{n-1}`-invariant line `X(t)` inside `Ω(C_n)` parameterized by `t = X(t)_{0,0}`. -/
noncomputable def brualdiLine (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then t
    else if i.val = 0 ∨ j.val = 0 then aLine n t
    else if i = j then 0
    else bLine n t

@[simp]
lemma brualdiLine_transpose (n : ℕ) (t : ℝ) : (brualdiLine n t)ᵀ = brualdiLine n t := by
  ext i j
  simp only [Matrix.transpose_apply, brualdiLine, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0 <;> simp [hi]
  · have hji : j ≠ i := Ne.symm hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, hij, hji]

lemma aLine_nonneg {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht1 : t ≤ 1) : 0 ≤ aLine n t := by
  unfold aLine
  have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  exact div_nonneg (sub_nonneg.mpr ht1) hm.le

lemma bLine_pos {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) : 0 < bLine n t := by
  unfold bLine
  have hm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
  exact div_pos (add_pos_of_pos_of_nonneg hm2 ht0) (mul_pos hm1 hm2)

lemma brualdiLine_row_sum {n : ℕ} (hn : 3 ≤ n) (t : ℝ) (i : Fin n) :
    ∑ j : Fin n, brualdiLine n t i j = 1 := by
  have hm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hm2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
  have hm_rel : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (n - 2) + 1 = n - 1)
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have h00 : brualdiLine n t ⟨0, by omega⟩ ⟨0, by omega⟩ = t := by simp [brualdiLine]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        brualdiLine n t ⟨0, by omega⟩ j = ((n - 1 : ℕ) : ℝ) * aLine n t := by
      have hconst : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          brualdiLine n t ⟨0, by omega⟩ j = aLine n t := by
        intro j hj
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [brualdiLine, hj0]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h00, hrest, aLine]
    field_simp [hm1]
    ring
  · have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hi_mem : i ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Fin.val h), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hi_mem]
    have hi0_val : brualdiLine n t i ⟨0, by omega⟩ = aLine n t := by simp [brualdiLine, hi0]
    have hii_val : brualdiLine n t i i = 0 := by simp [brualdiLine, hi0]
    have hrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase i, brualdiLine n t i j =
        ((n - 2 : ℕ) : ℝ) * bLine n t := by
      have hconst : ∀ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase i,
          brualdiLine n t i j = bLine n t := by
        intro j hj
        have hj1 := Finset.mem_erase.mp hj
        have hj2 := Finset.mem_erase.mp hj1.2
        have hj0 : j.val ≠ 0 := fun h => hj2.1 (Fin.ext h)
        have hij : i ≠ j := hj1.1.symm
        simp [brualdiLine, hi0, hj0, hij]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem h0_mem,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]
    rw [hi0_val, hii_val, zero_add, hrest, aLine, bLine]
    field_simp [hm1, hm2]
    rw [← hm_rel]
    ring

lemma brualdiLine_isInBrualdiFace {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsInBrualdiFace (brualdiLine n t) := by
  refine ⟨⟨fun i j => ?_, fun i => brualdiLine_row_sum hn t i, fun j => ?_⟩, fun i hi => ?_⟩
  · unfold brualdiLine
    simp only [Matrix.of_apply]
    split_ifs
    · exact ht0
    · exact aLine_nonneg hn ht1
    · exact le_rfl
    · exact (bLine_pos hn ht0).le
  · have hcol : ∑ i : Fin n, brualdiLine n t i j = ∑ i : Fin n, (brualdiLine n t)ᵀ j i := rfl
    rw [hcol, brualdiLine_transpose]
    exact brualdiLine_row_sum hn t j
  · simp [brualdiLine, hi]

/-! ## Exact Stationary Parameters `tStar`, `aStar`, `bStar`, `XStar` -/

/-- Exact integer denominator `D_m = m * d_m + (m - 1) * d_{m - 1}`. -/
def D_denom (m : ℕ) : ℕ :=
  m * derangement m + (m - 1) * derangement (m - 1)

lemma D_denom_pos {m : ℕ} (hm : 3 ≤ m) : 0 < D_denom m := by
  unfold D_denom
  have hdm := derangement_pos m (by omega)
  positivity

/-- Rational stationary parameter `t^*(n) = (n - 2) d_{n-2} / D_{n-1}`. -/
def tStarQ (n : ℕ) : ℚ :=
  (((n - 2) * derangement (n - 2) : ℕ) : ℚ) / (D_denom (n - 1) : ℚ)

/-- Rational `a^*(n) = d_{n-1} / D_{n-1}`. -/
def aStarQ (n : ℕ) : ℚ :=
  (derangement (n - 1) : ℚ) / (D_denom (n - 1) : ℚ)

/-- Rational `b^*(n) = (d_{n-1} + d_{n-2}) / D_{n-1}`. -/
def bStarQ (n : ℕ) : ℚ :=
  ((derangement (n - 1) + derangement (n - 2) : ℕ) : ℚ) / (D_denom (n - 1) : ℚ)

noncomputable def tStar (n : ℕ) : ℝ := (tStarQ n : ℝ)
noncomputable def aStar (n : ℕ) : ℝ := (aStarQ n : ℝ)
noncomputable def bStar (n : ℕ) : ℝ := (bStarQ n : ℝ)

/-- The `S_{n-1}`-invariant stationary matrix `X^*(n) = X(t^*(n)) ∈ Ω(C_n)`. -/
noncomputable def XStar (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  brualdiLine n (tStar n)

lemma tStar_pos {n : ℕ} (hn : 4 ≤ n) : 0 < tStar n := by
  unfold tStar tStarQ
  have hD : 0 < D_denom (n - 1) := D_denom_pos (by omega)
  have hd : 0 < derangement (n - 2) := derangement_pos (n - 2) (by omega)
  have hnm2 : 0 < n - 2 := by omega
  push_cast
  positivity

lemma tStar_lt_one {n : ℕ} (hn : 4 ≤ n) : tStar n < 1 := by
  unfold tStar tStarQ D_denom
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hD : (0 : ℝ) < (((n - 1) * derangement (n - 1) + (n - 2) * derangement (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← hsub]; exact D_denom_pos (by omega))
  have hdm : 0 < derangement (n - 1) := derangement_pos (n - 1) (by omega)
  have hnm1 : 0 < n - 1 := by omega
  rw [hsub]
  push_cast
  rw [div_lt_one]
  · have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) := by positivity
    linarith
  · push_cast at hD
    exact hD

lemma aLine_tStar {n : ℕ} (hn : 4 ≤ n) : aLine n (tStar n) = aStar n := by
  unfold aLine aStar aStarQ tStar tStarQ D_denom
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hD : (((n - 1 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) +
      ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ)) ≠ 0 := by
    have hDnat : 0 < D_denom (n - 1) := D_denom_pos (by omega)
    unfold D_denom at hDnat
    rw [hsub] at hDnat
    exact_mod_cast hDnat.ne'
  have hm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  rw [hsub]
  push_cast
  field_simp [hD, hm1]
  ring

lemma bLine_tStar {n : ℕ} (hn : 4 ≤ n) : bLine n (tStar n) = bStar n := by
  unfold bLine bStar bStarQ tStar tStarQ D_denom
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hD : (((n - 1 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) +
      ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ)) ≠ 0 := by
    have hDnat : 0 < D_denom (n - 1) := D_denom_pos (by omega)
    unfold D_denom at hDnat
    rw [hsub] at hDnat
    exact_mod_cast hDnat.ne'
  have hm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hm2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
  have hm_rel : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (n - 2) + 1 = n - 1)
  rw [hsub]
  push_cast
  field_simp [hD, hm1, hm2]
  linear_combination (derangement (n - 2) : ℝ) * hm_rel

lemma XStar_isInBrualdiFace {n : ℕ} (hn : 4 ≤ n) : IsInBrualdiFace (XStar n) :=
  brualdiLine_isInBrualdiFace (by omega) (tStar_pos hn).le (tStar_lt_one hn).le

/-! ## Permanent Cofactors, Hessian Quadratic Form, and Tangent Space -/

/-- The `(i, j)`-permanent cofactor `per(A(i|j))` defined directly on `Fin n`. -/
noncomputable def cofactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), if σ j = i then ∏ k ∈ Finset.univ.erase j, A (σ k) k else 0

lemma permanent_eq_sum_row_cofactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    A.permanent = ∑ j : Fin n, A i j * cofactor A i j := by
  unfold Matrix.permanent cofactor
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [apply_symm_apply, ↓reduceIte]
    have hprod := Finset.mul_prod_erase Finset.univ (fun k => A (σ k) k) (Finset.mem_univ (σ.symm i))
    simpa [apply_symm_apply] using hprod.symm
  · intro j _ hj
    have hne : σ j ≠ i := fun h => hj (σ.injective (by simpa using h))
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma permanent_eq_sum_col_cofactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    A.permanent = ∑ i : Fin n, A i j * cofactor A i j := by
  unfold Matrix.permanent cofactor
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte]
    exact (Finset.mul_prod_erase Finset.univ (fun k => A (σ k) k) (Finset.mem_univ j)).symm
  · intro i _ hi
    simp [hi.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma cofactor_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cofactor Aᵀ i j = cofactor A j i := by
  unfold cofactor
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun σ =>
    if σ j = i then ∏ k ∈ Finset.univ.erase j, Aᵀ (σ k) k else 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, Matrix.transpose_apply]
  by_cases hij : σ i = j
  · have hij' : σ⁻¹ j = i := by simpa using (Equiv.symm_apply_eq σ).mpr hij.symm
    simp only [hij, hij', ↓reduceIte]
    refine Finset.prod_bij (fun k _ => σ⁻¹ k) (fun k hk => ?_) (fun k₁ _ k₂ _ h => σ⁻¹.injective h)
      (fun l hl => ?_) (fun k _ => by simp)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      intro h
      exact hk (by rw [← hij, ← h]; exact (Equiv.apply_symm_apply σ k).symm)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      refine ⟨σ l, Finset.mem_erase.mpr ⟨fun h => hl (σ.injective (h.trans hij.symm)),
        Finset.mem_univ _⟩, by simp⟩
  · have hij' : (Equiv.symm σ) j ≠ i := fun h =>
      hij ((Equiv.symm_apply_eq σ).mp h).symm
    simp [hij, hij']

lemma cofactor_eq_submatrix_permanent {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin (m + 1)) :
    cofactor A i j = (A.submatrix i.succAbove j.succAbove).permanent := by
  unfold cofactor Matrix.permanent
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun σ hσ => Equiv.ofBijective
      (fun k : Fin m =>
        ((finSuccAboveEquiv i).symm
          ⟨σ (j.succAbove k),
            fun heq => (j.succAbove_ne k) (σ.injective (heq.trans (Finset.mem_filter.mp hσ).2.symm))⟩))
      ⟨fun k₁ k₂ h => ?_, fun l => ?_⟩)
    (fun τ _ => ((finSuccEquiv' j).trans (Equiv.optionCongr τ)).trans (finSuccEquiv' i).symm)
    ?_ ?_ ?_ ?_ ?_
  · have h1 := (finSuccAboveEquiv i).symm.injective h
    exact j.succAbove_right_injective (σ.injective (congrArg Subtype.val h1))
  · have hσ' : σ j = i := (Finset.mem_filter.mp hσ).2
    have hne : σ.symm (i.succAbove l) ≠ j := fun heq =>
      (i.succAbove_ne l) (by simpa [← heq] using hσ'.symm)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    refine ⟨k, ?_⟩
    apply (finSuccAboveEquiv i).injective
    ext
    simp [finSuccAboveEquiv_apply, hk]
  · intro _ _
    exact Finset.mem_univ _
  · intro τ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [finSuccEquiv']
  · intro σ hσ
    have hσ' : σ j = i := (Finset.mem_filter.mp hσ).2
    refine Equiv.ext fun x => ?_
    rcases eq_or_ne x j with rfl | hx
    · simp [finSuccEquiv', hσ']
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx
      simp only [Equiv.trans_apply, finSuccEquiv'_succAbove, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv'_symm_some]
      change i.succAbove ((finSuccAboveEquiv i).symm _) = σ (j.succAbove k)
      exact congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply
        ⟨σ (j.succAbove k), fun heq => (j.succAbove_ne k) (σ.injective (heq.trans hσ'.symm))⟩)
  · intro τ _
    refine Equiv.ext fun k => ?_
    simp only [Equiv.trans_apply, finSuccEquiv'_succAbove,
      Equiv.optionCongr_apply, Option.map_some, finSuccEquiv'_symm_some]
    change (finSuccAboveEquiv i).symm ⟨i.succAbove (τ k), _⟩ = τ k
    apply (finSuccAboveEquiv i).injective
    rw [Equiv.apply_symm_apply]
    rfl
  · intro σ hσ
    refine Finset.prod_bij
      (fun x hx => (finSuccAboveEquiv j).symm ⟨x, (Finset.mem_erase.mp hx).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun k _ => ?_) (fun x hx => ?_)
    · have := (finSuccAboveEquiv j).symm.injective h
      exact congrArg Subtype.val this
    · refine ⟨j.succAbove k, Finset.mem_erase.mpr ⟨j.succAbove_ne k, Finset.mem_univ _⟩, ?_⟩
      apply (finSuccAboveEquiv j).injective
      rw [Equiv.apply_symm_apply]
      rfl
    · have hx0 : x ≠ j := (Finset.mem_erase.mp hx).1
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx0
      have hk : (finSuccAboveEquiv j).symm ⟨j.succAbove k, hx0⟩ = k := by
        apply (finSuccAboveEquiv j).injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hk]
      simp only [Matrix.submatrix_apply]
      change A (σ (j.succAbove k)) (j.succAbove k) =
        A (i.succAbove ((finSuccAboveEquiv i).symm _)) (j.succAbove k)
      have hsub : i.succAbove ((finSuccAboveEquiv i).symm ⟨σ (j.succAbove k),
          fun heq => (j.succAbove_ne k) (σ.injective (heq.trans (Finset.mem_filter.mp hσ).2.symm))⟩) =
          σ (j.succAbove k) :=
        congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply
          ⟨σ (j.succAbove k),
            fun heq => (j.succAbove_ne k) (σ.injective (heq.trans (Finset.mem_filter.mp hσ).2.symm))⟩)
      rw [hsub]

/-- Tangent space `T Ω(C_n)`: zero row sums, zero column sums, and `V_{ii} = 0` for `i ≥ 1`. -/
def TangentBrualdi (n : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, V i j = 0) ∧
  (∀ j : Fin n, ∑ i : Fin n, V i j = 0) ∧
  (∀ i : Fin n, i.val ≠ 0 → V i i = 0)

/-- The Hessian quadratic form `Vᵀ H(A) V = d²/dh² per(A + hV)|_{h=0}`. -/
noncomputable def hessianQuad {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
    V (σ p) p * V (σ q) q * ∏ r ∈ (Finset.univ.erase p).erase q, A (σ r) r

end MincProblem14
