import Conjectures.MincProblem14.AllNStationary

/-!
# Minc Problem 14: Elimination of `x_{11} = 0`, Elimination of Partly Decomposable Minimizers,
# and Self-Contained London KKT Theorem (Theorem 2)

For every `n ≥ 4`, this file formalizes Theorem 2 from `PROOF_ALLN.md`:
1. `decomp_min_lower_bound`: For all `1 ≤ k ≤ n - 1`,
   `per(X*(n)) < d_n / (n - 1)^n < (n - 1)! / (n - 1)^(n - 1) ≤ (k! / k^k) * ((n - k)! / (n - k)^(n - k))`.
   This uses the discrete monotonicity of `r ↦ (1 + 1/r)^r` (via Bernoulli's inequality) and
   `d_n ≤ n! / 2`.
2. Explicit theorem-hypothesis definitions `VdW_Statement` and `Conj44_Statement` (zero custom axioms):
   - `min_x00_pos_of_conj44`: Any minimizer `X` on `Ω(C_n)` satisfies `0 < X 0 0` assuming Conj 44.
   - `min_not_partlyDecomposable_of_vdw`: Any minimizer `X` on `Ω(C_n)` is fully indecomposable
     (`¬ PartlyDecomposable X`) assuming van der Waerden's theorem in dimensions `< n`.
3. Self-contained first-order variational KKT proof (`london_kkt_of_minimizer`):
   Using explicit alternating bipartite walks `BWalk X` in `supp(X)`, the variance identity
   `∑ i, (u i)^2 - ∑ j, (∑ i, X i j * u i)^2 = (1/2) * ∑ j i k, X i j * X k j * (u i - u k)^2`,
   and full indecomposability, we prove WITHOUT any external LP duality or axiom that any
   fully indecomposable minimizer `X ∈ Ω(C_n)` satisfies:
   - `∀ i j, 0 < X i j → cofactor X i j = X.permanent`, and
   - `∀ i j, i.val = 0 ∨ j.val = 0 ∨ i ≠ j → X.permanent ≤ cofactor X i j`.
-/

namespace MincProblem14

open scoped BigOperators
open Matrix Finset

/-! ## 1. Discrete Ratio Inequality and Decomposability Lower Bound -/

/-- Monotonicity of `r ↦ ((r + 1) / r)^r` for `1 ≤ r` (proved via Bernoulli's inequality). -/
lemma ratio_one_add_inv_mono {r : ℕ} (hr : 1 ≤ r) :
    (((r : ℝ) + 1) / (r : ℝ)) ^ r ≤ (((r : ℝ) + 2) / ((r : ℝ) + 1)) ^ (r + 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hbase : 0 ≤ 1 - 1 / ((r : ℝ) + 1) ^ 2 := by
    have : 1 / ((r : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have ha : (-2 : ℝ) ≤ -(1 / ((r : ℝ) + 1) ^ 2) := by
    have h1 : 1 / ((r : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hbern := one_add_mul_le_pow ha (r + 1)
  have hbern_simp : (r : ℝ) / ((r : ℝ) + 1) ≤ (1 - 1 / ((r : ℝ) + 1) ^ 2) ^ (r + 1) := by
    have hlhs : 1 + ((r + 1 : ℕ) : ℝ) * (-(1 / ((r : ℝ) + 1) ^ 2)) = (r : ℝ) / ((r : ℝ) + 1) := by
      push_cast
      field_simp [hr1.ne']
      ring
    have hrhs : 1 + (-(1 / ((r : ℝ) + 1) ^ 2)) = 1 - 1 / ((r : ℝ) + 1) ^ 2 := by ring
    rw [hlhs, hrhs] at hbern
    exact hbern
  have hfrac_id : 1 - 1 / ((r : ℝ) + 1) ^ 2 =
      ((r : ℝ) * ((r : ℝ) + 2)) / ((r : ℝ) + 1) ^ 2 := by
    field_simp [hr1.ne']
    ring
  rw [hfrac_id] at hbern_simp
  have hpos_lhs : 0 < (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern_simp hpos_lhs.le
  have hL : (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) * ((r : ℝ) / ((r : ℝ) + 1)) =
      (((r : ℝ) + 1) / (r : ℝ)) ^ r := by
    rw [pow_succ]
    field_simp [hr0.ne', hr1.ne']
  have hR : (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) *
      (((r : ℝ) * ((r : ℝ) + 2)) / ((r : ℝ) + 1) ^ 2) ^ (r + 1) =
      (((r : ℝ) + 2) / ((r : ℝ) + 1)) ^ (r + 1) := by
    rw [← mul_pow]
    congr 1
    field_simp [hr0.ne', hr1.ne']
  linarith

lemma ratio_one_add_inv_le {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    (((r : ℝ) + 1) / (r : ℝ)) ^ r ≤ (((s : ℝ) + 1) / (s : ℝ)) ^ s := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := le_trans hr hm
    refine le_trans ih ?_
    rw [Nat.cast_succ, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    exact ratio_one_add_inv_mono hm1

/-- Telescoping step for `a_r = r! / r^r`: `a_{r+1} = a_r * (r / (r + 1))^r`. -/
lemma factorial_div_pow_succ (r : ℕ) (hr : 1 ≤ r) :
    ((Nat.factorial (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) =
      ((Nat.factorial r : ℝ) / (r : ℝ) ^ r) * (((r : ℝ) / ((r : ℝ) + 1)) ^ r) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]
  push_cast
  field_simp [hr0, hr1]

/-- For `1 ≤ k`, `a_m = (∏_{r ∈ Ico 1 m} (r / (r + 1))^r)` (in exact `Finset.prod` form). -/
lemma factorial_div_pow_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.factorial m : ℝ) / (m : ℝ) ^ m) =
      ∏ r ∈ Finset.Ico 1 m, ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, factorial_div_pow_succ k hk, ih]

/-- For all `1 ≤ k ≤ n - 1`, `(n - 1)! / (n - 1)^(n - 1) ≤ (k! / k^k) * ((n - k)! / (n - k)^(n - k))`. -/
theorem factorial_div_pow_mul_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Nat.factorial (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1) ≤
      ((Nat.factorial k : ℝ) / (k : ℝ) ^ k) *
        ((Nat.factorial (n - k) : ℝ) / ((n - k : ℕ) : ℝ) ^ (n - k)) := by
  have hnk1 : 1 ≤ n - k := by omega
  have hm1 : 1 ≤ n - 1 := by omega
  rw [factorial_div_pow_eq_prod hm1, factorial_div_pow_eq_prod hk1, factorial_div_pow_eq_prod hnk1]
  have hsplit : Finset.Ico 1 (n - 1) = Finset.Ico 1 k ∪ Finset.Ico k (n - 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico k (n - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have htail : ∏ r ∈ Finset.Ico k (n - 1), ((r : ℝ) / ((r : ℝ) + 1)) ^ r ≤
      ∏ s ∈ Finset.Ico 1 (n - k), ((s : ℝ) / ((s : ℝ) + 1)) ^ s := by
    let f_shift : ℕ ↪ ℕ := ⟨fun s => s + (k - 1), fun a b h => add_right_cancel h⟩
    have hf_apply : ∀ s : ℕ, f_shift s = s + (k - 1) := fun _ => rfl
    have hshift : Finset.Ico k (n - 1) = (Finset.Ico 1 (n - k)).map f_shift := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_map, hf_apply]
      constructor
      · intro hr
        exact ⟨r - (k - 1), by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩
        omega
    rw [hshift, Finset.prod_map]
    refine Finset.prod_le_prod ?_ ?_
    · intro s _
      positivity
    · intro s hs
      rw [hf_apply]
      simp only [Finset.mem_Ico] at hs
      have hs1 : 1 ≤ s := hs.1
      have hle : s ≤ s + (k - 1) := by omega
      have hratio := ratio_one_add_inv_le hs1 hle
      have hs_pos : (0 : ℝ) < (((s : ℝ) + 1) / (s : ℝ)) ^ s := by positivity
      have hr_pos : (0 : ℝ) < (((((s + (k - 1) : ℕ) : ℝ) + 1) / ((s + (k - 1) : ℕ) : ℝ))) ^ (s + (k - 1)) := by
        have : (0 : ℝ) < ((s + (k - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + (k - 1))
        positivity
      have hinv := one_div_le_one_div_of_le hs_pos hratio
      have hL : 1 / (((((s + (k - 1) : ℕ) : ℝ) + 1) / ((s + (k - 1) : ℕ) : ℝ))) ^ (s + (k - 1)) =
          (((s + (k - 1) : ℕ) : ℝ) / (((s + (k - 1) : ℕ) : ℝ) + 1)) ^ (s + (k - 1)) := by
        rw [one_div, ← inv_pow, inv_div]
      have hR : 1 / (((s : ℝ) + 1) / (s : ℝ)) ^ s = ((s : ℝ) / ((s : ℝ) + 1)) ^ s := by
        rw [one_div, ← inv_pow, inv_div]
      rw [← hL, ← hR]
      exact hinv
  have hhead_nonneg : 0 ≤ ∏ r ∈ Finset.Ico 1 k, ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
    refine Finset.prod_nonneg fun r _ => by positivity
  exact mul_le_mul_of_nonneg_left htail hhead_nonneg

/-- Strict gap `d_n / (n - 1)^n < (n - 1)! / (n - 1)^(n - 1)` for all `n ≥ 4`. -/
theorem derangement_div_pow_lt_factorial {n : ℕ} (hn : 4 ≤ n) :
    (derangement n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ n <
      (Nat.factorial (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hpow_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ n := by positivity
  have hd_le : (2 * derangement n : ℝ) ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast derangement_le_half_factorial n (by omega)
  have hpow_n : ((n - 1 : ℕ) : ℝ) ^ n = ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact pow_succ' _ _
  have hfac_n : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hlt_n : (n : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
    have : n < 2 * (n - 1) := by omega
    exact_mod_cast this
  have hfac_pos : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
  have hstrict : (derangement n : ℝ) < ((n - 1 : ℕ) : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
    have hmul : (n : ℝ) * (Nat.factorial (n - 1) : ℝ) <
        2 * ((n - 1 : ℕ) : ℝ) * (Nat.factorial (n - 1) : ℝ) :=
      mul_lt_mul_of_pos_right hlt_n hfac_pos
    linarith
  have hdiv := div_lt_div_of_pos_right hstrict hpow_pos
  have hrhs_eq : (((n - 1 : ℕ) : ℝ) * (Nat.factorial (n - 1) : ℝ)) / ((n - 1 : ℕ) : ℝ) ^ n =
      (Nat.factorial (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
    rw [hpow_n]
    field_simp [hm1_pos.ne']
  linarith [hdiv, hrhs_eq]

/-- **Theorem 2 (Numerical / Analytical Chain):**
For every `n ≥ 4` and `1 ≤ k ≤ n - 1`:
`(XStar n).permanent < (brualdiLine n 0).permanent = d_n / (n - 1)^n < (n - 1)! / (n - 1)^(n - 1) ≤ (k! / k^k) * ((n - k)! / (n - k)^(n - k))`. -/
theorem decomp_min_lower_bound {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (XStar n).permanent < (brualdiLine n 0).permanent ∧
    (brualdiLine n 0).permanent = (derangement n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ n ∧
    (derangement n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ n <
      (Nat.factorial (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1) ∧
    (Nat.factorial (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1) ≤
      ((Nat.factorial k : ℝ) / (k : ℝ) ^ k) *
        ((Nat.factorial (n - k) : ℝ) / ((n - k : ℕ) : ℝ) ^ (n - k)) := by
  refine ⟨by rw [brualdiLine_zero_permanent hn]; exact XStar_permanent_lt_zeroDiag hn,
    brualdiLine_zero_permanent hn, derangement_div_pow_lt_factorial hn,
    factorial_div_pow_mul_le hk1 hkn⟩

/-! ## 2. Eliminating `x_{0,0} = 0` and Partly Decomposable Minimizers (Explicit Hypotheses) -/

/-- A matrix `X` is a global permanent minimizer on Brualdi's face `Ω(C_n)`. -/
def IsBrualdiMinimizer {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsInBrualdiFace X ∧ ∀ Y : Matrix (Fin n) (Fin n) ℝ, IsInBrualdiFace Y → X.permanent ≤ Y.permanent

/-- Explicit statement of van der Waerden's theorem (Egorychev–Falikman) in dimension `k`
(taken as an explicit theorem hypothesis, never a Lean axiom). -/
def VdW_Statement (k : ℕ) : Prop :=
  ∀ B : Matrix (Fin k) (Fin k) ℝ, GyiresConjecture20.IsDoublyStochastic B →
    (Nat.factorial k : ℝ) / (k : ℝ) ^ k ≤ B.permanent

/-- Explicit statement of Lavi's Conjecture 44 in dimension `n`:
`X(0) = (J_n - I_n) / (n - 1)` minimizes `permanent` on the zero-diagonal face `Ω(J_n - I_n)`. -/
def Conj44_Statement (n : ℕ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, IsInZeroDiagFace X → (brualdiLine n 0).permanent ≤ X.permanent

/-- **Theorem 2(a):** Under Lavi's Conjecture 44, every Brualdi minimizer satisfies `0 < X 0 0`. -/
theorem min_x00_pos_of_conj44 {n : ℕ} (hn : 4 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hmin : IsBrualdiMinimizer X) (hconj : Conj44_Statement n) :
    0 < X ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have hnonneg : 0 ≤ X ⟨0, by omega⟩ ⟨0, by omega⟩ := hmin.1.1.nonneg _ _
  by_contra hle
  push Not at hle
  have hzero : X ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := le_antisymm hle hnonneg
  have hzd : IsInZeroDiagFace X := by
    refine ⟨hmin.1.1, fun i => ?_⟩
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, hzero]
    · exact hmin.1.2 i hi
  have h1 : (brualdiLine n 0).permanent ≤ X.permanent := hconj X hzd
  have h2 : X.permanent ≤ (XStar n).permanent := hmin.2 (XStar n) (XStar_isInBrualdiFace hn)
  have h3 : (XStar n).permanent < (brualdiLine n 0).permanent := by
    rw [brualdiLine_zero_permanent hn]
    exact XStar_permanent_lt_zeroDiag hn
  linarith

/-- A `n × n` matrix is partly decomposable if it has a `|I| × |J|` zero block with
`1 ≤ |I| < n` and `|J| = n - |I|`. -/
def PartlyDecomposable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ I J : Finset (Fin n), 1 ≤ I.card ∧ I.card < n ∧ J.card = n - I.card ∧
    ∀ i ∈ I, ∀ j ∈ J, X i j = 0

/-- Doubly stochastic matrix with a `|I| × (n - |I|)` zero block `(I, J)` also vanishes on `(Iᶜ, Jᶜ)`,
splits into two doubly stochastic blocks `B₁ : k × k` and `B₂ : (n-k) × (n-k)`, and satisfies
`X.permanent = B₁.permanent * B₂.permanent`. -/
lemma block_decomp_permanent {n : ℕ} (_hn : 1 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : GyiresConjecture20.IsDoublyStochastic X)
    {I J : Finset (Fin n)} (hI1 : 1 ≤ I.card) (hIn : I.card < n) (hJn : J.card = n - I.card)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, X i j = 0) :
    ∃ (B₁ : Matrix (Fin I.card) (Fin I.card) ℝ)
      (B₂ : Matrix (Fin (n - I.card)) (Fin (n - I.card)) ℝ),
      GyiresConjecture20.IsDoublyStochastic B₁ ∧
      GyiresConjecture20.IsDoublyStochastic B₂ ∧
      X.permanent = B₁.permanent * B₂.permanent := by
  let k : ℕ := I.card
  let J' : Finset (Fin n) := Jᶜ
  let Ic : Finset (Fin n) := Iᶜ
  have hk_pos : NeZero k := ⟨by omega⟩
  have hnk_pos : NeZero (n - k) := ⟨by omega⟩
  have hJ'_card : J'.card = k := by
    dsimp [J', k]
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hIc_card : Ic.card = n - k := by
    dsimp [Ic, k]
    rw [Finset.card_compl, Fintype.card_fin]
  have hJ_card : J.card = n - k := hJn
  -- Sum over I × J' equals k and equals sum over Finset.univ × J', forcing X = 0 on Iᶜ × J'
  have hsum_IJ' : ∑ i ∈ I, ∑ j ∈ J', X i j = (k : ℝ) := by
    have hrow : ∀ i ∈ I, ∑ j ∈ J', X i j = 1 := by
      intro i hi
      have htot := hX.row_sum i
      have hsplit : ∑ j : Fin n, X i j = ∑ j ∈ J', X i j + ∑ j ∈ J, X i j := by
        rw [← Finset.sum_compl_add_sum J (fun j => X i j)]
      have hzero_row : ∑ j ∈ J, X i j = 0 := Finset.sum_eq_zero fun j hj => hzero i hi j hj
      linarith
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_allJ' : ∑ j ∈ J', ∑ i : Fin n, X i j = (k : ℝ) := by
    have hcol : ∀ j ∈ J', ∑ i : Fin n, X i j = 1 := fun j _ => hX.col_sum j
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one, hJ'_card]
  have hzero_comp : ∀ i ∈ Ic, ∀ j ∈ J', X i j = 0 := by
    have hsum_zero : ∑ i ∈ Ic, ∑ j ∈ J', X i j = 0 := by
      have hswap : ∑ i : Fin n, ∑ j ∈ J', X i j = (k : ℝ) := by
        rw [Finset.sum_comm (f := fun i j => X i j)]
        exact hsum_allJ'
      have hsplit2 : ∑ i : Fin n, ∑ j ∈ J', X i j =
          ∑ i ∈ I, ∑ j ∈ J', X i j + ∑ i ∈ Ic, ∑ j ∈ J', X i j := by
        rw [← Finset.sum_add_sum_compl I (fun i => ∑ j ∈ J', X i j)]
      linarith
    intro i hi j hj
    have h1 : ∑ j ∈ J', X i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
        Finset.sum_nonneg fun s _ => hX.nonneg r s)).mp hsum_zero i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hX.nonneg i s)).mp h1 j hj
  -- Equivalences Fin k ≃ I, Fin k ≃ J', Fin (n - k) ≃ Ic, Fin (n - k) ≃ J
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let eJ' : Fin k ≃ J' := (Fintype.equivFinOfCardEq (by simp [hJ'_card])).symm
  let eIc : Fin (n - k) ≃ Ic := (Fintype.equivFinOfCardEq (by simp [hIc_card])).symm
  let eJ : Fin (n - k) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ_card])).symm
  let B₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => X (eI a).1 (eJ' b).1
  let B₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := Matrix.of fun a b => X (eIc a).1 (eJ b).1
  have hB₁_ds : GyiresConjecture20.IsDoublyStochastic B₁ := by
    refine ⟨fun a b => hX.nonneg _ _, fun a => ?_, fun b => ?_⟩
    · simp only [B₁, Matrix.of_apply]
      rw [Fintype.sum_equiv eJ' _ (fun j => X (eI a).1 j.1) (fun _ => rfl)]
      simp only [Finset.univ_eq_attach]
      rw [Finset.sum_attach J' (fun j => X (eI a).1 j)]
      have htot := hX.row_sum (eI a).1
      rw [← Finset.sum_compl_add_sum J (fun j => X (eI a).1 j)] at htot
      have hzr : ∑ j ∈ J, X (eI a).1 j = 0 := Finset.sum_eq_zero fun j hj => hzero _ (eI a).2 j hj
      linarith
    · simp only [B₁, Matrix.of_apply]
      rw [Fintype.sum_equiv eI _ (fun i => X i.1 (eJ' b).1) (fun _ => rfl)]
      simp only [Finset.univ_eq_attach]
      rw [Finset.sum_attach I (fun i => X i (eJ' b).1)]
      have htot := hX.col_sum (eJ' b).1
      rw [← Finset.sum_add_sum_compl I (fun i => X i (eJ' b).1)] at htot
      have hzc : ∑ i ∈ Ic, X i (eJ' b).1 = 0 :=
        Finset.sum_eq_zero fun i hi => hzero_comp i hi _ (eJ' b).2
      linarith
  have hB₂_ds : GyiresConjecture20.IsDoublyStochastic B₂ := by
    refine ⟨fun a b => hX.nonneg _ _, fun a => ?_, fun b => ?_⟩
    · simp only [B₂, Matrix.of_apply]
      rw [Fintype.sum_equiv eJ _ (fun j => X (eIc a).1 j.1) (fun _ => rfl)]
      simp only [Finset.univ_eq_attach]
      rw [Finset.sum_attach J (fun j => X (eIc a).1 j)]
      have htot := hX.row_sum (eIc a).1
      rw [← Finset.sum_compl_add_sum J (fun j => X (eIc a).1 j)] at htot
      have hzr : ∑ j ∈ J', X (eIc a).1 j = 0 :=
        Finset.sum_eq_zero fun j hj => hzero_comp _ (eIc a).2 j hj
      linarith
    · simp only [B₂, Matrix.of_apply]
      rw [Fintype.sum_equiv eIc _ (fun i => X i.1 (eJ b).1) (fun _ => rfl)]
      simp only [Finset.univ_eq_attach]
      rw [Finset.sum_attach Ic (fun i => X i (eJ b).1)]
      have htot := hX.col_sum (eJ b).1
      rw [← Finset.sum_add_sum_compl I (fun i => X i (eJ b).1)] at htot
      have hzc : ∑ i ∈ I, X i (eJ b).1 = 0 :=
        Finset.sum_eq_zero fun i hi => hzero i hi _ (eJ b).2
      linarith
  let eR : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    ⟨fun i => if hi : i ∈ I then Sum.inl (eI.symm ⟨i, hi⟩)
              else Sum.inr (eIc.symm ⟨i, Finset.mem_compl.mpr hi⟩),
     fun s => match s with | Sum.inl a => (eI a).1 | Sum.inr b => (eIc b).1,
     fun i => by
       by_cases hi : i ∈ I
       · simp [hi]
       · simp [hi, Ic],
     fun s => match s with
       | Sum.inl a => by simp [(eI a).2]
       | Sum.inr b => by
         have hb : (eIc b).1 ∉ I := Finset.mem_compl.mp (eIc b).2
         simp [hb, Ic]⟩
  let eC : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    ⟨fun j => if hj : j ∈ J' then Sum.inl (eJ'.symm ⟨j, hj⟩)
              else Sum.inr (eJ.symm ⟨j, by simpa [J'] using hj⟩),
     fun s => match s with | Sum.inl a => (eJ' a).1 | Sum.inr b => (eJ b).1,
     fun j => by
       by_cases hj : j ∈ J'
       · simp [hj]
       · simp [hj],
     fun s => match s with
       | Sum.inl a => by simp [(eJ' a).2]
       | Sum.inr b => by
         have hb : (eJ b).1 ∉ J' := by simp [J', (eJ b).2]
         simp [hb]⟩
  -- Build X_block := X.submatrix eR.symm eC.symm; X_block.permanent = X.permanent
  let Xblk : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ := X.submatrix eR.symm eC.symm
  have hperm_eq : X.permanent = Xblk.permanent := by
    unfold Matrix.permanent
    let φ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin k ⊕ Fin (n - k)) :=
      { toFun := fun σ => eC.symm.trans (σ.trans eR)
        invFun := fun τ => eC.trans (τ.trans eR.symm)
        left_inv := fun σ => Equiv.ext fun j => by simp
        right_inv := fun τ => Equiv.ext fun s => by simp }
    refine (Equiv.sum_comp φ.symm (fun σ => ∏ j : Fin n, X (σ j) j)).symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine (Equiv.prod_comp eC.symm (fun j => X ((φ.symm τ) j) j)).symm.trans ?_
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [Xblk, φ, Matrix.submatrix_apply]
  have hXblk_perm : Xblk.permanent = B₁.permanent * B₂.permanent := by
    unfold Matrix.permanent
    have hdiag_vanish : ∀ τ : Equiv.Perm (Fin k ⊕ Fin (n - k)),
        (∏ s : Fin k ⊕ Fin (n - k), Xblk (τ s) s) =
        if ∀ a : Fin k, (τ (Sum.inl a)).isLeft then
          (∏ s : Fin k ⊕ Fin (n - k), Xblk (τ s) s) else 0 := by
      intro τ
      by_cases hpres : ∀ a : Fin k, (τ (Sum.inl a)).isLeft
      · rw [if_pos hpres]
      · rw [if_neg hpres]
        push Not at hpres
        obtain ⟨a, ha⟩ := hpres
        cases hta : τ (Sum.inl a) with
        | inl _ => simp [hta] at ha
        | inr b =>
          refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_
          rw [hta]
          simp only [Xblk, Matrix.submatrix_apply]
          exact hzero_comp (eIc b).1 (eIc b).2 (eJ' a).1 (eJ' a).2
    have hpres_iff : ∀ τ : Equiv.Perm (Fin k ⊕ Fin (n - k)),
        (∀ a : Fin k, (τ (Sum.inl a)).isLeft) →
        (∀ b : Fin (n - k), (τ (Sum.inr b)).isRight) := by
      intro τ hL b
      -- Image of inl fills all inl by injectivity / card Fin k = card Fin k
      let f : Fin k → Fin k := fun a => match τ (Sum.inl a) with | Sum.inl a' => a' | Sum.inr _ => 0
      have hf_inj : Function.Injective f := by
        intro a₁ a₂ heq
        have ha₁ := hL a₁
        have ha₂ := hL a₂
        cases h1 : τ (Sum.inl a₁) with
        | inr _ => simp [h1] at ha₁
        | inl x₁ =>
          cases h2 : τ (Sum.inl a₂) with
          | inr _ => simp [h2] at ha₂
          | inl x₂ =>
            have hx : x₁ = x₂ := by simpa [f, h1, h2] using heq
            have hτ := h1.trans (by rw [hx, ← h2])
            exact Sum.inl.inj (τ.injective hτ)
      have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
      cases htb : τ (Sum.inr b) with
      | inr _ => rfl
      | inl x =>
        obtain ⟨a, ha⟩ := hf_surj x
        cases h1 : τ (Sum.inl a) with
        | inr _ => exact absurd (hL a) (by simp [h1])
        | inl y =>
          have hy : y = x := by simpa [f, h1] using ha
          have heq : τ (Sum.inl a) = τ (Sum.inr b) := by rw [h1, htb, hy]
          exact False.elim (Sum.inl_ne_inr (τ.injective heq))
    rw [Finset.sum_congr rfl fun τ _ => hdiag_vanish τ]
    rw [← Finset.sum_filter]
    -- Bijection between {τ | ∀ a, (τ (inl a)).isLeft} and Perm (Fin k) × Perm (Fin (n - k))
    have hbij : (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k ⊕ Fin (n - k)) =>
          ∀ a : Fin k, (τ (Sum.inl a)).isLeft), ∏ s, Xblk (τ s) s) =
        ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)),
          (∏ a : Fin k, B₁ (p.1 a) a) * (∏ b : Fin (n - k), B₂ (p.2 b) b) := by
      refine Finset.sum_bij'
        (fun τ hτ =>
          (Equiv.ofBijective (fun a : Fin k => match τ (Sum.inl a) with | Sum.inl x => x | Sum.inr _ => 0)
            ⟨fun a₁ a₂ h => by
              have hL := (Finset.mem_filter.mp hτ).2
              cases h1 : τ (Sum.inl a₁) with
              | inr _ => exact absurd (hL a₁) (by simp [h1])
              | inl x₁ =>
                cases h2 : τ (Sum.inl a₂) with
                | inr _ => exact absurd (hL a₂) (by simp [h2])
                | inl x₂ =>
                  have hx : x₁ = x₂ := by simpa [h1, h2] using h
                  exact Sum.inl.inj (τ.injective (h1.trans (by rw [hx, ← h2]))),
             Finite.injective_iff_surjective.mp (fun a₁ a₂ h => by
              have hL := (Finset.mem_filter.mp hτ).2
              cases h1 : τ (Sum.inl a₁) with
              | inr _ => exact absurd (hL a₁) (by simp [h1])
              | inl x₁ =>
                cases h2 : τ (Sum.inl a₂) with
                | inr _ => exact absurd (hL a₂) (by simp [h2])
                | inl x₂ =>
                  have hx : x₁ = x₂ := by simpa [h1, h2] using h
                  exact Sum.inl.inj (τ.injective (h1.trans (by rw [hx, ← h2]))) )⟩,
           Equiv.ofBijective (fun b : Fin (n - k) => match τ (Sum.inr b) with | Sum.inr y => y | Sum.inl _ => 0)
            ⟨fun b₁ b₂ h => by
              have hR := hpres_iff τ (Finset.mem_filter.mp hτ).2
              cases h1 : τ (Sum.inr b₁) with
              | inl _ => exact absurd (hR b₁) (by simp [h1])
              | inr y₁ =>
                cases h2 : τ (Sum.inr b₂) with
                | inl _ => exact absurd (hR b₂) (by simp [h2])
                | inr y₂ =>
                  have hy : y₁ = y₂ := by simpa [h1, h2] using h
                  exact Sum.inr.inj (τ.injective (h1.trans (by rw [hy, ← h2]))),
             Finite.injective_iff_surjective.mp (fun b₁ b₂ h => by
              have hR := hpres_iff τ (Finset.mem_filter.mp hτ).2
              cases h1 : τ (Sum.inr b₁) with
              | inl _ => exact absurd (hR b₁) (by simp [h1])
              | inr y₁ =>
                cases h2 : τ (Sum.inr b₂) with
                | inl _ => exact absurd (hR b₂) (by simp [h2])
                | inr y₂ =>
                  have hy : y₁ = y₂ := by simpa [h1, h2] using h
                  exact Sum.inr.inj (τ.injective (h1.trans (by rw [hy, ← h2]))) )⟩))
        (fun p _ => Equiv.sumCongr p.1 p.2)
        (fun _ _ => Finset.mem_univ _)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => by simp⟩)
        (fun τ hτ => Equiv.ext fun s => by
          have hL := (Finset.mem_filter.mp hτ).2
          have hR := hpres_iff τ hL
          cases s with
          | inl a =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl]
            change Sum.inl (match τ (Sum.inl a) with | Sum.inl x => x | Sum.inr _ => 0) = τ (Sum.inl a)
            cases h1 : τ (Sum.inl a) with
            | inl x => rfl
            | inr _ => exact absurd (hL a) (by simp [h1])
          | inr b =>
            simp only [Equiv.sumCongr_apply, Sum.map_inr]
            change Sum.inr (match τ (Sum.inr b) with | Sum.inr y => y | Sum.inl _ => 0) = τ (Sum.inr b)
            cases h2 : τ (Sum.inr b) with
            | inr y => rfl
            | inl _ => exact absurd (hR b) (by simp [h2]))
        (fun p _ => Prod.ext
          (Equiv.ext fun a => by
            simp only [Equiv.coe_ofBijective, Equiv.sumCongr_apply, Sum.map_inl])
          (Equiv.ext fun b => by
            simp only [Equiv.coe_ofBijective, Equiv.sumCongr_apply, Sum.map_inr]))
        (fun τ hτ => by
          have hL := (Finset.mem_filter.mp hτ).2
          have hR := hpres_iff τ hL
          rw [Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun a _ => ?_
            change X (eR.symm (τ (Sum.inl a))) (eC.symm (Sum.inl a)) =
              B₁ (match τ (Sum.inl a) with | Sum.inl x => x | Sum.inr _ => 0) a
            cases h1 : τ (Sum.inl a) with
            | inl x => rfl
            | inr _ => exact absurd (hL a) (by simp [h1])
          · refine Finset.prod_congr rfl fun b _ => ?_
            change X (eR.symm (τ (Sum.inr b))) (eC.symm (Sum.inr b)) =
              B₂ (match τ (Sum.inr b) with | Sum.inr y => y | Sum.inl _ => 0) b
            cases h2 : τ (Sum.inr b) with
            | inr y => rfl
            | inl _ => exact absurd (hR b) (by simp [h2]))
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact ⟨B₁, B₂, hB₁_ds, hB₂_ds, hperm_eq.trans hXblk_perm⟩

/-- **Theorem 2(b):** Assuming van der Waerden's theorem for dimensions `< n`, every Brualdi
minimizer `X` on `Ω(C_n)` (`n ≥ 4`) is fully indecomposable (`¬ PartlyDecomposable X`). -/
theorem min_not_partlyDecomposable_of_vdw {n : ℕ} (hn : 4 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hmin : IsBrualdiMinimizer X)
    (hvdw : ∀ k : ℕ, 1 ≤ k → k < n → VdW_Statement k) :
    ¬ PartlyDecomposable X := by
  rintro ⟨I, J, hI1, hIn, hJn, hzero⟩
  obtain ⟨B₁, B₂, hB₁, hB₂, hperm⟩ :=
    block_decomp_permanent (by omega) hmin.1.1 hI1 hIn hJn hzero
  let k := I.card
  have hk1 : 1 ≤ k := hI1
  have hkn : k ≤ n - 1 := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnk_lt : n - k < n := by omega
  have h1 := hvdw k hk1 (by omega) B₁ hB₁
  have h2 := hvdw (n - k) hnk1 hnk_lt B₂ hB₂
  have hprod_lb' : ((Nat.factorial k : ℝ) / (k : ℝ) ^ k) *
      ((Nat.factorial (n - k) : ℝ) / ((n - k : ℕ) : ℝ) ^ (n - k)) ≤ B₁.permanent * B₂.permanent :=
    mul_le_mul h1 h2 (by positivity) (GyiresConjecture20.permanent_nonneg_of_nonneg hB₁.nonneg)
  obtain ⟨hxs, hzero_eq, hfac_lt, hfac_le⟩ := decomp_min_lower_bound hn hk1 hkn
  have hxmin := hmin.2 (XStar n) (XStar_isInBrualdiFace hn)
  linarith [hperm, hprod_lb', hxs, hzero_eq, hfac_lt, hfac_le, hxmin]

/-! ## 3. Directional Derivative of Permanent & Variance Identity -/

/-- Directional derivative of `t ↦ (X + t • M).permanent` at `t = 0` equals
`∑ i j, cofactor X i j * M i j`. -/
lemma hasDerivAt_permanent_line {n : ℕ} (X M : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (X + t • M).permanent)
      (∑ i : Fin n, ∑ j : Fin n, cofactor X i j * M i j) 0 := by
  have heq : (fun t : ℝ => (X + t • M).permanent) =
      fun t => ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, (X (σ j) j + t * M (σ j) j) := by
    ext t
    simp [Matrix.permanent]
  rw [heq]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t : ℝ => ∏ j : Fin n, (X (σ j) j + t * M (σ j) j))
        (∑ j ∈ Finset.univ, (M (σ j) j * ∏ k ∈ Finset.univ.erase j, X (σ k) k)) 0 := by
    intro σ
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => X (σ j) j + t * M (σ j) j) (M (σ j) j) 0 := fun j _ => by
      simpa using (hasDerivAt_const (0 : ℝ) (X (σ j) j)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (M (σ j) j))
    have hp := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n))) hfac
    have hp_fun : (fun t : ℝ => ∏ j : Fin n, (X (σ j) j + t * M (σ j) j)) =
        ∏ j : Fin n, fun t : ℝ => (X (σ j) j + t * M (σ j) j) := by
      ext t; simp [Finset.prod_apply]
    rw [hp_fun]
    refine hp.congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul, zero_mul, add_zero]
    rw [mul_comm]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun σ _ => hterm σ
  refine hsum.congr_deriv ?_
  calc
    (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        M (σ j) j * ∏ k ∈ Finset.univ.erase j, X (σ k) k)
        = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
            M (σ j) j * ∏ k ∈ Finset.univ.erase j, X (σ k) k := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ i : Fin n,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i),
            M (σ j) j * ∏ k ∈ Finset.univ.erase j, X (σ k) k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin n) => σ j)]
    _ = ∑ j : Fin n, ∑ i : Fin n, cofactor X i j * M i j := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        unfold cofactor
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hij : σ j = i := (Finset.mem_filter.mp hσ).2
        rw [hij, mul_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n, cofactor X i j * M i j := Finset.sum_comm

/-- If `f` has derivative `d` at `0` and achieves a minimum on `[0, ε]` (`0 < ε`) at `0`,
then `0 ≤ d`. -/
lemma deriv_nonneg_of_min_Icc {f : ℝ → ℝ} {d ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ t ∈ Set.Icc 0 ε, f 0 ≤ f t) (hf : HasDerivAt f d 0) : 0 ≤ d := by
  by_contra hd
  push Not at hd
  have htend := hf.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), t⁻¹ * (f (0 + t) - f 0) < 0 := by
    simpa [smul_eq_mul] using htend.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hlt⟩ := hev
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  have ht_Ioi : t ∈ Set.Ioi (0 : ℝ) := ht0
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hslope : t⁻¹ * (f (0 + t) - f 0) < 0 := hlt ht_dist ht_Ioi
  have hle : t ≤ ε := le_trans (min_le_left _ _) (half_le_self hε.le)
  have hf_le : f 0 ≤ f t := hmin t ⟨ht0.le, hle⟩
  have hslope_nonneg : 0 ≤ t⁻¹ * (f (0 + t) - f 0) :=
    mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (by simpa using hf_le))
  linarith

/-- If `f` has derivative `d` at `0` and achieves a minimum on `(-ε, ε)` (`0 < ε`) at `0`,
then `d = 0`. -/
lemma deriv_eq_zero_of_min_Ioo {f : ℝ → ℝ} {d ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ t ∈ Set.Ioo (-ε) ε, f 0 ≤ f t) (hf : HasDerivAt f d 0) : d = 0 := by
  have hpos : 0 ≤ d := deriv_nonneg_of_min_Icc (half_pos hε)
    (fun t ht => hmin t ⟨by linarith [ht.1, hε], by linarith [ht.2, hε]⟩) hf
  have hneg_f : HasDerivAt (fun t => f (-t)) (-d) 0 := by
    have hf' : HasDerivAt f d (-0) := by simpa using hf
    have hcomp := hf'.comp 0 (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, neg_mul, mul_neg_one] using hcomp
  have hneg : 0 ≤ -d := deriv_nonneg_of_min_Icc (half_pos hε)
    (fun t ht => by
      have h1 : -ε < -t := by linarith [ht.2, hε]
      have h2 : -t < ε := by linarith [ht.1, hε]
      simpa only [neg_zero] using hmin (-t) ⟨h1, h2⟩) hneg_f
  linarith

/-- Variance identity for a doubly stochastic matrix `X`:
`∑ i, (u i)^2 - ∑ j, (∑ i, X i j * u i)^2 = (1/2) * ∑ j, ∑ i, ∑ k, X i j * X k j * (u i - u k)^2`. -/
lemma variance_identity {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : GyiresConjecture20.IsDoublyStochastic X) (u : Fin n → ℝ) :
    ∑ i : Fin n, (u i) ^ 2 - ∑ j : Fin n, (∑ i : Fin n, X i j * u i) ^ 2 =
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        X i j * X k j * (u i - u k) ^ 2 := by
  have hrhs : ∀ j : Fin n,
      (∑ i : Fin n, ∑ k : Fin n, X i j * X k j * (u i - u k) ^ 2) =
      2 * (∑ i : Fin n, X i j * (u i) ^ 2) - 2 * (∑ i : Fin n, X i j * u i) ^ 2 := by
    intro j
    have hcol := hX.col_sum j
    calc
      ∑ i : Fin n, ∑ k : Fin n, X i j * X k j * (u i - u k) ^ 2
          = ∑ i : Fin n, ∑ k : Fin n,
              (X i j * (u i) ^ 2 * X k j + X i j * (X k j * (u k) ^ 2) -
                2 * (X i j * u i) * (X k j * u k)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = (∑ i : Fin n, ∑ k : Fin n, X i j * (u i) ^ 2 * X k j) +
            (∑ i : Fin n, ∑ k : Fin n, X i j * (X k j * (u k) ^ 2)) -
            2 * ∑ i : Fin n, ∑ k : Fin n, (X i j * u i) * (X k j * u k) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = (∑ i : Fin n, X i j * (u i) ^ 2 * ∑ k : Fin n, X k j) +
            ((∑ i : Fin n, X i j) * ∑ k : Fin n, X k j * (u k) ^ 2) -
            2 * ((∑ i : Fin n, X i j * u i) * ∑ k : Fin n, X k j * u k) := by
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
            · congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
      _ = 2 * (∑ i : Fin n, X i j * (u i) ^ 2) - 2 * (∑ i : Fin n, X i j * u i) ^ 2 := by
            rw [hcol]
            simp_rw [mul_one, one_mul, ← sq]
            ring
  simp_rw [hrhs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hswap : (∑ j : Fin n, ∑ i : Fin n, X i j * (u i) ^ 2) = ∑ i : Fin n, (u i) ^ 2 := by
    rw [Finset.sum_comm (f := fun j i => X i j * (u i) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hX.row_sum i, one_mul]
  rw [hswap]
  ring

/-- If a doubly stochastic matrix `X` is fully indecomposable (`¬ PartlyDecomposable X`) and
`u i = u k` whenever `X i j > 0` and `X k j > 0`, then `u` is constant. -/
lemma const_of_not_partlyDecomposable {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : GyiresConjecture20.IsDoublyStochastic X)
    (hfull : ¬ PartlyDecomposable X) (u : Fin n → ℝ)
    (hstep : ∀ i k j : Fin n, 0 < X i j → 0 < X k j → u i = u k) :
    ∀ i i' : Fin n, u i = u i' := by
  let i0 : Fin n := ⟨0, by omega⟩
  let I : Finset (Fin n) := Finset.univ.filter (fun i => u i = u i0)
  have hi0 : i0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i0, hi0⟩
  by_cases hIall : I.card = n
  · have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIall)
    intro i i'
    have hi : i ∈ I := hIuniv ▸ Finset.mem_univ i
    have hi' : i' ∈ I := hIuniv ▸ Finset.mem_univ i'
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi').2.symm
  · exfalso
    have hIn : I.card < n := lt_of_le_of_ne (by simpa using I.card_le_univ) hIall
    let Jpos : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i ∈ I, 0 < X i j)
    have hzero_Jpos : ∀ k ∉ I, ∀ j ∈ Jpos, X k j = 0 := by
      intro k hk j hj
      obtain ⟨i, hiI, hXij⟩ := (Finset.mem_filter.mp hj).2
      by_contra hne
      have hXkj : 0 < X k j := lt_of_le_of_ne (hX.nonneg k j) (Ne.symm hne)
      have huki : u k = u i := hstep k i j hXkj hXij
      have hui : u i = u i0 := (Finset.mem_filter.mp hiI).2
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huki.trans hui⟩)
    have hzero_J : ∀ i ∈ I, ∀ j ∈ Jposᶜ, X i j = 0 := by
      intro i hi j hj
      have hnot : ¬ ∃ i' ∈ I, 0 < X i' j := by
        simpa [Jpos] using Finset.mem_compl.mp hj
      by_contra hne
      have hXij : 0 < X i j := lt_of_le_of_ne (hX.nonneg i j) (Ne.symm hne)
      exact hnot ⟨i, hi, hXij⟩
    -- Prove |I| = |Jpos| by comparing double sum ∑_{i ∈ I, j ∈ Jpos} X i j
    have hsum1 : ∑ i ∈ I, ∑ j ∈ Jpos, X i j = (I.card : ℝ) := by
      have hrow : ∀ i ∈ I, ∑ j ∈ Jpos, X i j = 1 := by
        intro i hi
        have htot := hX.row_sum i
        rw [← Finset.sum_add_sum_compl Jpos (fun j => X i j)] at htot
        have hz : ∑ j ∈ Jposᶜ, X i j = 0 := Finset.sum_eq_zero fun j hj => hzero_J i hi j hj
        linarith
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum2 : ∑ j ∈ Jpos, ∑ i ∈ I, X i j = (Jpos.card : ℝ) := by
      have hcol : ∀ j ∈ Jpos, ∑ i ∈ I, X i j = 1 := by
        intro j hj
        have htot := hX.col_sum j
        rw [← Finset.sum_add_sum_compl I (fun i => X i j)] at htot
        have hz : ∑ i ∈ Iᶜ, X i j = 0 :=
          Finset.sum_eq_zero fun i hi => hzero_Jpos i (Finset.mem_compl.mp hi) j hj
        linarith
      rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_eq : (I.card : ℝ) = (Jpos.card : ℝ) := by
      rw [← hsum1, Finset.sum_comm (f := fun i j => X i j), hsum2]
    have hcard_nat : I.card = Jpos.card := by exact_mod_cast hcard_eq
    have hJc : Jposᶜ.card = n - I.card := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_nat]
    exact hfull ⟨I, Jposᶜ, hI1, hIn, hJc, hzero_J⟩

/-! ## 4. Alternating Bipartite Walks and Self-Contained London KKT Proof -/

/-- Alternating walk in the bipartite positivity graph of `X`:
`Sum.inl i` represents row `i`, `Sum.inr j` represents column `j`. -/
inductive BWalk {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Type
  | nil (u : Fin n ⊕ Fin n) : BWalk X u u
  | fwd {i j : Fin n} {v : Fin n ⊕ Fin n} :
      0 < X i j → BWalk X (Sum.inr j) v → BWalk X (Sum.inl i) v
  | bwd {j i : Fin n} {v : Fin n ⊕ Fin n} :
      0 < X i j → BWalk X (Sum.inl i) v → BWalk X (Sum.inr j) v

namespace BWalk

def append {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v w : Fin n ⊕ Fin n} :
    BWalk X u v → BWalk X v w → BWalk X u w
  | nil _, q => q
  | fwd h p, q => fwd h (p.append q)
  | bwd h p, q => bwd h (p.append q)

def reverse {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n} :
    BWalk X u v → BWalk X v u
  | nil u => nil u
  | fwd h p => p.reverse.append (bwd h (nil _))
  | bwd h p => p.reverse.append (fwd h (nil _))

/-- Signed matrix of a bipartite walk (`+1` for `fwd`, `-1` for `bwd`). -/
noncomputable def mat {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n} :
    BWalk X u v → Matrix (Fin n) (Fin n) ℝ
  | nil _ => 0
  | fwd (i := i) (j := j) _ p =>
      Matrix.of (fun r c => if r = i ∧ c = j then 1 else 0) + p.mat
  | bwd (j := j) (i := i) _ p =>
      Matrix.of (fun r c => if r = i ∧ c = j then -1 else 0) + p.mat

lemma mat_append {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v w : Fin n ⊕ Fin n}
    (p : BWalk X u v) (q : BWalk X v w) :
    (p.append q).mat = p.mat + q.mat := by
  induction p with
  | nil _ => simp [append, mat]
  | fwd _ _ ih => simp [append, mat, ih, add_assoc]
  | bwd _ _ ih => simp [append, mat, ih, add_assoc]

lemma mat_reverse {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n}
    (p : BWalk X u v) : p.reverse.mat = -p.mat := by
  induction p with
  | nil _ => simp [reverse, mat]
  | fwd _ p ih =>
    rw [reverse, mat_append, ih]
    ext r c
    simp only [mat, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, add_zero]
    split_ifs <;> ring
  | bwd _ p ih =>
    rw [reverse, mat_append, ih]
    ext r c
    simp only [mat, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, add_zero]
    split_ifs <;> ring

def rowBal {n : ℕ} (u : Fin n ⊕ Fin n) (r : Fin n) : ℝ :=
  match u with | Sum.inl i => if r = i then 1 else 0 | Sum.inr _ => 0

def colBal {n : ℕ} (u : Fin n ⊕ Fin n) (c : Fin n) : ℝ :=
  match u with | Sum.inr j => if c = j then 1 else 0 | Sum.inl _ => 0

lemma row_sum_mat {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n}
    (p : BWalk X u v) (r : Fin n) :
    ∑ c : Fin n, p.mat r c = rowBal u r - rowBal v r := by
  induction p with
  | nil u => simp [mat]
  | @fwd i j _ _ p ih =>
    simp only [mat, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib, ih, rowBal]
    have h1 : (∑ c : Fin n, if r = i ∧ c = j then (1 : ℝ) else 0) = if r = i then 1 else 0 := by
      by_cases hri : r = i <;> simp [hri]
    rw [h1]
    cases v <;> by_cases hri : r = i <;> simp [hri] <;> ring
  | @bwd j i _ _ p ih =>
    simp only [mat, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib, ih, rowBal]
    have h1 : (∑ c : Fin n, if r = i ∧ c = j then (-1 : ℝ) else 0) = if r = i then -1 else 0 := by
      by_cases hri : r = i <;> simp [hri]
    rw [h1]
    cases v <;> by_cases hri : r = i <;> simp [hri] <;> ring

lemma col_sum_mat {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n}
    (p : BWalk X u v) (c : Fin n) :
    ∑ r : Fin n, p.mat r c = colBal v c - colBal u c := by
  induction p with
  | nil u => simp [mat]
  | @fwd i j _ _ p ih =>
    simp only [mat, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib, ih, colBal]
    have h1 : (∑ r : Fin n, if r = i ∧ c = j then (1 : ℝ) else 0) = if c = j then 1 else 0 := by
      by_cases hcj : c = j <;> simp [hcj]
    rw [h1]
    cases v <;> by_cases hcj : c = j <;> simp [hcj]
  | @bwd j i _ _ p ih =>
    simp only [mat, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib, ih, colBal]
    have h1 : (∑ r : Fin n, if r = i ∧ c = j then (-1 : ℝ) else 0) = if c = j then -1 else 0 := by
      by_cases hcj : c = j <;> simp [hcj]
    rw [h1]
    cases v <;> by_cases hcj : c = j <;> simp [hcj] <;> ring

/-- Support of `p.mat` is contained in `{(r, c) | 0 < X r c}`. -/
lemma mat_support {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n}
    (p : BWalk X u v) : ∀ r c : Fin n, p.mat r c ≠ 0 → 0 < X r c := by
  induction p with
  | nil _ => simp [mat]
  | @fwd i j _ h _ ih =>
    intro r c hne
    simp only [mat, Matrix.add_apply, Matrix.of_apply] at hne
    by_cases hrc : r = i ∧ c = j
    · rw [hrc.1, hrc.2]; exact h
    · simp only [hrc, ↓reduceIte, zero_add] at hne
      exact ih r c hne
  | @bwd j i _ h _ ih =>
    intro r c hne
    simp only [mat, Matrix.add_apply, Matrix.of_apply] at hne
    by_cases hrc : r = i ∧ c = j
    · rw [hrc.1, hrc.2]; exact h
    · simp only [hrc, ↓reduceIte, zero_add] at hne
      exact ih r c hne

/-- Cost of a walk wrt weight function `C`. -/
noncomputable def cost {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n ⊕ Fin n}
    (C : Fin n → Fin n → ℝ) (p : BWalk X u v) : ℝ :=
  ∑ r : Fin n, ∑ c : Fin n, C r c * p.mat r c

lemma cost_nil {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (C : Fin n → Fin n → ℝ)
    (u : Fin n ⊕ Fin n) : cost C (nil u : BWalk X u u) = 0 := by
  simp [cost, mat]

lemma cost_fwd {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (C : Fin n → Fin n → ℝ)
    {i j : Fin n} {v : Fin n ⊕ Fin n} (h : 0 < X i j) (p : BWalk X (Sum.inr j) v) :
    cost C (fwd h p) = C i j + cost C p := by
  unfold cost
  simp only [mat, Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  have h1 : (∑ r : Fin n, ∑ c : Fin n, C r c * if r = i ∧ c = j then (1 : ℝ) else 0) = C i j := by
    calc
      ∑ r : Fin n, ∑ c : Fin n, C r c * (if r = i ∧ c = j then (1 : ℝ) else 0)
          = ∑ r : Fin n, ∑ c : Fin n, (if r = i then (if c = j then C r c else 0) else 0) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc]
      _ = C i j := by simp
  exact h1

lemma cost_bwd {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (C : Fin n → Fin n → ℝ)
    {j i : Fin n} {v : Fin n ⊕ Fin n} (h : 0 < X i j) (p : BWalk X (Sum.inl i) v) :
    cost C (bwd h p) = -C i j + cost C p := by
  unfold cost
  simp only [mat, Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  have h1 : (∑ r : Fin n, ∑ c : Fin n, C r c * if r = i ∧ c = j then (-1 : ℝ) else 0) = -C i j := by
    calc
      ∑ r : Fin n, ∑ c : Fin n, C r c * (if r = i ∧ c = j then (-1 : ℝ) else 0)
          = ∑ r : Fin n, ∑ c : Fin n, (if r = i then (if c = j then -C r c else 0) else 0) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc]
      _ = -C i j := by simp
  exact h1

lemma cost_append {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (C : Fin n → Fin n → ℝ)
    {u v w : Fin n ⊕ Fin n} (p : BWalk X u v) (q : BWalk X v w) :
    cost C (p.append q) = cost C p + cost C q := by
  unfold cost
  rw [mat_append]
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma cost_reverse {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (C : Fin n → Fin n → ℝ)
    {u v : Fin n ⊕ Fin n} (p : BWalk X u v) :
    cost C p.reverse = -cost C p := by
  unfold cost
  rw [mat_reverse]
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

def sideBal {n : ℕ} : Fin n ⊕ Fin n → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

lemma cost_const_of_support {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (C : Fin n → Fin n → ℝ)
    (val : ℝ) (hC : ∀ r c : Fin n, 0 < X r c → C r c = val) {u v : Fin n ⊕ Fin n}
    (p : BWalk X u v) :
    cost C p = val * (sideBal v - sideBal u) := by
  induction p with
  | nil u => simp [cost_nil]
  | @fwd i j _ h _ ih =>
    rw [cost_fwd, ih, hC i j h, sideBal, sideBal]
    ring
  | @bwd j i _ h _ ih =>
    rw [cost_bwd, ih, hC i j h, sideBal, sideBal]
    ring

end BWalk

/-- Small perturbation lemma: if `M r c ≠ 0 → 0 < X r c`, then there exists `ε > 0` such that
`0 ≤ X r c + t * M r c` for all `r c` and all `t ∈ (-ε, ε)`. -/
lemma exists_pos_perturbation {n : ℕ} (X M : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ r c : Fin n, 0 ≤ X r c) (hsupp : ∀ r c : Fin n, M r c ≠ 0 → 0 < X r c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, ∀ r c : Fin n, 0 ≤ X r c + t * M r c := by
  have hpair : ∀ p : Fin n × Fin n,
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, 0 ≤ X p.1 p.2 + t * M p.1 p.2 := by
    rintro ⟨r, c⟩
    by_cases hM : M r c = 0
    · exact ⟨1, one_pos, fun t _ => by simp [hM, hX r c]⟩
    · have hpos := hsupp r c hM
      refine ⟨X r c / (2 * |M r c|), by positivity, fun t ht => ?_⟩
      have habs : |t| < X r c / (2 * |M r c|) := abs_lt.mpr ht
      have hmul : |t * M r c| ≤ X r c / 2 := by
        rw [abs_mul]
        have hMabs : 0 < |M r c| := abs_pos.mpr hM
        calc
          |t| * |M r c| ≤ (X r c / (2 * |M r c|)) * |M r c| :=
            mul_le_mul_of_nonneg_right habs.le hMabs.le
          _ = X r c / 2 := by field_simp [hMabs.ne']
      linarith [neg_abs_le (t * M r c)]
  have hfin : ∀ S : Finset (Fin n × Fin n),
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, ∀ p ∈ S, 0 ≤ X p.1 p.2 + t * M p.1 p.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ _ _ hp => by simp at hp⟩
    | @insert a s has ih =>
      obtain ⟨δ₁, hδ₁, hp₁⟩ := hpair a
      obtain ⟨δ₂, hδ₂, hp₂⟩ := ih
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht p hp => ?_⟩
      have ht₁ : t ∈ Set.Ioo (-δ₁) δ₁ :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
         lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have ht₂ : t ∈ Set.Ioo (-δ₂) δ₂ :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
         lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact hp₁ t ht₁
      · exact hp₂ t ht₂ p hps
  obtain ⟨ε, hε, hP⟩ := hfin Finset.univ
  exact ⟨ε, hε, fun t ht r c => hP t ht (r, c) (Finset.mem_univ _)⟩

/-- If `X` is doubly stochastic and `¬ PartlyDecomposable X`, then every vertex in `Fin n ⊕ Fin n`
is connected to `Sum.inl 0` via a `BWalk X`. -/
lemma bwalk_connected_of_not_partlyDecomposable {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : GyiresConjecture20.IsDoublyStochastic X)
    (hfull : ¬ PartlyDecomposable X) (v : Fin n ⊕ Fin n) :
    Nonempty (BWalk X (Sum.inl ⟨0, by omega⟩) v) := by
  classical
  let src : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  let I : Finset (Fin n) := Finset.univ.filter (fun i => Nonempty (BWalk X src (Sum.inl i)))
  let Jpos : Finset (Fin n) := Finset.univ.filter (fun j => Nonempty (BWalk X src (Sum.inr j)))
  have hi0 : ⟨0, by omega⟩ ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨BWalk.nil src⟩⟩
  have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨_, hi0⟩
  have hclosed1 : ∀ i ∈ I, ∀ j ∈ Jposᶜ, X i j = 0 := by
    intro i hi j hj
    obtain ⟨w⟩ := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hXij : 0 < X i j := lt_of_le_of_ne (hX.nonneg i j) (Ne.symm hne)
    have hw' : BWalk X src (Sum.inr j) := w.append (BWalk.fwd hXij (BWalk.nil _))
    exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hw'⟩⟩)
  have hclosed2 : ∀ i ∈ Iᶜ, ∀ j ∈ Jpos, X i j = 0 := by
    intro i hi j hj
    obtain ⟨w⟩ := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hXij : 0 < X i j := lt_of_le_of_ne (hX.nonneg i j) (Ne.symm hne)
    have hw' : BWalk X src (Sum.inl i) := w.append (BWalk.bwd hXij (BWalk.nil _))
    exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hw'⟩⟩)
  have hsum1 : ∑ i ∈ I, ∑ j ∈ Jpos, X i j = (I.card : ℝ) := by
    have hrow : ∀ i ∈ I, ∑ j ∈ Jpos, X i j = 1 := by
      intro i hi
      have htot := hX.row_sum i
      rw [← Finset.sum_add_sum_compl Jpos (fun j => X i j)] at htot
      have hz : ∑ j ∈ Jposᶜ, X i j = 0 := Finset.sum_eq_zero fun j hj => hclosed1 i hi j hj
      linarith
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ j ∈ Jpos, ∑ i ∈ I, X i j = (Jpos.card : ℝ) := by
    have hcol : ∀ j ∈ Jpos, ∑ i ∈ I, X i j = 1 := by
      intro j hj
      have htot := hX.col_sum j
      rw [← Finset.sum_add_sum_compl I (fun i => X i j)] at htot
      have hz : ∑ i ∈ Iᶜ, X i j = 0 := Finset.sum_eq_zero fun i hi => hclosed2 i hi j hj
      linarith
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_eq : I.card = Jpos.card := by
    have : (I.card : ℝ) = (Jpos.card : ℝ) := by
      rw [← hsum1, Finset.sum_comm (f := fun i j => X i j), hsum2]
    exact_mod_cast this
  have hIall : I.card = n := by
    by_contra hne
    have hIn : I.card < n := lt_of_le_of_ne (by simpa using I.card_le_univ) hne
    have hJc : Jposᶜ.card = n - I.card := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_eq]
    exact hfull ⟨I, Jposᶜ, hI1, hIn, hJc, hclosed1⟩
  have hJall : Jpos.card = n := hcard_eq.symm.trans hIall
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIall)
  have hJuniv : Jpos = Finset.univ := Finset.eq_univ_of_card Jpos (by simpa using hJall)
  cases v with
  | inl i =>
    have hi : i ∈ I := by rw [hIuniv]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  | inr j =>
    have hj : j ∈ Jpos := by rw [hJuniv]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2

/-- **Theorem 2(c) — Self-Contained London KKT Theorem:**
Let `X ∈ Ω(C_n)` (`n ≥ 4`) be a global minimizer of `permanent` on `Ω(C_n)` that is
fully indecomposable (`¬ PartlyDecomposable X`). Then:
1. For every active entry `(i, j)` with `0 < X i j`, `cofactor X i j = X.permanent`.
2. For every entry `(i, j) ∈ supp(C_n)`, `X.permanent ≤ cofactor X i j`.
(Notice that under `VdW_Statement` for `< n`, `¬ PartlyDecomposable X` holds automatically by
`min_not_partlyDecomposable_of_vdw`!) -/
theorem london_kkt_of_minimizer {n : ℕ} (hn : 4 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hmin : IsBrualdiMinimizer X)
    (hfull : ¬ PartlyDecomposable X) :
    (∀ i j : Fin n, 0 < X i j → cofactor X i j = X.permanent) ∧
    (∀ i j : Fin n, i.val = 0 ∨ j.val = 0 ∨ i ≠ j → X.permanent ≤ cofactor X i j) := by
  have hconn : ∀ v : Fin n ⊕ Fin n, Nonempty (BWalk X (Sum.inl ⟨0, by omega⟩) v) :=
    bwalk_connected_of_not_partlyDecomposable (by omega) hmin.1.1 hfull
  -- Step 1: Every closed walk at src has cost 0 w.r.t. cofactor X
  have hclosed_cost : ∀ {u : Fin n ⊕ Fin n} (c : BWalk X u u),
      BWalk.cost (cofactor X) c = 0 := by
    intro u c
    obtain ⟨ε, hε, hnonneg⟩ := exists_pos_perturbation X c.mat hmin.1.1.nonneg c.mat_support
    have hface : ∀ t ∈ Set.Ioo (-ε) ε, IsInBrualdiFace (X + t • c.mat) := by
      intro t ht
      refine ⟨⟨fun r c' => hnonneg t ht r c', fun r => ?_, fun c' => ?_⟩, fun r hri => ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, c.row_sum_mat r, sub_self, mul_zero, add_zero]
        exact hmin.1.1.row_sum r
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, c.col_sum_mat c', sub_self, mul_zero, add_zero]
        exact hmin.1.1.col_sum c'
      · have hX0 : X r r = 0 := hmin.1.2 r hri
        have hc0 : c.mat r r = 0 := by
          by_contra hne
          linarith [c.mat_support r r hne]
        simp [hX0, hc0]
    have hloc : ∀ t ∈ Set.Ioo (-ε) ε, (X + (0 : ℝ) • c.mat).permanent ≤ (X + t • c.mat).permanent := by
      intro t ht
      simpa using hmin.2 (X + t • c.mat) (hface t ht)
    have hder := hasDerivAt_permanent_line X c.mat
    have hzero_d := deriv_eq_zero_of_min_Ioo hε hloc hder
    simpa [BWalk.cost] using hzero_d
  -- Step 2: Walk cost from src := inl 0 is path-independent
  let src : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  have hindep : ∀ {v : Fin n ⊕ Fin n} (p q : BWalk X src v),
      BWalk.cost (cofactor X) p = BWalk.cost (cofactor X) q := by
    intro v p q
    have h0 := hclosed_cost (p.append q.reverse)
    rw [BWalk.cost_append (cofactor X) p q.reverse, BWalk.cost_reverse] at h0
    linarith
  let pot : Fin n ⊕ Fin n → ℝ := fun v => BWalk.cost (cofactor X) (Classical.choice (hconn v))
  let u : Fin n → ℝ := fun i => -pot (Sum.inl i)
  let v : Fin n → ℝ := fun j => pot (Sum.inr j)
  have huv : ∀ i j : Fin n, 0 < X i j → u i + v j = cofactor X i j := by
    intro i j hij
    let pi := Classical.choice (hconn (Sum.inl i))
    let pj := Classical.choice (hconn (Sum.inr j))
    have heq := hindep (pi.append (BWalk.fwd hij (BWalk.nil _))) pj
    rw [BWalk.cost_append, BWalk.cost_fwd, BWalk.cost_nil] at heq
    have hpi : BWalk.cost (cofactor X) pi = -u i := by simp [u, pot, pi]
    have hpj : BWalk.cost (cofactor X) pj = v j := rfl
    linarith
  -- Step 3: Row and column cofactor identities + variance identity force u constant
  have hrow_sys : ∀ i : Fin n, u i + ∑ j : Fin n, X i j * v j = X.permanent := by
    intro i
    have hexp := permanent_eq_sum_row_cofactor X i
    have hsub : ∑ j : Fin n, X i j * cofactor X i j = ∑ j : Fin n, X i j * (u i + v j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : X i j = 0
      · simp [hij]
      · have hpos : 0 < X i j := lt_of_le_of_ne (hmin.1.1.nonneg i j) (Ne.symm hij)
        rw [huv i j hpos]
    rw [hsub] at hexp
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmin.1.1.row_sum i, one_mul] at hexp
    exact hexp.symm
  have hcol_sys : ∀ j : Fin n, (∑ i : Fin n, X i j * u i) + v j = X.permanent := by
    intro j
    have hexp := permanent_eq_sum_col_cofactor X j
    have hsub : ∑ i : Fin n, X i j * cofactor X i j = ∑ i : Fin n, X i j * (u i + v j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : X i j = 0
      · simp [hij]
      · have hpos : 0 < X i j := lt_of_le_of_ne (hmin.1.1.nonneg i j) (Ne.symm hij)
        rw [huv i j hpos]
    rw [hsub] at hexp
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmin.1.1.col_sum j, one_mul] at hexp
    exact hexp.symm
  have hvar_zero : ∑ i : Fin n, (u i) ^ 2 - ∑ j : Fin n, (∑ i : Fin n, X i j * u i) ^ 2 = 0 := by
    have h1 : ∑ i : Fin n, u i * (u i + ∑ j : Fin n, X i j * v j) =
        ∑ i : Fin n, u i * X.permanent :=
      Finset.sum_congr rfl fun i _ => by rw [hrow_sys i]
    have h2 : ∑ j : Fin n, (∑ i : Fin n, X i j * u i) * ((∑ i : Fin n, X i j * u i) + v j) =
        ∑ j : Fin n, (∑ i : Fin n, X i j * u i) * X.permanent :=
      Finset.sum_congr rfl fun j _ => by rw [hcol_sys j]
    have hc1 : (∑ i : Fin n, u i * X.permanent) =
        ∑ j : Fin n, (∑ i : Fin n, X i j * u i) * X.permanent := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_comm (f := fun j i => X i j * u i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hmin.1.1.row_sum i, one_mul]
    have hsub1 : (∑ i : Fin n, u i * (u i + ∑ j : Fin n, X i j * v j)) =
        (∑ i : Fin n, (u i) ^ 2) + ∑ i : Fin n, ∑ j : Fin n, u i * (X i j * v j) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq]
    have hsub2 : (∑ j : Fin n, (∑ i : Fin n, X i j * u i) * ((∑ i : Fin n, X i j * u i) + v j)) =
        (∑ j : Fin n, (∑ i : Fin n, X i j * u i) ^ 2) +
          ∑ j : Fin n, ∑ i : Fin n, X i j * u i * v j := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, sq]
    have hcross : (∑ i : Fin n, ∑ j : Fin n, u i * (X i j * v j)) =
        ∑ j : Fin n, ∑ i : Fin n, X i j * u i * v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hvar_eq := variance_identity hmin.1.1 u
  have hvar_sum_zero : ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      X i j * X k j * (u i - u k) ^ 2 = 0 := by linarith
  have hstep : ∀ i k j : Fin n, 0 < X i j → 0 < X k j → u i = u k := by
    intro i k j hij hkj
    have hnonneg : ∀ j' : Fin n, 0 ≤ ∑ i' : Fin n, ∑ k' : Fin n,
        X i' j' * X k' j' * (u i' - u k') ^ 2 := fun j' =>
      Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun k' _ =>
        mul_nonneg (mul_nonneg (hmin.1.1.nonneg i' j') (hmin.1.1.nonneg k' j')) (sq_nonneg _)
    have hj0 : ∑ i' : Fin n, ∑ k' : Fin n, X i' j * X k' j * (u i' - u k') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hnonneg j')).mp hvar_sum_zero j (Finset.mem_univ _)
    have hi0 : ∑ k' : Fin n, X i j * X k' j * (u i - u k') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun k' _ =>
          mul_nonneg (mul_nonneg (hmin.1.1.nonneg i' j) (hmin.1.1.nonneg k' j)) (sq_nonneg _))).mp
        hj0 i (Finset.mem_univ _)
    have hik0 : X i j * X k j * (u i - u k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
        mul_nonneg (mul_nonneg (hmin.1.1.nonneg i j) (hmin.1.1.nonneg k' j)) (sq_nonneg _))).mp
        hi0 k (Finset.mem_univ _)
    rcases mul_eq_zero.mp hik0 with hXprod | hsq
    · exfalso
      exact (mul_pos hij hkj).ne' hXprod
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hu_const : ∀ i i' : Fin n, u i = u i' :=
    const_of_not_partlyDecomposable (by omega) hmin.1.1 hfull u hstep
  have hv_const : ∀ j : Fin n, u ⟨0, by omega⟩ + v j = X.permanent := by
    intro j
    have hcs := hcol_sys j
    have hsum_u : ∑ i : Fin n, X i j * u i = u ⟨0, by omega⟩ := by
      calc
        ∑ i : Fin n, X i j * u i = ∑ i : Fin n, X i j * u ⟨0, by omega⟩ :=
          Finset.sum_congr rfl fun i _ => by rw [hu_const i ⟨0, by omega⟩]
        _ = (∑ i : Fin n, X i j) * u ⟨0, by omega⟩ := (Finset.sum_mul _ _ _).symm
        _ = u ⟨0, by omega⟩ := by rw [hmin.1.1.col_sum j, one_mul]
    linarith
  have hactive : ∀ i j : Fin n, 0 < X i j → cofactor X i j = X.permanent := by
    intro i j hij
    rw [← huv i j hij, hu_const i ⟨0, by omega⟩, hv_const j]
  refine ⟨hactive, fun i₀ j₀ hsupp => ?_⟩
  -- Step 4: For (i₀, j₀) ∈ supp(C_n), pick walk w : BWalk X (inl i₀) (inr j₀)
  obtain ⟨p_i0⟩ := hconn (Sum.inl i₀)
  obtain ⟨p_j0⟩ := hconn (Sum.inr j₀)
  let w : BWalk X (Sum.inl i₀) (Sum.inr j₀) := p_i0.reverse.append p_j0
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun r c => if r = i₀ ∧ c = j₀ then 1 else 0) - w.mat
  have hM_supp : ∀ r c : Fin n, M r c ≠ 0 → 0 < X r c ∨ (r = i₀ ∧ c = j₀) := by
    intro r c hne
    by_cases hrc : r = i₀ ∧ c = j₀
    · exact Or.inr hrc
    · left
      simp only [M, Matrix.sub_apply, Matrix.of_apply, hrc, ↓reduceIte, zero_sub,
        neg_ne_zero] at hne
      exact w.mat_support r c hne
  -- Need 0 ≤ X r c + t * M r c for t ∈ [0, ε]
  have hpert : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc 0 ε, ∀ r c : Fin n, 0 ≤ X r c + t * M r c := by
    obtain ⟨ε, hε, hpos⟩ := exists_pos_perturbation X w.mat hmin.1.1.nonneg w.mat_support
    refine ⟨ε / 2, half_pos hε, fun t ht r c => ?_⟩
    have ht_Ioo : (-t) ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.1, ht.2, hε], by linarith [ht.1, ht.2, hε]⟩
    have hnonneg := hpos (-t) ht_Ioo r c
    have hM_eq : M r c = (if r = i₀ ∧ c = j₀ then 1 else 0) - w.mat r c := rfl
    rw [hM_eq]
    by_cases hrc : r = i₀ ∧ c = j₀
    · rcases hrc with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hrew : X r c + t * (1 - w.mat r c) = (X r c + (-t) * w.mat r c) + t := by ring
      linarith [ht.1, hrew, hnonneg]
    · simp only [hrc, ↓reduceIte]
      have hrew : X r c + t * (0 - w.mat r c) = X r c + (-t) * w.mat r c := by ring
      linarith [hrew, hnonneg]
  obtain ⟨ε, hε, hnonneg⟩ := hpert
  have hface : ∀ t ∈ Set.Icc 0 ε, IsInBrualdiFace (X + t • M) := by
    intro t ht
    refine ⟨⟨fun r c => hnonneg t ht r c, fun r => ?_, fun c => ?_⟩, fun r hri => ?_⟩
    · have hrow_M : ∑ c : Fin n, M r c = 0 := by
        simp only [M, Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib,
          w.row_sum_mat r, BWalk.rowBal]
        by_cases hri : r = i₀
        · simp [hri]
        · simp [hri]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hrow_M, mul_zero, add_zero]
      exact hmin.1.1.row_sum r
    · have hcol_M : ∑ r : Fin n, M r c = 0 := by
        simp only [M, Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib,
          w.col_sum_mat c, BWalk.colBal]
        by_cases hcj : c = j₀
        · simp [hcj]
        · simp [hcj]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hcol_M, mul_zero, add_zero]
      exact hmin.1.1.col_sum c
    · have hX0 : X r r = 0 := hmin.1.2 r hri
      have hne_pair : ¬ (r = i₀ ∧ r = j₀) := by
        rintro ⟨rfl, rfl⟩
        exact hsupp.elim (fun h => hri h) (fun h => h.elim (fun h => hri h) (fun h => h rfl))
      have hM0 : M r r = 0 := by
        have hw0 : w.mat r r = 0 := by
          by_contra hne
          linarith [w.mat_support r r hne]
        simp [M, hne_pair, hw0]
      simp [hX0, hM0]
  have hloc : ∀ t ∈ Set.Icc 0 ε, (X + (0 : ℝ) • M).permanent ≤ (X + t • M).permanent := by
    intro t ht
    simpa using hmin.2 (X + t • M) (hface t ht)
  have hder := hasDerivAt_permanent_line X M
  have hdn := deriv_nonneg_of_min_Icc hε hloc hder
  have hcost_eq : (∑ r : Fin n, ∑ c : Fin n, cofactor X r c * M r c) =
      cofactor X i₀ j₀ - BWalk.cost (cofactor X) w := by
    simp only [M, Matrix.sub_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, BWalk.cost]
    congr 1
    calc
      ∑ r : Fin n, ∑ c : Fin n, cofactor X r c * (if r = i₀ ∧ c = j₀ then (1 : ℝ) else 0)
          = ∑ r : Fin n, ∑ c : Fin n, (if r = i₀ then (if c = j₀ then cofactor X r c else 0) else 0) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            by_cases hr : r = i₀ <;> by_cases hc : c = j₀ <;> simp [hr, hc]
      _ = cofactor X i₀ j₀ := by simp
  have hw_cost : BWalk.cost (cofactor X) w = X.permanent := by
    rw [BWalk.cost_const_of_support (cofactor X) X.permanent hactive w]
    simp [BWalk.sideBal]
  linarith

end MincProblem14
