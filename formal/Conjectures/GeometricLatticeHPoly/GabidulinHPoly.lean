import Conjectures.GeometricLatticeHPoly.Absorption
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Gabidulin `h`-Polynomials: Global Rank-10 Classification & All-Rank `r ≥ 11` Asymptotic Disproof

This module formalizes the analytic and computational core of Theorem A (zero `sorry`, zero `native_decide`):
1. Exact computable `q`-binomial coefficients `qBinom`, subspace/affine multichain counts
   `multichainsPG`, `multichainsAG`, and exact `ℤ`-valued Gabidulin `h`-polynomial evaluators
   `evalA_h r q j` and `evalG_h r q j` matching Eq. (2) (`seqAbsorb_multichainCount_hom`).
2. Fast `List ℤ` polynomial arithmetic (`PolyZ`) with an exact evaluation bridge to `evalA_h 10 q`
   and `evalG_h 10 q`, certifying via pure kernel `decide`:
   - Taylor shift at `q = 75`: ALL 18 shifted difference polynomials `9! * (h_{j+1}(75+u) - h_j(75+u))`
     have strictly positive coefficients, proving strict unimodality for **every `q ≥ 75`**;
   - Exact finite check on `2 ≤ q ≤ 74`: unimodality for `2 ≤ q ≤ 26`, and strict valley
     `h_6 < h_7 > h_8 < h_9` for **all `27 ≤ q ≤ 74`** (hence the exact global set of 16 prime powers
     `{27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73}`).
3. All-rank `r ≥ 11` asymptotic disproof in `Polynomial ℚ` via exact finite-difference (`Δ^k`)
   decomposition of Eq. (2): for EVERY `r ≥ 11`, both `evalA_h r q` and `evalG_h r q` satisfy
   `h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}` (strictly non-unimodal!) for all sufficiently large `q`.
-/

open scoped BigOperators
open Polynomial

namespace GeometricLatticeHPoly

/-! ### Part 1: Exact Computable `q`-Binomials, Multichains, and Gabidulin `h`-Polynomial Evaluators -/

section ComputableEvaluators

/-- Gaussian `q`-binomial coefficient `[n, k]_q` via Pascal recurrence (division-free!). -/
def qBinom : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, q => q ^ (k + 1) * qBinom n (k + 1) q + qBinom n k q

@[simp] lemma qBinom_zero_right (n q : ℕ) : qBinom n 0 q = 1 := by cases n <;> rfl

lemma qBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) (q : ℕ) : qBinom n k q = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [qBinom, ih (by omega : n < k' + 1), ih (by omega : n < k'), mul_zero, add_zero]

@[simp] lemma qBinom_self (n q : ℕ) : qBinom n n q = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, zero_add, ih]

/-- Number of `t`-multichains in `PG(N - 1, q)` (subspace lattice of `𝔽_q^N`) ending at a
`d`-dimensional subspace. -/
def multichainsPG (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | d, 0, _ => if d = 0 then 1 else 0
  | d, t + 1, q =>
      ∑ j ∈ Finset.range (d + 1), multichainsPG N j t q * qBinom (N - j) (d - j) q

/-- Number of `t`-multichains in `AG(N, q)` (lattice of affine flats of `𝔽_q^N`, where rank `0`
is `∅` and rank `d ≥ 1` is a `(d - 1)`-dimensional affine subspace) ending at a rank-`d` flat. -/
def multichainsAG (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | d, 0, _ => if d = 0 then 1 else 0
  | 0, _ + 1, _ => 1
  | d + 1, t + 1, q =>
      multichainsAG N 0 t q * (q ^ (N - d) * qBinom N d q) +
      ∑ j ∈ Finset.range (d + 1),
        multichainsAG N (j + 1) t q * qBinom (N - j) (d - j) q

@[simp] lemma multichainsPG_zero_rank (N t q : ℕ) : multichainsPG N 0 t q = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [multichainsPG, ih]

@[simp] lemma multichainsAG_zero_rank (N t q : ℕ) : multichainsAG N 0 t q = 1 := by
  cases t <;> rfl

/-- Exact Eq. (2) multichain count `A(t)` for the affine Gabidulin family `𝒜_{r,q}` (`r ≥ 4`). -/
def evalA_A (r q t : ℕ) : ℤ :=
  let n_a := r - 2
  let N := 2 * n_a
  let m := q ^ n_a
  let h_abs := q ^ (n_a * (n_a + 1))
  let NH := fun d u => multichainsAG n_a d u q
  (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
      (multichainsAG N d t q : ℤ) * (Nat.choose m s : ℤ) * (t : ℤ) ^ s)
  + (multichainsAG N (r - 1) t q : ℤ)
  + (h_abs : ℤ) * ((BAbsOf r NH t : ℤ) - (NH (r - 1) t : ℤ) - (NH (r - 2) t : ℤ) * (t : ℤ))

/-- Exact proper chain count `c_k(\bar{L})` for `𝒜_{r,q}` via binomial inversion. -/
def evalA_c (r q k : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * evalA_A r q t

/-- Exact order-complex `h`-polynomial coefficient `h_j(𝒜_{r,q})`. -/
def evalA_h (r q j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - k) * (Nat.choose (r - 1 - k) (j - k) : ℤ) * evalA_c r q k

/-- Exact Eq. (2) multichain count `A(t)` for the projective Gabidulin family `𝒢_{r,q}` (`r ≥ 4`). -/
def evalG_A (r q t : ℕ) : ℤ :=
  let n_p := r - 1
  let N := 2 * n_p
  let m := q ^ n_p
  let h_abs := q ^ (n_p * n_p)
  let NH := fun d u => multichainsPG n_p d u q
  (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
      (multichainsPG N d t q : ℤ) * (Nat.choose m s : ℤ) * (t : ℤ) ^ s)
  + (multichainsPG N (r - 1) t q : ℤ)
  + (h_abs : ℤ) * ((BAbsOf r NH t : ℤ) - (NH (r - 1) t : ℤ) - (NH (r - 2) t : ℤ) * (t : ℤ))

/-- Exact proper chain count `c_k(\bar{L})` for `𝒢_{r,q}` via binomial inversion. -/
def evalG_c (r q k : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * evalG_A r q t

/-- Exact order-complex `h`-polynomial coefficient `h_j(𝒢_{r,q})`. -/
def evalG_h (r q j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - k) * (Nat.choose (r - 1 - k) (j - k) : ℤ) * evalG_c r q k

lemma evalA_A_zero {r : ℕ} (hr : 3 ≤ r) (q : ℕ) : evalA_A r q 0 = 1 := by
  unfold evalA_A BAbsOf
  have h1 : r - 1 ≠ 0 := by omega
  have h2 : r - 2 ≠ 0 := by omega
  simp only [multichainsAG, h1, h2, ↓reduceIte, Nat.cast_zero, sub_self, mul_zero, add_zero]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs; simp [zero_pow hs]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  · intro d _ hd
    apply Finset.sum_eq_zero; intro s _; simp [hd]
  · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0

lemma evalG_A_zero {r : ℕ} (hr : 3 ≤ r) (q : ℕ) : evalG_A r q 0 = 1 := by
  unfold evalG_A BAbsOf
  have h1 : r - 1 ≠ 0 := by omega
  have h2 : r - 2 ≠ 0 := by omega
  simp only [multichainsPG, h1, h2, ↓reduceIte, Nat.cast_zero, sub_self, mul_zero, add_zero]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs; simp [zero_pow hs]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  · intro d _ hd
    apply Finset.sum_eq_zero; intro s _; simp [hd]
  · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0

end ComputableEvaluators

/-! ### Part 2: All-Rank `r ≥ 11` Asymptotic Disproof via `Polynomial ℚ` -/

section AllRankAsymptotics

/-- Clean degree upper-bound predicate `DegLe P d` (`∀ k > d, P.coeff k = 0`), free of `P ≠ 0` side conditions. -/
def DegLe (P : Polynomial ℚ) (d : ℕ) : Prop :=
  ∀ k, d < k → P.coeff k = 0

lemma degLe_zero (d : ℕ) : DegLe 0 d := fun _ _ => coeff_zero _

lemma degLe_mono {P : Polynomial ℚ} {d₁ d₂ : ℕ} (h : DegLe P d₁) (hle : d₁ ≤ d₂) : DegLe P d₂ :=
  fun k hk => h k (lt_of_le_of_lt hle hk)

lemma degLe_C (c : ℚ) (d : ℕ) : DegLe (C c) d := fun k hk => coeff_C_of_ne_zero (by omega)

lemma degLe_X_pow (n : ℕ) : DegLe (X ^ n) n := fun k hk => by
  rw [coeff_X_pow, if_neg (by omega)]

lemma degLe_add {P Q : Polynomial ℚ} {d : ℕ} (hP : DegLe P d) (hQ : DegLe Q d) :
    DegLe (P + Q) d := fun k hk => by rw [coeff_add, hP k hk, hQ k hk, add_zero]

lemma degLe_sub {P Q : Polynomial ℚ} {d : ℕ} (hP : DegLe P d) (hQ : DegLe Q d) :
    DegLe (P - Q) d := fun k hk => by rw [coeff_sub, hP k hk, hQ k hk, sub_zero]

lemma degLe_smul (c : ℚ) {P : Polynomial ℚ} {d : ℕ} (hP : DegLe P d) :
    DegLe (c • P) d := fun k hk => by rw [coeff_smul, hP k hk, smul_zero]

lemma degLe_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (d : ℕ)
    (hf : ∀ i ∈ s, DegLe (f i) d) : DegLe (∑ i ∈ s, f i) d := fun k hk => by
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => hf i hi k hk

lemma degLe_mul {P Q : Polynomial ℚ} {d₁ d₂ : ℕ} (hP : DegLe P d₁) (hQ : DegLe Q d₂) :
    DegLe (P * Q) (d₁ + d₂) := fun k hk => by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨a, b⟩ hab
  have hsum : a + b = k := Finset.mem_antidiagonal.1 hab
  by_cases ha : d₁ < a
  · rw [hP a ha, zero_mul]
  · rw [hQ b (by omega), mul_zero]

lemma coeff_mul_of_degLe {P Q : Polynomial ℚ} {d₁ d₂ : ℕ} (hP : DegLe P d₁) (hQ : DegLe Q d₂) :
    (P * Q).coeff (d₁ + d₂) = P.coeff d₁ * Q.coeff d₂ := by
  rw [coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro ⟨a, b⟩ hab hne
    have hsum : a + b = d₁ + d₂ := Finset.mem_antidiagonal.1 hab
    by_cases ha : d₁ < a
    · rw [hP a ha, zero_mul]
    · by_cases hb : d₂ < b
      · rw [hQ b hb, mul_zero]
      · exfalso; apply hne; ext <;> dsimp only <;> omega
  · intro hnot; exact (hnot (Finset.mem_antidiagonal.2 rfl)).elim

lemma coeff_mul_sub_one_of_degLe {P Q : Polynomial ℚ} {d₁ d₂ : ℕ}
    (hP : DegLe P d₁) (hQ : DegLe Q d₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (P * Q).coeff (d₁ + d₂ - 1) = P.coeff d₁ * Q.coeff (d₂ - 1) + P.coeff (d₁ - 1) * Q.coeff d₂ := by
  rw [coeff_mul]
  have hpair : ({(d₁, d₂ - 1), (d₁ - 1, d₂)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (d₁ + d₂ - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_antidiagonal.2 (by omega)
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; dsimp only at this; omega)]
  · intro ⟨a, b⟩ hab hnot
    have hsum : a + b = d₁ + d₂ - 1 := Finset.mem_antidiagonal.1 hab
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
    by_cases ha : d₁ < a
    · rw [hP a ha, zero_mul]
    · by_cases hb : d₂ < b
      · rw [hQ b hb, mul_zero]
      · exfalso; omega

lemma degLe_pred_of_coeff_zero {P : Polynomial ℚ} {d : ℕ} (hP : DegLe P d) (h0 : P.coeff d = 0) :
    DegLe P (d - 1) := fun k hk => by
  by_cases hdk : d = k
  · rwa [← hdk]
  · exact hP k (by omega)

/-- Elementary positivity for large `q : ℕ` whenever `DegLe P d` and `0 < P.coeff d`. -/
theorem exists_eval_pos_of_degLe_coeff_pos {P : Polynomial ℚ} {d : ℕ}
    (hP : DegLe P d) (hpos : 0 < P.coeff d) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → 0 < P.eval (q : ℚ) := by
  have hdeg : P.natDegree = d := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]; exact hP
    · exact le_natDegree_of_ne_zero hpos.ne'
  cases d with
  | zero =>
    refine ⟨0, fun q _ => ?_⟩
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_one]
    simpa using hpos
  | succ d' =>
    let M : ℚ := ∑ i ∈ Finset.range (d' + 1), |P.coeff i|
    obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (M / P.coeff (d' + 1))
    refine ⟨max Q₀ 1, fun q hq => ?_⟩
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (le_trans (le_max_right Q₀ 1) hq)
    have hqQ : M / P.coeff (d' + 1) < (q : ℚ) := lt_of_lt_of_le hQ₀ (by exact_mod_cast (le_trans (le_max_left Q₀ 1) hq))
    have hq_pos : (0 : ℚ) < (q : ℚ) := lt_of_lt_of_le zero_lt_one hq1
    have hMq : M < P.coeff (d' + 1) * (q : ℚ) := by
      have := (div_lt_iff₀ hpos).1 hqQ
      linarith
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ]
    have hlower : - (M * (q : ℚ) ^ d') ≤ ∑ i ∈ Finset.range (d' + 1), P.coeff i * (q : ℚ) ^ i := by
      rw [neg_le, ← Finset.sum_neg_distrib]
      calc ∑ i ∈ Finset.range (d' + 1), -(P.coeff i * (q : ℚ) ^ i)
          ≤ ∑ i ∈ Finset.range (d' + 1), |P.coeff i| * (q : ℚ) ^ d' := by
            apply Finset.sum_le_sum; intro i hi
            have hi_le : i ≤ d' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hpow_le : (q : ℚ) ^ i ≤ (q : ℚ) ^ d' := pow_le_pow_right₀ hq1 hi_le
            have hpow_nn : (0 : ℚ) ≤ (q : ℚ) ^ i := pow_nonneg hq_pos.le i
            calc -(P.coeff i * (q : ℚ) ^ i)
                = (-P.coeff i) * (q : ℚ) ^ i := by ring
              _ ≤ |P.coeff i| * (q : ℚ) ^ i := mul_le_mul_of_nonneg_right (neg_le_abs _) hpow_nn
              _ ≤ |P.coeff i| * (q : ℚ) ^ d' := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ = M * (q : ℚ) ^ d' := by rw [← Finset.sum_mul]
    have hpow_pos : (0 : ℚ) < (q : ℚ) ^ d' := pow_pos hq_pos d'
    have hlead : M * (q : ℚ) ^ d' < P.coeff (d' + 1) * (q : ℚ) ^ (d' + 1) := by
      rw [pow_succ]
      calc M * (q : ℚ) ^ d'
          < (P.coeff (d' + 1) * (q : ℚ)) * (q : ℚ) ^ d' := mul_lt_mul_of_pos_right hMq hpow_pos
        _ = P.coeff (d' + 1) * ((q : ℚ) ^ d' * (q : ℚ)) := by ring
    linarith

/-! #### Exact `Polynomial ℚ` Models of `qBinom`, `strictPG`, `strictAG`, `evalG`, and `evalA` -/

/-- Exact `q`-binomial polynomial `[n, k]_X ∈ ℚ[X]`. -/
noncomputable def qBinomPoly : ℕ → ℕ → Polynomial ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => X ^ (k + 1) * qBinomPoly n (k + 1) + qBinomPoly n k

lemma eval_qBinomPoly (n k q : ℕ) : (qBinomPoly n k).eval (q : ℚ) = (qBinom n k q : ℚ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinomPoly, qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinomPoly, qBinom]
    | succ k' => simp [qBinomPoly, qBinom, ih]

lemma qBinomPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinomPoly n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => simp [qBinomPoly, ih (by omega : n < k' + 1), ih (by omega : n < k')]

@[simp] lemma qBinomPoly_self (n : ℕ) : qBinomPoly n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qBinomPoly, qBinomPoly_eq_zero_of_lt (Nat.lt_succ_self n), ih]

lemma degLe_qBinomPoly (n k : ℕ) : DegLe (qBinomPoly n k) (k * (n - k)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [qBinomPoly] using degLe_C (1 : ℚ) 0
    | succ _ => simpa [qBinomPoly] using degLe_zero 0
  | succ n ih =>
    cases k with
    | zero => simpa [qBinomPoly] using degLe_C (1 : ℚ) 0
    | succ k' =>
      by_cases hle : k' + 1 ≤ n + 1
      · simp only [qBinomPoly]
        apply degLe_add
        · by_cases hlt : n < k' + 1
          · rw [qBinomPoly_eq_zero_of_lt hlt, mul_zero]; exact degLe_zero _
          · have h1 := degLe_mul (degLe_X_pow (k' + 1)) (ih (k' + 1))
            exact degLe_mono h1 (by
              have hle' : k' + 1 ≤ n := by omega
              have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
              rw [hsub]; nlinarith)
        · exact degLe_mono (ih k') (by
            have hsub : n + 1 - (k' + 1) = n - k' := by omega
            rw [hsub]; nlinarith)
      · rw [qBinomPoly_eq_zero_of_lt (by omega)]; exact degLe_zero _

lemma coeff_top_qBinomPoly {n k : ℕ} (hk : k ≤ n) :
    (qBinomPoly n k).coeff (k * (n - k)) = 1 := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [qBinomPoly]
  | succ n ih =>
    cases k with
    | zero => simp [qBinomPoly]
    | succ k' =>
      by_cases heq : k' + 1 = n + 1
      · rw [heq, Nat.sub_self, mul_zero, qBinomPoly_self]; simp
      · have hle : k' + 1 ≤ n := by omega
        simp only [qBinomPoly, coeff_add]
        have h1 : (X ^ (k' + 1) * qBinomPoly n (k' + 1)).coeff ((k' + 1) * (n + 1 - (k' + 1))) = 1 := by
          have hexp : (k' + 1) * (n + 1 - (k' + 1)) = (k' + 1) * (n - (k' + 1)) + (k' + 1) := by
            have : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
            rw [this]; ring
          rw [hexp, coeff_X_pow_mul, ih hle]
        have h2 : (qBinomPoly n k').coeff ((k' + 1) * (n + 1 - (k' + 1))) = 0 := by
          apply degLe_qBinomPoly n k'
          have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
          have hpos : 1 ≤ n - k' := by omega
          rw [hsub1]; nlinarith
        rw [h1, h2, add_zero]

lemma coeff_sub_one_qBinomPoly {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (qBinomPoly n k).coeff (k * (n - k) - 1) = 1 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [qBinomPoly, coeff_add]
      by_cases hkn' : k' + 1 = n
      · -- `n = k' + 1`: `X^{k'+1} * 1 + qBinomPoly (k'+1) k'`
        rw [← hkn', qBinomPoly_self, mul_one]
        have heq1 : (k' + 1) * (k' + 1 + 1 - (k' + 1)) - 1 = k' := by
          rw [show k' + 1 + 1 - (k' + 1) = 1 by omega, mul_one]; omega
        rw [heq1, coeff_X_pow, if_neg (by omega), zero_add]
        have htop := coeff_top_qBinomPoly (n := k' + 1) (k := k') (by omega)
        simpa [show k' * (k' + 1 - k') = k' by rw [show k' + 1 - k' = 1 by omega, mul_one]] using htop
      · -- `k' + 1 < n`: first term contributes `1` by IH, second term has strictly smaller degree!
        have hle2 : k' + 2 ≤ n := by omega
        have hsub : (k' + 1) * (n + 1 - (k' + 1)) - 1 = ((k' + 1) * (n - (k' + 1)) - 1) + (k' + 1) := by
          have h1 : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
          have hpos : 1 ≤ (k' + 1) * (n - (k' + 1)) := by
            have : 1 ≤ n - (k' + 1) := by omega
            nlinarith
          rw [h1, mul_add, mul_one]; omega
        have h1 : (X ^ (k' + 1) * qBinomPoly n (k' + 1)).coeff ((k' + 1) * (n + 1 - (k' + 1)) - 1) = 1 := by
          rw [hsub, coeff_X_pow_mul, ih (by omega) hle2]
        have h2 : (qBinomPoly n k').coeff ((k' + 1) * (n + 1 - (k' + 1)) - 1) = 0 := by
          apply degLe_qBinomPoly n k'
          have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
          have hpos2 : 2 ≤ n - k' := by omega
          rw [hsub1]
          have hmul : (k' + 1) * (n - k') = k' * (n - k') + (n - k') := by ring
          omega
        rw [h1, h2, add_zero]

/-- Double cancellation for projective `(r - 2, 1)` Type I flats (`n ≥ 3`):
`X^n * [2n, n - 1]_X - X^(n^2) * [n, n - 1]_X` has degree `≤ n^2 + n - 3`! -/
lemma degLe_proj_double_cancel {n : ℕ} (hn : 3 ≤ n) :
    DegLe (X ^ n * qBinomPoly (2 * n) (n - 1) - X ^ (n * n) * qBinomPoly n (n - 1))
      (n * n + n - 3) := by
  set P := X ^ n * qBinomPoly (2 * n) (n - 1)
  set Q := X ^ (n * n) * qBinomPoly n (n - 1)
  have hdegP : DegLe P (n * n + n - 1) := by
    have h := degLe_mul (degLe_X_pow n) (degLe_qBinomPoly (2 * n) (n - 1))
    have heq : n + (n - 1) * (2 * n - (n - 1)) = n * n + n - 1 := by
      have h1 : 2 * n - (n - 1) = n + 1 := by omega
      rw [h1]; zify [show 1 ≤ n by omega, show 1 ≤ n * n + n by nlinarith]; ring
    exact heq ▸ h
  have hdegQ : DegLe Q (n * n + n - 1) := by
    have h := degLe_mul (degLe_X_pow (n * n)) (degLe_qBinomPoly n (n - 1))
    have heq : n * n + (n - 1) * (n - (n - 1)) = n * n + n - 1 := by
      have h1 : n - (n - 1) = 1 := by omega
      rw [h1]; omega
    exact heq ▸ h
  have hD : DegLe (P - Q) (n * n + n - 1) := degLe_sub hdegP hdegQ
  have hc0 : (P - Q).coeff (n * n + n - 1) = 0 := by
    rw [coeff_sub]
    have hP0 : P.coeff (n * n + n - 1) = 1 := by
      have heq : n * n + n - 1 = (n - 1) * (2 * n - (n - 1)) + n := by
        have h1 : 2 * n - (n - 1) = n + 1 := by omega
        rw [h1]; zify [show 1 ≤ n by omega, show 1 ≤ n * n + n by nlinarith]; ring
      dsimp only [P]
      rw [heq, coeff_X_pow_mul, coeff_top_qBinomPoly (by omega)]
    have hQ0 : Q.coeff (n * n + n - 1) = 1 := by
      have heq : n * n + n - 1 = (n - 1) * (n - (n - 1)) + n * n := by
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1]; omega
      dsimp only [Q]
      rw [heq, coeff_X_pow_mul, coeff_top_qBinomPoly (by omega)]
    rw [hP0, hQ0, sub_self]
  have hc1 : (P - Q).coeff (n * n + n - 2) = 0 := by
    rw [coeff_sub]
    have hP1 : P.coeff (n * n + n - 2) = 1 := by
      have heq : n * n + n - 2 = ((n - 1) * (2 * n - (n - 1)) - 1) + n := by
        have h1 : 2 * n - (n - 1) = n + 1 := by omega
        have hnm1 : 1 ≤ n - 1 := by omega
        have h2 : 1 ≤ (n - 1) * (n + 1) := by nlinarith
        have h3 : 2 ≤ n * n + n := by nlinarith
        rw [h1]; zify [show 1 ≤ n by omega, h2, h3]; ring
      dsimp only [P]
      rw [heq, coeff_X_pow_mul, coeff_sub_one_qBinomPoly (by omega) (by omega)]
    have hQ1 : Q.coeff (n * n + n - 2) = 1 := by
      have heq : n * n + n - 2 = ((n - 1) * (n - (n - 1)) - 1) + n * n := by
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1]; omega
      dsimp only [Q]
      rw [heq, coeff_X_pow_mul, coeff_sub_one_qBinomPoly (by omega) (by omega)]
    rw [hP1, hQ1, sub_self]
  have h1 := degLe_pred_of_coeff_zero hD hc0
  rw [show n * n + n - 1 - 1 = n * n + n - 2 by omega] at h1
  have h2 := degLe_pred_of_coeff_zero h1 hc1
  rwa [show n * n + n - 2 - 1 = n * n + n - 3 by omega] at h2

/-- Double cancellation for affine `(r - 2, 1)` Type I flats (`n_a ≥ 2`):
`X^{n_a} * (X^{n_a + 1} * [2n_a, n_a - 1]_X) - X^{n_a(n_a+1)} * (X * [n_a, n_a - 1]_X)`
has degree `≤ n_a^2 + 2 n_a - 2`! -/
lemma degLe_aff_double_cancel {n : ℕ} (hn : 2 ≤ n) :
    DegLe (X ^ n * (X ^ (n + 1) * qBinomPoly (2 * n) (n - 1)) -
           X ^ (n * (n + 1)) * (X ^ 1 * qBinomPoly n (n - 1)))
      (n * n + 2 * n - 2) := by
  have hP_rw : X ^ n * (X ^ (n + 1) * qBinomPoly (2 * n) (n - 1)) =
      X ^ (2 * n + 1) * qBinomPoly (2 * n) (n - 1) := by
    rw [← mul_assoc, ← pow_add, show n + (n + 1) = 2 * n + 1 by omega]
  have hQ_rw : X ^ (n * (n + 1)) * (X ^ 1 * qBinomPoly n (n - 1)) =
      X ^ (n * n + n + 1) * qBinomPoly n (n - 1) := by
    rw [← mul_assoc, ← pow_add, show n * (n + 1) + 1 = n * n + n + 1 by ring]
  rw [hP_rw, hQ_rw]
  set P := X ^ (2 * n + 1) * qBinomPoly (2 * n) (n - 1)
  set Q := X ^ (n * n + n + 1) * qBinomPoly n (n - 1)
  have hdegP : DegLe P (n * n + 2 * n) := by
    have h := degLe_mul (degLe_X_pow (2 * n + 1)) (degLe_qBinomPoly (2 * n) (n - 1))
    have heq : 2 * n + 1 + (n - 1) * (2 * n - (n - 1)) = n * n + 2 * n := by
      have h1 : 2 * n - (n - 1) = n + 1 := by omega
      rw [h1]; zify [show 1 ≤ n by omega]; ring
    exact heq ▸ h
  have hdegQ : DegLe Q (n * n + 2 * n) := by
    have h := degLe_mul (degLe_X_pow (n * n + n + 1)) (degLe_qBinomPoly n (n - 1))
    have heq : n * n + n + 1 + (n - 1) * (n - (n - 1)) = n * n + 2 * n := by
      have h1 : n - (n - 1) = 1 := by omega
      rw [h1]; omega
    exact heq ▸ h
  have hD : DegLe (P - Q) (n * n + 2 * n) := degLe_sub hdegP hdegQ
  have hc0 : (P - Q).coeff (n * n + 2 * n) = 0 := by
    rw [coeff_sub]
    have hP0 : P.coeff (n * n + 2 * n) = 1 := by
      have heq : n * n + 2 * n = (n - 1) * (2 * n - (n - 1)) + (2 * n + 1) := by
        have h1 : 2 * n - (n - 1) = n + 1 := by omega
        rw [h1]; zify [show 1 ≤ n by omega]; ring
      dsimp only [P]
      rw [heq, coeff_X_pow_mul, coeff_top_qBinomPoly (by omega)]
    have hQ0 : Q.coeff (n * n + 2 * n) = 1 := by
      have heq : n * n + 2 * n = (n - 1) * (n - (n - 1)) + (n * n + n + 1) := by
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1]; omega
      dsimp only [Q]
      rw [heq, coeff_X_pow_mul, coeff_top_qBinomPoly (by omega)]
    rw [hP0, hQ0, sub_self]
  have hc1 : (P - Q).coeff (n * n + 2 * n - 1) = 0 := by
    rw [coeff_sub]
    have hP1 : P.coeff (n * n + 2 * n - 1) = 1 := by
      have heq : n * n + 2 * n - 1 = ((n - 1) * (2 * n - (n - 1)) - 1) + (2 * n + 1) := by
        have h1 : 2 * n - (n - 1) = n + 1 := by omega
        have hnm1 : 1 ≤ n - 1 := by omega
        have h2 : 1 ≤ (n - 1) * (n + 1) := by nlinarith
        have h3 : 1 ≤ n * n + 2 * n := by nlinarith
        rw [h1]; zify [show 1 ≤ n by omega, h2, h3]; ring
      dsimp only [P]
      rw [heq, coeff_X_pow_mul, coeff_sub_one_qBinomPoly (by omega) (by omega)]
    have hQ1 : Q.coeff (n * n + 2 * n - 1) = 1 := by
      have heq : n * n + 2 * n - 1 = ((n - 1) * (n - (n - 1)) - 1) + (n * n + n + 1) := by
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1]; omega
      dsimp only [Q]
      rw [heq, coeff_X_pow_mul, coeff_sub_one_qBinomPoly (by omega) (by omega)]
    rw [hP1, hQ1, sub_self]
  have h1 := degLe_pred_of_coeff_zero hD hc0
  have h2 := degLe_pred_of_coeff_zero h1 hc1
  rwa [show n * n + 2 * n - 1 - 1 = n * n + 2 * n - 2 by omega] at h2

/-- Combinatorial finite-difference coefficient `G(a, s, k) = ∑_{t=0}^k (-1)^{k-t} C(k, t) C(t, a) t^s`. -/
def GDiff (a s k : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ) * (Nat.choose t a : ℚ) * (t : ℚ) ^ s

lemma GDiff_eq_zero_of_lt {a s k : ℕ} (h : k < a) : GDiff a s k = 0 := by
  unfold GDiff
  apply Finset.sum_eq_zero; intro t ht
  have hta : t < a := by have := Finset.mem_range.1 ht; omega
  rw [Nat.choose_eq_zero_of_lt hta]; simp

lemma GDiff_self (a s : ℕ) : GDiff a s a = (a : ℚ) ^ s := by
  unfold GDiff
  rw [Finset.sum_eq_single a]
  · simp
  · intro t ht hne
    have hta : t < a := by have := Finset.mem_range.1 ht; omega
    rw [Nat.choose_eq_zero_of_lt hta]; simp
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self a)) hnot

lemma GDiff_succ (a s : ℕ) : GDiff a s (a + 1) = ((a + 1 : ℕ) : ℚ) * (((a + 1 : ℕ) : ℚ) ^ s - (a : ℚ) ^ s) := by
  unfold GDiff
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : ∑ t ∈ Finset.range a,
      (-1 : ℚ) ^ (a + 1 - t) * (Nat.choose (a + 1) t : ℚ) * (Nat.choose t a : ℚ) * (t : ℚ) ^ s = 0 := by
    apply Finset.sum_eq_zero; intro t ht
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 ht)]; simp
  rw [hrest, zero_add]
  have hch : Nat.choose (a + 1) a = a + 1 := Nat.choose_succ_self_right a
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
    show a + 1 - a = 1 by omega, pow_one, hch]
  ring

lemma GDiff_zero_right (a k : ℕ) : GDiff a 0 k = if a = k then 1 else 0 := by
  by_cases hak : a = k
  · subst hak; rw [if_pos rfl, GDiff_self, pow_zero]
  · rw [if_neg hak]
    by_cases hlt : k < a
    · exact GDiff_eq_zero_of_lt hlt
    · have hal : a < k := by omega
      unfold GDiff
      simp only [pow_zero, mul_one]
      have hfilt : (Finset.range (k + 1)).filter (fun t => a ≤ t) = Finset.Icc a k := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← Finset.sum_subset (Finset.filter_subset (fun t => a ≤ t) (Finset.range (k + 1)))]
      · rw [hfilt]
        have hre : Finset.Icc a k = (Finset.range (k - a + 1)).image (fun u => a + u) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨t - a, by omega, by omega⟩, fun ⟨u, hu, hut⟩ => by omega⟩
        rw [hre, Finset.sum_image (fun x _ y _ h => Nat.add_left_cancel h)]
        have hterm : ∀ u ∈ Finset.range (k - a + 1),
            (-1 : ℚ) ^ (k - (a + u)) * (Nat.choose k (a + u) : ℚ) * (Nat.choose (a + u) a : ℚ) =
            (Nat.choose k a : ℚ) * ((-1 : ℚ) ^ (k - a) * ((-1 : ℚ) ^ u * (Nat.choose (k - a) u : ℚ))) := by
          intro u hu
          have hu_le : u ≤ k - a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
          have hch : Nat.choose k (a + u) * Nat.choose (a + u) a = Nat.choose k a * Nat.choose (k - a) u := by
            have h2 := Nat.choose_mul (n := k) (k := a + u) (s := a) (by omega)
            rwa [show a + u - a = u by omega] at h2
          have hchq : (Nat.choose k (a + u) : ℚ) * (Nat.choose (a + u) a : ℚ) =
              (Nat.choose k a : ℚ) * (Nat.choose (k - a) u : ℚ) := by exact_mod_cast hch
          have hsign : (-1 : ℚ) ^ (k - (a + u)) = (-1 : ℚ) ^ (k - a) * (-1 : ℚ) ^ u := by
            have h1 : (-1 : ℚ) ^ (k - (a + u)) * (-1 : ℚ) ^ u = (-1 : ℚ) ^ (k - a) := by
              rw [← pow_add, show k - (a + u) + u = k - a by omega]
            have hsq : (-1 : ℚ) ^ u * (-1 : ℚ) ^ u = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc (-1 : ℚ) ^ (k - (a + u))
                = (-1 : ℚ) ^ (k - (a + u)) * ((-1 : ℚ) ^ u * (-1 : ℚ) ^ u) := by rw [hsq, mul_one]
              _ = ((-1 : ℚ) ^ (k - (a + u)) * (-1 : ℚ) ^ u) * (-1 : ℚ) ^ u := by ring
              _ = (-1 : ℚ) ^ (k - a) * (-1 : ℚ) ^ u := by rw [h1]
          calc (-1 : ℚ) ^ (k - (a + u)) * (Nat.choose k (a + u) : ℚ) * (Nat.choose (a + u) a : ℚ)
              = (-1 : ℚ) ^ (k - (a + u)) * ((Nat.choose k (a + u) : ℚ) * (Nat.choose (a + u) a : ℚ)) := by ring
            _ = ((-1 : ℚ) ^ (k - a) * (-1 : ℚ) ^ u) * ((Nat.choose k a : ℚ) * (Nat.choose (k - a) u : ℚ)) := by
                rw [hsign, hchq]
            _ = (Nat.choose k a : ℚ) * ((-1 : ℚ) ^ (k - a) * ((-1 : ℚ) ^ u * (Nat.choose (k - a) u : ℚ))) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
        have haltz := Int.alternating_sum_range_choose_of_ne (n := k - a) (by omega)
        have haltq : ∑ u ∈ Finset.range (k - a + 1), (-1 : ℚ) ^ u * (Nat.choose (k - a) u : ℚ) = 0 := by
          exact_mod_cast haltz
        rw [haltq, mul_zero, mul_zero]
      · intro t ht hnot
        simp only [Finset.mem_filter, ht, true_and, not_le] at hnot
        rw [Nat.choose_eq_zero_of_lt hnot]; simp

/-- Finite-difference shift identity: `Δ^k (∑_{u < t} g(u)) = Δ^{k-1} g` for `k ≥ 1`. -/
lemma delta_sum_lt (g : ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ) * (∑ u ∈ Finset.range t, g u) =
      ∑ u ∈ Finset.range k, (-1 : ℚ) ^ (k - 1 - u) * (Nat.choose (k - 1) u : ℚ) * g u := by
  have hswap :
      (∑ t ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ) * (∑ u ∈ Finset.range t, g u)) =
      ∑ u ∈ Finset.range k, (∑ t ∈ Finset.Icc (u + 1) k, (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ)) * g u := by
    have h1 : ∀ t ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ) * (∑ u ∈ Finset.range t, g u) =
        ∑ u ∈ Finset.range k, if u < t then (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ) * g u else 0 := by
      intro t ht
      have htk : t ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.range k).filter (· < t) = Finset.range t := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u hu
    have huk : u < k := Finset.mem_range.1 hu
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hfilt : (Finset.range (k + 1)).filter (fun t => u < t) = Finset.Icc (u + 1) k := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
  rw [hswap]
  apply Finset.sum_congr rfl; intro u hu
  have huk : u < k := Finset.mem_range.1 hu
  congr 1
  -- Telescoping via Pascal: `(-1)^{k-t} C(k, t) = (-1)^{k-t} C(k-1, t-1) - (-1)^{k-1-t} C(k-1, t)`
  have htele : ∀ m ≤ k,
      ∑ t ∈ Finset.Icc (k - m) k, (-1 : ℚ) ^ (k - t) * (Nat.choose k t : ℚ) =
        if m = 0 then 1 else if m = k then 0 else (-1 : ℚ) ^ m * (Nat.choose (k - 1) (k - m - 1) : ℚ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc (k - (m + 1)) k = insert (k - (m + 1)) (Finset.Icc (k - m) k) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k - (m + 1) ∉ Finset.Icc (k - m) k := by simp; omega
      rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, show k - (0 + 1) = k - 1 by omega, show k - (k - 1) = 1 by omega, pow_one]
        by_cases hk1 : 1 = k
        · rw [if_pos hk1, ← hk1]; simp
        · rw [if_neg hk1]
          have hch : Nat.choose k (k - 1) = k := by
            have := Nat.choose_succ_self_right (k - 1); rwa [show k - 1 + 1 = k by omega] at this
          have hch2 : Nat.choose (k - 1) (k - 1 - 1) = k - 1 := by
            have := Nat.choose_succ_self_right (k - 2); rwa [show k - 2 + 1 = k - 1 by omega] at this
          rw [hch, hch2]; push_cast [show 1 ≤ k by omega]; ring
      · rw [if_neg hm0, if_neg (by omega : m ≠ k), if_neg (Nat.succ_ne_zero m)]
        by_cases hmk : m + 1 = k
        · rw [if_pos hmk, ← hmk, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
              show m + 1 - m - 1 = 0 by omega, Nat.choose_zero_right, Nat.cast_one, mul_one,
              Nat.sub_zero, pow_succ]
          ring
        · rw [if_neg hmk]
          have hpas : Nat.choose k (k - (m + 1)) =
              Nat.choose (k - 1) (k - (m + 1) - 1) + Nat.choose (k - 1) (k - (m + 1)) := by
            have := Nat.choose_succ_succ (k - 1) (k - (m + 1) - 1)
            simp only [Nat.succ_eq_add_one] at this
            rw [show k - 1 + 1 = k by omega, show k - (m + 1) - 1 + 1 = k - (m + 1) by omega] at this
            rw [this, add_comm]
          rw [show k - (k - (m + 1)) = m + 1 by omega, show k - m - 1 = k - (m + 1) by omega,
              hpas, Nat.cast_add, pow_succ]
          ring
  have ht := htele (k - (u + 1)) (by omega)
  rw [show k - (k - (u + 1)) = u + 1 by omega] at ht
  rw [ht]
  split_ifs with h0 hk'
  · have hu_eq : u = k - 1 := by omega
    subst hu_eq; simp
  · omega
  · rw [show k - (u + 1) = k - 1 - u by omega, show u + 1 - 1 = u by omega]

/-- Binomial polynomial `C(X^e, s) ∈ ℚ[X]`. -/
noncomputable def choosePowPoly (e s : ℕ) : Polynomial ℚ :=
  ((Nat.factorial s : ℚ)⁻¹) • (∏ i ∈ Finset.range s, (X ^ e - C (i : ℚ)))

lemma eval_choosePowPoly (e s q : ℕ) :
    (choosePowPoly e s).eval (q : ℚ) = (Nat.choose (q ^ e) s : ℚ) := by
  unfold choosePowPoly
  rw [eval_smul, smul_eq_mul, eval_prod]
  have hprod : (∏ i ∈ Finset.range s, (X ^ e - C (i : ℚ)).eval (q : ℚ)) =
      (Nat.descFactorial (q ^ e) s : ℚ) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      by_cases hle : s ≤ q ^ e
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow]; ring
      · have h1 : Nat.descFactorial (q ^ e) (s + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
        have h2 : Nat.descFactorial (q ^ e) s = 0 := by
          by_cases hlt : q ^ e < s
          · exact Nat.descFactorial_eq_zero_iff_lt.2 hlt
          · omega
        rw [h1, h2]; simp
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s))]

lemma degLe_choosePowPoly (e s : ℕ) : DegLe (choosePowPoly e s) (e * s) := by
  unfold choosePowPoly
  apply degLe_smul
  induction s with
  | zero => simpa using degLe_C (1 : ℚ) 0
  | succ s ih =>
    rw [Finset.prod_range_succ, show e * (s + 1) = e * s + e by ring]
    exact degLe_mul ih (degLe_sub (degLe_X_pow e) (degLe_C _ e))

lemma coeff_top_choosePowPoly {e : ℕ} (he : 1 ≤ e) (s : ℕ) :
    (choosePowPoly e s).coeff (e * s) = (Nat.factorial s : ℚ)⁻¹ := by
  unfold choosePowPoly
  rw [coeff_smul, smul_eq_mul]
  suffices h : (∏ i ∈ Finset.range s, (X ^ e - C (i : ℚ))).coeff (e * s) = 1 by rw [h, mul_one]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, show e * (s + 1) = e * s + e by ring]
    have hdeg1 : DegLe (∏ i ∈ Finset.range s, (X ^ e - C (i : ℚ))) (e * s) := by
      have := degLe_choosePowPoly e s
      unfold choosePowPoly at this
      intro k hk
      have h0 := this k hk
      rw [coeff_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)))
    have hdeg2 : DegLe (X ^ e - C (s : ℚ)) e := degLe_sub (degLe_X_pow e) (degLe_C _ e)
    rw [coeff_mul_of_degLe hdeg1 hdeg2, ih, coeff_sub, coeff_X_pow_self, coeff_C_of_ne_zero (by omega), sub_zero, mul_one]

/-- Strict `a`-chain polynomial `F_PG(N, d, a)` in `ℚ[X]` (chains `0 < F_1 < ... < F_a`, `rk F_a = d`). -/
noncomputable def strictPGPoly (N : ℕ) : ℕ → ℕ → Polynomial ℚ
  | d, 0 => if d = 0 then 1 else 0
  | d, a + 1 => ∑ j ∈ Finset.range d, strictPGPoly N j a * qBinomPoly (N - j) (d - j)

/-- Strict `a`-chain polynomial `F_AG(N, d, a)` in `ℚ[X]` (chains `0 < F_1 < ... < F_a`, `rk F_a = d`). -/
noncomputable def strictAGPoly (N : ℕ) : ℕ → ℕ → Polynomial ℚ
  | d, 0 => if d = 0 then 1 else 0
  | 0, _ + 1 => 0
  | d + 1, a + 1 =>
      strictAGPoly N 0 a * (X ^ (N - d) * qBinomPoly N d) +
      ∑ j ∈ Finset.range d, strictAGPoly N (j + 1) a * qBinomPoly (N - j) (d - j)

lemma strictPGPoly_eq_zero_of_lt (N : ℕ) {d a : ℕ} (h : d < a) : strictPGPoly N d a = 0 := by
  induction a generalizing d with
  | zero => omega
  | succ a ih =>
    simp only [strictPGPoly]
    apply Finset.sum_eq_zero; intro j hj
    rw [ih (by have := Finset.mem_range.1 hj; omega), zero_mul]

lemma strictAGPoly_eq_zero_of_lt (N : ℕ) {d a : ℕ} (h : d < a) : strictAGPoly N d a = 0 := by
  induction a generalizing d with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [strictAGPoly]
      have h0 : strictAGPoly N 0 a = 0 := by
        cases a with
        | zero => omega
        | succ _ => rfl
      rw [h0, zero_mul, zero_add]
      apply Finset.sum_eq_zero; intro j hj
      rw [ih (by have := Finset.mem_range.1 hj; omega), zero_mul]

/-- Exact multichain-to-strict-chain decomposition for `PG`:
`(multichainsPG N d t q : ℚ) = ∑_{a=0}^d C(t, a) * (strictPGPoly N d a).eval q`. -/
lemma multichainsPG_eq_sum_strictPGPoly (N d t q : ℕ) :
    (multichainsPG N d t q : ℚ) =
      ∑ a ∈ Finset.range (d + 1), (Nat.choose t a : ℚ) * (strictPGPoly N d a).eval (q : ℚ) := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [multichainsPG, strictPGPoly]
    | succ d' =>
      simp only [multichainsPG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_zero]
      symm; apply Finset.sum_eq_zero; intro a _
      cases a with
      | zero => simp [strictPGPoly]
      | succ a' => simp [Nat.choose_zero_succ]
  | succ t ih =>
    simp only [multichainsPG, Nat.cast_sum, Nat.cast_mul]
    rw [Finset.sum_range_succ, Nat.sub_self, qBinom_zero_right, Nat.cast_one, mul_one, ih d]
    have htail :
        (∑ j ∈ Finset.range d, (multichainsPG N j t q : ℚ) * (qBinom (N - j) (d - j) q : ℚ)) =
        ∑ a ∈ Finset.range d, (Nat.choose t a : ℚ) * (strictPGPoly N d (a + 1)).eval (q : ℚ) := by
      have hsub : ∀ j ∈ Finset.range d,
          (multichainsPG N j t q : ℚ) * (qBinom (N - j) (d - j) q : ℚ) =
          ∑ a ∈ Finset.range d, (Nat.choose t a : ℚ) *
            ((strictPGPoly N j a).eval (q : ℚ) * (qBinomPoly (N - j) (d - j)).eval (q : ℚ)) := by
        intro j hj
        have hjd : j < d := Finset.mem_range.1 hj
        rw [ih j, ← eval_qBinomPoly, Finset.sum_mul]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ d))]
        · apply Finset.sum_congr rfl; intro a _; ring
        · intro a ha hnot
          have hja : j < a := by simp only [Finset.mem_range] at ha hnot; omega
          rw [strictPGPoly_eq_zero_of_lt N hja, eval_zero, zero_mul, mul_zero]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.mul_sum]
      congr 1
      simp only [strictPGPoly, eval_finsetSum, eval_mul]
    rw [htail]
    cases d with
    | zero => simp [strictPGPoly]
    | succ d' =>
      rw [Finset.sum_range_succ' (fun a => (Nat.choose (t + 1) a : ℚ) * (strictPGPoly N (d' + 1) a).eval (q : ℚ))]
      rw [Finset.sum_range_succ' (fun a => (Nat.choose t a : ℚ) * (strictPGPoly N (d' + 1) a).eval (q : ℚ))]
      have h0 : strictPGPoly N (d' + 1) 0 = 0 := by simp [strictPGPoly]
      simp only [h0, eval_zero, mul_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Exact multichain-to-strict-chain decomposition for `AG`:
`(multichainsAG N d t q : ℚ) = ∑_{a=0}^d C(t, a) * (strictAGPoly N d a).eval q`. -/
lemma multichainsAG_eq_sum_strictAGPoly (N d t q : ℕ) :
    (multichainsAG N d t q : ℚ) =
      ∑ a ∈ Finset.range (d + 1), (Nat.choose t a : ℚ) * (strictAGPoly N d a).eval (q : ℚ) := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [multichainsAG, strictAGPoly]
    | succ d' =>
      simp only [multichainsAG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_zero]
      symm; apply Finset.sum_eq_zero; intro a _
      cases a with
      | zero => simp [strictAGPoly]
      | succ a' => simp [Nat.choose_zero_succ]
  | succ t ih =>
    cases d with
    | zero => simp [multichainsAG, strictAGPoly]
    | succ d' =>
      simp only [multichainsAG, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
      rw [Finset.sum_range_succ, Nat.sub_self, qBinom_zero_right, Nat.cast_one, mul_one, ih (d' + 1)]
      have h0 : (multichainsAG N 0 t q : ℚ) * ((q : ℚ) ^ (N - d') * (qBinom N d' q : ℚ)) =
          ∑ a ∈ Finset.range (d' + 1), (Nat.choose t a : ℚ) *
            ((strictAGPoly N 0 a).eval (q : ℚ) * (X ^ (N - d') * qBinomPoly N d').eval (q : ℚ)) := by
        rw [Finset.sum_eq_single 0]
        · simp [strictAGPoly, eval_qBinomPoly]
        · intro a _ ha
          cases a with | zero => exact absurd rfl ha | succ _ => simp [strictAGPoly]
        · intro hnot; exact absurd (Finset.mem_range.2 (Nat.succ_pos d')) hnot
      have htail :
          (∑ j ∈ Finset.range d', (multichainsAG N (j + 1) t q : ℚ) * (qBinom (N - j) (d' - j) q : ℚ)) =
          ∑ a ∈ Finset.range (d' + 1), (Nat.choose t a : ℚ) *
            ∑ j ∈ Finset.range d', (strictAGPoly N (j + 1) a).eval (q : ℚ) *
              (qBinomPoly (N - j) (d' - j)).eval (q : ℚ) := by
        have hsub : ∀ j ∈ Finset.range d',
            (multichainsAG N (j + 1) t q : ℚ) * (qBinom (N - j) (d' - j) q : ℚ) =
            ∑ a ∈ Finset.range (d' + 1), (Nat.choose t a : ℚ) *
              ((strictAGPoly N (j + 1) a).eval (q : ℚ) * (qBinomPoly (N - j) (d' - j)).eval (q : ℚ)) := by
          intro j hj
          have hjd : j < d' := Finset.mem_range.1 hj
          rw [ih (j + 1), ← eval_qBinomPoly, Finset.sum_mul]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 + 1 ≤ d' + 1))]
          · apply Finset.sum_congr rfl; intro a _; ring
          · intro a ha hnot
            have hja : j + 1 < a := by simp only [Finset.mem_range] at ha hnot; omega
            rw [strictAGPoly_eq_zero_of_lt N hja, eval_zero, zero_mul, mul_zero]
        rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.mul_sum]
      rw [h0, htail, ← add_assoc, ← Finset.sum_add_distrib]
      have hcomb :
          (∑ a ∈ Finset.range (d' + 1),
            ((Nat.choose t a : ℚ) * ((strictAGPoly N 0 a).eval (q : ℚ) * (X ^ (N - d') * qBinomPoly N d').eval (q : ℚ)) +
             (Nat.choose t a : ℚ) * ∑ j ∈ Finset.range d', (strictAGPoly N (j + 1) a).eval (q : ℚ) *
               (qBinomPoly (N - j) (d' - j)).eval (q : ℚ))) =
          ∑ a ∈ Finset.range (d' + 1), (Nat.choose t a : ℚ) * (strictAGPoly N (d' + 1) (a + 1)).eval (q : ℚ) := by
        apply Finset.sum_congr rfl; intro a _
        simp only [strictAGPoly, eval_add, eval_mul, eval_finsetSum]
        ring
      rw [hcomb, add_comm]
      rw [Finset.sum_range_succ' (fun a => (Nat.choose (t + 1) a : ℚ) * (strictAGPoly N (d' + 1) a).eval (q : ℚ))]
      rw [Finset.sum_range_succ' (fun a => (Nat.choose t a : ℚ) * (strictAGPoly N (d' + 1) a).eval (q : ℚ))]
      have h0' : strictAGPoly N (d' + 1) 0 = 0 := by simp [strictAGPoly]
      simp only [h0', eval_zero, mul_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Standard `q`-binomial multiplicative identity `[M, c]_X [M - c, b - c]_X = [M, b]_X [b, c]_X`. -/
lemma qBinomPoly_mul_comm {M b c : ℕ} (hb : b ≤ M) (hc : c ≤ b) :
    qBinomPoly M c * qBinomPoly (M - c) (b - c) = qBinomPoly M b * qBinomPoly b c := by
  induction M generalizing b c with
  | zero =>
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hb0; subst hc0; simp [qBinomPoly]
  | succ M ihM =>
    by_cases hc0 : c = 0
    · subst hc0; simp [qBinomPoly]
    · by_cases hbM : b = M + 1
      · subst hbM; simp [qBinomPoly_self]
      · cases b with
        | zero => omega
        | succ b' =>
          cases c with
          | zero => omega
          | succ c' =>
            have hsub1 : M + 1 - (c' + 1) = M - c' := by omega
            have hsub2 : b' + 1 - (c' + 1) = b' - c' := by omega
            rw [hsub1, hsub2]
            by_cases hcb : c' = b'
            · subst hcb
              have hq0 : qBinomPoly (M - c') 0 = 1 := by simp [qBinomPoly]
              rw [Nat.sub_self, hq0, qBinomPoly_self]
            · have hMc : M - c' = (M - (c' + 1)) + 1 := by omega
              have hbc : b' - c' = (b' - (c' + 1)) + 1 := by omega
              have hpas : qBinomPoly (M - c') (b' - c') =
                  X ^ (b' - c') * qBinomPoly (M - (c' + 1)) (b' - c') +
                  qBinomPoly (M - (c' + 1)) (b' - (c' + 1)) := by
                conv_lhs => rw [hMc, hbc]
                simp only [qBinomPoly, ← hbc]
              have h1 := ihM (b := b' + 1) (c := c' + 1) (by omega) (by omega)
              have h2 := ihM (b := b') (c := c') (by omega) (by omega)
              have h3 := ihM (b := b') (c := c' + 1) (by omega) (by omega)
              have h1' : qBinomPoly M (c' + 1) * qBinomPoly (M - (c' + 1)) (b' - c') =
                  qBinomPoly M (b' + 1) * qBinomPoly (b' + 1) (c' + 1) := by
                simpa [show b' + 1 - (c' + 1) = b' - c' by omega] using h1
              have hexp : X ^ (c' + 1) * X ^ (b' - c') = (X : Polynomial ℚ) ^ (b' + 1) := by
                rw [← pow_add, show c' + 1 + (b' - c') = b' + 1 by omega]
              conv_lhs => rw [qBinomPoly]
              conv_rhs => rw [qBinomPoly]
              calc (X ^ (c' + 1) * qBinomPoly M (c' + 1) + qBinomPoly M c') * qBinomPoly (M - c') (b' - c')
                  = (X ^ (c' + 1) * X ^ (b' - c')) * (qBinomPoly M (c' + 1) * qBinomPoly (M - (c' + 1)) (b' - c')) +
                    X ^ (c' + 1) * (qBinomPoly M (c' + 1) * qBinomPoly (M - (c' + 1)) (b' - (c' + 1))) +
                    qBinomPoly M c' * qBinomPoly (M - c') (b' - c') := by rw [hpas]; ring
                _ = X ^ (b' + 1) * (qBinomPoly M (b' + 1) * qBinomPoly (b' + 1) (c' + 1)) +
                    X ^ (c' + 1) * (qBinomPoly M b' * qBinomPoly b' (c' + 1)) +
                    qBinomPoly M b' * qBinomPoly b' c' := by rw [hexp, h1', h3, h2]
                _ = (X ^ (b' + 1) * qBinomPoly M (b' + 1) + qBinomPoly M b') * qBinomPoly (b' + 1) (c' + 1) := by
                    have hqb : qBinomPoly (b' + 1) (c' + 1) =
                        X ^ (c' + 1) * qBinomPoly b' (c' + 1) + qBinomPoly b' c' := rfl
                    rw [hqb]; ring

/-- Exact factorization `strictPGPoly N d a = qBinomPoly N d * strictPGPoly d d a`. -/
lemma strictPGPoly_factor {N d : ℕ} (hdN : d ≤ N) (a : ℕ) :
    strictPGPoly N d a = qBinomPoly N d * strictPGPoly d d a := by
  induction a generalizing N d with
  | zero =>
    cases d with
    | zero => simp [strictPGPoly, qBinomPoly]
    | succ _ => simp [strictPGPoly]
  | succ a ih =>
    simp only [strictPGPoly, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hjd : j < d := Finset.mem_range.1 hj
    rw [ih (by omega : j ≤ N), ih (by omega : j ≤ d)]
    have hqmul := qBinomPoly_mul_comm hdN hjd.le
    calc qBinomPoly N j * strictPGPoly j j a * qBinomPoly (N - j) (d - j)
        = (qBinomPoly N j * qBinomPoly (N - j) (d - j)) * strictPGPoly j j a := by ring
      _ = (qBinomPoly N d * qBinomPoly d j) * strictPGPoly j j a := by rw [hqmul]
      _ = qBinomPoly N d * (qBinomPoly d j * strictPGPoly j j a * qBinomPoly (d - j) (d - j)) := by
          simp [qBinomPoly_self]; ring

/-- Exact factorization for `AG` (`d ≥ 1`, `d - 1 ≤ N`):
`strictAGPoly N d a = (X^(N - (d - 1)) * qBinomPoly N (d - 1)) * strictAGPoly (d - 1) d a`. -/
lemma strictAGPoly_factor {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d - 1 ≤ N) (a : ℕ) :
    strictAGPoly N d a = (X ^ (N - (d - 1)) * qBinomPoly N (d - 1)) * strictAGPoly (d - 1) d a := by
  induction a generalizing N d with
  | zero =>
    cases d with | zero => omega | succ _ => simp [strictAGPoly]
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d' =>
      simp only [Nat.add_sub_cancel, strictAGPoly, mul_add, Finset.mul_sum]
      congr 1
      · cases a with
        | zero => simp [strictAGPoly, qBinomPoly_self]
        | succ _ => simp [strictAGPoly]
      · apply Finset.sum_congr rfl; intro j hj
        have hjd : j < d' := Finset.mem_range.1 hj
        rw [ih (by omega : 1 ≤ j + 1) (by omega : j + 1 - 1 ≤ N),
            ih (by omega : 1 ≤ j + 1) (by omega : j + 1 - 1 ≤ d')]
        simp only [Nat.add_sub_cancel]
        have hq := qBinomPoly_mul_comm (M := N) (b := d') (c := j) (by omega) hjd.le
        have hpow : X ^ (N - j) = X ^ (N - d') * (X : Polynomial ℚ) ^ (d' - j) := by
          rw [← pow_add, show N - d' + (d' - j) = N - j by omega]
        calc X ^ (N - j) * qBinomPoly N j * strictAGPoly j (j + 1) a * qBinomPoly (N - j) (d' - j)
            = X ^ (N - j) * (qBinomPoly N j * qBinomPoly (N - j) (d' - j)) * strictAGPoly j (j + 1) a := by ring
          _ = (X ^ (N - d') * X ^ (d' - j)) * (qBinomPoly N d' * qBinomPoly d' j) * strictAGPoly j (j + 1) a := by
              rw [hpow, hq]
          _ = X ^ (N - d') * qBinomPoly N d' *
              (X ^ (d' - j) * qBinomPoly d' j * strictAGPoly j (j + 1) a * qBinomPoly (d' - j) (d' - j)) := by
              simp [qBinomPoly_self]; ring

/-- Maximal `q`-degree of flags in `PG(N - 1, q)` ending at rank `d`: `Φ_PG(N, d) = d*(N - d) + d*(d - 1)/2`. -/
def phiPG (N d : ℕ) : ℕ := d * (N - d) + d * (d - 1) / 2

/-- Maximal `q`-degree of flags in `AG(N, q)` ending at rank `d`: `0` if `d = 0`, else `d*(N - (d - 1)) + d*(d - 1)/2`. -/
def phiAG (N d : ℕ) : ℕ := if d = 0 then 0 else d * (N - (d - 1)) + d * (d - 1) / 2

lemma phiPG_step {N d j : ℕ} (hjd : j < d) (hdN : d ≤ N) :
    phiPG N j + (d - j) * (N - d) + (d - j) * (d - j - 1) / 2 = phiPG N d := by
  unfold phiPG
  by_cases hj0 : j = 0
  · subst hj0; simp
  · have h1 : 2 ∣ j * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
    have h2 : 2 ∣ (d - j) * (d - j - 1) := Nat.even_mul_pred_self (d - j) |>.two_dvd
    have h3 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
    have hmul : 2 * (j * (N - j) + j * (j - 1) / 2 + (d - j) * (N - d) + (d - j) * (d - j - 1) / 2) =
        2 * (d * (N - d) + d * (d - 1) / 2) := by
      rw [mul_add, mul_add, mul_add, mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2,
          Nat.mul_div_cancel' h3]
      zify [show j ≤ N by omega, hdN, hjd.le, show 1 ≤ j by omega, show 1 ≤ d by omega,
        show 1 ≤ d - j by omega]
      ring
    omega

lemma phiAG_step {N d j : ℕ} (hjd : j < d) (hdN : d - 1 ≤ N) :
    (if j = 0 then d * (N - (d - 1)) else phiAG N j + (d - j) * (N - (d - 1))) +
      (d - j) * (d - j - 1) / 2 = phiAG N d := by
  unfold phiAG
  have hd0 : d ≠ 0 := by omega
  rw [if_neg hd0]
  have h2 : 2 ∣ (d - j) * (d - j - 1) := Nat.even_mul_pred_self (d - j) |>.two_dvd
  have h3 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
  by_cases hj0 : j = 0
  · subst hj0; simp only [↓reduceIte, Nat.sub_zero]
  · rw [if_neg hj0, if_neg hj0]
    have h1 : 2 ∣ j * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
    have hmul : 2 * (j * (N - (j - 1)) + j * (j - 1) / 2 + (d - j) * (N - (d - 1)) +
        (d - j) * (d - j - 1) / 2) = 2 * (d * (N - (d - 1)) + d * (d - 1) / 2) := by
      rw [mul_add, mul_add, mul_add, mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2,
          Nat.mul_div_cancel' h3]
      have hs1 : N - (j - 1) = N + 1 - j := by omega
      have hs2 : N - (d - 1) = N + 1 - d := by omega
      rw [hs1, hs2]
      zify [show j ≤ N + 1 by omega, show d ≤ N + 1 by omega, hjd.le,
        show 1 ≤ j by omega, show 1 ≤ d by omega, show 1 ≤ d - j by omega]
      ring
    omega

/-- Universal degree bound `DegLe (strictPGPoly N d a) (phiPG N d - (d - a))` for all `a ≤ d ≤ N`! -/
lemma degLe_strictPGPoly {N d a : ℕ} (hdN : d ≤ N) (had : a ≤ d) :
    DegLe (strictPGPoly N d a) (phiPG N d - (d - a)) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    cases a with
    | zero =>
      cases d with
      | zero => simpa [strictPGPoly, phiPG] using degLe_C (1 : ℚ) 0
      | succ _ => simpa [strictPGPoly] using degLe_zero _
    | succ a' =>
      simp only [strictPGPoly]
      apply degLe_sum; intro j hj
      have hjd : j < d := Finset.mem_range.1 hj
      by_cases haj : a' ≤ j
      · have h1 := ih j hjd (by omega) haj
        have h2 := degLe_qBinomPoly (N - j) (d - j)
        rw [show (N - j) - (d - j) = N - d by omega] at h2
        have hmul := degLe_mul h1 h2
        have hstep := phiPG_step hjd hdN
        have hgap : d - j - 1 ≤ (d - j) * (d - j - 1) / 2 := by
          have : 2 * (d - j - 1) ≤ (d - j) * (d - j - 1) := by
            rcases eq_or_lt_of_le (show 1 ≤ d - j by omega) with h1' | h2'
            · omega
            · exact Nat.mul_le_mul_right _ h2'
          omega
        have hj_phi : j - a' ≤ phiPG N j := by
          unfold phiPG
          cases j with
          | zero => omega
          | succ j' =>
            exact le_trans (by omega)
              (le_trans (Nat.le_mul_of_pos_right (j' + 1) (by omega : 0 < N - (j' + 1))) (Nat.le_add_right _ _))
        exact degLe_mono hmul (by omega)
      · rw [strictPGPoly_eq_zero_of_lt N (by omega), zero_mul]; exact degLe_zero _

/-- Universal degree bound `DegLe (strictAGPoly N d a) (phiAG N d - (d - a))` for all `a ≤ d`, `d - 1 ≤ N`! -/
lemma degLe_strictAGPoly {N d a : ℕ} (hdN : d - 1 ≤ N) (had : a ≤ d) :
    DegLe (strictAGPoly N d a) (phiAG N d - (d - a)) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    cases a with
    | zero =>
      cases d with
      | zero => simpa [strictAGPoly, phiAG] using degLe_C (1 : ℚ) 0
      | succ _ => simpa [strictAGPoly] using degLe_zero _
    | succ a' =>
      cases d with
      | zero => omega
      | succ d' =>
        simp only [strictAGPoly]
        apply degLe_add
        · cases a' with
          | zero =>
            simp only [strictAGPoly, ↓reduceIte, one_mul]
            have h1 := degLe_mul (degLe_X_pow (N - d')) (degLe_qBinomPoly N d')
            have hstep := phiAG_step (N := N) (d := d' + 1) (j := 0) (Nat.succ_pos d') hdN
            simp only [↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel] at hstep
            have hgap : d' ≤ (d' + 1) * d' / 2 := by
              have : 2 * d' ≤ (d' + 1) * d' := by
                cases d' with | zero => omega | succ k => nlinarith
              omega
            exact degLe_mono h1 (by
              have : N - d' + d' * (N - d') = (d' + 1) * (N - d') := by ring
              omega)
          | succ _ => simp only [strictAGPoly, zero_mul]; exact degLe_zero _
        · apply degLe_sum; intro j hj
          have hjd : j < d' := Finset.mem_range.1 hj
          by_cases haj : a' ≤ j + 1
          · have h1 := ih (j + 1) (by omega) (by omega) haj
            have h2 := degLe_qBinomPoly (N - j) (d' - j)
            rw [show (N - j) - (d' - j) = N - d' by omega] at h2
            have hmul := degLe_mul h1 h2
            have hstep := phiAG_step (N := N) (d := d' + 1) (j := j + 1) (by omega) hdN
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_add_right, Nat.add_sub_cancel] at hstep
            have hgap : d' - j - 1 ≤ (d' - j) * (d' - j - 1) / 2 := by
              have : 2 * (d' - j - 1) ≤ (d' - j) * (d' - j - 1) := by
                rcases eq_or_lt_of_le (show 1 ≤ d' - j by omega) with h1' | h2'
                · omega
                · exact Nat.mul_le_mul_right _ h2'
              omega
            have hj_phi : j + 1 - a' ≤ phiAG N (j + 1) := by
              unfold phiAG
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              exact le_trans (by omega)
                (le_trans (Nat.le_mul_of_pos_right (j + 1) (by omega : 0 < N - j)) (Nat.le_add_right _ _))
            exact degLe_mono hmul (by omega)
          · rw [strictAGPoly_eq_zero_of_lt N (by omega), zero_mul]; exact degLe_zero _

/-- Complete flags in `PG(N - 1, q)` ending at rank `d` are monic of degree `phiPG N d`. -/
lemma coeff_top_strictPGPoly {N d : ℕ} (hdN : d ≤ N) :
    (strictPGPoly N d d).coeff (phiPG N d) = 1 := by
  induction d with
  | zero => simp [strictPGPoly, phiPG]
  | succ d' ih =>
    simp only [strictPGPoly, finsetSum_coeff]
    rw [Finset.sum_eq_single d']
    · have h1 := degLe_strictPGPoly (N := N) (d := d') (a := d') (by omega) le_rfl
      simp only [Nat.sub_self, Nat.sub_zero] at h1
      have h2 := degLe_qBinomPoly (N - d') 1
      have hstep := phiPG_step (N := N) (d := d' + 1) (j := d') (Nat.lt_succ_self d') hdN
      simp only [Nat.add_sub_cancel_left, Nat.sub_self, mul_zero, Nat.zero_div, add_zero, one_mul] at hstep
      rw [Nat.add_sub_cancel_left, ← hstep, show N - (d' + 1) = 1 * (N - d' - 1) by omega]
      rw [coeff_mul_of_degLe h1 h2, ih (by omega), coeff_top_qBinomPoly (by omega), mul_one]
    · intro j hj hne
      have hlt : j < d' := by have := Finset.mem_range.1 hj; omega
      rw [strictPGPoly_eq_zero_of_lt N hlt, zero_mul, coeff_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d')) hnot

/-- Complete flags in `AG(N, q)` ending at rank `d` are monic of degree `phiAG N d`. -/
lemma coeff_top_strictAGPoly {N d : ℕ} (hdN : d - 1 ≤ N) :
    (strictAGPoly N d d).coeff (phiAG N d) = 1 := by
  induction d with
  | zero => simp [strictAGPoly, phiAG]
  | succ d' ih =>
    cases d' with
    | zero =>
      simp [strictAGPoly, qBinomPoly, phiAG]
    | succ d'' =>
      rw [strictAGPoly, strictAGPoly_eq_zero_of_lt N (by omega : 0 < d'' + 1), zero_mul, zero_add,
          finsetSum_coeff]
      rw [Finset.sum_eq_single d'']
      · have h1 := degLe_strictAGPoly (N := N) (d := d'' + 1) (a := d'' + 1) (by omega) le_rfl
        simp only [Nat.sub_self, Nat.sub_zero] at h1
        have h2 := degLe_qBinomPoly (N - d'') 1
        have hstep := phiAG_step (N := N) (d := d'' + 2) (j := d'' + 1) (by omega) hdN
        rw [if_neg (by omega : d'' + 1 ≠ 0)] at hstep
        simp only [show d'' + 2 - (d'' + 1) = 1 by omega, Nat.sub_self, mul_zero, Nat.zero_div,
          add_zero, one_mul, show d'' + 2 - 1 = d'' + 1 by omega] at hstep
        rw [← hstep, show d'' + 1 - d'' = 1 by omega,
            show N - (d'' + 1) = 1 * (N - d'' - 1) by omega]
        rw [coeff_mul_of_degLe h1 h2, ih (by omega), coeff_top_qBinomPoly (by omega), mul_one]
      · intro j hj hne
        have hlt : j + 1 < d'' + 1 := by have := Finset.mem_range.1 hj; omega
        rw [strictAGPoly_eq_zero_of_lt N hlt, zero_mul, coeff_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d'')) hnot

/-- Flags omitting one rank in `PG(N - 1, q)` ending at rank `d ≥ 2` have coeff `d - 1` at `phiPG N d - 1`. -/
lemma coeff_sub_one_strictPGPoly {N d : ℕ} (hd2 : 2 ≤ d) (hdN : d ≤ N) :
    (strictPGPoly N d (d - 1)).coeff (phiPG N d - 1) = ((d - 1 : ℕ) : ℚ) := by
  induction d with
  | zero => omega
  | succ d' ih =>
    cases d' with
    | zero => omega
    | succ d'' =>
      rw [Nat.add_sub_cancel, strictPGPoly, finsetSum_coeff]
      have hpair : ({d'', d'' + 1} : Finset ℕ) ⊆ Finset.range (d'' + 2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (by omega)]
        -- Term `j = d''`: `strictPGPoly N d'' d'' * qBinomPoly (N - d'') 2` (monic of deg `phiPG - 1`)
        have hterm1 : (strictPGPoly N d'' d'' * qBinomPoly (N - d'') (d'' + 2 - d'')).coeff
            (phiPG N (d'' + 2) - 1) = 1 := by
          rw [show d'' + 2 - d'' = 2 by omega]
          have h1 := degLe_strictPGPoly (N := N) (d := d'') (a := d'') (by omega) le_rfl
          simp only [Nat.sub_self, Nat.sub_zero] at h1
          have h2 := degLe_qBinomPoly (N - d'') 2
          have hstep := phiPG_step (N := N) (d := d'' + 2) (j := d'') (by omega) hdN
          simp only [show d'' + 2 - d'' = 2 by omega] at hstep
          have heq : phiPG N (d'' + 2) - 1 = phiPG N d'' + 2 * (N - d'' - 2) := by omega
          rw [heq, coeff_mul_of_degLe h1 h2, coeff_top_strictPGPoly (by omega),
              coeff_top_qBinomPoly (by omega), mul_one]
        -- Term `j = d'' + 1`: `strictPGPoly N (d'' + 1) d'' * qBinomPoly (N - (d'' + 1)) 1` (coeff `d''` at `phiPG - 1`)
        have hterm2 : (strictPGPoly N (d'' + 1) d'' * qBinomPoly (N - (d'' + 1)) (d'' + 2 - (d'' + 1))).coeff
            (phiPG N (d'' + 2) - 1) = (d'' : ℚ) := by
          rw [show d'' + 2 - (d'' + 1) = 1 by omega]
          cases d'' with
          | zero => simp [strictPGPoly]
          | succ k =>
            have h1 := degLe_strictPGPoly (N := N) (d := k + 2) (a := k + 1) (by omega) (by omega)
            rw [show k + 2 - (k + 1) = 1 by omega] at h1
            have h2 := degLe_qBinomPoly (N - (k + 2)) 1
            have hstep := phiPG_step (N := N) (d := k + 3) (j := k + 2) (by omega) hdN
            simp only [show k + 3 - (k + 2) = 1 by omega, Nat.sub_self, mul_zero, Nat.zero_div,
              add_zero, one_mul] at hstep
            have hphi_pos : 1 ≤ phiPG N (k + 2) := by
              unfold phiPG; rw [show k + 2 - 1 = k + 1 by omega]
              have : 2 ≤ (k + 2) * (k + 1) := by nlinarith
              omega
            have heq : phiPG N (k + 3) - 1 = (phiPG N (k + 2) - 1) + 1 * (N - (k + 2) - 1) := by omega
            have hih := ih (by omega) (by omega)
            simp only [show k + 1 + 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega] at hih
            rw [heq, coeff_mul_of_degLe h1 h2, hih, coeff_top_qBinomPoly (by omega), mul_one]
        rw [hterm1, hterm2]; push_cast; ring
      · intro j hj hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hlt : j < d'' := by have := Finset.mem_range.1 hj; omega
        rw [strictPGPoly_eq_zero_of_lt N hlt, zero_mul, coeff_zero]

/-- Flags omitting one rank in `AG(N, q)` ending at rank `d ≥ 2` have coeff `d - 1` at `phiAG N d - 1`. -/
lemma coeff_sub_one_strictAGPoly {N d : ℕ} (hd2 : 2 ≤ d) (hdN : d - 1 ≤ N) :
    (strictAGPoly N d (d - 1)).coeff (phiAG N d - 1) = ((d - 1 : ℕ) : ℚ) := by
  induction d with
  | zero => omega
  | succ d' ih =>
    cases d' with
    | zero => omega
    | succ d'' =>
      cases d'' with
      | zero =>
        -- `d = 2, a = 1`: `strictAGPoly N 2 1 = X^(N - 1) * qBinomPoly N 1` (monic of deg `2N - 2 = phiAG N 2 - 1`)
        have hstr : strictAGPoly N 2 1 = X ^ (N - 1) * qBinomPoly N 1 := by
          simp [strictAGPoly]
        rw [Nat.add_sub_cancel, show (0 : ℕ) + 1 + 1 = 2 from rfl, hstr]
        have h1 := degLe_X_pow (N - 1)
        have h2 := degLe_qBinomPoly N 1
        have heq : phiAG N 2 - 1 = (N - 1) + 1 * (N - 1) := by simp [phiAG]; omega
        rw [heq, coeff_mul_of_degLe h1 h2, coeff_X_pow_self, coeff_top_qBinomPoly (by omega)]
        norm_num
      | succ k =>
        -- `d = k + 3, a = k + 2`
        rw [Nat.add_sub_cancel, strictAGPoly, strictAGPoly_eq_zero_of_lt N (by omega : 0 < k + 1),
            zero_mul, zero_add, finsetSum_coeff]
        have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair (by omega)]
          have hterm1 : (strictAGPoly N (k + 1) (k + 1) * qBinomPoly (N - k) (k + 2 - k)).coeff
              (phiAG N (k + 3) - 1) = 1 := by
            rw [show k + 2 - k = 2 by omega]
            have h1 := degLe_strictAGPoly (N := N) (d := k + 1) (a := k + 1) (by omega) le_rfl
            simp only [Nat.sub_self, Nat.sub_zero] at h1
            have h2 := degLe_qBinomPoly (N - k) 2
            have hstep := phiAG_step (N := N) (d := k + 3) (j := k + 1) (by omega) hdN
            rw [if_neg (by omega : k + 1 ≠ 0)] at hstep
            simp only [show k + 3 - (k + 1) = 2 by omega, show k + 3 - 1 = k + 2 by omega] at hstep
            have heq : phiAG N (k + 3) - 1 = phiAG N (k + 1) + 2 * (N - k - 2) := by omega
            rw [heq, coeff_mul_of_degLe h1 h2, coeff_top_strictAGPoly (by omega),
                coeff_top_qBinomPoly (by omega), mul_one]
          have hterm2 : (strictAGPoly N (k + 2) (k + 1) * qBinomPoly (N - (k + 1)) (k + 2 - (k + 1))).coeff
              (phiAG N (k + 3) - 1) = ((k + 1 : ℕ) : ℚ) := by
            rw [show k + 2 - (k + 1) = 1 by omega]
            have h1 := degLe_strictAGPoly (N := N) (d := k + 2) (a := k + 1) (by omega) (by omega)
            rw [show k + 2 - (k + 1) = 1 by omega] at h1
            have h2 := degLe_qBinomPoly (N - (k + 1)) 1
            have hstep := phiAG_step (N := N) (d := k + 3) (j := k + 2) (by omega) hdN
            rw [if_neg (by omega : k + 2 ≠ 0)] at hstep
            simp only [show k + 3 - (k + 2) = 1 by omega, Nat.sub_self, mul_zero, Nat.zero_div,
              add_zero, one_mul, show k + 3 - 1 = k + 2 by omega] at hstep
            have hphi_pos : 1 ≤ phiAG N (k + 2) := by
              unfold phiAG; rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
              have : 2 ≤ (k + 2) * (k + 1) := by nlinarith
              omega
            have heq : phiAG N (k + 3) - 1 = (phiAG N (k + 2) - 1) + 1 * (N - (k + 1) - 1) := by omega
            have hih := ih (by omega) (by omega)
            simp only [show k + 1 + 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega] at hih
            rw [heq, coeff_mul_of_degLe h1 h2, hih, coeff_top_qBinomPoly (by omega), mul_one]
          rw [hterm1, hterm2]; push_cast; ring
        · intro j hj hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hlt : j + 1 < k + 1 := by have := Finset.mem_range.1 hj; omega
          rw [strictAGPoly_eq_zero_of_lt N hlt, zero_mul, coeff_zero]

/-- Exact `Δ^k` polynomial representation `cPolyG r k ∈ ℚ[X]` for `k ≥ 1` (and `1` for `k = 0`). -/
noncomputable def cPolyG (r : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 =>
      let n := r - 1
      let N := 2 * n
      -- Type I terms `(d, s)` except `(r - 2, 1)`
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        if d = r - 2 ∧ s = 1 then 0
        else choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictPGPoly N d a)
      -- Combined `(r - 2, 1)` Type I minus excluded `(r - 2, 1)` (factored for double cancellation!)
      + (X ^ n * qBinomPoly N (r - 2) - X ^ (n * n) * qBinomPoly n (r - 2)) *
          (∑ a ∈ Finset.range (r - 1), GDiff a 1 (k + 1) • strictPGPoly (r - 2) (r - 2) a)
      -- Type II + base Type III: `F_0(r - 1, k + 1)`
      + strictPGPoly N (r - 1) (k + 1)
      -- Absorbed Type III excess `h_abs * ∑_{d=0}^{r-3} ∑_a G(a, 1, k) F_H(d, a)`
      + X ^ (n * n) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
          GDiff a 1 k • strictPGPoly n d a

/-- Exact `Δ^k` polynomial representation `cPolyA r k ∈ ℚ[X]` for `k ≥ 1` (and `1` for `k = 0`). -/
noncomputable def cPolyA (r : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 =>
      let n := r - 2
      let N := 2 * n
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        if d = r - 2 ∧ s = 1 then 0
        else choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictAGPoly N d a)
      + (X ^ n * (X ^ (n + 1) * qBinomPoly N (n - 1)) - X ^ (n * (n + 1)) * (X ^ 1 * qBinomPoly n (n - 1))) *
          (∑ a ∈ Finset.range (r - 1), GDiff a 1 (k + 1) • strictAGPoly (n - 1) (r - 2) a)
      + strictAGPoly N (r - 1) (k + 1)
      + X ^ (n * (n + 1)) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
          GDiff a 1 k • strictAGPoly n d a

noncomputable def hPolyG (r j : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (j + 1), ((-1 : ℚ) ^ (j - k) * (Nat.choose (r - 1 - k) (j - k) : ℚ)) • cPolyG r k

noncomputable def hPolyA (r j : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (j + 1), ((-1 : ℚ) ^ (j - k) * (Nat.choose (r - 1 - k) (j - k) : ℚ)) • cPolyA r k

/-- Telescoping identity for `BAbsOf` over `PG`: `BAbsOf r NH t - NH (r - 1) t = ∑_{u < t} u * ∑_{d < r - 2} NH d u`. -/
lemma BAbsOf_sub_NH_PG {r : ℕ} (hr : 4 ≤ r) (q t : ℕ) :
    let NH := fun d u => multichainsPG (r - 1) d u q
    (BAbsOf r NH t : ℚ) - (NH (r - 1) t : ℚ) =
      ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (NH d u : ℚ) := by
  intro NH
  induction t with
  | zero => simp [BAbsOf, NH, multichainsPG, show r - 1 ≠ 0 by omega]
  | succ t ih =>
    cases t with
    | zero =>
      simp only [BAbsOf, NH, multichainsPG]
      rw [Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_mul]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
    | succ t' =>
      have hNH_step : (NH (r - 1) (t' + 2) : ℚ) =
          (NH (r - 1) (t' + 1) : ℚ) + ∑ d ∈ Finset.range (r - 1), (NH d (t' + 1) : ℚ) := by
        simp only [NH, multichainsPG, Nat.cast_sum, Nat.cast_mul]
        rw [show r - 1 + 1 = (r - 1) + 1 from rfl, Finset.sum_range_succ, Nat.sub_self,
            qBinom_self, Nat.cast_one, mul_one, add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro d hd
        rw [qBinom_self, Nat.cast_one, mul_one]
      rw [Finset.sum_range_succ]
      simp only [BAbsOf, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      rw [hNH_step]
      linarith

/-- Telescoping identity for `BAbsOf` over `AG`: `BAbsOf r NH t - NH (r - 1) t = ∑_{u < t} u * ∑_{d < r - 2} NH d u`. -/
lemma BAbsOf_sub_NH_AG {r : ℕ} (hr : 4 ≤ r) (q t : ℕ) :
    let NH := fun d u => multichainsAG (r - 2) d u q
    (BAbsOf r NH t : ℚ) - (NH (r - 1) t : ℚ) =
      ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (NH d u : ℚ) := by
  intro NH
  induction t with
  | zero => simp [BAbsOf, NH, multichainsAG, show r - 1 ≠ 0 by omega]
  | succ t ih =>
    cases t with
    | zero =>
      have h1 : NH (r - 1) 1 = 1 := by
        dsimp only [NH]
        rw [show r - 1 = (r - 2) + 1 by omega]
        simp [multichainsAG]
      simp [BAbsOf, h1]
    | succ t' =>
      have hNH_step : (NH (r - 1) (t' + 2) : ℚ) =
          (NH (r - 1) (t' + 1) : ℚ) + ∑ d ∈ Finset.range (r - 1), (NH d (t' + 1) : ℚ) := by
        dsimp only [NH]
        have hstep : multichainsAG (r - 2) (r - 1) (t' + 2) q =
            multichainsAG (r - 2) 0 (t' + 1) q * (q ^ (r - 2 - (r - 2)) * qBinom (r - 2) (r - 2) q) +
            ∑ j ∈ Finset.range (r - 2 + 1),
              multichainsAG (r - 2) (j + 1) (t' + 1) q * qBinom (r - 2 - j) (r - 2 - j) q := by
          conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega]
          rfl
        rw [hstep, Nat.sub_self, pow_zero, qBinom_self, mul_one, mul_one, Nat.cast_add, Nat.cast_sum]
        rw [Finset.sum_range_succ (fun j => ((multichainsAG (r - 2) (j + 1) (t' + 1) q *
            qBinom (r - 2 - j) (r - 2 - j) q : ℕ) : ℚ))]
        simp only [qBinom_self, mul_one, show r - 2 + 1 = r - 1 by omega]
        have hsum_eq : ∑ d ∈ Finset.range (r - 1), (multichainsAG (r - 2) d (t' + 1) q : ℚ) =
            (∑ x ∈ Finset.range (r - 2), (multichainsAG (r - 2) (x + 1) (t' + 1) q : ℚ)) +
              (multichainsAG (r - 2) 0 (t' + 1) q : ℚ) := by
          rw [show r - 1 = (r - 2) + 1 by omega, Finset.sum_range_succ']
        rw [hsum_eq]
        ring
      rw [Finset.sum_range_succ]
      simp only [BAbsOf, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      rw [hNH_step]
      linarith

/-- Evaluation bridge: `(cPolyG r k).eval q = evalG_c r q k` for all `r ≥ 4` and `k`. -/
theorem eval_cPolyG {r : ℕ} (hr : 4 ≤ r) (q k : ℕ) :
    (cPolyG r k).eval (q : ℚ) = (evalG_c r q k : ℚ) := by
  cases k with
  | zero =>
    simp [cPolyG, evalG_c, evalG_A_zero (by omega : 3 ≤ r)]
  | succ k' =>
    set n := r - 1
    set N := 2 * n
    unfold evalG_c
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have hA_rw : ∀ t, (evalG_A r q t : ℚ) =
        (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsPG N d t q : ℚ) * (Nat.choose (q ^ n) s : ℚ) * (t : ℚ) ^ s)
        + (multichainsPG N (r - 1) t q : ℚ)
        + ((q : ℚ) ^ (n * n)) * (∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsPG n d u q : ℚ))
        - ((q : ℚ) ^ (n * n)) * ((multichainsPG n (r - 2) t q : ℚ) * (t : ℚ)) := by
      intro t
      unfold evalG_A
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow,
        Int.cast_natCast, Nat.cast_pow]
      have htel := BAbsOf_sub_NH_PG hr q t
      dsimp only [n, N] at htel ⊢
      rw [htel]; ring
    have hsum_split :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) * (evalG_A r q t : ℚ)) =
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsPG N d t q : ℚ) * (Nat.choose (q ^ n) s : ℚ) * (t : ℚ) ^ s) +
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          (multichainsPG N (r - 1) t q : ℚ)) +
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * n) * ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsPG n d u q : ℚ))) -
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * n) * ((multichainsPG n (r - 2) t q : ℚ) * (t : ℚ)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _; rw [hA_rw t]; ring
    rw [hsum_split]
    -- Piece 1: double sum over `(d, s)`
    have hP1 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsPG N d t q : ℚ) * (Nat.choose (q ^ n) s : ℚ) * (t : ℚ) ^ s) =
        ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          (choosePowPoly n s).eval (q : ℚ) *
            ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictPGPoly N d a).eval (q : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [eval_choosePowPoly]
      simp_rw [multichainsPG_eq_sum_strictPGPoly N d _ q, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      unfold GDiff
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _; ring
    -- Piece 2: `multichainsPG N (r - 1) t q` -> `strictPGPoly N (r - 1) (k' + 1)`
    have hP2 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          (multichainsPG N (r - 1) t q : ℚ)) = (strictPGPoly N (r - 1) (k' + 1)).eval (q : ℚ) := by
      simp_rw [multichainsPG_eq_sum_strictPGPoly N (r - 1) _ q, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ a ∈ Finset.range (r - 1 + 1),
          (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ((Nat.choose t a : ℚ) * (strictPGPoly N (r - 1) a).eval (q : ℚ))) =
          GDiff a 0 (k' + 1) * (strictPGPoly N (r - 1) a).eval (q : ℚ) := by
        intro a _; unfold GDiff; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [GDiff_zero_right]
      by_cases hk : k' + 1 < r
      · rw [Finset.sum_eq_single (k' + 1)]
        · simp
        · intro a _ hne; rw [if_neg hne, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      · rw [strictPGPoly_eq_zero_of_lt N (by omega), eval_zero]
        apply Finset.sum_eq_zero; intro a ha
        rw [if_neg (by have := Finset.mem_range.1 ha; omega), zero_mul]
    -- Piece 3: `h_abs * ∑_{u < t} u * ∑_{d < r - 2} NH d u` via `delta_sum_lt`!
    have hP3 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * n) * ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsPG n d u q : ℚ))) =
        (q : ℚ) ^ (n * n) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
          GDiff a 1 k' * (strictPGPoly n d a).eval (q : ℚ) := by
      have hpull : ∀ t ∈ Finset.range (k' + 2),
          (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ((q : ℚ) ^ (n * n) * ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsPG n d u q : ℚ)) =
          (q : ℚ) ^ (n * n) * ((-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsPG n d u q : ℚ)) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum,
          delta_sum_lt (k := k' + 1) (fun u => (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsPG n d u q : ℚ)) (by omega)]
      congr 1
      simp only [Nat.add_sub_cancel]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      simp_rw [multichainsPG_eq_sum_strictPGPoly n d _ q, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      unfold GDiff
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _; ring
    -- Piece 4: excluded `h_abs * multichainsPG n (r - 2) t q * t`
    have hP4 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * n) * ((multichainsPG n (r - 2) t q : ℚ) * (t : ℚ)))) =
        (q : ℚ) ^ (n * n) * ∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * (strictPGPoly n (r - 2) a).eval (q : ℚ) := by
      rw [show r - 1 = (r - 2) + 1 by omega]
      have hpull : ∀ t ∈ Finset.range (k' + 2),
          (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ((q : ℚ) ^ (n * n) * ((multichainsPG n (r - 2) t q : ℚ) * (t : ℚ))) =
          (q : ℚ) ^ (n * n) * ((-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            (multichainsPG n (r - 2) t q : ℚ) * (t : ℚ)) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      congr 1
      simp_rw [multichainsPG_eq_sum_strictPGPoly n (r - 2) _ q, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      unfold GDiff; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hP1, hP2, hP3, hP4]
    -- Now split `(d = r - 2, s = 1)` out of `hP1` and combine with `- hP4` via `strictPGPoly_factor`!
    have hsplit :
        (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          (choosePowPoly n s).eval (q : ℚ) *
            ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictPGPoly N d a).eval (q : ℚ)) =
        (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          if d = r - 2 ∧ s = 1 then 0
          else (choosePowPoly n s).eval (q : ℚ) *
            ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictPGPoly N d a).eval (q : ℚ)) +
        (q : ℚ) ^ n * ∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * (strictPGPoly N (r - 2) a).eval (q : ℚ) := by
      have h1 : ∀ d ∈ Finset.range (r - 1),
          (∑ s ∈ Finset.range (r - d),
            (choosePowPoly n s).eval (q : ℚ) *
              ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictPGPoly N d a).eval (q : ℚ)) =
          (∑ s ∈ Finset.range (r - d),
            if d = r - 2 ∧ s = 1 then 0
            else (choosePowPoly n s).eval (q : ℚ) *
              ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictPGPoly N d a).eval (q : ℚ)) +
          (if d = r - 2 then (q : ℚ) ^ n * ∑ a ∈ Finset.range (r - 1),
            GDiff a 1 (k' + 1) * (strictPGPoly N (r - 2) a).eval (q : ℚ) else 0) := by
        intro d hd
        by_cases hdr : d = r - 2
        · subst hdr
          rw [if_pos rfl, show r - (r - 2) = 2 by omega, show r - 2 + 1 = r - 1 by omega]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            true_and, Nat.zero_ne_one, ↓reduceIte, add_zero]
          rw [eval_choosePowPoly n 1, Nat.choose_one_right, Nat.cast_pow]
        · rw [if_neg hdr, add_zero]
          apply Finset.sum_congr rfl; intro s _; rw [if_neg (fun h => hdr h.1)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.2 (by omega))]
    rw [hsplit]
    have hfacN : ∀ a, (strictPGPoly N (r - 2) a).eval (q : ℚ) =
        (qBinomPoly N (r - 2)).eval (q : ℚ) * (strictPGPoly (r - 2) (r - 2) a).eval (q : ℚ) := fun a => by
      rw [strictPGPoly_factor (by omega : r - 2 ≤ N) a, eval_mul]
    have hfacn : ∀ a, (strictPGPoly n (r - 2) a).eval (q : ℚ) =
        (qBinomPoly n (r - 2)).eval (q : ℚ) * (strictPGPoly (r - 2) (r - 2) a).eval (q : ℚ) := fun a => by
      rw [strictPGPoly_factor (by omega : r - 2 ≤ n) a, eval_mul]
    simp_rw [hfacN, hfacn]
    have hcomb_fac :
        (q : ℚ) ^ n * (∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * ((qBinomPoly N (r - 2)).eval (q : ℚ) * (strictPGPoly (r - 2) (r - 2) a).eval (q : ℚ))) -
        (q : ℚ) ^ (n * n) * (∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * ((qBinomPoly n (r - 2)).eval (q : ℚ) * (strictPGPoly (r - 2) (r - 2) a).eval (q : ℚ))) =
        ((q : ℚ) ^ n * (qBinomPoly N (r - 2)).eval (q : ℚ) - (q : ℚ) ^ (n * n) * (qBinomPoly n (r - 2)).eval (q : ℚ)) *
          (∑ a ∈ Finset.range (r - 1), GDiff a 1 (k' + 1) * (strictPGPoly (r - 2) (r - 2) a).eval (q : ℚ)) := by
      have h1 : ∀ c : ℚ, ∀ b : ℚ, ∀ f : ℕ → ℚ,
          c * ∑ a ∈ Finset.range (r - 1), GDiff a 1 (k' + 1) * (b * f a) =
          (c * b) * ∑ a ∈ Finset.range (r - 1), GDiff a 1 (k' + 1) * f a := by
        intro c b f; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      rw [h1, h1, ← sub_mul]
    simp only [cPolyG, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_finsetSum,
      eval_smul, smul_eq_mul, apply_ite (eval (q : ℚ)), eval_zero]
    dsimp only [n, N] at hcomb_fac ⊢
    linarith

/-- Evaluation bridge: `(cPolyA r k).eval q = evalA_c r q k` for all `r ≥ 4` and `k`. -/
theorem eval_cPolyA {r : ℕ} (hr : 4 ≤ r) (q k : ℕ) :
    (cPolyA r k).eval (q : ℚ) = (evalA_c r q k : ℚ) := by
  cases k with
  | zero =>
    simp [cPolyA, evalA_c, evalA_A_zero (by omega : 3 ≤ r)]
  | succ k' =>
    set n := r - 2
    set N := 2 * n
    unfold evalA_c
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have hA_rw : ∀ t, (evalA_A r q t : ℚ) =
        (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsAG N d t q : ℚ) * (Nat.choose (q ^ n) s : ℚ) * (t : ℚ) ^ s)
        + (multichainsAG N (r - 1) t q : ℚ)
        + ((q : ℚ) ^ (n * (n + 1))) * (∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsAG n d u q : ℚ))
        - ((q : ℚ) ^ (n * (n + 1))) * ((multichainsAG n (r - 2) t q : ℚ) * (t : ℚ)) := by
      intro t
      unfold evalA_A
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow,
        Int.cast_natCast, Nat.cast_pow]
      have htel := BAbsOf_sub_NH_AG hr q t
      dsimp only [n, N] at htel ⊢
      rw [htel]; ring
    have hsum_split :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) * (evalA_A r q t : ℚ)) =
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsAG N d t q : ℚ) * (Nat.choose (q ^ n) s : ℚ) * (t : ℚ) ^ s) +
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          (multichainsAG N (r - 1) t q : ℚ)) +
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * (n + 1)) * ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsAG n d u q : ℚ))) -
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * (n + 1)) * ((multichainsAG n (r - 2) t q : ℚ) * (t : ℚ)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _; rw [hA_rw t]; ring
    rw [hsum_split]
    have hP1 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsAG N d t q : ℚ) * (Nat.choose (q ^ n) s : ℚ) * (t : ℚ) ^ s) =
        ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          (choosePowPoly n s).eval (q : ℚ) *
            ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictAGPoly N d a).eval (q : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [eval_choosePowPoly]
      simp_rw [multichainsAG_eq_sum_strictAGPoly N d _ q, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      unfold GDiff
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _; ring
    have hP2 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          (multichainsAG N (r - 1) t q : ℚ)) = (strictAGPoly N (r - 1) (k' + 1)).eval (q : ℚ) := by
      simp_rw [multichainsAG_eq_sum_strictAGPoly N (r - 1) _ q, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ a ∈ Finset.range (r - 1 + 1),
          (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ((Nat.choose t a : ℚ) * (strictAGPoly N (r - 1) a).eval (q : ℚ))) =
          GDiff a 0 (k' + 1) * (strictAGPoly N (r - 1) a).eval (q : ℚ) := by
        intro a _; unfold GDiff; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [GDiff_zero_right]
      by_cases hk : k' + 1 < r
      · rw [Finset.sum_eq_single (k' + 1)]
        · simp
        · intro a _ hne; rw [if_neg hne, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      · rw [strictAGPoly_eq_zero_of_lt N (by omega), eval_zero]
        apply Finset.sum_eq_zero; intro a ha
        rw [if_neg (by have := Finset.mem_range.1 ha; omega), zero_mul]
    have hP3 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * (n + 1)) * ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsAG n d u q : ℚ))) =
        (q : ℚ) ^ (n * (n + 1)) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
          GDiff a 1 k' * (strictAGPoly n d a).eval (q : ℚ) := by
      have hpull : ∀ t ∈ Finset.range (k' + 2),
          (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ((q : ℚ) ^ (n * (n + 1)) * ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsAG n d u q : ℚ)) =
          (q : ℚ) ^ (n * (n + 1)) * ((-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ∑ u ∈ Finset.range t, (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsAG n d u q : ℚ)) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum,
          delta_sum_lt (k := k' + 1) (fun u => (u : ℚ) * ∑ d ∈ Finset.range (r - 2), (multichainsAG n d u q : ℚ)) (by omega)]
      congr 1
      simp only [Nat.add_sub_cancel]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      simp_rw [multichainsAG_eq_sum_strictAGPoly n d _ q, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      unfold GDiff
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _; ring
    have hP4 :
        (∑ t ∈ Finset.range (k' + 2), (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
          ((q : ℚ) ^ (n * (n + 1)) * ((multichainsAG n (r - 2) t q : ℚ) * (t : ℚ)))) =
        (q : ℚ) ^ (n * (n + 1)) * ∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * (strictAGPoly n (r - 2) a).eval (q : ℚ) := by
      rw [show r - 1 = (r - 2) + 1 by omega]
      have hpull : ∀ t ∈ Finset.range (k' + 2),
          (-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            ((q : ℚ) ^ (n * (n + 1)) * ((multichainsAG n (r - 2) t q : ℚ) * (t : ℚ))) =
          (q : ℚ) ^ (n * (n + 1)) * ((-1 : ℚ) ^ (k' + 1 - t) * (Nat.choose (k' + 1) t : ℚ) *
            (multichainsAG n (r - 2) t q : ℚ) * (t : ℚ)) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      congr 1
      simp_rw [multichainsAG_eq_sum_strictAGPoly n (r - 2) _ q, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      unfold GDiff; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hP1, hP2, hP3, hP4]
    have hsplit :
        (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          (choosePowPoly n s).eval (q : ℚ) *
            ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictAGPoly N d a).eval (q : ℚ)) =
        (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          if d = r - 2 ∧ s = 1 then 0
          else (choosePowPoly n s).eval (q : ℚ) *
            ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictAGPoly N d a).eval (q : ℚ)) +
        (q : ℚ) ^ n * ∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * (strictAGPoly N (r - 2) a).eval (q : ℚ) := by
      have h1 : ∀ d ∈ Finset.range (r - 1),
          (∑ s ∈ Finset.range (r - d),
            (choosePowPoly n s).eval (q : ℚ) *
              ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictAGPoly N d a).eval (q : ℚ)) =
          (∑ s ∈ Finset.range (r - d),
            if d = r - 2 ∧ s = 1 then 0
            else (choosePowPoly n s).eval (q : ℚ) *
              ∑ a ∈ Finset.range (d + 1), GDiff a s (k' + 1) * (strictAGPoly N d a).eval (q : ℚ)) +
          (if d = r - 2 then (q : ℚ) ^ n * ∑ a ∈ Finset.range (r - 1),
            GDiff a 1 (k' + 1) * (strictAGPoly N (r - 2) a).eval (q : ℚ) else 0) := by
        intro d hd
        by_cases hdr : d = r - 2
        · subst hdr
          rw [if_pos rfl, show r - (r - 2) = 2 by omega, show r - 2 + 1 = r - 1 by omega]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            true_and, Nat.zero_ne_one, ↓reduceIte, add_zero]
          rw [eval_choosePowPoly n 1, Nat.choose_one_right, Nat.cast_pow]
        · rw [if_neg hdr, add_zero]
          apply Finset.sum_congr rfl; intro s _; rw [if_neg (fun h => hdr h.1)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.2 (by omega))]
    rw [hsplit]
    have hfacN : ∀ a, (strictAGPoly N (r - 2) a).eval (q : ℚ) =
        ((q : ℚ) ^ (n + 1) * (qBinomPoly N (n - 1)).eval (q : ℚ)) *
          (strictAGPoly (n - 1) (r - 2) a).eval (q : ℚ) := fun a => by
      have hf := strictAGPoly_factor (N := N) (d := r - 2) (by omega) (by omega) a
      rw [show N - (r - 2 - 1) = n + 1 by omega, show r - 2 - 1 = n - 1 by omega] at hf
      rw [hf, eval_mul, eval_mul, eval_pow, eval_X]
    have hfacn : ∀ a, (strictAGPoly n (r - 2) a).eval (q : ℚ) =
        ((q : ℚ) ^ 1 * (qBinomPoly n (n - 1)).eval (q : ℚ)) *
          (strictAGPoly (n - 1) (r - 2) a).eval (q : ℚ) := fun a => by
      have hf := strictAGPoly_factor (N := n) (d := r - 2) (by omega) (by omega) a
      rw [show n - (r - 2 - 1) = 1 by omega, show r - 2 - 1 = n - 1 by omega] at hf
      rw [hf, eval_mul, eval_mul, eval_pow, eval_X]
    simp_rw [hfacN, hfacn]
    have hcomb_fac :
        (q : ℚ) ^ n * (∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * (((q : ℚ) ^ (n + 1) * (qBinomPoly N (n - 1)).eval (q : ℚ)) *
            (strictAGPoly (n - 1) (r - 2) a).eval (q : ℚ))) -
        (q : ℚ) ^ (n * (n + 1)) * (∑ a ∈ Finset.range (r - 1),
          GDiff a 1 (k' + 1) * (((q : ℚ) ^ 1 * (qBinomPoly n (n - 1)).eval (q : ℚ)) *
            (strictAGPoly (n - 1) (r - 2) a).eval (q : ℚ))) =
        ((q : ℚ) ^ n * ((q : ℚ) ^ (n + 1) * (qBinomPoly N (n - 1)).eval (q : ℚ)) -
         (q : ℚ) ^ (n * (n + 1)) * ((q : ℚ) ^ 1 * (qBinomPoly n (n - 1)).eval (q : ℚ))) *
          (∑ a ∈ Finset.range (r - 1), GDiff a 1 (k' + 1) * (strictAGPoly (n - 1) (r - 2) a).eval (q : ℚ)) := by
      have h1 : ∀ c b : ℚ, ∀ f : ℕ → ℚ,
          c * ∑ a ∈ Finset.range (r - 1), GDiff a 1 (k' + 1) * (b * f a) =
          (c * b) * ∑ a ∈ Finset.range (r - 1), GDiff a 1 (k' + 1) * f a := by
        intro c b f; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      rw [h1, h1, ← sub_mul]
    simp only [cPolyA, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_finsetSum,
      eval_smul, smul_eq_mul, apply_ite (eval (q : ℚ)), eval_zero]
    dsimp only [n, N] at hcomb_fac ⊢
    linarith

lemma eval_hPolyG {r : ℕ} (hr : 4 ≤ r) (q j : ℕ) :
    (hPolyG r j).eval (q : ℚ) = (evalG_h r q j : ℚ) := by
  unfold hPolyG evalG_h
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  apply Finset.sum_congr rfl; intro k _
  rw [eval_cPolyG hr]

lemma eval_hPolyA {r : ℕ} (hr : 4 ≤ r) (q j : ℕ) :
    (hPolyA r j).eval (q : ℚ) = (evalA_h r q j : ℚ) := by
  unfold hPolyA evalA_h
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  apply Finset.sum_congr rfl; intro k _
  rw [eval_cPolyA hr]

/-! #### Exact Leading-Order Degree & Coefficient Expansion for All Ranks `r ≥ 4` -/

/-- Exact top-exponent & leading-coefficient theorem for `cPolyG r k` (`r ≥ 4`, `E₀ = phiPG (2*(r-1)) (r-1)`). -/
theorem cPolyG_asymptotics {r : ℕ} (hr : 4 ≤ r) :
    let E₀ := phiPG (2 * (r - 1)) (r - 1)
    (∀ k ≤ r - 4, DegLe (cPolyG r k) (E₀ - 2)) ∧
    DegLe (cPolyG r (r - 3)) (E₀ - 1) ∧
    (cPolyG r (r - 3)).coeff (E₀ - 1) = ((r - 3 : ℕ) : ℚ) ^ 2 / 2 ∧
    DegLe (cPolyG r (r - 2)) (E₀ - 1) ∧
    (cPolyG r (r - 2)).coeff (E₀ - 1) = ((r : ℚ) * (2 * (r : ℚ) - 5)) / 2 ∧
    DegLe (cPolyG r (r - 1)) E₀ ∧
    (cPolyG r (r - 1)).coeff E₀ = 1 := by
  intro E₀
  set n := r - 1
  set N := 2 * n
  have hn3 : 3 ≤ n := by omega
  have hE0_val : E₀ = n * n + n * (n - 1) / 2 := by
    dsimp only [E₀, phiPG]; rw [show 2 * n - n = n by omega]
  have hE0_ge : 12 ≤ E₀ := by
    have h2 : 2 * E₀ = 2 * (n * n) + n * (n - 1) := by
      rw [hE0_val, mul_add, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have : 2 ≤ n - 1 := by omega
    nlinarith
  have hE_eq : phiPG N (r - 1) = E₀ := rfl
  -- Exponent comparison for Type I `(d, s)` (`d ≤ n - 1, d + s ≤ n`)
  have hExp_I : ∀ d s, d ≤ n - 1 → d + s ≤ n →
      phiPG N d + n * s + (n - d) * (n - d - 1) / 2 + n * (n - d - s) = E₀ := by
    intro d s hd hds
    have hstep := phiPG_step (N := N) (d := n) (j := d) (by omega) (by omega)
    rw [show N - n = n by omega] at hstep
    have h1 : (n - d) * n = n * s + n * (n - d - s) := by
      have hsub : n - d = s + (n - d - s) := by omega
      calc (n - d) * n = (s + (n - d - s)) * n := congrArg (· * n) hsub
        _ = n * s + n * (n - d - s) := by ring
    have hEn : phiPG N n = E₀ := rfl
    rw [hEn] at hstep
    omega
  -- Helper: double-cancellation term always has `DegLe _ (E₀ - 2)` for ALL `k ≥ 1`!
  have hCancel_deg : ∀ k,
      DegLe ((X ^ n * qBinomPoly N (r - 2) - X ^ (n * n) * qBinomPoly n (r - 2)) *
        ∑ a ∈ Finset.range (r - 1), GDiff a 1 (k + 1) • strictPGPoly (r - 2) (r - 2) a) (E₀ - 2) := by
    intro k
    have h1 := degLe_proj_double_cancel hn3
    rw [show n - 1 = r - 2 by omega] at h1
    have h2 : DegLe (∑ a ∈ Finset.range (r - 1), GDiff a 1 (k + 1) • strictPGPoly (r - 2) (r - 2) a)
        (phiPG (r - 2) (r - 2)) := by
      apply degLe_sum; intro a ha
      have ha_le : a ≤ r - 2 := by have := Finset.mem_range.1 ha; omega
      exact degLe_smul _ (degLe_mono (degLe_strictPGPoly le_rfl ha_le) (Nat.sub_le _ _))
    have hmul := degLe_mul h1 h2
    have hsum_le : (n * n + n - 3) + phiPG (r - 2) (r - 2) ≤ E₀ - 2 := by
      unfold phiPG; simp only [Nat.sub_self, mul_zero, zero_add]
      have h1' : 2 * ((r - 2) * (r - 3) / 2) = (r - 2) * (r - 3) := by
        simpa [show r - 2 - 1 = r - 3 by omega] using Nat.mul_div_cancel' (Nat.even_mul_pred_self (r - 2)).two_dvd
      have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hr2 : r - 2 = n - 1 := by omega
      have hr3 : r - 3 = n - 2 := by omega
      rw [show r - 2 - 1 = r - 3 by omega]
      rw [hr2, hr3] at h1' ⊢
      have hE2 : 2 * E₀ = 2 * (n * n) + n * (n - 1) := by rw [hE0_val, mul_add, h2']
      have h3 : 3 ≤ n * n + n := by nlinarith
      have hgoal : 2 * ((n * n + n - 3) + (n - 1) * (n - 2) / 2) ≤ 2 * (E₀ - 2) := by
        rw [mul_add, h1']
        zify [h3, show 2 ≤ E₀ by omega, show 1 ≤ n by omega, show 2 ≤ n by omega] at hE2 ⊢
        nlinarith
      omega
    exact degLe_mono hmul hsum_le
  -- Helper: Type I term `(d, s) ≠ (r - 2, 1)` has `DegLe _ (E₀ - 2)` unless `(d, s) = (r - 3, 2)`!
  have hT1_other : ∀ k d s, d < r - 1 → s < r - d → ¬ (d = r - 2 ∧ s = 1) → ¬ (d = r - 3 ∧ s = 2) →
      DegLe (choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictPGPoly N d a)
        (E₀ - 2) := by
    intro k d s hd hs hne1 hne2
    have h1 := degLe_choosePowPoly n s
    have h2 : DegLe (∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictPGPoly N d a) (phiPG N d) := by
      apply degLe_sum; intro a ha
      exact degLe_smul _ (degLe_mono (degLe_strictPGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (Nat.sub_le _ _))
    have hmul := degLe_mul h1 h2
    have hE := hExp_I d s (by omega) (by omega)
    have hle : n * s + phiPG N d ≤ E₀ - 2 := by
      by_cases hsum : d + s < n
      · have : 1 ≤ n - d - s := by omega
        have : n ≤ n * (n - d - s) := Nat.le_mul_of_pos_right n (by omega)
        omega
      · have hds : d + s = n := by omega
        have hs_ge3 : 3 ≤ s := by
          rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | rfl | h3
          · omega
          · exfalso; exact hne1 ⟨by omega, rfl⟩
          · exfalso; exact hne2 ⟨by omega, rfl⟩
          · exact h3
        have hgap3 : 3 ≤ (n - d) * (n - d - 1) / 2 := by
          have : n - d = s := by omega
          rw [this]
          have : 2 ≤ s - 1 := by omega
          have : 6 ≤ s * (s - 1) := by nlinarith
          omega
        omega
    exact degLe_mono hmul hle
  -- Helper: `(d, s) = (r - 3, 2)` term has `DegLe _ (E₀ - 1)` always, and:
  --  - for `k + 1 ≤ r - 4`: `DegLe _ (E₀ - 2)`;
  --  - for `k + 1 = r - 3`: coeff `(r - 3)^2 / 2` at `E₀ - 1`;
  --  - for `k + 1 = r - 2`: coeff `(r - 2)(2r - 5) / 2` at `E₀ - 1`!
  have hT1_main_deg : ∀ k,
      DegLe (choosePowPoly n 2 * ∑ a ∈ Finset.range (r - 3 + 1),
        GDiff a 2 (k + 1) • strictPGPoly N (r - 3) a) (E₀ - 1) := by
    intro k
    have h1 := degLe_choosePowPoly n 2
    have h2 : DegLe (∑ a ∈ Finset.range (r - 3 + 1), GDiff a 2 (k + 1) • strictPGPoly N (r - 3) a)
        (phiPG N (r - 3)) := by
      apply degLe_sum; intro a ha
      exact degLe_smul _ (degLe_mono (degLe_strictPGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (Nat.sub_le _ _))
    have hE := hExp_I (r - 3) 2 (by omega) (by omega)
    have hnd : n - (r - 3) = 2 := by omega
    rw [hnd] at hE
    exact degLe_mono (degLe_mul h1 h2) (by omega)
  have hT1_main_coeff : ∀ k,
      (choosePowPoly n 2 * ∑ a ∈ Finset.range (r - 3 + 1),
        GDiff a 2 (k + 1) • strictPGPoly N (r - 3) a).coeff (E₀ - 1) =
      GDiff (r - 3) 2 (k + 1) / 2 := by
    intro k
    have hE := hExp_I (r - 3) 2 (by omega) (by omega)
    have hnd : n - (r - 3) = 2 := by omega
    rw [hnd] at hE
    have hsum_eq : E₀ - 1 = n * 2 + phiPG N (r - 3) := by omega
    have h1 := degLe_choosePowPoly n 2
    have h2 : DegLe (∑ a ∈ Finset.range (r - 3 + 1), GDiff a 2 (k + 1) • strictPGPoly N (r - 3) a)
        (phiPG N (r - 3)) := by
      apply degLe_sum; intro a ha
      exact degLe_smul _ (degLe_mono (degLe_strictPGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (Nat.sub_le _ _))
    rw [hsum_eq, coeff_mul_of_degLe h1 h2, coeff_top_choosePowPoly (by omega) 2, finsetSum_coeff]
    rw [Finset.sum_eq_single (r - 3)]
    · rw [coeff_smul, smul_eq_mul, coeff_top_strictPGPoly (by omega), mul_one]
      norm_num [Nat.factorial]; ring
    · intro a ha hne
      have halt : a < r - 3 := by have := Finset.mem_range.1 ha; omega
      rw [coeff_smul, smul_eq_mul]
      have h0 : (strictPGPoly N (r - 3) a).coeff (phiPG N (r - 3)) = 0 :=
        degLe_strictPGPoly (by omega) halt.le (phiPG N (r - 3)) (by
          have hpos : 1 ≤ phiPG N (r - 3) := by
            unfold phiPG
            exact le_trans (Nat.mul_le_mul (show 1 ≤ r - 3 by omega) (show 1 ≤ N - (r - 3) by omega))
              (Nat.le_add_right _ _)
          omega)
      rw [h0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
  -- Helper: Type III excess `X^(n^2) * ∑_{d < r - 2} ∑_a G(a, 1, k) F_H(d, a)`
  have hPhiH_le : ∀ d < r - 2, phiPG n d ≤ phiPG n (r - 3) ∧
      n * n + phiPG n (r - 3) = E₀ - 1 := by
    intro d hd
    have hstep := phiPG_step (N := n) (d := n) (j := r - 3) (by omega) le_rfl
    simp only [Nat.sub_self, mul_zero, add_zero] at hstep
    have hnd : n - (r - 3) = 2 := by omega
    rw [hnd] at hstep
    have hphin : phiPG n n = n * (n - 1) / 2 := by unfold phiPG; simp
    rw [hphin] at hstep
    refine ⟨?_, by omega⟩
    by_cases hdeq : d = r - 3
    · rw [hdeq]
    · have hst := phiPG_step (N := n) (d := r - 3) (j := d) (by omega) (by omega)
      omega
  have hPhiH_strict : ∀ d < r - 3, n * n + phiPG n d ≤ E₀ - 2 := by
    intro d hd
    have hst := phiPG_step (N := n) (d := r - 3) (j := d) hd (by omega)
    have h1 : 1 ≤ (r - 3 - d) * (n - (r - 3)) := by
      have : 1 ≤ r - 3 - d := by omega
      have : 2 ≤ n - (r - 3) := by omega
      nlinarith
    have h2 := (hPhiH_le (r - 3) (by omega)).2
    omega
  have hT3_deg : ∀ k,
      DegLe (X ^ (n * n) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
        GDiff a 1 k • strictPGPoly n d a) (E₀ - 1) := by
    intro k
    have hinner : DegLe (∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
        GDiff a 1 k • strictPGPoly n d a) (phiPG n (r - 3)) := by
      apply degLe_sum; intro d hd
      apply degLe_sum; intro a ha
      have ha_le : a ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hd_lt : d < r - 2 := Finset.mem_range.1 hd
      exact degLe_smul _ (degLe_mono (degLe_strictPGPoly (by omega) ha_le)
        ((Nat.sub_le _ _).trans (hPhiH_le d hd_lt).1))
    have hmul := degLe_mul (degLe_X_pow (n * n)) hinner
    rwa [(hPhiH_le (r - 3) (by omega)).2] at hmul
  have hT3_coeff : ∀ k,
      (X ^ (n * n) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
        GDiff a 1 k • strictPGPoly n d a).coeff (E₀ - 1) = GDiff (r - 3) 1 k := by
    intro k
    have heq := (hPhiH_le (r - 3) (by omega)).2
    rw [← heq, add_comm, coeff_X_pow_mul, finsetSum_coeff]
    rw [Finset.sum_eq_single (r - 3)]
    · rw [finsetSum_coeff, Finset.sum_eq_single (r - 3)]
      · rw [coeff_smul, smul_eq_mul, coeff_top_strictPGPoly (by omega), mul_one]
      · intro a ha hne
        have halt : a < r - 3 := by have := Finset.mem_range.1 ha; omega
        rw [coeff_smul, smul_eq_mul]
        have hpos : 1 ≤ phiPG n (r - 3) := by
          unfold phiPG
          exact le_trans (Nat.mul_le_mul (show 1 ≤ r - 3 by omega) (show 1 ≤ n - (r - 3) by omega))
            (Nat.le_add_right _ _)
        rw [degLe_strictPGPoly (by omega) halt.le (phiPG n (r - 3)) (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
    · intro d hd hne
      have hdlt : d < r - 3 := by have := Finset.mem_range.1 hd; omega
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero; intro a ha
      rw [coeff_smul, smul_eq_mul]
      have hlt : phiPG n d < phiPG n (r - 3) := by
        have := hPhiH_strict d hdlt; omega
      rw [degLe_strictPGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (phiPG n (r - 3)) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  -- Helper: split Type I double sum into `(r - 3, 2)` + rest (which has `DegLe _ (E₀ - 2)`)
  have hT1_sum_deg : ∀ k,
      DegLe (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        if d = r - 2 ∧ s = 1 then 0
        else choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictPGPoly N d a) (E₀ - 1) := by
    intro k
    apply degLe_sum; intro d hd
    apply degLe_sum; intro s hs
    split_ifs with h1
    · exact degLe_zero _
    · by_cases h2 : d = r - 3 ∧ s = 2
      · rcases h2 with ⟨rfl, rfl⟩; exact hT1_main_deg k
      · exact degLe_mono (hT1_other k d s (Finset.mem_range.1 hd) (Finset.mem_range.1 hs) h1 h2) (by omega)
  have hT1_sum_coeff : ∀ k,
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        if d = r - 2 ∧ s = 1 then 0
        else choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictPGPoly N d a).coeff (E₀ - 1) =
      GDiff (r - 3) 2 (k + 1) / 2 := by
    intro k
    rw [finsetSum_coeff, Finset.sum_eq_single (r - 3)]
    · rw [finsetSum_coeff, Finset.sum_eq_single 2]
      · rw [if_neg (by omega)]; exact hT1_main_coeff k
      · intro s hs hne
        split_ifs with h1
        · exact coeff_zero _
        · exact hT1_other k (r - 3) s (by omega) (Finset.mem_range.1 hs) h1 (fun h => hne h.2) (E₀ - 1) (by omega)
      · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
    · intro d hd hne
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero; intro s hs
      split_ifs with h1
      · exact coeff_zero _
      · exact hT1_other k d s (Finset.mem_range.1 hd) (Finset.mem_range.1 hs) h1 (fun h => hne h.1) (E₀ - 1) (by omega)
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  -- Assemble all four claims!
  have hc_le4 : ∀ k ≤ r - 4, DegLe (cPolyG r k) (E₀ - 2) := by
    intro k hk
    cases k with
    | zero => simpa [cPolyG] using degLe_C (1 : ℚ) (E₀ - 2)
    | succ k' =>
      have hdeg1 : DegLe (cPolyG r (k' + 1)) (E₀ - 1) := by
        unfold cPolyG
        refine degLe_add (degLe_add (degLe_add (hT1_sum_deg k') (degLe_mono (hCancel_deg k') (by omega))) ?_) (hT3_deg k')
        exact degLe_mono (degLe_strictPGPoly (by omega) (by omega)) (by rw [hE_eq]; omega)
      apply degLe_pred_of_coeff_zero hdeg1
      unfold cPolyG
      simp only [coeff_add]
      rw [hT1_sum_coeff k', GDiff_eq_zero_of_lt (by omega : k' + 1 < r - 3), zero_div]
      rw [hCancel_deg k' (E₀ - 1) (by omega)]
      rw [degLe_strictPGPoly (N := N) (d := r - 1) (a := k' + 1) (by omega) (by omega) (E₀ - 1) (by rw [hE_eq]; omega)]
      rw [hT3_coeff k', GDiff_eq_zero_of_lt (by omega : k' < r - 3)]
      norm_num
  have hcr3_deg : DegLe (cPolyG r (r - 3)) (E₀ - 1) := by
    rw [show r - 3 = (r - 4) + 1 by omega]
    unfold cPolyG
    refine degLe_add (degLe_add (degLe_add (hT1_sum_deg (r - 4)) (degLe_mono (hCancel_deg (r - 4)) (by omega))) ?_) (hT3_deg (r - 4))
    exact degLe_mono (degLe_strictPGPoly (by omega) (by omega)) (by rw [hE_eq]; omega)
  have hcr3_coeff : (cPolyG r (r - 3)).coeff (E₀ - 1) = ((r - 3 : ℕ) : ℚ) ^ 2 / 2 := by
    rw [show r - 3 = (r - 4) + 1 by omega]
    unfold cPolyG
    simp only [coeff_add]
    rw [hT1_sum_coeff (r - 4), hCancel_deg (r - 4) (E₀ - 1) (by omega),
        show r - 4 + 1 = r - 3 by omega, GDiff_self]
    rw [degLe_strictPGPoly (N := N) (d := r - 1) (a := r - 3) (by omega) (by omega) (E₀ - 1) (by rw [hE_eq]; omega)]
    rw [hT3_coeff (r - 4), GDiff_eq_zero_of_lt (by omega : r - 4 < r - 3)]
    ring
  have hcr2_deg : DegLe (cPolyG r (r - 2)) (E₀ - 1) := by
    rw [show r - 2 = (r - 3) + 1 by omega]
    unfold cPolyG
    refine degLe_add (degLe_add (degLe_add (hT1_sum_deg (r - 3)) (degLe_mono (hCancel_deg (r - 3)) (by omega))) ?_) (hT3_deg (r - 3))
    exact degLe_mono (degLe_strictPGPoly (by omega) (by omega)) (by rw [hE_eq]; omega)
  have hcr2_coeff : (cPolyG r (r - 2)).coeff (E₀ - 1) = ((r : ℚ) * (2 * (r : ℚ) - 5)) / 2 := by
    rw [show r - 2 = (r - 3) + 1 by omega]
    unfold cPolyG
    simp only [coeff_add]
    rw [hT1_sum_coeff (r - 3), GDiff_succ]
    rw [hCancel_deg (r - 3) (E₀ - 1) (by omega)]
    have hP2c : (strictPGPoly N (r - 1) (r - 3 + 1)).coeff (E₀ - 1) = ((r - 2 : ℕ) : ℚ) := by
      have := coeff_sub_one_strictPGPoly (N := N) (d := r - 1) (by omega) (by omega)
      simpa [show r - 1 - 1 = r - 2 by omega, show r - 3 + 1 = r - 2 by omega, hE_eq] using this
    rw [hP2c, hT3_coeff (r - 3), GDiff_self, pow_one]
    have hcast1 : ((r - 3 : ℕ) : ℚ) = (r : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ r)]; norm_num
    have hcast2 : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
    rw [show ((r - 3 + 1 : ℕ) : ℚ) = ((r - 3 : ℕ) : ℚ) + 1 by push_cast; ring, hcast1, hcast2]
    ring
  have hcr1_deg : DegLe (cPolyG r (r - 1)) E₀ := by
    rw [show r - 1 = (r - 2) + 1 by omega]
    unfold cPolyG
    refine degLe_add (degLe_add (degLe_add (degLe_mono (hT1_sum_deg (r - 2)) (by omega))
      (degLe_mono (hCancel_deg (r - 2)) (by omega))) ?_) (degLe_mono (hT3_deg (r - 2)) (by omega))
    have h := degLe_strictPGPoly (N := N) (d := r - 1) (a := r - 1) (by omega) le_rfl
    simpa [show r - 2 + 1 = r - 1 by omega, hE_eq] using h
  have hcr1_coeff : (cPolyG r (r - 1)).coeff E₀ = 1 := by
    rw [show r - 1 = (r - 2) + 1 by omega]
    unfold cPolyG
    simp only [coeff_add]
    rw [hT1_sum_deg (r - 2) E₀ (by omega), hCancel_deg (r - 2) E₀ (by omega), hT3_deg (r - 2) E₀ (by omega)]
    rw [show r - 2 + 1 = r - 1 by omega, ← hE_eq, coeff_top_strictPGPoly (by omega)]
    ring
  exact ⟨hc_le4, hcr3_deg, hcr3_coeff, hcr2_deg, hcr2_coeff, hcr1_deg, hcr1_coeff⟩

/-- Exact top-exponent & leading-coefficient theorem for `cPolyA r k` (`r ≥ 4`, `E₀ = phiAG (2*(r-2)) (r-1)`). -/
theorem cPolyA_asymptotics {r : ℕ} (hr : 4 ≤ r) :
    let E₀ := phiAG (2 * (r - 2)) (r - 1)
    (∀ k ≤ r - 4, DegLe (cPolyA r k) (E₀ - 2)) ∧
    DegLe (cPolyA r (r - 3)) (E₀ - 1) ∧
    (cPolyA r (r - 3)).coeff (E₀ - 1) = ((r - 3 : ℕ) : ℚ) ^ 2 / 2 ∧
    DegLe (cPolyA r (r - 2)) (E₀ - 1) ∧
    (cPolyA r (r - 2)).coeff (E₀ - 1) = ((r : ℚ) * (2 * (r : ℚ) - 5)) / 2 ∧
    DegLe (cPolyA r (r - 1)) E₀ ∧
    (cPolyA r (r - 1)).coeff E₀ = 1 := by
  intro E₀
  set n := r - 2
  set N := 2 * n
  have hn2 : 2 ≤ n := by omega
  have hE0_val : E₀ = (n + 1) * n + (n + 1) * n / 2 := by
    dsimp only [E₀, phiAG]
    rw [if_neg (by omega : r - 1 ≠ 0)]
    rw [show r - 1 = n + 1 by omega, Nat.add_sub_cancel, show 2 * (r - 2) = 2 * n from rfl,
        show 2 * n - n = n by omega]
  have hE0_ge : 9 ≤ E₀ := by
    have h2 : 2 * E₀ = 2 * ((n + 1) * n) + (n + 1) * n := by
      rw [hE0_val, mul_add]
      congr 1
      simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
    nlinarith
  have hE_eq : phiAG N (r - 1) = E₀ := rfl
  have hExp_I : ∀ d s, d ≤ n → d + s ≤ n + 1 →
      phiAG N d + n * s + (n + 1 - d) * (n - d) / 2 + n * (n + 1 - d - s) = E₀ := by
    intro d s hd hds
    by_cases hd0 : d = 0
    · subst hd0
      simp only [phiAG, ↓reduceIte, zero_add, Nat.sub_zero]
      have h1 : n * s + n * (n + 1 - s) = n * (n + 1) := by
        have : s + (n + 1 - s) = n + 1 := by omega
        calc n * s + n * (n + 1 - s) = n * (s + (n + 1 - s)) := by ring
          _ = n * (n + 1) := by rw [this]
      rw [hE0_val]; ring_nf at h1 ⊢; omega
    · have hstep := phiAG_step (N := N) (d := n + 1) (j := d) (by omega) (by omega)
      rw [if_neg hd0, show N - (n + 1 - 1) = n by omega, show n + 1 - d - 1 = n - d by omega] at hstep
      have h1 : (n + 1 - d) * n = n * s + n * (n + 1 - d - s) := by
        have hsub : n + 1 - d = s + (n + 1 - d - s) := by omega
        calc (n + 1 - d) * n = (s + (n + 1 - d - s)) * n := congrArg (· * n) hsub
          _ = n * s + n * (n + 1 - d - s) := by ring
      have : E₀ = phiAG N (n + 1) := by dsimp only [E₀]; rw [show r - 1 = n + 1 by omega]
      omega
  have hCancel_deg : ∀ k,
      DegLe ((X ^ n * (X ^ (n + 1) * qBinomPoly N (n - 1)) - X ^ (n * (n + 1)) * (X ^ 1 * qBinomPoly n (n - 1))) *
        ∑ a ∈ Finset.range (r - 1), GDiff a 1 (k + 1) • strictAGPoly (n - 1) (r - 2) a) (E₀ - 2) := by
    intro k
    have h1 := degLe_aff_double_cancel hn2
    have h2 : DegLe (∑ a ∈ Finset.range (r - 1), GDiff a 1 (k + 1) • strictAGPoly (n - 1) (r - 2) a)
        (phiAG (n - 1) (r - 2)) := by
      apply degLe_sum; intro a ha
      have ha_le : a ≤ r - 2 := by have := Finset.mem_range.1 ha; omega
      exact degLe_smul _ (degLe_mono (degLe_strictAGPoly (by omega) ha_le) (Nat.sub_le _ _))
    have hmul := degLe_mul h1 h2
    have hsum_le : (n * n + 2 * n - 2) + phiAG (n - 1) (r - 2) ≤ E₀ - 2 := by
      unfold phiAG
      rw [if_neg (by omega : r - 2 ≠ 0), show r - 2 = n by omega, Nat.sub_self,
          mul_zero, zero_add]
      have h1' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have h2' : 2 * ((n + 1) * n / 2) = (n + 1) * n := by
        simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
      have hE2 : 2 * E₀ = 2 * ((n + 1) * n) + (n + 1) * n := by rw [hE0_val, mul_add, h2']
      have h3 : 2 ≤ n * n + 2 * n := by nlinarith
      have hgoal : 2 * ((n * n + 2 * n - 2) + n * (n - 1) / 2) ≤ 2 * (E₀ - 2) := by
        rw [mul_add, h1']
        zify [h3, show 2 ≤ E₀ by omega, show 1 ≤ n by omega] at hE2 ⊢
        nlinarith
      omega
    exact degLe_mono hmul hsum_le
  have hT1_other : ∀ k d s, d < r - 1 → s < r - d → ¬ (d = r - 2 ∧ s = 1) → ¬ (d = r - 3 ∧ s = 2) →
      DegLe (choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictAGPoly N d a)
        (E₀ - 2) := by
    intro k d s hd hs hne1 hne2
    have h1 := degLe_choosePowPoly n s
    have h2 : DegLe (∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictAGPoly N d a) (phiAG N d) := by
      apply degLe_sum; intro a ha
      exact degLe_smul _ (degLe_mono (degLe_strictAGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (Nat.sub_le _ _))
    have hmul := degLe_mul h1 h2
    have hE := hExp_I d s (by omega) (by omega)
    have hle : n * s + phiAG N d ≤ E₀ - 2 := by
      by_cases hsum : d + s < n + 1
      · have : n ≤ n * (n + 1 - d - s) := Nat.le_mul_of_pos_right n (by omega)
        omega
      · have hds : d + s = n + 1 := by omega
        have hs_ge3 : 3 ≤ s := by
          rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | rfl | h3
          · omega
          · exfalso; exact hne1 ⟨by omega, rfl⟩
          · exfalso; exact hne2 ⟨by omega, rfl⟩
          · exact h3
        have hgap3 : 3 ≤ (n + 1 - d) * (n - d) / 2 := by
          have h1' : n + 1 - d = s := by omega
          have h2' : n - d = s - 1 := by omega
          rw [h1', h2']
          have : 2 ≤ s - 1 := by omega
          have : 6 ≤ s * (s - 1) := by nlinarith
          omega
        omega
    exact degLe_mono hmul hle
  have hT1_main_deg : ∀ k,
      DegLe (choosePowPoly n 2 * ∑ a ∈ Finset.range (r - 3 + 1),
        GDiff a 2 (k + 1) • strictAGPoly N (r - 3) a) (E₀ - 1) := by
    intro k
    have h1 := degLe_choosePowPoly n 2
    have h2 : DegLe (∑ a ∈ Finset.range (r - 3 + 1), GDiff a 2 (k + 1) • strictAGPoly N (r - 3) a)
        (phiAG N (r - 3)) := by
      apply degLe_sum; intro a ha
      exact degLe_smul _ (degLe_mono (degLe_strictAGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (Nat.sub_le _ _))
    have hE := hExp_I (r - 3) 2 (by omega) (by omega)
    have h1' : n + 1 - (r - 3) = 2 := by omega
    have h2' : n - (r - 3) = 1 := by omega
    rw [h1', h2'] at hE
    exact degLe_mono (degLe_mul h1 h2) (by omega)
  have hT1_main_coeff : ∀ k,
      (choosePowPoly n 2 * ∑ a ∈ Finset.range (r - 3 + 1),
        GDiff a 2 (k + 1) • strictAGPoly N (r - 3) a).coeff (E₀ - 1) =
      GDiff (r - 3) 2 (k + 1) / 2 := by
    intro k
    have hE := hExp_I (r - 3) 2 (by omega) (by omega)
    have h1' : n + 1 - (r - 3) = 2 := by omega
    have h2' : n - (r - 3) = 1 := by omega
    rw [h1', h2'] at hE
    have hsum_eq : E₀ - 1 = n * 2 + phiAG N (r - 3) := by omega
    have h1 := degLe_choosePowPoly n 2
    have h2 : DegLe (∑ a ∈ Finset.range (r - 3 + 1), GDiff a 2 (k + 1) • strictAGPoly N (r - 3) a)
        (phiAG N (r - 3)) := by
      apply degLe_sum; intro a ha
      exact degLe_smul _ (degLe_mono (degLe_strictAGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))) (Nat.sub_le _ _))
    rw [hsum_eq, coeff_mul_of_degLe h1 h2, coeff_top_choosePowPoly (by omega) 2, finsetSum_coeff]
    rw [Finset.sum_eq_single (r - 3)]
    · rw [coeff_smul, smul_eq_mul, coeff_top_strictAGPoly (by omega), mul_one]
      norm_num [Nat.factorial]; ring
    · intro a ha hne
      have halt : a < r - 3 := by have := Finset.mem_range.1 ha; omega
      rw [coeff_smul, smul_eq_mul]
      have hpos : 1 ≤ phiAG N (r - 3) := by
        unfold phiAG; rw [if_neg (by omega)]
        exact le_trans (Nat.mul_le_mul (show 1 ≤ r - 3 by omega) (show 1 ≤ N - (r - 3 - 1) by omega))
          (Nat.le_add_right _ _)
      rw [degLe_strictAGPoly (by omega) halt.le (phiAG N (r - 3)) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
  have hPhiH_le : ∀ d < r - 2, phiAG n d ≤ phiAG n (r - 3) ∧
      n * (n + 1) + phiAG n (r - 3) = E₀ - 1 := by
    intro d hd
    have hstep := phiAG_step (N := n) (d := n + 1) (j := r - 3) (by omega) (by omega)
    rw [if_neg (by omega : r - 3 ≠ 0), show n - (n + 1 - 1) = 0 by omega, mul_zero, add_zero,
        show n + 1 - (r - 3) = 2 by omega] at hstep
    have hphin : phiAG n (n + 1) = (n + 1) * n / 2 := by
      unfold phiAG; rw [if_neg (by omega), Nat.add_sub_cancel, Nat.sub_self, mul_zero, zero_add]
    rw [hphin] at hstep
    refine ⟨?_, by rw [hE0_val]; ring_nf at hstep ⊢; omega⟩
    by_cases hdeq : d = r - 3
    · rw [hdeq]
    · by_cases hd0 : d = 0
      · subst hd0; simp [phiAG]
      · have hst := phiAG_step (N := n) (d := r - 3) (j := d) (by omega) (by omega)
        rw [if_neg hd0] at hst; omega
  have hPhiH_strict : ∀ d < r - 3, n * (n + 1) + phiAG n d ≤ E₀ - 2 := by
    intro d hd
    have h2 := (hPhiH_le (r - 3) (by omega)).2
    by_cases hd0 : d = 0
    · subst hd0
      have hpos : 2 ≤ phiAG n (r - 3) := by
        unfold phiAG; rw [if_neg (by omega)]
        exact le_trans (by norm_num : 2 ≤ 1 * 2)
          (le_trans (Nat.mul_le_mul (show 1 ≤ r - 3 by omega) (show 2 ≤ n - (r - 3 - 1) by omega))
            (Nat.le_add_right _ _))
      simp only [phiAG, ↓reduceIte, add_zero]; omega
    · have hst := phiAG_step (N := n) (d := r - 3) (j := d) hd (by omega)
      rw [if_neg hd0] at hst
      have h1 : 1 ≤ (r - 3 - d) * (n - (r - 3 - 1)) := by
        have : 1 ≤ r - 3 - d := by omega
        have : 2 ≤ n - (r - 3 - 1) := by omega
        nlinarith
      omega
  have hT3_deg : ∀ k,
      DegLe (X ^ (n * (n + 1)) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
        GDiff a 1 k • strictAGPoly n d a) (E₀ - 1) := by
    intro k
    have hinner : DegLe (∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
        GDiff a 1 k • strictAGPoly n d a) (phiAG n (r - 3)) := by
      apply degLe_sum; intro d hd
      apply degLe_sum; intro a ha
      have ha_le : a ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hd_lt : d < r - 2 := Finset.mem_range.1 hd
      exact degLe_smul _ (degLe_mono (degLe_strictAGPoly (by omega) ha_le)
        ((Nat.sub_le _ _).trans (hPhiH_le d hd_lt).1))
    have hmul := degLe_mul (degLe_X_pow (n * (n + 1))) hinner
    rwa [(hPhiH_le (r - 3) (by omega)).2] at hmul
  have hT3_coeff : ∀ k,
      (X ^ (n * (n + 1)) * ∑ d ∈ Finset.range (r - 2), ∑ a ∈ Finset.range (d + 1),
        GDiff a 1 k • strictAGPoly n d a).coeff (E₀ - 1) = GDiff (r - 3) 1 k := by
    intro k
    have heq := (hPhiH_le (r - 3) (by omega)).2
    rw [← heq, add_comm (n * (n + 1)), coeff_X_pow_mul, finsetSum_coeff]
    rw [Finset.sum_eq_single (r - 3)]
    · rw [finsetSum_coeff, Finset.sum_eq_single (r - 3)]
      · rw [coeff_smul, smul_eq_mul, coeff_top_strictAGPoly (by omega), mul_one]
      · intro a ha hne
        have halt : a < r - 3 := by have := Finset.mem_range.1 ha; omega
        rw [coeff_smul, smul_eq_mul]
        have hpos : 1 ≤ phiAG n (r - 3) := by
          unfold phiAG; rw [if_neg (by omega)]
          exact le_trans (Nat.mul_le_mul (show 1 ≤ r - 3 by omega) (show 1 ≤ n - (r - 3 - 1) by omega))
            (Nat.le_add_right _ _)
        rw [degLe_strictAGPoly (by omega) halt.le (phiAG n (r - 3)) (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
    · intro d hd hne
      have hdlt : d < r - 3 := by have := Finset.mem_range.1 hd; omega
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero; intro a ha
      rw [coeff_smul, smul_eq_mul]
      have hlt : phiAG n d < phiAG n (r - 3) := by
        have := hPhiH_strict d hdlt; omega
      rw [degLe_strictAGPoly (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (phiAG n (r - 3)) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  have hT1_sum_deg : ∀ k,
      DegLe (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        if d = r - 2 ∧ s = 1 then 0
        else choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictAGPoly N d a) (E₀ - 1) := by
    intro k
    apply degLe_sum; intro d hd
    apply degLe_sum; intro s hs
    split_ifs with h1
    · exact degLe_zero _
    · by_cases h2 : d = r - 3 ∧ s = 2
      · rcases h2 with ⟨rfl, rfl⟩; exact hT1_main_deg k
      · exact degLe_mono (hT1_other k d s (Finset.mem_range.1 hd) (Finset.mem_range.1 hs) h1 h2) (by omega)
  have hT1_sum_coeff : ∀ k,
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        if d = r - 2 ∧ s = 1 then 0
        else choosePowPoly n s * ∑ a ∈ Finset.range (d + 1), GDiff a s (k + 1) • strictAGPoly N d a).coeff (E₀ - 1) =
      GDiff (r - 3) 2 (k + 1) / 2 := by
    intro k
    rw [finsetSum_coeff, Finset.sum_eq_single (r - 3)]
    · rw [finsetSum_coeff, Finset.sum_eq_single 2]
      · rw [if_neg (by omega)]; exact hT1_main_coeff k
      · intro s hs hne
        split_ifs with h1
        · exact coeff_zero _
        · exact hT1_other k (r - 3) s (by omega) (Finset.mem_range.1 hs) h1 (fun h => hne h.2) (E₀ - 1) (by omega)
      · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
    · intro d hd hne
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero; intro s hs
      split_ifs with h1
      · exact coeff_zero _
      · exact hT1_other k d s (Finset.mem_range.1 hd) (Finset.mem_range.1 hs) h1 (fun h => hne h.1) (E₀ - 1) (by omega)
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  have hc_le4 : ∀ k ≤ r - 4, DegLe (cPolyA r k) (E₀ - 2) := by
    intro k hk
    cases k with
    | zero => simpa [cPolyA] using degLe_C (1 : ℚ) (E₀ - 2)
    | succ k' =>
      have hdeg1 : DegLe (cPolyA r (k' + 1)) (E₀ - 1) := by
        unfold cPolyA
        refine degLe_add (degLe_add (degLe_add (hT1_sum_deg k') (degLe_mono (hCancel_deg k') (by omega))) ?_) (hT3_deg k')
        exact degLe_mono (degLe_strictAGPoly (by omega) (by omega)) (by rw [hE_eq]; omega)
      apply degLe_pred_of_coeff_zero hdeg1
      unfold cPolyA
      simp only [coeff_add]
      rw [hT1_sum_coeff k', GDiff_eq_zero_of_lt (by omega : k' + 1 < r - 3), zero_div]
      rw [hCancel_deg k' (E₀ - 1) (by omega)]
      rw [degLe_strictAGPoly (N := N) (d := r - 1) (a := k' + 1) (by omega) (by omega) (E₀ - 1) (by rw [hE_eq]; omega)]
      rw [hT3_coeff k', GDiff_eq_zero_of_lt (by omega : k' < r - 3)]
      norm_num
  have hcr3_deg : DegLe (cPolyA r (r - 3)) (E₀ - 1) := by
    rw [show r - 3 = (r - 4) + 1 by omega]
    unfold cPolyA
    refine degLe_add (degLe_add (degLe_add (hT1_sum_deg (r - 4)) (degLe_mono (hCancel_deg (r - 4)) (by omega))) ?_) (hT3_deg (r - 4))
    exact degLe_mono (degLe_strictAGPoly (by omega) (by omega)) (by rw [hE_eq]; omega)
  have hcr3_coeff : (cPolyA r (r - 3)).coeff (E₀ - 1) = ((r - 3 : ℕ) : ℚ) ^ 2 / 2 := by
    rw [show r - 3 = (r - 4) + 1 by omega]
    unfold cPolyA
    simp only [coeff_add]
    rw [hT1_sum_coeff (r - 4), hCancel_deg (r - 4) (E₀ - 1) (by omega),
        show r - 4 + 1 = r - 3 by omega, GDiff_self]
    rw [degLe_strictAGPoly (N := N) (d := r - 1) (a := r - 3) (by omega) (by omega) (E₀ - 1) (by rw [hE_eq]; omega)]
    rw [hT3_coeff (r - 4), GDiff_eq_zero_of_lt (by omega : r - 4 < r - 3)]
    ring
  have hcr2_deg : DegLe (cPolyA r (r - 2)) (E₀ - 1) := by
    rw [show r - 2 = (r - 3) + 1 by omega]
    unfold cPolyA
    refine degLe_add (degLe_add (degLe_add (hT1_sum_deg (r - 3)) (degLe_mono (hCancel_deg (r - 3)) (by omega))) ?_) (hT3_deg (r - 3))
    exact degLe_mono (degLe_strictAGPoly (by omega) (by omega)) (by rw [hE_eq]; omega)
  have hcr2_coeff : (cPolyA r (r - 2)).coeff (E₀ - 1) = ((r : ℚ) * (2 * (r : ℚ) - 5)) / 2 := by
    rw [show r - 2 = (r - 3) + 1 by omega]
    unfold cPolyA
    simp only [coeff_add]
    rw [hT1_sum_coeff (r - 3), GDiff_succ]
    rw [hCancel_deg (r - 3) (E₀ - 1) (by omega)]
    have hP2c : (strictAGPoly N (r - 1) (r - 3 + 1)).coeff (E₀ - 1) = ((r - 2 : ℕ) : ℚ) := by
      have := coeff_sub_one_strictAGPoly (N := N) (d := r - 1) (by omega) (by omega)
      simpa [show r - 1 - 1 = r - 2 by omega, show r - 3 + 1 = r - 2 by omega, hE_eq] using this
    rw [hP2c, hT3_coeff (r - 3), GDiff_self, pow_one]
    have hcast1 : ((r - 3 : ℕ) : ℚ) = (r : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ r)]; norm_num
    have hcast2 : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
    rw [show ((r - 3 + 1 : ℕ) : ℚ) = ((r - 3 : ℕ) : ℚ) + 1 by push_cast; ring, hcast1, hcast2]
    ring
  have hcr1_deg : DegLe (cPolyA r (r - 1)) E₀ := by
    rw [show r - 1 = (r - 2) + 1 by omega]
    unfold cPolyA
    refine degLe_add (degLe_add (degLe_add (degLe_mono (hT1_sum_deg (r - 2)) (by omega))
      (degLe_mono (hCancel_deg (r - 2)) (by omega))) ?_) (degLe_mono (hT3_deg (r - 2)) (by omega))
    have h := degLe_strictAGPoly (N := N) (d := r - 1) (a := r - 1) (by omega) le_rfl
    simpa [show r - 2 + 1 = r - 1 by omega, hE_eq] using h
  have hcr1_coeff : (cPolyA r (r - 1)).coeff E₀ = 1 := by
    rw [show r - 1 = (r - 2) + 1 by omega]
    unfold cPolyA
    simp only [coeff_add]
    rw [hT1_sum_deg (r - 2) E₀ (by omega), hCancel_deg (r - 2) E₀ (by omega), hT3_deg (r - 2) E₀ (by omega)]
    rw [show r - 2 + 1 = r - 1 by omega, ← hE_eq, coeff_top_strictAGPoly (by omega)]
    ring
  exact ⟨hc_le4, hcr3_deg, hcr3_coeff, hcr2_deg, hcr2_coeff, hcr1_deg, hcr1_coeff⟩

/-- Shared passage from `cPoly` asymptotics to strict valley `h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}`
for every `r ≥ 11` and all sufficiently large `q`! -/
private lemma hPoly_valley_of_cPoly_asymptotics {r E₀ : ℕ} (hr : 11 ≤ r) (hE : 2 ≤ E₀)
    (cP : ℕ → Polynomial ℚ) (hEval : ℕ → ℕ → ℤ)
    (hbridge : ∀ (q j : ℕ), (∑ k ∈ Finset.range (j + 1),
      ((-1 : ℚ) ^ (j - k) * (Nat.choose (r - 1 - k) (j - k) : ℚ)) • cP k).eval (q : ℚ) = (hEval q j : ℚ))
    (hc4 : ∀ k ≤ r - 4, DegLe (cP k) (E₀ - 2))
    (hc3_d : DegLe (cP (r - 3)) (E₀ - 1))
    (hc3_c : (cP (r - 3)).coeff (E₀ - 1) = ((r - 3 : ℕ) : ℚ) ^ 2 / 2)
    (hc2_d : DegLe (cP (r - 2)) (E₀ - 1))
    (hc2_c : (cP (r - 2)).coeff (E₀ - 1) = ((r : ℚ) * (2 * (r : ℚ) - 5)) / 2)
    (hc1_d : DegLe (cP (r - 1)) E₀)
    (hc1_c : (cP (r - 1)).coeff E₀ = 1) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      hEval q (r - 4) < hEval q (r - 3) ∧
      hEval q (r - 2) < hEval q (r - 3) ∧
      hEval q (r - 2) < hEval q (r - 1) ∧
      0 < hEval q (r - 1) := by
  let hP (j : ℕ) : Polynomial ℚ :=
    ∑ k ∈ Finset.range (j + 1), ((-1 : ℚ) ^ (j - k) * (Nat.choose (r - 1 - k) (j - k) : ℚ)) • cP k
  have hh4_d : DegLe (hP (r - 4)) (E₀ - 2) := by
    apply degLe_sum; intro k hk
    exact degLe_smul _ (hc4 k (by have := Finset.mem_range.1 hk; omega))
  have hh3_d : DegLe (hP (r - 3)) (E₀ - 1) := by
    apply degLe_sum; intro k hk
    have hkle : k ≤ r - 3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    by_cases hkeq : k = r - 3
    · subst hkeq; exact degLe_smul _ hc3_d
    · exact degLe_smul _ (degLe_mono (hc4 k (by omega)) (by omega))
  have hh3_c : (hP (r - 3)).coeff (E₀ - 1) = ((r : ℚ) - 3) ^ 2 / 2 := by
    dsimp only [hP]
    rw [finsetSum_coeff, Finset.sum_eq_single (r - 3)]
    · rw [coeff_smul, smul_eq_mul, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, one_mul, hc3_c]
      rw [Nat.cast_sub (by omega : 3 ≤ r)]; norm_num
    · intro k hk hne
      rw [coeff_smul, smul_eq_mul, hc4 k (by have := Finset.mem_range.1 hk; omega) (E₀ - 1) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
  have hh2_d : DegLe (hP (r - 2)) (E₀ - 1) := by
    apply degLe_sum; intro k hk
    have hkle : k ≤ r - 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    by_cases h2 : k = r - 2
    · subst h2; exact degLe_smul _ hc2_d
    · by_cases h3 : k = r - 3
      · subst h3; exact degLe_smul _ hc3_d
      · exact degLe_smul _ (degLe_mono (hc4 k (by omega)) (by omega))
  have hh2_c : (hP (r - 2)).coeff (E₀ - 1) = (7 * (r : ℚ) - 18) / 2 := by
    dsimp only [hP]
    rw [finsetSum_coeff]
    have hpair : ({r - 3, r - 2} : Finset ℕ) ⊆ Finset.range (r - 2 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by omega)]
      simp only [coeff_smul, smul_eq_mul, show r - 2 - (r - 3) = 1 by omega,
        show r - 1 - (r - 3) = 2 by omega, Nat.sub_self, pow_one, pow_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, hc3_c, hc2_c]
      rw [Nat.cast_sub (by omega : 3 ≤ r), show Nat.choose 2 1 = 2 by decide]
      push_cast
      ring
    · intro k hk hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [coeff_smul, smul_eq_mul, hc4 k (by have := Finset.mem_range.1 hk; omega) (E₀ - 1) (by omega), mul_zero]
  have hh1_d : DegLe (hP (r - 1)) E₀ := by
    apply degLe_sum; intro k hk
    have hkle : k ≤ r - 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    by_cases h1 : k = r - 1
    · subst h1; exact degLe_smul _ hc1_d
    · by_cases h2 : k = r - 2
      · subst h2; exact degLe_smul _ (degLe_mono hc2_d (by omega))
      · by_cases h3 : k = r - 3
        · subst h3; exact degLe_smul _ (degLe_mono hc3_d (by omega))
        · exact degLe_smul _ (degLe_mono (hc4 k (by omega)) (by omega))
  have hh1_c : (hP (r - 1)).coeff E₀ = 1 := by
    dsimp only [hP]
    rw [finsetSum_coeff, Finset.sum_eq_single (r - 1)]
    · rw [coeff_smul, smul_eq_mul, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, one_mul, hc1_c]
    · intro k hk hne
      have hkle : k ≤ r - 2 := by have := Finset.mem_range.1 hk; omega
      rw [coeff_smul, smul_eq_mul]
      have h0 : (cP k).coeff E₀ = 0 := by
        by_cases h2 : k = r - 2
        · subst h2; exact hc2_d E₀ (by omega)
        · by_cases h3 : k = r - 3
          · subst h3; exact hc3_d E₀ (by omega)
          · exact hc4 k (by omega) E₀ (by omega)
      rw [h0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
  -- Apply `exists_eval_pos_of_degLe_coeff_pos` to all three differences!
  have hrq : (11 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hd1 : DegLe (hP (r - 3) - hP (r - 4)) (E₀ - 1) := degLe_sub hh3_d (degLe_mono hh4_d (by omega))
  have hc1' : 0 < (hP (r - 3) - hP (r - 4)).coeff (E₀ - 1) := by
    rw [coeff_sub, hh3_c, hh4_d (E₀ - 1) (by omega), sub_zero]
    nlinarith
  obtain ⟨Q1, hQ1⟩ := exists_eval_pos_of_degLe_coeff_pos hd1 hc1'
  have hd2 : DegLe (hP (r - 3) - hP (r - 2)) (E₀ - 1) := degLe_sub hh3_d hh2_d
  have hc2' : 0 < (hP (r - 3) - hP (r - 2)).coeff (E₀ - 1) := by
    rw [coeff_sub, hh3_c, hh2_c]
    -- `((r - 3)^2 - (7r - 18)) / 2 = (r^2 - 13r + 27) / 2 = ((r - 11)(r - 2) + 5) / 2 > 0` for `r ≥ 11`!
    nlinarith
  obtain ⟨Q2, hQ2⟩ := exists_eval_pos_of_degLe_coeff_pos hd2 hc2'
  have hd3 : DegLe (hP (r - 1) - hP (r - 2)) E₀ := degLe_sub hh1_d (degLe_mono hh2_d (by omega))
  have hc3' : 0 < (hP (r - 1) - hP (r - 2)).coeff E₀ := by
    rw [coeff_sub, hh1_c, hh2_d E₀ (by omega), sub_zero]
    norm_num
  obtain ⟨Q3, hQ3⟩ := exists_eval_pos_of_degLe_coeff_pos hd3 hc3'
  obtain ⟨Q4, hQ4⟩ := exists_eval_pos_of_degLe_coeff_pos hh1_d (by rw [hh1_c]; norm_num : (0 : ℚ) < (hP (r - 1)).coeff E₀)
  refine ⟨max Q1 (max Q2 (max Q3 Q4)), fun q hq => ?_⟩
  have h1 := hQ1 q (le_trans (le_max_left _ _) hq)
  have h2 := hQ2 q (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq)
  have h3 := hQ3 q (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq)
  have h4 := hQ4 q (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq)
  simp only [eval_sub, hP, hbridge] at h1 h2 h3 h4
  exact ⟨by exact_mod_cast (sub_pos.1 h1), by exact_mod_cast (sub_pos.1 h2),
         by exact_mod_cast (sub_pos.1 h3), by exact_mod_cast h4⟩

/-- **Theorem A (All-Rank `r ≥ 11` Asymptotic Disproof for `𝒜_{r,q}`):**
For EVERY rank `r ≥ 11`, there exists `Q₀` such that for all `q ≥ Q₀`,
`evalA_h r q` has the strict valley `h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}` (with `0 < h_{r-1}`)
and is therefore strictly non-unimodal! -/
theorem evalA_h_not_unimodal_eventually {r : ℕ} (hr : 11 ≤ r) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      evalA_h r q (r - 4) < evalA_h r q (r - 3) ∧
      evalA_h r q (r - 2) < evalA_h r q (r - 3) ∧
      evalA_h r q (r - 2) < evalA_h r q (r - 1) ∧
      0 < evalA_h r q (r - 1) ∧
      ¬ IsUnimodalSeq (evalA_h r q) (r - 1) := by
  obtain ⟨hc4, hc3_d, hc3_c, hc2_d, hc2_c, hc1_d, hc1_c⟩ := cPolyA_asymptotics (r := r) (by omega)
  have hE : 2 ≤ phiAG (2 * (r - 2)) (r - 1) := by
    unfold phiAG; rw [if_neg (by omega)]
    exact le_trans (by norm_num : 2 ≤ 10 * 9)
      (le_trans (Nat.mul_le_mul (show 10 ≤ r - 1 by omega)
        (show 9 ≤ 2 * (r - 2) - (r - 1 - 1) by omega)) (Nat.le_add_right _ _))
  obtain ⟨Q₀, hQ₀⟩ := hPoly_valley_of_cPoly_asymptotics hr hE (cPolyA r) (evalA_h r)
    (fun q j => eval_hPolyA (r := r) (by omega) q j) hc4 hc3_d hc3_c hc2_d hc2_c hc1_d hc1_c
  refine ⟨Q₀, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hQ₀ q hq
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro ⟨m, hmr, hinc, hdec⟩
  by_cases hm : m ≤ r - 3
  · have := hdec (r - 2) (r - 1) (by omega) (by omega) le_rfl
    linarith
  · have := hinc (r - 3) (r - 2) (by omega) (by omega)
    linarith

/-- **Theorem A (All-Rank `r ≥ 11` Asymptotic Disproof for `𝒢_{r,q}`):**
For EVERY rank `r ≥ 11`, there exists `Q₀` such that for all `q ≥ Q₀`,
`evalG_h r q` has the strict valley `h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}` (with `0 < h_{r-1}`)
and is therefore strictly non-unimodal! -/
theorem evalG_h_not_unimodal_eventually {r : ℕ} (hr : 11 ≤ r) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      evalG_h r q (r - 4) < evalG_h r q (r - 3) ∧
      evalG_h r q (r - 2) < evalG_h r q (r - 3) ∧
      evalG_h r q (r - 2) < evalG_h r q (r - 1) ∧
      0 < evalG_h r q (r - 1) ∧
      ¬ IsUnimodalSeq (evalG_h r q) (r - 1) := by
  obtain ⟨hc4, hc3_d, hc3_c, hc2_d, hc2_c, hc1_d, hc1_c⟩ := cPolyG_asymptotics (r := r) (by omega)
  have hE : 2 ≤ phiPG (2 * (r - 1)) (r - 1) := by
    unfold phiPG
    exact le_trans (by norm_num : 2 ≤ 10 * 10)
      (le_trans (Nat.mul_le_mul (show 10 ≤ r - 1 by omega)
        (show 10 ≤ 2 * (r - 1) - (r - 1) by omega)) (Nat.le_add_right _ _))
  obtain ⟨Q₀, hQ₀⟩ := hPoly_valley_of_cPoly_asymptotics hr hE (cPolyG r) (evalG_h r)
    (fun q j => eval_hPolyG (r := r) (by omega) q j) hc4 hc3_d hc3_c hc2_d hc2_c hc1_d hc1_c
  refine ⟨Q₀, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hQ₀ q hq
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro ⟨m, hmr, hinc, hdec⟩
  by_cases hm : m ≤ r - 3
  · have := hdec (r - 2) (r - 1) (by omega) (by omega) le_rfl
    linarith
  · have := hinc (r - 3) (r - 2) (by omega) (by omega)
    linarith

end AllRankAsymptotics

/-! ### Part 3: Pure-Kernel Rank-10 Global Certification via Integer DP + Greedy Horner Positivity -/

section Rank10GlobalCertification

/-- Two polynomials in `ℚ[X]` of degree `≤ D` that agree at `0, 1, ..., D` are identically equal. -/
lemma poly_eq_of_eval_nat_eq {P Q : Polynomial ℚ} {D : ℕ}
    (hP : DegLe P D) (hQ : DegLe Q D)
    (heq : ∀ q : ℕ, q ≤ D → P.eval (q : ℚ) = Q.eval (q : ℚ)) :
    P = Q := by
  by_contra hne
  have hRne : P - Q ≠ 0 := sub_ne_zero.2 hne
  have hRdeg : (P - Q).natDegree ≤ D :=
    natDegree_le_iff_coeff_eq_zero.2 (degLe_sub hP hQ)
  have hsub : (Finset.range (D + 1)).image (Nat.cast : ℕ → ℚ) ⊆ (P - Q).roots.toFinset := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, IsRoot.def, eval_sub,
        heq q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)), sub_self]
  have hcard1 : ((Finset.range (D + 1)).image (Nat.cast : ℕ → ℚ)).card = D + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 := Finset.card_le_card hsub
  have hcard3 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
  have hcard4 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' _
  omega

/-- Evaluate a little-endian `List ℤ` polynomial at `x : ℤ`. -/
def evalZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: p, x => a + x * evalZ p x

lemma evalZ_append (p q : List ℤ) (x : ℤ) :
    evalZ (p ++ q) x = evalZ p x + x ^ p.length * evalZ q x := by
  induction p with
  | nil => simp [evalZ]
  | cons a p ih =>
    simp only [List.cons_append, evalZ, ih, List.length_cons, pow_succ]
    ring

/-- Strict tail-recursive Horner evaluation of a big-endian `List ℤ` polynomial (O(1) kernel stack!). -/
def evalZRevLoop (x acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | a :: rest =>
      match Int.add a (Int.mul x acc) with
      | Int.ofNat 0 => evalZRevLoop x (Int.ofNat 0) rest
      | Int.ofNat (n + 1) => evalZRevLoop x (Int.ofNat (n + 1)) rest
      | Int.negSucc 0 => evalZRevLoop x (Int.negSucc 0) rest
      | Int.negSucc (n + 1) => evalZRevLoop x (Int.negSucc (n + 1)) rest

/-- Constant-stack kernel evaluation of a little-endian `List ℤ` polynomial. -/
def evalZFast (p : List ℤ) (x : ℤ) : ℤ :=
  evalZRevLoop x 0 p.reverse

lemma evalZRevLoop_eq (x acc : ℤ) (l : List ℤ) :
    evalZRevLoop x acc l = evalZ l.reverse x + acc * x ^ l.length := by
  induction l generalizing acc with
  | nil => simp [evalZRevLoop, evalZ]
  | cons a rest ih =>
    have hstep : evalZRevLoop x acc (a :: rest) = evalZRevLoop x (a + x * acc) rest := by
      change (match Int.add a (Int.mul x acc) with
              | Int.ofNat 0 => evalZRevLoop x (Int.ofNat 0) rest
              | Int.ofNat (n + 1) => evalZRevLoop x (Int.ofNat (n + 1)) rest
              | Int.negSucc 0 => evalZRevLoop x (Int.negSucc 0) rest
              | Int.negSucc (n + 1) => evalZRevLoop x (Int.negSucc (n + 1)) rest) =
             evalZRevLoop x (Int.add a (Int.mul x acc)) rest
      cases Int.add a (Int.mul x acc) with
      | ofNat n => cases n <;> rfl
      | negSucc n => cases n <;> rfl
    rw [hstep, ih, List.reverse_cons, evalZ_append, List.length_reverse, List.length_cons, pow_succ]
    simp only [evalZ, mul_zero, add_zero]
    ring

lemma evalZFast_eq_evalZ (p : List ℤ) (x : ℤ) : evalZFast p x = evalZ p x := by
  unfold evalZFast
  rw [evalZRevLoop_eq, List.reverse_reverse, zero_mul, add_zero]

/-- Embed a little-endian `List ℤ` polynomial into `Polynomial ℚ`. -/
noncomputable def toPolyQ : List ℤ → Polynomial ℚ
  | [] => 0
  | a :: p => C (a : ℚ) + X * toPolyQ p

lemma eval_toPolyQ (p : List ℤ) (x : ℤ) :
    (toPolyQ p).eval (x : ℚ) = (evalZ p x : ℚ) := by
  induction p with
  | nil => simp [toPolyQ, evalZ]
  | cons a p ih =>
    simp only [toPolyQ, evalZ, eval_add, eval_C, eval_mul, eval_X, ih, Int.cast_add, Int.cast_mul]

lemma degLe_toPolyQ (p : List ℤ) : DegLe (toPolyQ p) (p.length - 1) := by
  induction p with
  | nil => simpa [toPolyQ] using degLe_zero 0
  | cons a p ih =>
    cases p with
    | nil => simpa [toPolyQ] using degLe_C (a : ℚ) 0
    | cons b rest =>
      simp only [toPolyQ, List.length_cons, Nat.add_sub_cancel]
      refine degLe_add (degLe_C (a : ℚ) _) ?_
      have hX : DegLe (X : Polynomial ℚ) 1 := by simpa using degLe_X_pow 1
      have hmul := degLe_mul hX ih
      simp only [List.length_cons, Nat.add_sub_cancel] at hmul
      exact degLe_mono hmul (by omega)

/-- Structural tail-recursive negation in big-endian (reversed) order. -/
def pNegRevLoop (acc : List ℤ) : List ℤ → List ℤ
  | [] => acc
  | b :: q => pNegRevLoop (Int.neg b :: acc) q

lemma evalZ_pNegRevLoop (acc q : List ℤ) (x : ℤ) :
    evalZ (pNegRevLoop acc q).reverse x =
      evalZ acc.reverse x - x ^ acc.length * evalZ q x := by
  induction q generalizing acc with
  | nil => simp [pNegRevLoop, evalZ]
  | cons b q ih =>
    rw [pNegRevLoop, ih, List.reverse_cons, evalZ_append,
        List.length_reverse, List.length_cons, pow_succ]
    have hneg : Int.neg b = -b := rfl
    simp only [evalZ, mul_zero, add_zero, hneg]
    ring

/-- Structural tail-recursive subtraction producing `(p - q)` directly in big-endian order. -/
def pSubRevLoop (acc : List ℤ) : List ℤ → List ℤ → List ℤ
  | [], q => pNegRevLoop acc q
  | a :: p, [] => pSubRevLoop (a :: acc) p []
  | a :: p, b :: q => pSubRevLoop (Int.sub a b :: acc) p q

lemma evalZ_pSubRevLoop (acc p q : List ℤ) (x : ℤ) :
    evalZ (pSubRevLoop acc p q).reverse x =
      evalZ acc.reverse x + x ^ acc.length * (evalZ p x - evalZ q x) := by
  induction p generalizing acc q with
  | nil =>
    rw [pSubRevLoop, evalZ_pNegRevLoop]
    simp only [evalZ, zero_sub, mul_neg]
    ring
  | cons a p ih =>
    cases q with
    | nil =>
      rw [pSubRevLoop, ih, List.reverse_cons, evalZ_append,
          List.length_reverse, List.length_cons, pow_succ]
      simp only [evalZ, mul_zero, add_zero]
      ring
    | cons b q =>
      rw [pSubRevLoop, ih, List.reverse_cons, evalZ_append,
          List.length_reverse, List.length_cons, pow_succ]
      have hsub : Int.sub a b = a - b := rfl
      simp only [evalZ, mul_zero, add_zero, hsub]
      ring

/-- Strict tail-recursive one-pass greedy Horner positivity certifier on a big-endian `List ℤ`
at threshold `c ≥ 0`: certifies `0 < evalZ l.reverse q` for EVERY `q ≥ c` in O(1) kernel stack! -/
def hornerPosLoop (c v : ℤ) : List ℤ → Bool
  | [] =>
      match v with
      | Int.ofNat (_ + 1) => true
      | _ => false
  | a :: rest =>
      match Int.add a (Int.mul c v) with
      | Int.ofNat (k + 1) => hornerPosLoop c (Int.ofNat (k + 1)) rest
      | _ => false

lemma hornerPosLoop_spec {c : ℤ} (hc : 0 ≤ c) (l : List ℤ) :
    ∀ (v : ℤ) (y : ℤ → ℤ),
      0 ≤ v → (∀ q : ℤ, c ≤ q → v ≤ y q) →
      hornerPosLoop c v l = true →
      ∀ q : ℤ, c ≤ q → 0 < evalZ l.reverse q + y q * q ^ l.length := by
  induction l with
  | nil =>
    intro v y _ hvy hok q hq
    simp only [hornerPosLoop] at hok
    have hv_pos : 0 < v := by
      cases v with
      | ofNat n =>
        cases n with
        | zero => simp at hok
        | succ k => exact Int.natCast_pos.2 (Nat.succ_pos k)
      | negSucc _ => simp at hok
    have hle := hvy q hq
    simp only [List.reverse_nil, evalZ, List.length_nil, pow_zero, mul_one, zero_add]
    linarith
  | cons a rest ih =>
    intro v y hv hvy hok q hq
    simp only [hornerPosLoop] at hok
    have hadd_eq : Int.add a (Int.mul c v) = a + c * v := rfl
    cases hmatch : Int.add a (Int.mul c v) with
    | negSucc _ => rw [hmatch] at hok; simp at hok
    | ofNat n =>
      cases n with
      | zero => rw [hmatch] at hok; simp at hok
      | succ k =>
        rw [hmatch] at hok
        have hv'_eq : (Int.ofNat (k + 1) : ℤ) = a + c * v := by rw [← hmatch, hadd_eq]
        have hv'_nonneg : (0 : ℤ) ≤ Int.ofNat (k + 1) := Int.natCast_nonneg (k + 1)
        have hv'_le : ∀ q' : ℤ, c ≤ q' → (Int.ofNat (k + 1) : ℤ) ≤ a + q' * y q' := by
          intro q' hq'
          rw [hv'_eq]
          have h1 : c * v ≤ q' * v := mul_le_mul_of_nonneg_right hq' hv
          have h2 : q' * v ≤ q' * y q' := mul_le_mul_of_nonneg_left (hvy q' hq') (le_trans hc hq')
          linarith
        have hres := ih (Int.ofNat (k + 1)) (fun q' => a + q' * y q') hv'_nonneg hv'_le hok q hq
        rw [List.reverse_cons, evalZ_append, List.length_reverse, List.length_cons, pow_succ]
        simp only [evalZ, mul_zero, add_zero]
        have hring : evalZ rest.reverse q + q ^ rest.length * a + y q * (q ^ rest.length * q) =
            evalZ rest.reverse q + (a + q * y q) * q ^ rest.length := by ring
        rw [hring]
        exact hres

lemma evalZ_sub_pos_of_hornerPos {c : ℤ} (hc : 0 ≤ c) {p q_poly : List ℤ}
    (hp : hornerPosLoop c 0 (pSubRevLoop [] p q_poly) = true) {q : ℤ} (hq : c ≤ q) :
    evalZ q_poly q < evalZ p q := by
  have h := hornerPosLoop_spec hc (pSubRevLoop [] p q_poly) 0 (fun _ => 0) le_rfl (fun _ _ => le_rfl) hp q hq
  rw [evalZ_pSubRevLoop, zero_mul, add_zero] at h
  simp only [List.reverse_nil, evalZ, List.length_nil, pow_zero, one_mul, zero_add] at h
  linarith

/-! #### Fast Strict Call-by-Value Native-GMP Integer DP Evaluator for `9! * h_j(q)` -/

lemma list_map_range_getD {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp

/-- Forces a list to WHNF before passing it to continuation `k` (prevents kernel thunk duplication). -/
def withForcedList {α β : Type*} (l : List α) (k : List α → β) : β :=
  match l with
  | [] => k []
  | x :: xs => k (x :: xs)

lemma withForcedList_eq {α β : Type*} (l : List α) (k : List α → β) :
    withForcedList l k = k l := by
  cases l <;> rfl

/-- Tail-recursive list forcer evaluating every `ℕ` entry to a reduced GMP literal. -/
def forceNatList : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc =>
      match x with
      | 0 => forceNatList xs (0 :: acc)
      | m + 1 => forceNatList xs ((m + 1) :: acc)

lemma forceNatList_eq (l acc : List ℕ) : forceNatList l acc = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp [forceNatList]
  | cons x xs ih =>
    have hstep : forceNatList (x :: xs) acc = forceNatList xs (x :: acc) := by
      cases x <;> rfl
    rw [hstep, ih, List.reverse_cons, List.append_assoc]; rfl

/-- Tail-recursive list forcer evaluating every `ℤ` entry to a reduced GMP literal. -/
def forceIntList : List ℤ → List ℤ → List ℤ
  | [], acc => acc.reverse
  | x :: xs, acc =>
      match x with
      | Int.ofNat 0 => forceIntList xs (Int.ofNat 0 :: acc)
      | Int.ofNat (m + 1) => forceIntList xs (Int.ofNat (m + 1) :: acc)
      | Int.negSucc 0 => forceIntList xs (Int.negSucc 0 :: acc)
      | Int.negSucc (m + 1) => forceIntList xs (Int.negSucc (m + 1) :: acc)

lemma forceIntList_eq (l acc : List ℤ) : forceIntList l acc = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp [forceIntList]
  | cons x xs ih =>
    have hstep : forceIntList (x :: xs) acc = forceIntList xs (x :: acc) := by
      cases x with
      | ofNat n => cases n <;> rfl
      | negSucc n => cases n <;> rfl
    rw [hstep, ih, List.reverse_cons, List.append_assoc]; rfl

/-- Strict tail-recursive summation of `f` over `0..n-1` in `ℕ` (O(1) kernel stack). -/
def sumNatLoop (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
      match Nat.add acc (f k) with
      | 0 => sumNatLoop f k 0
      | m + 1 => sumNatLoop f k (m + 1)

lemma sumNatLoop_eq (f : ℕ → ℕ) (n acc : ℕ) :
    sumNatLoop f n acc = acc + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp [sumNatLoop]
  | succ k ih =>
    have hstep : sumNatLoop f (k + 1) acc = sumNatLoop f k (acc + f k) := by
      change (match Nat.add acc (f k) with
              | 0 => sumNatLoop f k 0
              | m + 1 => sumNatLoop f k (m + 1)) =
             sumNatLoop f k (Nat.add acc (f k))
      cases Nat.add acc (f k) <;> rfl
    rw [hstep, ih, Finset.sum_range_succ]; omega

/-- Strict tail-recursive summation of `f` over `0..n-1` in `ℤ` (O(1) kernel stack). -/
def sumIntLoop (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc =>
      match Int.add acc (f k) with
      | Int.ofNat 0 => sumIntLoop f k (Int.ofNat 0)
      | Int.ofNat (m + 1) => sumIntLoop f k (Int.ofNat (m + 1))
      | Int.negSucc 0 => sumIntLoop f k (Int.negSucc 0)
      | Int.negSucc (m + 1) => sumIntLoop f k (Int.negSucc (m + 1))

lemma sumIntLoop_eq (f : ℕ → ℤ) (n : ℕ) (acc : ℤ) :
    sumIntLoop f n acc = acc + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp [sumIntLoop]
  | succ k ih =>
    have hstep : sumIntLoop f (k + 1) acc = sumIntLoop f k (acc + f k) := by
      change (match Int.add acc (f k) with
              | Int.ofNat 0 => sumIntLoop f k (Int.ofNat 0)
              | Int.ofNat (m + 1) => sumIntLoop f k (Int.ofNat (m + 1))
              | Int.negSucc 0 => sumIntLoop f k (Int.negSucc 0)
              | Int.negSucc (m + 1) => sumIntLoop f k (Int.negSucc (m + 1))) =
             sumIntLoop f k (Int.add acc (f k))
      cases Int.add acc (f k) with
      | ofNat m => cases m <;> rfl
      | negSucc m => cases m <;> rfl
    rw [hstep, ih, Finset.sum_range_succ]; ring

def nextQBRowNat (q : ℕ) (prev : List ℕ) : List ℕ :=
  1 :: (List.range prev.length).map (fun j => q ^ (j + 1) * prev.getD (j + 1) 0 + prev.getD j 0)

def qbRowNat (q : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextQBRowNat q (qbRowNat q n)

lemma qbRowNat_length (q n : ℕ) : (qbRowNat q n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qbRowNat, nextQBRowNat, ih]

lemma qbRowNat_getD (q n k : ℕ) : (qbRowNat q n).getD k 0 = qBinom n k q := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [qbRowNat, nextQBRowNat, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD]
      by_cases hk : k' < (qbRowNat q n).length
      · rw [List.getElem?_map, List.getElem?_range hk]
        simp only [Option.map_some, Option.getD_some, ih (k' + 1), ih k', qBinom]
      · have hgt : n < k' := by rw [qbRowNat_length] at hk; omega
        rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
        simp only [qBinom, qBinom_eq_zero_of_lt (by omega : n < k' + 1),
          qBinom_eq_zero_of_lt hgt, mul_zero, add_zero]

/-- Strict iterative reversed table of `q`-binomial rows `0..N` (forces every row to GMP literals). -/
def qbRevTblLoop (q : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, acc => acc
  | step + 1, acc =>
      let prev := acc.headD [1]
      match forceNatList (nextQBRowNat q prev) [] with
      | [] => qbRevTblLoop q step ([] :: acc)
      | r0 :: rs => qbRevTblLoop q step ((r0 :: rs) :: acc)

def qbRevTblNat (q N : ℕ) : List (List ℕ) :=
  qbRevTblLoop q N [[1]]

lemma qbRevTblLoop_getD (q : ℕ) : ∀ (step n : ℕ) (acc : List (List ℕ)),
    (∀ k ≤ n, acc.getD (n - k) [] = qbRowNat q k) →
    acc.headD [1] = qbRowNat q n →
    ∀ k ≤ n + step, (qbRevTblLoop q step acc).getD (n + step - k) [] = qbRowNat q k := by
  intro step
  induction step with
  | zero => intro n acc hget _ k hk; simpa [qbRevTblLoop] using hget k hk
  | succ step ih =>
    intro n acc hget hhead k hk
    have hforce : forceNatList (nextQBRowNat q (acc.headD [1])) [] = qbRowNat q (n + 1) := by
      rw [forceNatList_eq, List.reverse_nil, List.nil_append, hhead]; rfl
    have hstep_eq : qbRevTblLoop q (step + 1) acc =
        qbRevTblLoop q step (qbRowNat q (n + 1) :: acc) := by
      conv_lhs => rw [qbRevTblLoop]
      rw [hforce]
      cases qbRowNat q (n + 1) <;> rfl
    rw [hstep_eq, show n + (step + 1) - k = (n + 1) + step - k by omega]
    refine ih (n + 1) (qbRowNat q (n + 1) :: acc) ?_ rfl k (by omega)
    intro j hj
    by_cases hjeq : j = n + 1
    · subst hjeq; simp
    · rw [show n + 1 - j = (n - j) + 1 by omega, List.getD_cons_succ]
      exact hget j (by omega)

lemma qbRevTblNat_getD (q : ℕ) {N n : ℕ} (hn : n ≤ N) :
    (qbRevTblNat q N).getD (N - n) [] = qbRowNat q n := by
  have h0 : ∀ k ≤ 0, ([[1]] : List (List ℕ)).getD (0 - k) [] = qbRowNat q k := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  have h := qbRevTblLoop_getD q N 0 [[1]] h0 rfl n (by omega)
  simpa [qbRevTblNat] using h

def qbGetNat (N : ℕ) (tbl : List (List ℕ)) (n k : ℕ) : ℕ :=
  (tbl.getD (N - n) []).getD k 0

lemma qbGetNat_eq (q : ℕ) {N n : ℕ} (hn : n ≤ N) (k : ℕ) :
    qbGetNat N (qbRevTblNat q N) n k = qBinom n k q := by
  rw [qbGetNat, qbRevTblNat_getD q hn, qbRowNat_getD]

def nextMCPGRow (N maxD : ℕ) (tbl : List (List ℕ)) (prev : List ℕ) : List ℕ :=
  (List.range (maxD + 1)).map (fun d =>
    sumNatLoop (fun j => prev.getD j 0 * qbGetNat N tbl (N - j) (d - j)) (d + 1) 0)

def nextMCAGRow (N maxD q : ℕ) (tbl : List (List ℕ)) (prev : List ℕ) : List ℕ :=
  1 :: (List.range maxD).map (fun d =>
    prev.getD 0 0 * (q ^ (N - d) * qbGetNat N tbl N d) +
    sumNatLoop (fun j => prev.getD (j + 1) 0 * qbGetNat N tbl (N - j) (d - j)) (d + 1) 0)

/-- Strict iterative reversed table of `multichainsPG` vectors for `t = 0..step`. -/
def mcPGRevTblLoop (N maxD : ℕ) (tbl : List (List ℕ)) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, acc => acc
  | step + 1, acc =>
      let prev := acc.headD []
      match forceNatList (nextMCPGRow N maxD tbl prev) [] with
      | [] => mcPGRevTblLoop N maxD tbl step ([] :: acc)
      | r0 :: rs => mcPGRevTblLoop N maxD tbl step ((r0 :: rs) :: acc)

/-- Strict iterative reversed table of `multichainsAG` vectors for `t = 0..step`. -/
def mcAGRevTblLoop (N maxD q : ℕ) (tbl : List (List ℕ)) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, acc => acc
  | step + 1, acc =>
      let prev := acc.headD []
      match forceNatList (nextMCAGRow N maxD q tbl prev) [] with
      | [] => mcAGRevTblLoop N maxD q tbl step ([] :: acc)
      | r0 :: rs => mcAGRevTblLoop N maxD q tbl step ((r0 :: rs) :: acc)

lemma mcPGRevTblLoop_getD (N maxD q : ℕ) : ∀ (step t0 : ℕ) (acc : List (List ℕ)),
    (∀ t ≤ t0, ∀ d ≤ maxD, (acc.getD (t0 - t) []).getD d 0 = multichainsPG N d t q) →
    (∀ d ≤ maxD, (acc.headD []).getD d 0 = multichainsPG N d t0 q) →
    ∀ t ≤ t0 + step, ∀ d ≤ maxD,
      ((mcPGRevTblLoop N maxD (qbRevTblNat q N) step acc).getD (t0 + step - t) []).getD d 0 =
        multichainsPG N d t q := by
  intro step
  induction step with
  | zero => intro t0 acc hget _ t ht d hd; simpa [mcPGRevTblLoop] using hget t ht d hd
  | succ step ih =>
    intro t0 acc hget hhead t ht d hd
    set nxt := nextMCPGRow N maxD (qbRevTblNat q N) (acc.headD [])
    have hforce : forceNatList nxt [] = nxt := by
      rw [forceNatList_eq, List.reverse_nil, List.nil_append]
    have hstep_eq : mcPGRevTblLoop N maxD (qbRevTblNat q N) (step + 1) acc =
        mcPGRevTblLoop N maxD (qbRevTblNat q N) step (nxt :: acc) := by
      conv_lhs => rw [mcPGRevTblLoop]
      change (match forceNatList nxt [] with
              | [] => mcPGRevTblLoop N maxD (qbRevTblNat q N) step ([] :: acc)
              | r0 :: rs => mcPGRevTblLoop N maxD (qbRevTblNat q N) step ((r0 :: rs) :: acc)) = _
      rw [hforce]
      cases nxt <;> rfl
    have hnxt : ∀ d' ≤ maxD, nxt.getD d' 0 = multichainsPG N d' (t0 + 1) q := by
      intro d' hd'
      dsimp only [nxt, nextMCPGRow]
      rw [list_map_range_getD (maxD + 1) _ 0 (Nat.lt_succ_of_le hd'), sumNatLoop_eq, zero_add]
      simp only [multichainsPG]
      apply Finset.sum_congr rfl; intro j hj
      have hj_le : j ≤ d' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [hhead j (hj_le.trans hd'), qbGetNat_eq q (Nat.sub_le N j)]
    rw [hstep_eq, show t0 + (step + 1) - t = (t0 + 1) + step - t by omega]
    refine ih (t0 + 1) (nxt :: acc) ?_ (fun d' hd' => by simpa using hnxt d' hd') t (by omega) d hd
    intro u hu d' hd'
    by_cases hueq : u = t0 + 1
    · subst hueq; simpa using hnxt d' hd'
    · rw [show t0 + 1 - u = (t0 - u) + 1 by omega, List.getD_cons_succ]
      exact hget u (by omega) d' hd'

lemma mcAGRevTblLoop_getD (N maxD q : ℕ) : ∀ (step t0 : ℕ) (acc : List (List ℕ)),
    (∀ t ≤ t0, ∀ d ≤ maxD, (acc.getD (t0 - t) []).getD d 0 = multichainsAG N d t q) →
    (∀ d ≤ maxD, (acc.headD []).getD d 0 = multichainsAG N d t0 q) →
    ∀ t ≤ t0 + step, ∀ d ≤ maxD,
      ((mcAGRevTblLoop N maxD q (qbRevTblNat q N) step acc).getD (t0 + step - t) []).getD d 0 =
        multichainsAG N d t q := by
  intro step
  induction step with
  | zero => intro t0 acc hget _ t ht d hd; simpa [mcAGRevTblLoop] using hget t ht d hd
  | succ step ih =>
    intro t0 acc hget hhead t ht d hd
    set nxt := nextMCAGRow N maxD q (qbRevTblNat q N) (acc.headD [])
    have hforce : forceNatList nxt [] = nxt := by
      rw [forceNatList_eq, List.reverse_nil, List.nil_append]
    have hstep_eq : mcAGRevTblLoop N maxD q (qbRevTblNat q N) (step + 1) acc =
        mcAGRevTblLoop N maxD q (qbRevTblNat q N) step (nxt :: acc) := by
      conv_lhs => rw [mcAGRevTblLoop]
      change (match forceNatList nxt [] with
              | [] => mcAGRevTblLoop N maxD q (qbRevTblNat q N) step ([] :: acc)
              | r0 :: rs => mcAGRevTblLoop N maxD q (qbRevTblNat q N) step ((r0 :: rs) :: acc)) = _
      rw [hforce]
      cases nxt <;> rfl
    have hnxt : ∀ d' ≤ maxD, nxt.getD d' 0 = multichainsAG N d' (t0 + 1) q := by
      intro d' hd'
      cases d' with
      | zero => rfl
      | succ d'' =>
        dsimp only [nxt, nextMCAGRow]
        rw [List.getD_cons_succ, list_map_range_getD maxD _ 0 (by omega), sumNatLoop_eq, zero_add]
        simp only [multichainsAG]
        rw [hhead 0 (Nat.zero_le maxD), qbGetNat_eq q le_rfl]
        congr 1
        apply Finset.sum_congr rfl; intro j hj
        have hj_le : j ≤ d'' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [hhead (j + 1) (by omega), qbGetNat_eq q (Nat.sub_le N j)]
    rw [hstep_eq, show t0 + (step + 1) - t = (t0 + 1) + step - t by omega]
    refine ih (t0 + 1) (nxt :: acc) ?_ (fun d' hd' => by simpa using hnxt d' hd') t (by omega) d hd
    intro u hu d' hd'
    by_cases hueq : u = t0 + 1
    · subst hueq; simpa using hnxt d' hd'
    · rw [show t0 + 1 - u = (t0 - u) + 1 by omega, List.getD_cons_succ]
      exact hget u (by omega) d' hd'

def fallInt (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | s + 1 => fallInt m s * ((m : ℤ) - (s : ℤ))

lemma fallInt_eq_factorial_mul_choose (m s : ℕ) :
    fallInt m s = (Nat.factorial s : ℤ) * (Nat.choose m s : ℤ) := by
  have hdesc : fallInt m s = (Nat.descFactorial m s : ℤ) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [fallInt, ih]
      by_cases hms : s ≤ m
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hms]; ring
      · have h1 : Nat.descFactorial m (s + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
        have h2 : Nat.descFactorial m s = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
        rw [h1, h2]; simp
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

def babsNat (r : ℕ) (NH : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | t + 2 =>
      babsNat r NH (t + 1) +
      sumNatLoop (fun d => NH d (t + 1)) (r - 1) 0 +
      (t + 1) * sumNatLoop (fun d => NH d (t + 1)) (r - 2) 0

/-- Fast strict call-by-value native-GMP integer evaluator returning
`[9! * h_0(q), ..., 9! * h_9(q)]` for `𝒜_{10,q}` (`isAffine = true`) or `𝒢_{10,q}` (`isAffine = false`). -/
def scaledH10IntVec (isAffine : Bool) (q : ℕ) : List ℤ :=
  let nh : ℕ := if isAffine then 8 else 9
  let N : ℕ := if isAffine then 16 else 18
  withForcedList (qbRevTblNat q N) fun tblN =>
  withForcedList (qbRevTblNat q nh) fun tblH =>
  withForcedList
    (if isAffine then mcAGRevTblLoop N 9 q tblN 9 [1 :: List.replicate 9 0]
     else mcPGRevTblLoop N 9 tblN 9 [1 :: List.replicate 9 0]) fun N0Rev =>
  withForcedList
    (if isAffine then mcAGRevTblLoop nh 9 q tblH 9 [1 :: List.replicate 9 0]
     else mcPGRevTblLoop nh 9 tblH 9 [1 :: List.replicate 9 0]) fun NHRev =>
  let N0At (d t : ℕ) : ℕ := (N0Rev.getD (9 - t) []).getD d 0
  let NHAt (d t : ℕ) : ℕ := (NHRev.getD (9 - t) []).getD d 0
  let m := q ^ nh
  let habs : ℕ := if isAffine then q ^ 72 else q ^ 81
  withForcedList (forceIntList ((List.range 10).map (fallInt m)) []) fun fallVec =>
  let AVecsRaw : List ℤ := (List.range 10).map (fun (t : ℕ) =>
    let s1 : ℤ := sumIntLoop (fun d =>
      sumIntLoop (fun s =>
        (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
          ((N0At d t : ℤ) * fallVec.getD s 0)) (10 - d) 0) 9 0
    let s2 : ℤ := (362880 : ℤ) * (N0At 9 t : ℤ)
    let s3 : ℤ := (362880 : ℤ) * ((habs : ℤ) * ((babsNat 10 NHAt t : ℤ) - (NHAt 9 t : ℤ) - (NHAt 8 t : ℤ) * (t : ℤ)))
    s1 + s2 + s3)
  withForcedList (forceIntList AVecsRaw []) fun AVecs =>
  let cVecsRaw : List ℤ := (List.range 10).map (fun (k : ℕ) =>
    sumIntLoop (fun t =>
      (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * AVecs.getD t 0) (k + 1) 0)
  withForcedList (forceIntList cVecsRaw []) fun cVecs =>
  forceIntList ((List.range 10).map (fun (j : ℕ) =>
    sumIntLoop (fun k =>
      (-1 : ℤ) ^ (j - k) * (Nat.choose (9 - k) (j - k) : ℤ) * cVecs.getD k 0) (j + 1) 0)) []

private lemma scaledH10IntVec_A (q : ℕ) {j : ℕ} (hj : j < 10) :
    (scaledH10IntVec true q).getD j 0 = (362880 : ℤ) * evalA_h 10 q j := by
  unfold scaledH10IntVec
  simp only [↓reduceIte, withForcedList_eq, forceIntList_eq, List.reverse_nil, List.nil_append]
  have hF_eq : (362880 : ℕ) = Nat.factorial 9 := by decide
  set N0Rev := mcAGRevTblLoop 16 9 q (qbRevTblNat q 16) 9 [1 :: List.replicate 9 0]
  set NHRev := mcAGRevTblLoop 8 9 q (qbRevTblNat q 8) 9 [1 :: List.replicate 9 0]
  let N0At (d t : ℕ) : ℕ := (N0Rev.getD (9 - t) []).getD d 0
  let NHAt (d t : ℕ) : ℕ := (NHRev.getD (9 - t) []).getD d 0
  set fallVec := (List.range 10).map (fallInt (q ^ 8))
  have hinitAG : ∀ N d, d ≤ 9 → (1 :: List.replicate 9 0).getD d 0 = multichainsAG N d 0 q := by
    intro N d hd
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [List.getD_cons_succ, multichainsAG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
  have hN0At : ∀ d < 10, ∀ t < 10, N0At d t = multichainsAG 16 d t q := by
    intro d hd t ht
    have hbase : ∀ u ≤ 0, ∀ d' ≤ 9, (([1 :: List.replicate 9 0] : List (List ℕ)).getD (0 - u) []).getD d' 0 =
        multichainsAG 16 d' u q := by
      intro u hu d' hd'
      have hu0 : u = 0 := by omega
      subst hu0; exact hinitAG 16 d' hd'
    simpa [N0At, N0Rev] using mcAGRevTblLoop_getD 16 9 q 9 0 [1 :: List.replicate 9 0] hbase (hinitAG 16) t (by omega) d (by omega)
  have hNHAt : ∀ d < 10, ∀ t < 10, NHAt d t = multichainsAG 8 d t q := by
    intro d hd t ht
    have hbase : ∀ u ≤ 0, ∀ d' ≤ 9, (([1 :: List.replicate 9 0] : List (List ℕ)).getD (0 - u) []).getD d' 0 =
        multichainsAG 8 d' u q := by
      intro u hu d' hd'
      have hu0 : u = 0 := by omega
      subst hu0; exact hinitAG 8 d' hd'
    simpa [NHAt, NHRev] using mcAGRevTblLoop_getD 8 9 q 9 0 [1 :: List.replicate 9 0] hbase (hinitAG 8) t (by omega) d (by omega)
  have hfall : ∀ s < 10, fallVec.getD s 0 = (Nat.factorial s : ℤ) * (Nat.choose (q ^ 8) s : ℤ) := by
    intro s hs
    rw [list_map_range_getD 10 _ 0 hs]
    exact fallInt_eq_factorial_mul_choose (q ^ 8) s
  have hBAbs : ∀ t < 10, babsNat 10 NHAt t = BAbsOf 10 (fun d u => multichainsAG 8 d u q) t := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | h t ih =>
      match t with
      | 0 => rfl
      | 1 => rfl
      | u + 2 =>
        simp only [babsNat, BAbsOf, sumNatLoop_eq, zero_add]
        rw [ih (u + 1) (by omega) (by omega)]
        have hs1 : ∑ d ∈ Finset.range 9, NHAt d (u + 1) = ∑ d ∈ Finset.range 9, multichainsAG 8 d (u + 1) q :=
          Finset.sum_congr rfl fun d hd => hNHAt d (by have := Finset.mem_range.1 hd; omega) (u + 1) (by omega)
        have hs2 : ∑ d ∈ Finset.range 8, NHAt d (u + 1) = ∑ d ∈ Finset.range 8, multichainsAG 8 d (u + 1) q :=
          Finset.sum_congr rfl fun d hd => hNHAt d (by have := Finset.mem_range.1 hd; omega) (u + 1) (by omega)
        rw [hs1, hs2]
  set AVecs : List ℤ := (List.range 10).map (fun (t : ℕ) =>
    let s1 : ℤ := sumIntLoop (fun d =>
      sumIntLoop (fun s =>
        (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
          ((N0At d t : ℤ) * fallVec.getD s 0)) (10 - d) 0) 9 0
    let s2 : ℤ := (362880 : ℤ) * (N0At 9 t : ℤ)
    let s3 : ℤ := (362880 : ℤ) * (((q ^ 72 : ℕ) : ℤ) * ((babsNat 10 NHAt t : ℤ) - (NHAt 9 t : ℤ) - (NHAt 8 t : ℤ) * (t : ℤ)))
    s1 + s2 + s3)
  have hA : ∀ t < 10, AVecs.getD t 0 = (362880 : ℤ) * evalA_A 10 q t := by
    intro t ht
    rw [list_map_range_getD 10 _ 0 ht]
    dsimp only
    have hs1 :
        sumIntLoop (fun d =>
          sumIntLoop (fun s =>
            (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
              ((N0At d t : ℤ) * fallVec.getD s 0)) (10 - d) 0) 9 0 =
        (362880 : ℤ) * ∑ d ∈ Finset.range 9, ∑ s ∈ Finset.range (10 - d),
          (multichainsAG 16 d t q : ℤ) * (Nat.choose (q ^ 8) s : ℤ) * (t : ℤ) ^ s := by
      rw [sumIntLoop_eq, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hd9 : d < 9 := Finset.mem_range.1 hd
      rw [sumIntLoop_eq, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s hs
      have hs10 : s < 10 - d := Finset.mem_range.1 hs
      have hdvd : Nat.factorial s ∣ 362880 := by rw [hF_eq]; exact Nat.factorial_dvd_factorial (by omega)
      have hmul_divz : ((362880 / Nat.factorial s : ℕ) : ℤ) * (Nat.factorial s : ℤ) = (362880 : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [hN0At d (by omega) t ht, hfall s (by omega)]
      calc (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
            ((multichainsAG 16 d t q : ℤ) * ((Nat.factorial s : ℤ) * (Nat.choose (q ^ 8) s : ℤ)))
          = (((362880 / Nat.factorial s : ℕ) : ℤ) * (Nat.factorial s : ℤ)) *
            ((multichainsAG 16 d t q : ℤ) * (Nat.choose (q ^ 8) s : ℤ) * (t : ℤ) ^ s) := by ring
        _ = (362880 : ℤ) * ((multichainsAG 16 d t q : ℤ) * (Nat.choose (q ^ 8) s : ℤ) * (t : ℤ) ^ s) := by
            rw [hmul_divz]
    rw [hs1, hN0At 9 (by omega) t ht, hBAbs t ht, hNHAt 9 (by omega) t ht, hNHAt 8 (by omega) t ht]
    unfold evalA_A; ring
  set cVecs : List ℤ := (List.range 10).map (fun (k : ℕ) =>
    sumIntLoop (fun t =>
      (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * AVecs.getD t 0) (k + 1) 0)
  have hc : ∀ k < 10, cVecs.getD k 0 = (362880 : ℤ) * evalA_c 10 q k := by
    intro k hk
    rw [list_map_range_getD 10 _ 0 hk, sumIntLoop_eq, zero_add]
    unfold evalA_c; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t ht
    rw [hA t (by have := Finset.mem_range.1 ht; omega)]; ring
  rw [list_map_range_getD 10 _ 0 hj, sumIntLoop_eq, zero_add]
  unfold evalA_h; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  rw [hc k (by have := Finset.mem_range.1 hk; omega)]; ring

private lemma scaledH10IntVec_G (q : ℕ) {j : ℕ} (hj : j < 10) :
    (scaledH10IntVec false q).getD j 0 = (362880 : ℤ) * evalG_h 10 q j := by
  unfold scaledH10IntVec
  simp only [Bool.false_eq_true, ↓reduceIte, withForcedList_eq, forceIntList_eq, List.reverse_nil, List.nil_append]
  have hF_eq : (362880 : ℕ) = Nat.factorial 9 := by decide
  set N0Rev := mcPGRevTblLoop 18 9 (qbRevTblNat q 18) 9 [1 :: List.replicate 9 0]
  set NHRev := mcPGRevTblLoop 9 9 (qbRevTblNat q 9) 9 [1 :: List.replicate 9 0]
  let N0At (d t : ℕ) : ℕ := (N0Rev.getD (9 - t) []).getD d 0
  let NHAt (d t : ℕ) : ℕ := (NHRev.getD (9 - t) []).getD d 0
  set fallVec := (List.range 10).map (fallInt (q ^ 9))
  have hinitPG : ∀ N d, d ≤ 9 → (1 :: List.replicate 9 0).getD d 0 = multichainsPG N d 0 q := by
    intro N d hd
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [List.getD_cons_succ, multichainsPG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
  have hN0At : ∀ d < 10, ∀ t < 10, N0At d t = multichainsPG 18 d t q := by
    intro d hd t ht
    have hbase : ∀ u ≤ 0, ∀ d' ≤ 9, (([1 :: List.replicate 9 0] : List (List ℕ)).getD (0 - u) []).getD d' 0 =
        multichainsPG 18 d' u q := by
      intro u hu d' hd'
      have hu0 : u = 0 := by omega
      subst hu0; exact hinitPG 18 d' hd'
    simpa [N0At, N0Rev] using mcPGRevTblLoop_getD 18 9 q 9 0 [1 :: List.replicate 9 0] hbase (hinitPG 18) t (by omega) d (by omega)
  have hNHAt : ∀ d < 10, ∀ t < 10, NHAt d t = multichainsPG 9 d t q := by
    intro d hd t ht
    have hbase : ∀ u ≤ 0, ∀ d' ≤ 9, (([1 :: List.replicate 9 0] : List (List ℕ)).getD (0 - u) []).getD d' 0 =
        multichainsPG 9 d' u q := by
      intro u hu d' hd'
      have hu0 : u = 0 := by omega
      subst hu0; exact hinitPG 9 d' hd'
    simpa [NHAt, NHRev] using mcPGRevTblLoop_getD 9 9 q 9 0 [1 :: List.replicate 9 0] hbase (hinitPG 9) t (by omega) d (by omega)
  have hfall : ∀ s < 10, fallVec.getD s 0 = (Nat.factorial s : ℤ) * (Nat.choose (q ^ 9) s : ℤ) := by
    intro s hs
    rw [list_map_range_getD 10 _ 0 hs]
    exact fallInt_eq_factorial_mul_choose (q ^ 9) s
  have hBAbs : ∀ t < 10, babsNat 10 NHAt t = BAbsOf 10 (fun d u => multichainsPG 9 d u q) t := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | h t ih =>
      match t with
      | 0 => rfl
      | 1 => rfl
      | u + 2 =>
        simp only [babsNat, BAbsOf, sumNatLoop_eq, zero_add]
        rw [ih (u + 1) (by omega) (by omega)]
        have hs1 : ∑ d ∈ Finset.range 9, NHAt d (u + 1) = ∑ d ∈ Finset.range 9, multichainsPG 9 d (u + 1) q :=
          Finset.sum_congr rfl fun d hd => hNHAt d (by have := Finset.mem_range.1 hd; omega) (u + 1) (by omega)
        have hs2 : ∑ d ∈ Finset.range 8, NHAt d (u + 1) = ∑ d ∈ Finset.range 8, multichainsPG 9 d (u + 1) q :=
          Finset.sum_congr rfl fun d hd => hNHAt d (by have := Finset.mem_range.1 hd; omega) (u + 1) (by omega)
        rw [hs1, hs2]
  set AVecs : List ℤ := (List.range 10).map (fun (t : ℕ) =>
    let s1 : ℤ := sumIntLoop (fun d =>
      sumIntLoop (fun s =>
        (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
          ((N0At d t : ℤ) * fallVec.getD s 0)) (10 - d) 0) 9 0
    let s2 : ℤ := (362880 : ℤ) * (N0At 9 t : ℤ)
    let s3 : ℤ := (362880 : ℤ) * (((q ^ 81 : ℕ) : ℤ) * ((babsNat 10 NHAt t : ℤ) - (NHAt 9 t : ℤ) - (NHAt 8 t : ℤ) * (t : ℤ)))
    s1 + s2 + s3)
  have hA : ∀ t < 10, AVecs.getD t 0 = (362880 : ℤ) * evalG_A 10 q t := by
    intro t ht
    rw [list_map_range_getD 10 _ 0 ht]
    dsimp only
    have hs1 :
        sumIntLoop (fun d =>
          sumIntLoop (fun s =>
            (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
              ((N0At d t : ℤ) * fallVec.getD s 0)) (10 - d) 0) 9 0 =
        (362880 : ℤ) * ∑ d ∈ Finset.range 9, ∑ s ∈ Finset.range (10 - d),
          (multichainsPG 18 d t q : ℤ) * (Nat.choose (q ^ 9) s : ℤ) * (t : ℤ) ^ s := by
      rw [sumIntLoop_eq, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hd9 : d < 9 := Finset.mem_range.1 hd
      rw [sumIntLoop_eq, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s hs
      have hs10 : s < 10 - d := Finset.mem_range.1 hs
      have hdvd : Nat.factorial s ∣ 362880 := by rw [hF_eq]; exact Nat.factorial_dvd_factorial (by omega)
      have hmul_divz : ((362880 / Nat.factorial s : ℕ) : ℤ) * (Nat.factorial s : ℤ) = (362880 : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [hN0At d (by omega) t ht, hfall s (by omega)]
      calc (((362880 / Nat.factorial s : ℕ) : ℤ) * (t : ℤ) ^ s) *
            ((multichainsPG 18 d t q : ℤ) * ((Nat.factorial s : ℤ) * (Nat.choose (q ^ 9) s : ℤ)))
          = (((362880 / Nat.factorial s : ℕ) : ℤ) * (Nat.factorial s : ℤ)) *
            ((multichainsPG 18 d t q : ℤ) * (Nat.choose (q ^ 9) s : ℤ) * (t : ℤ) ^ s) := by ring
        _ = (362880 : ℤ) * ((multichainsPG 18 d t q : ℤ) * (Nat.choose (q ^ 9) s : ℤ) * (t : ℤ) ^ s) := by
            rw [hmul_divz]
    rw [hs1, hN0At 9 (by omega) t ht, hBAbs t ht, hNHAt 9 (by omega) t ht, hNHAt 8 (by omega) t ht]
    unfold evalG_A; ring
  set cVecs : List ℤ := (List.range 10).map (fun (k : ℕ) =>
    sumIntLoop (fun t =>
      (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * AVecs.getD t 0) (k + 1) 0)
  have hc : ∀ k < 10, cVecs.getD k 0 = (362880 : ℤ) * evalG_c 10 q k := by
    intro k hk
    rw [list_map_range_getD 10 _ 0 hk, sumIntLoop_eq, zero_add]
    unfold evalG_c; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t ht
    rw [hA t (by have := Finset.mem_range.1 ht; omega)]; ring
  rw [list_map_range_getD 10 _ 0 hj, sumIntLoop_eq, zero_add]
  unfold evalG_h; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  rw [hc k (by have := Finset.mem_range.1 hk; omega)]; ring

/-! #### Explicit Rank-10 Polynomial Certificates (`9! * h_j(q)`) & Pure-Kernel Verification -/

private def certA10 : List (List ℤ) := [
  -- h_0 (deg 0)
  [362880],
  -- h_1 (deg 92)
  [-3265920, 0, 0, 0, 0, 0, 0, 0, 633456, 725760, 1451520, 2540160, 4354560, 6894720, 10886400, 16329600, 24347196, 31570560, 43001280, 56004480, 73090080, 92002176, 116327232, 142379424, 175069736, 207189792, 246798144, 286315776, 332894448, 376691040, 427971024, 474591024, 528100065, 574926336, 627098400, 669972672, 717684336, 752218416, 790372728, 814897440, 842142189, 853163640, 867098736, 864458784, 864940104, 848402856, 834987384, 805746312, 781537995, 741704040, 708405768, 662538744, 623661192, 573779808, 532362096, 482031648, 441378870, 393242472, 354549384, 311169600, 277236288, 238880880, 209912976, 178367616, 154920375, 129369744, 110638080, 90438768, 76908384, 61753104, 51732072, 40953600, 33998725, 25750440, 21078864, 15685056, 12719016, 9318024, 7316136, 5152968, 4164129, 2979720, 2293272, 1595736, 1181448, 796896, 642672, 288288, 209664, 115416, 97272, 18144, 18144],
  -- h_2 (deg 99)
  [13063680, 0, 0, 0, 0, 0, 0, 0, 8026272, -5443200, -10160640, -16329600, -25401600, -35199360, -47537280, -56609280, -97989336, -37013760, -2177280, 72213120, 185129280, 374298624, 633830400, 1030497984, 1574236784, 2267732160, 3173468544, 4357231488, 5807306016, 7612761024, 9771112800, 12329590176, 15327510966, 18773792640, 22693223232, 27085373568, 31936335264, 37239616800, 42921008208, 48981674304, 55270262334, 61834432464, 68473421856, 75143920320, 81706323888, 88071638256, 94122091728, 99731565360, 104831208594, 109242275184, 112952049840, 115843419216, 117908119728, 119046182976, 119311192224, 118612492992, 117055072356, 114622527600, 111434703408, 107462896128, 102899647872, 97749499680, 92189843424, 86260349952, 80134269786, 73828752480, 67536217728, 61268834592, 55175230656, 49258873440, 43666851312, 38345671296, 33438687694, 28883698416, 24766946784, 21010475520, 17701180272, 14740123824, 12181331952, 9945342000, 8047824822, 6414309936, 5071470480, 3941873424, 3028429872, 2280888000, 1699636896, 1231700544, 885144960, 616870800, 424258128, 279768384, 184468032, 111476736, 67931136, 37884672, 20176128, 8225280, 3870720, 483840],
  -- h_3 (deg 102)
  [-30481920, 0, 0, 0, 0, 0, 0, 0, 464290848, 17781120, 30844800, 45360000, 63866880, 76930560, 88542720, 80922240, -1166115672, -29030400, -102695040, -208595520, -281534400, -331472736, -303434208, 42003360, 1488552200, 1584979488, 3151980000, 5763597120, 9543500352, 15063343632, 22704461424, 32593512960, 46220980158, 62855775648, 84400833168, 110694296448, 142639464528, 180460545840, 224776250784, 276175357704, 333371507448, 399575138760, 471501837072, 550094739264, 634449224808, 724118767848, 817745029920, 914370915528, 1013223699684, 1110553683624, 1206709033320, 1299538521288, 1387016106840, 1467662231448, 1539635035680, 1601461246392, 1651475274792, 1689916064760, 1714777650936, 1725909740352, 1723028083056, 1706378980824, 1676205694800, 1633844616768, 1579572223902, 1514881884096, 1440961062912, 1359912646512, 1272723060672, 1181679665040, 1087911016416, 993210018696, 899118027064, 807099283080, 718121347488, 633339476496, 553509162072, 479295983592, 411036721920, 349198781112, 293524515288, 244177033176, 200806757640, 163251640152, 130961560680, 103678454088, 80803781568, 61951805208, 46636103808, 34430907672, 24849982584, 17515150128, 12019794192, 8000047944, 5150700576, 3188590272, 1886068800, 1054269216, 551698560, 261198000, 106550640, 34292160, 6531840],
  -- h_4 (deg 104)
  [45722880, 0, 0, 0, 0, 0, 0, 0, 3033674784, -33022080, -52980480, -71124480, -90720000, -95074560, -94711680, -66044160, -8433539640, 85639680, 140434560, 225832320, 258068160, 285356736, 269510976, 627734016, 7289045696, 1349222400, 1137723840, 1640494080, 2620723680, 5062966560, 8882679744, 14523421536, 25337560734, 36685972800, 57633835680, 85472757504, 122552420544, 170215446528, 231193899504, 307979807472, 395417288658, 514864153440, 647746827840, 803307758400, 982332469440, 1185603463296, 1412871361776, 1662726731904, 1940661720774, 2226974359680, 2534746527936, 2854733214816, 3183039298656, 3513812354640, 3841827653664, 4160162973456, 4460217295884, 4744014035040, 4999094382240, 5220593320320, 5404432793760, 5545326561264, 5641577093376, 5691047935104, 5693090327226, 5644878452640, 5550014219904, 5410822951296, 5230577814336, 5013766501632, 4764857879376, 4488650713008, 4192233135298, 3881406116160, 3562178876640, 3239461265760, 2919252828960, 2606107708224, 2304506966544, 2018239037856, 1749629612826, 1501069586400, 1273823030304, 1069049412864, 886524986304, 725933415024, 586459617120, 466855781328, 365744373120, 281560285440, 212598368640, 157085641440, 113311406880, 79618731696, 54216630720, 35717915520, 22606940160, 13712811840, 7848925056, 4246089120, 2087195040, 930182400, 341591040, 101606400, 11612160],
  -- h_5 (deg 105)
  [-45722880, 0, 0, 0, 0, 0, 0, 0, 6229117440, 38102400, 56246400, 68947200, 80196480, 74390400, 67495680, 39916800, -16807356000, -80196480, -104146560, -167106240, -193173120, -247937760, -166047840, -215429760, 13789041800, 1723986720, 1222335360, 848387520, 847994400, 900354960, 1171416240, 1998097200, 4337406720, 1126787040, 6466294080, 13358615040, 22516451280, 35158560480, 52365135600, 76426057800, 96799128510, 151174540440, 202068498240, 266654172960, 346778507880, 444783157560, 562457175840, 699338729880, 871856804070, 1045848578040, 1252934255160, 1483590298680, 1736367572520, 2009594898360, 2299864442400, 2604960169560, 2910417207180, 3232616514120, 3549699767880, 3859214284800, 4154587138800, 4429328014440, 4677516194400, 4895181980640, 5078819922660, 5216446131120, 5310082668240, 5357140150320, 5356665679680, 5308805955600, 5214843784080, 5075261656920, 4894975925950, 4679802785160, 4433890412160, 4162046863680, 3870386738280, 3565273928040, 3252684285360, 2938831870680, 2628603419670, 2326483623960, 2036972239560, 1763825100120, 1510047779400, 1276952522040, 1066334160240, 878327083080, 713270461680, 570072940920, 448176629880, 345632767200, 261164322720, 192762559080, 138745746720, 96843116160, 65404281600, 42473743200, 26418011760, 15560415360, 8626746240, 4386493440, 1999423440, 779647680, 242282880, 45360000],
  -- h_6 (deg 106)
  [30481920, 0, 0, 0, 0, 0, 0, 0, 4011938784, -27941760, -37739520, -42456960, -45722880, -39191040, -35199360, -22135680, -10974613896, 46811520, 56972160, 96405120, 112916160, 170964864, 163997568, -157780224, 9218701424, 1338009408, 951759936, 481140864, 262753632, -89778240, -154671264, 504288576, 125339490, -3508321536, -2487900960, -1350306432, -517434336, 745982784, 1618871472, 3201865920, -920528574, 10772581680, 14210771904, 18604930176, 24990534576, 32926363344, 44483551056, 56746318608, 81899867070, 96766140240, 122309952912, 153573171696, 190615169808, 234022182912, 283717685664, 341235199872, 398172461820, 469882960848, 544808645136, 624125416320, 706888933632, 792106197120, 876931804224, 962092361664, 1047465349470, 1124871100416, 1196781233760, 1260946606752, 1315965099456, 1360271568096, 1393642082448, 1413124362720, 1418633559250, 1412221860720, 1392149392416, 1359852443424, 1314872303184, 1259450481456, 1194050782224, 1121397434352, 1042272008586, 958483865520, 871775731728, 784055773584, 697190512752, 612550253664, 531274143168, 454953784032, 384153096096, 319854087504, 262120210128, 211449734496, 167367414816, 130037664960, 98827706880, 73329822720, 52892904960, 36973722240, 24899767200, 16061280480, 9889659360, 5701449600, 3057233760, 1448616960, 602138880, 179262720, 39191040],
  -- h_7 (deg 107)
  [-13063680, 0, 0, 0, 0, 0, 0, 0, 846463968, 12700800, 15603840, 16329600, 16692480, 14152320, 13426560, 10160640, -2197238184, -19595520, -24312960, -40703040, -43848000, -66243744, -97765920, -225487584, 1728392696, 191060640, 158353056, 85819392, 90802944, 66257136, 193666320, 467815104, 250420194, -475287840, -350950032, -146665728, -103540464, 42305040, -171815328, -196480584, -1369062744, 380595096, 344003184, 201035520, 189712152, 39463704, 309701952, 59837400, 1804570236, 789601176, 886105080, 1387966104, 1857301992, 2677777704, 3549452256, 5054266728, 5127078264, 7343973000, 9421021512, 11674660032, 14258050128, 17269285320, 20193140016, 23668098048, 28241996994, 32206658400, 36659633472, 41169210768, 46056767904, 50738108400, 55971514368, 60592352184, 64899675496, 69091239384, 72835003296, 76079193840, 78567087528, 80272019736, 81111090528, 81143983080, 80422635528, 78567059304, 76092658200, 72572053896, 68575050648, 63893832120, 58813709184, 53280163656, 47649722400, 42015171240, 36427014792, 31158657936, 26160302448, 21605502744, 17503716384, 13955977728, 10847716992, 8257032000, 6101887680, 4371993360, 2989541520, 1985981760, 1231705440, 727755840, 377516160, 178234560, 55520640, 8890560],
  -- h_8 (deg 107)
  [3265920, 0, 0, 0, 0, 0, 0, 0, 35786592, -3265920, -3628800, -3628800, -3628800, -3265920, -3265920, -2903040, -112163688, 5443200, 6894720, 10886400, 10584000, 12350016, 8261568, 3879360, 100604000, 24440832, 17159040, 6756480, 835488, -4789152, -3250944, 5607360, -22757238, -70774848, -62670528, -50675328, -42631488, -29299680, -28032624, -25964784, -49079058, 44644320, 69537888, 61157376, 79222752, 56572992, 84273840, 48287232, 119449386, 41259456, -504000, -15186528, -43293600, -53455248, -79037280, -59672592, -140764332, -102362400, -78263136, -53972352, -39253536, 13060656, 7872480, 39638592, 92432718, 110787264, 108668448, 106843968, 98719488, 75055680, 63940464, 44356464, -1477154, -31281120, -64722528, -57390336, -66464352, -59307552, -46426320, -16699392, 36983142, 81249984, 148193280, 188962848, 254950560, 308272752, 381206592, 408264912, 452767392, 474370848, 486301536, 476001792, 473090688, 433184976, 401333184, 358622208, 318245760, 263862144, 235599840, 191721600, 158941440, 122532480, 92746080, 67495680, 47416320, 32538240, 17055360, 9434880],
  -- h_9 (deg 108)
  [-362880, 0, 0, 0, 0, 0, 0, 0, 1389456, 362880, 362880, 362880, 362880, 362880, 362880, 362880, -809820, -725760, -907200, -1391040, -1481760, -1917216, -1977696, -2392416, -1714096, -1451520, -907200, 0, 529200, 1587600, 2451456, 3606624, 4180671, 4868640, 4505760, 5092416, 4336416, 4182192, 2151576, 1723608, -723723, -1980720, -3432240, -5201280, -6577200, -7380576, -7866936, -8273664, -7095249, -6320160, -5122656, -3293136, -1146096, 642600, 3444336, 5166504, 6476766, 7575120, 8935920, 8527680, 8603280, 7398216, 6595344, 3913056, 2968389, 574560, -910224, -3126816, -4608576, -5981472, -6143256, -6478488, -6864803, -5518800, -4853520, -3991680, -2676240, -1363824, -484344, 935424, 1844649, 2328480, 3157056, 3988656, 3988656, 3436776, 2509920, 2343672, 892080, 952560, -468720, -241920, -1330560, -604296, -1058400, -544320, -181440, -725760, -722736, -1270080, -362880, -362880, 15120, -362880, 0, 60480, 362880, 544320, 362880]
]

private def certG10 : List (List ℤ) := [
  -- h_0 (deg 0)
  [362880],
  -- h_1 (deg 101)
  [0, 3265920, 6168960, 8709120, 13789440, 18144000, 27216000, 34836480, 48625920, 64758240, 84446064, 106609392, 138657744, 170872848, 213777360, 261106416, 317872944, 378126576, 451785816, 527772348, 618472188, 714096540, 820230876, 930821004, 1056032748, 1179716796, 1313848908, 1449206432, 1590459624, 1729155384, 1873584720, 2008945008, 2146228632, 2275871040, 2398102200, 2510700336, 2615726394, 2703898989, 2779878069, 2842298973, 2887092549, 2915591229, 2928338469, 2922556581, 2901473757, 2865812250, 2810085201, 2743076385, 2662089633, 2569355145, 2463471297, 2352663369, 2229900561, 2105863641, 1974344148, 1843682274, 1709227674, 1579846338, 1446535818, 1322532162, 1198329426, 1082920986, 969135426, 867165396, 767112462, 679289022, 593516790, 519063462, 448518078, 388597590, 331159230, 283686534, 239007546, 202313421, 168033861, 140861277, 115046901, 95780061, 76938021, 63289269, 50333373, 40484890, 31048425, 25021593, 18949833, 14933457, 11174553, 8560305, 6134985, 4792833, 3394656, 2599848, 1752048, 1349352, 837216, 664344, 306936, 212688, 115416, 97272, 18144, 18144],
  -- h_2 (deg 108)
  [0, 0, 10160640, 38465280, 85276800, 171279360, 296472960, 499322880, 783457920, 1198244160, 1772889120, 2578952736, 3642669792, 5077386720, 6920364384, 9296960544, 12294598176, 16049110176, 20640808080, 26306124840, 33047047080, 41120012520, 50606162280, 61721789832, 74514949704, 89229576744, 105849414792, 124611563072, 145369333872, 168393927888, 193474504800, 220766577696, 249958982160, 281153366784, 313932100176, 348330330144, 383746662972, 420271011774, 457127841006, 494288359902, 530981542350, 567141764382, 601907029902, 635274209934, 666296695134, 695083065852, 720654853590, 743195219382, 761833300662, 776852412966, 787453431030, 794083390758, 796034883798, 793910500614, 787122149688, 776460115116, 761431523580, 742928741100, 720600731676, 695431950444, 667134263628, 636784316028, 604162558188, 570333178680, 535096925172, 499508327700, 463381240932, 427695698052, 392232347028, 357874002468, 324376624404, 292498901316, 261945890748, 233375760126, 206438641614, 181652273118, 158642471790, 137808489438, 118764166158, 101793993966, 86511561246, 73113479548, 61216269030, 50967970182, 41992528806, 34394551254, 27847493766, 22396977558, 17774315046, 14010509430, 10866048192, 8365897584, 6320172960, 4736179440, 3467185344, 2519602704, 1779188688, 1246841568, 842098320, 565297488, 359827776, 229223232, 133878528, 79011072, 41513472, 21385728, 8225280, 3870720, 483840],
  -- h_3 (deg 111)
  [0, 0, 0, 12700800, 75116160, 226437120, 555569280, 1153232640, 2197601280, 4071981600, 6337828800, 10477719360, 16370411040, 24919910496, 36741771072, 53140758048, 75136654944, 104489919648, 142206082344, 192627468144, 254897492976, 333635760144, 430745115600, 550358048880, 694627604640, 868219650576, 1073155346352, 1315470269384, 1594115649864, 1917424091592, 2284952265072, 2701333716480, 3166283012472, 3683483775144, 4250625211872, 4870865190096, 5537774368350, 6255520741728, 7014221606880, 7813466151264, 8643808974384, 9501976559952, 10375997854608, 11261168445240, 12143043570168, 13017064264176, 13865379847704, 14683286062368, 15454895835960, 16173858668688, 16825193966952, 17404209346608, 17897328828288, 18301578928416, 18605895895692, 18811347790032, 18909515222640, 18903459167712, 18789101559648, 18572845064256, 18253812107160, 17841468339576, 17338727899080, 16756957858920, 16100980256520, 15384357217296, 14613962457384, 13803895944288, 12961709390232, 12101153477112, 11229882203952, 10360214226864, 9499215984030, 8657722854432, 7840960530480, 7057595727216, 6311013683616, 5607440448768, 4948658660592, 4338257022360, 3776273852472, 3264211474624, 2800501201656, 2385000888912, 2014917668280, 1688885817696, 1403407901736, 1156134885264, 943396517808, 762460880976, 609647071824, 482186474064, 376666165584, 290591573184, 220943400192, 165529505664, 121922109000, 88259243688, 62574078168, 43457895936, 29426142816, 19421313912, 12409417944, 7680696912, 4550497056, 2579520384, 1367253216, 681110640, 299980800, 116348400, 34292160, 6531840],
  -- h_4 (deg 113)
  [0, 0, 0, 0, 5443200, 50803200, 201398400, 595123200, 1444262400, 4176339840, 4864445280, 10644553440, 18986957280, 32050429920, 51186276000, 79616628000, 120098224800, 177413461920, 253078917984, 366636878712, 507133203192, 693964610424, 935175464568, 1244811025944, 1633830179832, 2120080886712, 2715336894744, 3447410448368, 4312056223296, 5354228854368, 6579578257344, 8011316857824, 9663119296704, 11556521396208, 13699731655152, 16114437685440, 18790625329560, 21761487677250, 25000550679186, 28514070973602, 32284583039250, 36301253623938, 40533132625938, 44957866633218, 49529719883826, 54223118057892, 58965872338170, 63725377148874, 68437006632666, 73047901732218, 77490672283962, 81712097668026, 85645544416362, 89237485209978, 92426928405840, 95177863554228, 97437075553188, 99173607485652, 100355454539172, 100968331313556, 100998066310596, 100447936463700, 99327426681924, 97655319108024, 95454879891516, 92764863689292, 89626381349004, 86089704923196, 82207199235708, 78035884800300, 73635236016012, 69063787059804, 64383364085400, 59651714007810, 54924673885074, 50253206344578, 45684904303890, 41260814061282, 37019227748562, 32988431966562, 29194557289074, 25653492781828, 22379117409450, 19376664711066, 16648786287594, 14191078016682, 11997504610218, 10055657521674, 8353567276218, 6874241139882, 5601881922336, 4517083286640, 3602421979200, 2838642837264, 2208673552320, 1694599841520, 1281130582752, 952644945168, 696055473792, 498491704368, 349514863488, 239101768080, 159345445392, 102934026720, 64332854208, 38601263232, 22153231296, 11981795616, 6073401600, 2796262560, 1150813440, 390942720, 104509440, 11612160],
  -- h_5 (deg 114)
  [0, 0, 0, 0, 0, 362880, 9072000, 52617600, 194140800, 2624392800, -909247680, 2016446400, 5819796000, 11485476000, 20392944480, 34334375040, 55677741120, 87735381120, 128883368520, 208241352360, 299376904680, 427328669160, 602181131400, 835942983480, 1142978099400, 1541100953880, 2046606865560, 2695575378200, 3475104530040, 4454811014040, 5645463238080, 7076580159600, 8779879456200, 10786581649800, 13126257488880, 15835395454560, 18918360632430, 22442231323350, 26388581327190, 30780240682230, 35626243432230, 40923994959990, 46664418326310, 52827134485230, 59380594099470, 66299919910140, 73502661980790, 80950012217550, 88570322961750, 96280005742830, 103993821409590, 111616611828750, 119054590147710, 126198539241390, 132949411047180, 139220170277580, 144908916859980, 149924102651820, 154190521745820, 157635648395820, 160206699767940, 161855831565540, 162566323077060, 162317438733120, 161113456292220, 158973396498900, 155936756933100, 152050293241380, 147380711920380, 141997175148780, 135988264434420, 129439038995460, 122452626462750, 115126345645830, 107563028298390, 99859173559830, 92112562757430, 84411066602790, 76842285003270, 69479170721550, 62390229251310, 55629171915340, 49243847700870, 43268826297870, 37730376624870, 32643121818510, 28014300236070, 23840204004990, 20111999786910, 16813051043310, 13922670268080, 11414716124400, 9260558882640, 7429558165200, 5890282692480, 4610815344000, 3560214967560, 2708606524680, 2027850368040, 1491620659200, 1076126602320, 759988688760, 524063788920, 351876828240, 229288631040, 144404588160, 87446278080, 50574827520, 27677205360, 14140163520, 6619309200, 2755121040, 977719680, 269498880, 45360000],
  -- h_6 (deg 115)
  [0, 0, 0, 0, 0, 0, 0, 0, 2177280, 1247232960, -1318775904, -546629472, 356286816, 958290912, 2165784480, 3708409824, 6690253536, 11157195744, 15135503184, 33571220472, 48933537912, 71825550840, 107091017784, 155898436536, 224762442552, 316976911704, 439924008312, 607046119328, 807169214736, 1074022654896, 1411893316800, 1829162365632, 2344418905968, 2968397058240, 3720827559600, 4617228622464, 5665724908956, 6904254711906, 8330346229266, 9958807769922, 11809090088946, 13885210788066, 16200348033906, 18751312868274, 21542477632578, 24571439259780, 27812939431914, 31259629849770, 34893938825802, 38680834635450, 42593200680618, 46586502301626, 50625258765354, 54652115843514, 58621615231032, 62485384641876, 66187675033956, 69670049937012, 72884715833412, 75777243579828, 78305826661524, 80423615312964, 82103518553364, 83310875976264, 84024796694508, 84232532234988, 83932212570300, 83126816590428, 81831815815212, 80066096375580, 77860145348460, 75247700149116, 72272711535804, 68982466628034, 65426767917714, 61658917370658, 57732638872914, 53702188774434, 49621162396914, 45541212421266, 41508889213122, 37568551846660, 33757535943450, 30111038163162, 26655789892122, 23414910337098, 20403993871962, 17634474575370, 15110632975770, 12834297343242, 10800514335744, 9002614746672, 7428416005152, 6065328400848, 4897096691904, 3907586449296, 3078656954064, 2393277520032, 1833330716784, 1382628331728, 1024728931296, 745454920896, 530980148160, 369647470080, 250632325440, 165144994560, 105161474880, 64509147360, 37784063520, 21007213920, 10880684640, 5192056800, 2188408320, 795191040, 211921920, 39191040],
  -- h_7 (deg 116)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 223276320, -247354560, -146511936, 14780448, 20524320, 111865536, 66812256, 181553184, 209650464, -205098120, 1394195760, 1719592560, 2128804560, 3568232880, 5419888848, 8745568416, 13110016176, 19625913648, 29490755768, 40147512408, 56427351192, 78623323920, 106573600224, 143172533160, 188705468376, 246470691744, 317592132336, 403550892738, 510166790496, 637138685664, 786499139808, 962814180240, 1166824309968, 1402715679408, 1670733166536, 1974297608136, 2314732991088, 2690589048840, 3103315030368, 3553530798888, 4038168721104, 4556422193400, 5103611461872, 5677561576512, 6271095259296, 6879511288692, 7497136314864, 8116188680880, 8728104430080, 9325513741824, 9899150690016, 10441327137192, 10942753189032, 11396822559192, 11795160852600, 12130647056568, 12397867818480, 12592155372408, 12709901841408, 12749134210632, 12708733253832, 12589225258896, 12392373837744, 12121491683682, 11781590972544, 11377800541296, 10916975356272, 10406417133600, 9854152147872, 9268695214992, 8659037776104, 8033580801864, 7401101097952, 6769404446760, 6146446675248, 5539068653544, 4953461357376, 4394977589304, 3867886580112, 3375598792464, 2920611357360, 2504403469008, 2127676563216, 1790265409200, 1491157949760, 1229056717536, 1001779968096, 807102900792, 642177483192, 504318283560, 390442060512, 297767885184, 223317938088, 164567301192, 118850418288, 84014104608, 57914462592, 38881352160, 25258973040, 15852443040, 9521835120, 5454056160, 2920004640, 1448798400, 635765760, 241375680, 64411200, 8890560],
  -- h_8 (deg 116)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 8628480, -9499680, -6734880, 1041120, 709344, 5388768, 339552, 4535136, -127008, -23906304, 25909416, 20073384, -3688344, 2442600, -8723160, 12207240, 14193864, 46963368, 119080496, 113907456, 193256928, 349252128, 515612160, 789136128, 1119212496, 1601299728, 2215749024, 2990575440, 4102634142, 5485557870, 7177256766, 9328330926, 11944418238, 15170734062, 19026552510, 23653805742, 29155137564, 35487091206, 42824390742, 51254648550, 60801884262, 71521270758, 83429891622, 96547504662, 110823797574, 126184258368, 142678153548, 160085233980, 178323997068, 197171231292, 216487836684, 236004558300, 255523231404, 274746786300, 293469759240, 311275145700, 328011352884, 343302148116, 356972749092, 368709586308, 378370935828, 385680120948, 390581740836, 392883133680, 392647600638, 389753214030, 384331353534, 376405520814, 366153957342, 353710351278, 339351095070, 323258193198, 305764351036, 287086370454, 267585750918, 247526653590, 227222965494, 206949911094, 186976580886, 167540082822, 148859517654, 131104548576, 114441491376, 98972983296, 84767924016, 71881250688, 60322449456, 50080711680, 41097479472, 33335108352, 26693727984, 21098365344, 16431751728, 12610016496, 9517138848, 7060120704, 5127204096, 3654612864, 2535865920, 1716089760, 1119666240, 710004960, 427684320, 247000320, 131483520, 65560320, 26127360, 9434880],
  -- h_9 (deg 117)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 40320, -45360, -45360, 6480, 6480, 58320, -2160, 49680, -10800, -129024, 110268, 101628, -73764, -9828, -112644, -61812, -92052, 31356, 224072, -110016, -150768, 109296, 32256, 92736, 146232, 128088, 102960, -163080, 6525, 188469, -84627, -83115, -128403, -161163, -341523, -460971, 532938, 320985, 486801, 1150569, 1811817, 2771433, 4426569, 6226353, 9386937, 12287520, 16562322, 21841722, 29265138, 37276218, 47945394, 60457194, 75581730, 92016666, 113168076, 135020214, 161692398, 190238526, 221626134, 254990502, 292345470, 329016078, 369057366, 408277800, 449114445, 486907461, 525523437, 559434645, 592641693, 619899093, 643826493, 661272021, 676022842, 680942385, 682773849, 676772721, 666441153, 647871777, 626879601, 598584537, 568562193, 532846224, 496292040, 456085440, 417510216, 375598080, 336647880, 297404928, 260619912, 224558208, 193053672, 162196272, 136470600, 111861288, 91309680, 72539712, 57794688, 44319744, 34128864, 25567920, 19141920, 13199760, 9450000, 6108480, 4233600, 2600640, 1632960, 907200, 362880]
]

/-- Helper boolean unimodality checker for a length-10 sequence `v` (indices `0..9`). -/
def isUnimodal10Bool (v : List ℤ) : Bool :=
  (List.range 10).any (fun m =>
    (List.range m).all (fun i => decide (v.getD i 0 ≤ v.getD (i + 1) 0)) &&
    (List.range (9 - m)).all (fun k => decide (v.getD (m + k + 1) 0 ≤ v.getD (m + k) 0)))

lemma isUnimodalSeq_of_isUnimodal10Bool {f : ℕ → ℤ} {v : List ℤ}
    (hv : ∀ j < 10, v.getD j 0 = f j) (hok : isUnimodal10Bool v = true) :
    IsUnimodalSeq f 9 := by
  unfold isUnimodal10Bool at hok
  rw [List.any_eq_true] at hok
  obtain ⟨m, hm_mem, hm_ok⟩ := hok
  have hm_lt : m < 10 := List.mem_range.1 hm_mem
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hm_ok
  have hinc_step : ∀ i < m, f i ≤ f (i + 1) := by
    intro i hi
    have h := of_decide_eq_true (hm_ok.1 i (List.mem_range.2 hi))
    rwa [hv i (by omega), hv (i + 1) (by omega)] at h
  have hdec_step : ∀ k < 9 - m, f (m + k + 1) ≤ f (m + k) := by
    intro k hk
    have h := of_decide_eq_true (hm_ok.2 k (List.mem_range.2 hk))
    rwa [hv (m + k + 1) (by omega), hv (m + k) (by omega)] at h
  refine ⟨m, by omega, ?_, ?_⟩
  · intro i j hij hjm
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · exact (ih hij' (by omega)).trans (hinc_step j (by omega))
      · have hij_eq : i = j + 1 := by omega
        subst hij_eq; exact le_rfl
  · intro i j hmi hij hj9
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · have hstep := hdec_step (j - m) (by omega)
        rw [show m + (j - m) = j by omega] at hstep
        exact hstep.trans (ih hij' (by omega))
      · have hij_eq : i = j + 1 := by omega
        subst hij_eq; exact le_rfl

/-- Chunked pure-kernel agreement check between `scaledH10IntVec` and certificate polynomials. -/
def checkMatchChunk (isAffine : Bool) (certs : List (List ℤ)) (lo len : ℕ) : Bool :=
  (List.range len).all (fun i =>
    let q := lo + i
    withForcedList (scaledH10IntVec isAffine q) fun hv =>
      (List.range 10).all (fun j =>
        decide (hv.getD j 0 = evalZFast (certs.getD j []) (q : ℤ))))

private lemma matchChunk_elim {isAffine : Bool} {certs : List (List ℤ)} {lo len q j : ℕ}
    (hchunk : checkMatchChunk isAffine certs lo len = true)
    (hlo : lo ≤ q) (hhi : q < lo + len) (hj : j < 10) :
    (scaledH10IntVec isAffine q).getD j 0 = evalZ (certs.getD j []) (q : ℤ) := by
  unfold checkMatchChunk at hchunk
  rw [List.all_eq_true] at hchunk
  have hi := hchunk (q - lo) (List.mem_range.2 (by omega))
  rw [withForcedList_eq, List.all_eq_true] at hi
  have hj' := of_decide_eq_true (hi j (List.mem_range.2 hj))
  rw [show lo + (q - lo) = q by omega, evalZFast_eq_evalZ] at hj'
  exact hj'

/-- Greedy Horner positivity check at `q = 75` for all `j = 0..8`. -/
def checkCertShift (certs : List (List ℤ)) : Bool :=
  (List.range 9).all (fun j =>
    hornerPosLoop 75 0 (pSubRevLoop [] (certs.getD (j + 1) []) (certs.getD j [])))

/-- Strict valley check `h_6 < h_7 > h_8 < h_9` on `q ∈ [lo, lo + len)`. -/
def checkCertDip (certs : List (List ℤ)) (lo len : ℕ) : Bool :=
  (List.range len).all (fun k =>
    let q : ℤ := (lo + k : ℕ)
    let h6 := evalZFast (certs.getD 6 []) q
    let h7 := evalZFast (certs.getD 7 []) q
    let h8 := evalZFast (certs.getD 8 []) q
    let h9 := evalZFast (certs.getD 9 []) q
    decide (h6 < h7 ∧ h8 < h7 ∧ h8 < h9))

/-- Unimodality check on `q ∈ [lo, lo + len)`. -/
def checkCertLow (certs : List (List ℤ)) (lo len : ℕ) : Bool :=
  (List.range len).all (fun k =>
    let q : ℤ := (lo + k : ℕ)
    isUnimodal10Bool (certs.map (fun p => evalZFast p q)))

/-- Top-coefficient positivity `0 < h_9(q)` check on `q ∈ [lo, lo + len)`. -/
def checkCertH9Pos (certs : List (List ℤ)) (lo len : ℕ) : Bool :=
  (List.range len).all (fun k =>
    let q : ℤ := (lo + k : ℕ)
    decide (0 < evalZFast (certs.getD 9 []) q))

-- Pure-kernel `decide` chunks for `certA10` on `q = 0..108` (O(1) stack, strict call-by-value GMP DP)
private theorem checkA10_c0 : checkMatchChunk true certA10 0 10 = true := by decide
private theorem checkA10_c1 : checkMatchChunk true certA10 10 10 = true := by decide
private theorem checkA10_c2 : checkMatchChunk true certA10 20 10 = true := by decide
private theorem checkA10_c3 : checkMatchChunk true certA10 30 10 = true := by decide
private theorem checkA10_c4 : checkMatchChunk true certA10 40 10 = true := by decide
private theorem checkA10_c5 : checkMatchChunk true certA10 50 10 = true := by decide
private theorem checkA10_c6 : checkMatchChunk true certA10 60 10 = true := by decide
private theorem checkA10_c7 : checkMatchChunk true certA10 70 10 = true := by decide
private theorem checkA10_c8 : checkMatchChunk true certA10 80 10 = true := by decide
private theorem checkA10_c9 : checkMatchChunk true certA10 90 10 = true := by decide
private theorem checkA10_c10 : checkMatchChunk true certA10 100 9 = true := by decide
private theorem checkA10_len : (List.range 10).all (fun j => decide ((certA10.getD j []).length ≤ 109)) = true := by decide
private theorem checkA10_shift : checkCertShift certA10 = true := by decide
private theorem checkA10_dip1 : checkCertDip certA10 27 24 = true := by decide
private theorem checkA10_dip2 : checkCertDip certA10 51 24 = true := by decide
private theorem checkA10_low1 : checkCertLow certA10 2 13 = true := by decide
private theorem checkA10_low2 : checkCertLow certA10 15 12 = true := by decide
private theorem checkA10_h9pos1 : checkCertH9Pos certA10 2 37 = true := by decide
private theorem checkA10_h9pos2 : checkCertH9Pos certA10 39 36 = true := by decide

-- Pure-kernel `decide` chunks for `certG10` on `q = 0..117` (O(1) stack, strict call-by-value GMP DP)
private theorem checkG10_c0 : checkMatchChunk false certG10 0 10 = true := by decide
private theorem checkG10_c1 : checkMatchChunk false certG10 10 10 = true := by decide
private theorem checkG10_c2 : checkMatchChunk false certG10 20 10 = true := by decide
private theorem checkG10_c3 : checkMatchChunk false certG10 30 10 = true := by decide
private theorem checkG10_c4 : checkMatchChunk false certG10 40 10 = true := by decide
private theorem checkG10_c5 : checkMatchChunk false certG10 50 10 = true := by decide
private theorem checkG10_c6 : checkMatchChunk false certG10 60 10 = true := by decide
private theorem checkG10_c7 : checkMatchChunk false certG10 70 10 = true := by decide
private theorem checkG10_c8 : checkMatchChunk false certG10 80 10 = true := by decide
private theorem checkG10_c9 : checkMatchChunk false certG10 90 10 = true := by decide
private theorem checkG10_c10 : checkMatchChunk false certG10 100 10 = true := by decide
private theorem checkG10_c11 : checkMatchChunk false certG10 110 8 = true := by decide
private theorem checkG10_len : (List.range 10).all (fun j => decide ((certG10.getD j []).length ≤ 118)) = true := by decide
private theorem checkG10_shift : checkCertShift certG10 = true := by decide
private theorem checkG10_dip1 : checkCertDip certG10 27 24 = true := by decide
private theorem checkG10_dip2 : checkCertDip certG10 51 24 = true := by decide
private theorem checkG10_low1 : checkCertLow certG10 2 13 = true := by decide
private theorem checkG10_low2 : checkCertLow certG10 15 12 = true := by decide

/-- Exact universal bridge: for EVERY `q : ℕ` and `j < 10`, `certA10[j](q) = 9! * evalA_h 10 q j`! -/
private theorem certA10_eval_eq (q : ℕ) {j : ℕ} (hj : j < 10) :
    evalZ (certA10.getD j []) (q : ℤ) = (362880 : ℤ) * evalA_h 10 q j := by
  obtain ⟨hc4, hc3_d, _, hc2_d, _, hc1_d, _⟩ := cPolyA_asymptotics (r := 10) (by omega)
  have hE : phiAG (2 * (10 - 2)) (10 - 1) = 108 := by decide
  rw [hE] at hc4 hc3_d hc2_d hc1_d
  have hdegL : DegLe ((362880 : ℚ) • hPolyA 10 j) 108 := by
    apply degLe_smul; apply degLe_sum; intro k hk
    have hk9 : k ≤ 9 := by have := Finset.mem_range.1 hk; omega
    apply degLe_smul
    by_cases h1 : k ≤ 6
    · exact degLe_mono (hc4 k h1) (by omega)
    · by_cases h2 : k = 7
      · subst h2; exact degLe_mono hc3_d (by omega)
      · by_cases h3 : k = 8
        · subst h3; exact degLe_mono hc2_d (by omega)
        · have h4 : k = 9 := by omega
          subst h4; exact hc1_d
  have hdegR : DegLe (toPolyQ (certA10.getD j [])) 108 := by
    have hlen := checkA10_len
    rw [List.all_eq_true] at hlen
    have hl := of_decide_eq_true (hlen j (List.mem_range.2 hj))
    exact degLe_mono (degLe_toPolyQ _) (by omega)
  have hpoly : (362880 : ℚ) • hPolyA 10 j = toPolyQ (certA10.getD j []) := by
    apply poly_eq_of_eval_nat_eq hdegL hdegR
    intro q' hq'
    have hmatch : (scaledH10IntVec true q').getD j 0 = evalZ (certA10.getD j []) (q' : ℤ) := by
      rcases (show q' < 10 ∨ (10 ≤ q' ∧ q' < 20) ∨ (20 ≤ q' ∧ q' < 30) ∨ (30 ≤ q' ∧ q' < 40) ∨
          (40 ≤ q' ∧ q' < 50) ∨ (50 ≤ q' ∧ q' < 60) ∨ (60 ≤ q' ∧ q' < 70) ∨ (70 ≤ q' ∧ q' < 80) ∨
          (80 ≤ q' ∧ q' < 90) ∨ (90 ≤ q' ∧ q' < 100) ∨ (100 ≤ q' ∧ q' < 109) by omega) with
        h | h | h | h | h | h | h | h | h | h | h
      · exact matchChunk_elim checkA10_c0 (Nat.zero_le _) h hj
      · exact matchChunk_elim checkA10_c1 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c2 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c3 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c4 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c5 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c6 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c7 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c8 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c9 h.1 h.2 hj
      · exact matchChunk_elim checkA10_c10 h.1 h.2 hj
    rw [scaledH10IntVec_A q' hj] at hmatch
    rw [eval_smul, smul_eq_mul, eval_hPolyA (by omega), show (q' : ℚ) = ((q' : ℤ) : ℚ) from rfl, eval_toPolyQ]
    exact_mod_cast hmatch
  have hev := congrArg (fun P => P.eval (q : ℚ)) hpoly
  rw [eval_smul, smul_eq_mul, eval_hPolyA (by omega), show (q : ℚ) = ((q : ℤ) : ℚ) from rfl, eval_toPolyQ] at hev
  exact_mod_cast hev.symm

/-- Exact universal bridge: for EVERY `q : ℕ` and `j < 10`, `certG10[j](q) = 9! * evalG_h 10 q j`! -/
private theorem certG10_eval_eq (q : ℕ) {j : ℕ} (hj : j < 10) :
    evalZ (certG10.getD j []) (q : ℤ) = (362880 : ℤ) * evalG_h 10 q j := by
  obtain ⟨hc4, hc3_d, _, hc2_d, _, hc1_d, _⟩ := cPolyG_asymptotics (r := 10) (by omega)
  have hE : phiPG (2 * (10 - 1)) (10 - 1) = 117 := by decide
  rw [hE] at hc4 hc3_d hc2_d hc1_d
  have hdegL : DegLe ((362880 : ℚ) • hPolyG 10 j) 117 := by
    apply degLe_smul; apply degLe_sum; intro k hk
    have hk9 : k ≤ 9 := by have := Finset.mem_range.1 hk; omega
    apply degLe_smul
    by_cases h1 : k ≤ 6
    · exact degLe_mono (hc4 k h1) (by omega)
    · by_cases h2 : k = 7
      · subst h2; exact degLe_mono hc3_d (by omega)
      · by_cases h3 : k = 8
        · subst h3; exact degLe_mono hc2_d (by omega)
        · have h4 : k = 9 := by omega
          subst h4; exact hc1_d
  have hdegR : DegLe (toPolyQ (certG10.getD j [])) 117 := by
    have hlen := checkG10_len
    rw [List.all_eq_true] at hlen
    have hl := of_decide_eq_true (hlen j (List.mem_range.2 hj))
    exact degLe_mono (degLe_toPolyQ _) (by omega)
  have hpoly : (362880 : ℚ) • hPolyG 10 j = toPolyQ (certG10.getD j []) := by
    apply poly_eq_of_eval_nat_eq hdegL hdegR
    intro q' hq'
    have hmatch : (scaledH10IntVec false q').getD j 0 = evalZ (certG10.getD j []) (q' : ℤ) := by
      rcases (show q' < 10 ∨ (10 ≤ q' ∧ q' < 20) ∨ (20 ≤ q' ∧ q' < 30) ∨ (30 ≤ q' ∧ q' < 40) ∨
          (40 ≤ q' ∧ q' < 50) ∨ (50 ≤ q' ∧ q' < 60) ∨ (60 ≤ q' ∧ q' < 70) ∨ (70 ≤ q' ∧ q' < 80) ∨
          (80 ≤ q' ∧ q' < 90) ∨ (90 ≤ q' ∧ q' < 100) ∨ (100 ≤ q' ∧ q' < 110) ∨ (110 ≤ q' ∧ q' < 118) by omega) with
        h | h | h | h | h | h | h | h | h | h | h | h
      · exact matchChunk_elim checkG10_c0 (Nat.zero_le _) h hj
      · exact matchChunk_elim checkG10_c1 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c2 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c3 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c4 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c5 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c6 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c7 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c8 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c9 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c10 h.1 h.2 hj
      · exact matchChunk_elim checkG10_c11 h.1 h.2 hj
    rw [scaledH10IntVec_G q' hj] at hmatch
    rw [eval_smul, smul_eq_mul, eval_hPolyG (by omega), show (q' : ℚ) = ((q' : ℤ) : ℚ) from rfl, eval_toPolyQ]
    exact_mod_cast hmatch
  have hev := congrArg (fun P => P.eval (q : ℚ)) hpoly
  rw [eval_smul, smul_eq_mul, eval_hPolyG (by omega), show (q : ℚ) = ((q : ℤ) : ℚ) from rfl, eval_toPolyQ] at hev
  exact_mod_cast hev.symm

/-- **Rank-10 Global Classification for `𝒜_{10,q}`:**
For EVERY integer `q ≥ 2`, `evalA_h 10 q` is unimodal if and only if `q ∉ [27, 74]`.
Moreover, for every `27 ≤ q ≤ 74`, `evalA_h 10 q` exhibits the strict valley `h_6 < h_7 > h_8 < h_9`,
and for every `q ≥ 75`, `evalA_h 10 q` is strictly increasing (`h_0 < h_1 < ... < h_9`). -/
theorem rank10_A_global (q : ℕ) (hq : 2 ≤ q) :
    (27 ≤ q ∧ q ≤ 74 →
      evalA_h 10 q 6 < evalA_h 10 q 7 ∧
      evalA_h 10 q 8 < evalA_h 10 q 7 ∧
      evalA_h 10 q 8 < evalA_h 10 q 9) ∧
    (75 ≤ q → ∀ j < 9, evalA_h 10 q j < evalA_h 10 q (j + 1)) ∧
    (IsUnimodalSeq (evalA_h 10 q) 9 ↔ ¬ (27 ≤ q ∧ q ≤ 74)) := by
  have hF_pos : (0 : ℤ) < 362880 := by decide
  have hdip_thm : 27 ≤ q ∧ q ≤ 74 →
      evalA_h 10 q 6 < evalA_h 10 q 7 ∧
      evalA_h 10 q 8 < evalA_h 10 q 7 ∧
      evalA_h 10 q 8 < evalA_h 10 q 9 := by
    rintro ⟨h27, h74⟩
    have hk : evalZFast (certA10.getD 6 []) (q : ℤ) < evalZFast (certA10.getD 7 []) (q : ℤ) ∧
        evalZFast (certA10.getD 8 []) (q : ℤ) < evalZFast (certA10.getD 7 []) (q : ℤ) ∧
        evalZFast (certA10.getD 8 []) (q : ℤ) < evalZFast (certA10.getD 9 []) (q : ℤ) := by
      by_cases h51 : q < 51
      · have hd := checkA10_dip1
        unfold checkCertDip at hd; rw [List.all_eq_true] at hd
        have h := of_decide_eq_true (hd (q - 27) (List.mem_range.2 (by omega)))
        have hqeq : (((27 + (q - 27) : ℕ) : ℤ)) = (q : ℤ) := by omega
        rwa [hqeq] at h
      · have hd := checkA10_dip2
        unfold checkCertDip at hd; rw [List.all_eq_true] at hd
        have h := of_decide_eq_true (hd (q - 51) (List.mem_range.2 (by omega)))
        have hqeq : (((51 + (q - 51) : ℕ) : ℤ)) = (q : ℤ) := by omega
        rwa [hqeq] at h
    rw [evalZFast_eq_evalZ, evalZFast_eq_evalZ, evalZFast_eq_evalZ, evalZFast_eq_evalZ] at hk
    rw [certA10_eval_eq q (by omega), certA10_eval_eq q (by omega),
        certA10_eval_eq q (by omega), certA10_eval_eq q (by omega)] at hk
    exact ⟨lt_of_mul_lt_mul_left hk.1 hF_pos.le,
           lt_of_mul_lt_mul_left hk.2.1 hF_pos.le,
           lt_of_mul_lt_mul_left hk.2.2 hF_pos.le⟩
  have hinc_thm : 75 ≤ q → ∀ j < 9, evalA_h 10 q j < evalA_h 10 q (j + 1) := by
    intro h75 j hj
    have hsh := checkA10_shift
    unfold checkCertShift at hsh; rw [List.all_eq_true] at hsh
    have hs := hsh j (List.mem_range.2 hj)
    have hpos := evalZ_sub_pos_of_hornerPos (by omega : (0 : ℤ) ≤ 75) hs (show (75 : ℤ) ≤ (q : ℤ) by omega)
    rw [certA10_eval_eq q (by omega), certA10_eval_eq q (by omega)] at hpos
    exact lt_of_mul_lt_mul_left hpos hF_pos.le
  refine ⟨hdip_thm, hinc_thm, ?_⟩
  constructor
  · intro huni hwin
    obtain ⟨_, h87, h89⟩ := hdip_thm hwin
    obtain ⟨m, hm9, hinc, hdec⟩ := huni
    by_cases hm8 : m ≤ 7
    · have := hdec 8 9 (by omega) (by omega) le_rfl
      linarith
    · have := hinc 7 8 (by omega) (by omega)
      linarith
  · intro hnot
    by_cases h75 : 75 ≤ q
    · refine ⟨9, le_rfl, ?_, fun i j hi hij hj => by
        have hij_eq : i = j := by omega
        subst hij_eq; exact le_rfl⟩
      intro i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact le_rfl
      | succ j ih =>
        by_cases hij' : i ≤ j
        · exact (ih hij' (by omega)).trans (hinc_thm h75 j (by omega)).le
        · have hij_eq : i = j + 1 := by omega
          subst hij_eq; exact le_rfl
    · have h26 : q ≤ 26 := by omega
      have hok : isUnimodal10Bool (certA10.map (fun p => evalZFast p (q : ℤ))) = true := by
        by_cases h15 : q < 15
        · have hl := checkA10_low1
          unfold checkCertLow at hl; rw [List.all_eq_true] at hl
          have h := hl (q - 2) (List.mem_range.2 (by omega))
          have hqeq : (((2 + (q - 2) : ℕ) : ℤ)) = (q : ℤ) := by omega
          rwa [hqeq] at h
        · have hl := checkA10_low2
          unfold checkCertLow at hl; rw [List.all_eq_true] at hl
          have h := hl (q - 15) (List.mem_range.2 (by omega))
          have hqeq : (((15 + (q - 15) : ℕ) : ℤ)) = (q : ℤ) := by omega
          rwa [hqeq] at h
      have huni_scaled : IsUnimodalSeq (fun j => (362880 : ℤ) * evalA_h 10 q j) 9 := by
        refine isUnimodalSeq_of_isUnimodal10Bool (fun j hj => ?_) hok
        have hlen : certA10.length = 10 := rfl
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have hget : certA10[j]? = some (certA10.getD j []) := by
          rw [List.getD_eq_getElem?_getD]
          have hlt : j < certA10.length := by omega
          simp [List.getElem?_eq_getElem hlt]
        rw [hget]
        simp only [Option.map_some, Option.getD_some, evalZFast_eq_evalZ]
        exact certA10_eval_eq q hj
      obtain ⟨m, hm9, hinc, hdec⟩ := huni_scaled
      exact ⟨m, hm9,
        fun i j hij hjm => le_of_mul_le_mul_left (hinc i j hij hjm) hF_pos,
        fun i j hmi hij hj9 => le_of_mul_le_mul_left (hdec i j hmi hij hj9) hF_pos⟩

/-- Exact top-coefficient positivity `0 < evalA_h 10 q 9` for EVERY integer `q ≥ 2`. -/
theorem evalA_h_10_top_pos (q : ℕ) (hq : 2 ≤ q) : 0 < evalA_h 10 q 9 := by
  by_cases h75 : 75 ≤ q
  · have hinc := (rank10_A_global q hq).2.1 h75
    have h0 : evalA_h 10 q 0 = 1 := by
      simp [evalA_h, evalA_c, evalA_A_zero (by omega : 3 ≤ 10)]
    have h1 := hinc 0 (by omega); have h2 := hinc 1 (by omega); have h3 := hinc 2 (by omega)
    have h4 := hinc 3 (by omega); have h5 := hinc 4 (by omega); have h6 := hinc 5 (by omega)
    have h7 := hinc 6 (by omega); have h8 := hinc 7 (by omega); have h9 := hinc 8 (by omega)
    linarith
  · have hk : 0 < evalZFast (certA10.getD 9 []) (q : ℤ) := by
      by_cases h39 : q < 39
      · have hp := checkA10_h9pos1
        unfold checkCertH9Pos at hp; rw [List.all_eq_true] at hp
        have h := of_decide_eq_true (hp (q - 2) (List.mem_range.2 (by omega)))
        have hqeq : (((2 + (q - 2) : ℕ) : ℤ)) = (q : ℤ) := by omega
        rwa [hqeq] at h
      · have hp := checkA10_h9pos2
        unfold checkCertH9Pos at hp; rw [List.all_eq_true] at hp
        have h := of_decide_eq_true (hp (q - 39) (List.mem_range.2 (by omega)))
        have hqeq : (((39 + (q - 39) : ℕ) : ℤ)) = (q : ℤ) := by omega
        rwa [hqeq] at h
    rw [evalZFast_eq_evalZ, certA10_eval_eq q (by omega)] at hk
    linarith

/-- **Rank-10 Global Classification for `𝒢_{10,q}`:**
Identical global window: `evalG_h 10 q` is unimodal iff `q ∉ [27, 74]`, with strict valley
`h_6 < h_7 > h_8 < h_9` on `[27..74]` and strict monotonicity for all `q ≥ 75`. -/
theorem rank10_G_global (q : ℕ) (hq : 2 ≤ q) :
    (27 ≤ q ∧ q ≤ 74 →
      evalG_h 10 q 6 < evalG_h 10 q 7 ∧
      evalG_h 10 q 8 < evalG_h 10 q 7 ∧
      evalG_h 10 q 8 < evalG_h 10 q 9) ∧
    (75 ≤ q → ∀ j < 9, evalG_h 10 q j < evalG_h 10 q (j + 1)) ∧
    (IsUnimodalSeq (evalG_h 10 q) 9 ↔ ¬ (27 ≤ q ∧ q ≤ 74)) := by
  have hF_pos : (0 : ℤ) < 362880 := by decide
  have hdip_thm : 27 ≤ q ∧ q ≤ 74 →
      evalG_h 10 q 6 < evalG_h 10 q 7 ∧
      evalG_h 10 q 8 < evalG_h 10 q 7 ∧
      evalG_h 10 q 8 < evalG_h 10 q 9 := by
    rintro ⟨h27, h74⟩
    have hk : evalZFast (certG10.getD 6 []) (q : ℤ) < evalZFast (certG10.getD 7 []) (q : ℤ) ∧
        evalZFast (certG10.getD 8 []) (q : ℤ) < evalZFast (certG10.getD 7 []) (q : ℤ) ∧
        evalZFast (certG10.getD 8 []) (q : ℤ) < evalZFast (certG10.getD 9 []) (q : ℤ) := by
      by_cases h51 : q < 51
      · have hd := checkG10_dip1
        unfold checkCertDip at hd; rw [List.all_eq_true] at hd
        have h := of_decide_eq_true (hd (q - 27) (List.mem_range.2 (by omega)))
        have hqeq : (((27 + (q - 27) : ℕ) : ℤ)) = (q : ℤ) := by omega
        rwa [hqeq] at h
      · have hd := checkG10_dip2
        unfold checkCertDip at hd; rw [List.all_eq_true] at hd
        have h := of_decide_eq_true (hd (q - 51) (List.mem_range.2 (by omega)))
        have hqeq : (((51 + (q - 51) : ℕ) : ℤ)) = (q : ℤ) := by omega
        rwa [hqeq] at h
    rw [evalZFast_eq_evalZ, evalZFast_eq_evalZ, evalZFast_eq_evalZ, evalZFast_eq_evalZ] at hk
    rw [certG10_eval_eq q (by omega), certG10_eval_eq q (by omega),
        certG10_eval_eq q (by omega), certG10_eval_eq q (by omega)] at hk
    exact ⟨lt_of_mul_lt_mul_left hk.1 hF_pos.le,
           lt_of_mul_lt_mul_left hk.2.1 hF_pos.le,
           lt_of_mul_lt_mul_left hk.2.2 hF_pos.le⟩
  have hinc_thm : 75 ≤ q → ∀ j < 9, evalG_h 10 q j < evalG_h 10 q (j + 1) := by
    intro h75 j hj
    have hsh := checkG10_shift
    unfold checkCertShift at hsh; rw [List.all_eq_true] at hsh
    have hs := hsh j (List.mem_range.2 hj)
    have hpos := evalZ_sub_pos_of_hornerPos (by omega : (0 : ℤ) ≤ 75) hs (show (75 : ℤ) ≤ (q : ℤ) by omega)
    rw [certG10_eval_eq q (by omega), certG10_eval_eq q (by omega)] at hpos
    exact lt_of_mul_lt_mul_left hpos hF_pos.le
  refine ⟨hdip_thm, hinc_thm, ?_⟩
  constructor
  · intro huni hwin
    obtain ⟨_, h87, h89⟩ := hdip_thm hwin
    obtain ⟨m, hm9, hinc, hdec⟩ := huni
    by_cases hm8 : m ≤ 7
    · have := hdec 8 9 (by omega) (by omega) le_rfl
      linarith
    · have := hinc 7 8 (by omega) (by omega)
      linarith
  · intro hnot
    by_cases h75 : 75 ≤ q
    · refine ⟨9, le_rfl, ?_, fun i j hi hij hj => by
        have hij_eq : i = j := by omega
        subst hij_eq; exact le_rfl⟩
      intro i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact le_rfl
      | succ j ih =>
        by_cases hij' : i ≤ j
        · exact (ih hij' (by omega)).trans (hinc_thm h75 j (by omega)).le
        · have hij_eq : i = j + 1 := by omega
          subst hij_eq; exact le_rfl
    · have h26 : q ≤ 26 := by omega
      have hok : isUnimodal10Bool (certG10.map (fun p => evalZFast p (q : ℤ))) = true := by
        by_cases h15 : q < 15
        · have hl := checkG10_low1
          unfold checkCertLow at hl; rw [List.all_eq_true] at hl
          have h := hl (q - 2) (List.mem_range.2 (by omega))
          have hqeq : (((2 + (q - 2) : ℕ) : ℤ)) = (q : ℤ) := by omega
          rwa [hqeq] at h
        · have hl := checkG10_low2
          unfold checkCertLow at hl; rw [List.all_eq_true] at hl
          have h := hl (q - 15) (List.mem_range.2 (by omega))
          have hqeq : (((15 + (q - 15) : ℕ) : ℤ)) = (q : ℤ) := by omega
          rwa [hqeq] at h
      have huni_scaled : IsUnimodalSeq (fun j => (362880 : ℤ) * evalG_h 10 q j) 9 := by
        refine isUnimodalSeq_of_isUnimodal10Bool (fun j hj => ?_) hok
        have hlen : certG10.length = 10 := rfl
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have hget : certG10[j]? = some (certG10.getD j []) := by
          rw [List.getD_eq_getElem?_getD]
          have hlt : j < certG10.length := by omega
          simp [List.getElem?_eq_getElem hlt]
        rw [hget]
        simp only [Option.map_some, Option.getD_some, evalZFast_eq_evalZ]
        exact certG10_eval_eq q hj
      obtain ⟨m, hm9, hinc, hdec⟩ := huni_scaled
      exact ⟨m, hm9,
        fun i j hij hjm => le_of_mul_le_mul_left (hinc i j hij hjm) hF_pos,
        fun i j hmi hij hj9 => le_of_mul_le_mul_left (hdec i j hmi hij hj9) hF_pos⟩

/-- Exact set of 16 prime powers in `[27, 74]`. -/
def rank10PrimePowerWindow : Finset ℕ :=
  {27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73}

theorem rank10_primePower_iff (q : ℕ) (hq : ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ q = p ^ e) :
    (27 ≤ q ∧ q ≤ 74) ↔ q ∈ rank10PrimePowerWindow := by
  obtain ⟨p, e, hp, he, rfl⟩ := hq
  constructor
  · rintro ⟨h27, h74⟩
    by_cases he1 : e = 1
    · subst he1
      simp only [pow_one] at h27 h74 ⊢
      have hcheck1 : ∀ p' ∈ Finset.Icc 27 74, Nat.Prime p' → p' ∈ rank10PrimePowerWindow := by
        decide
      exact hcheck1 p (Finset.mem_Icc.2 ⟨h27, h74⟩) hp
    · have hp_le8 : p ≤ 8 := by
        by_contra h9
        have h9' : 9 ≤ p := by omega
        have : 9 ^ 2 ≤ p ^ e := (Nat.pow_le_pow_left h9' 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have he_le6 : e ≤ 6 := by
        by_contra h7
        have h2 : 2 ≤ p := hp.two_le
        have : 2 ^ 7 ≤ p ^ e := (Nat.pow_le_pow_left h2 7).trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have hcheck2 : ∀ p' ∈ Finset.Icc 2 8, ∀ e' ∈ Finset.Icc 2 6,
          Nat.Prime p' → 27 ≤ p' ^ e' → p' ^ e' ≤ 74 → p' ^ e' ∈ rank10PrimePowerWindow := by
        decide
      exact hcheck2 p (Finset.mem_Icc.2 ⟨hp.two_le, hp_le8⟩) e (Finset.mem_Icc.2 ⟨by omega, he_le6⟩) hp h27 h74
  · intro hmem
    have hwin : ∀ x ∈ rank10PrimePowerWindow, 27 ≤ x ∧ x ≤ 74 := by decide
    exact hwin (p ^ e) hmem

end Rank10GlobalCertification

end GeometricLatticeHPoly
