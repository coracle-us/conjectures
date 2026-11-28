import Conjectures.GyiresConjecture20.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20: All-`n` Structural Theorems (T1 & T2, Lemmas L1–L3)

This file formalizes:
- **Lemma L1:** All-`n` Cauchy–Binet permanent identity
  `per(A * Bᵀ) = ∑ c ∈ profiles n, (1 / c!) * q_c(A) * q_c(B)` and exact SOS identity
  `per(A * Aᵀ) + per(Aᵀ * A) - 2 * per(A * A) = ∑ c ∈ profiles n, (1 / c!) * (q_c(A) - q_c(Aᵀ))^2 ≥ 0`.
- **Lemma L2:** Strict super-multiplicativity `d_n (m + k) < d_n m * d_n k` for `m, k ≥ 1`.
- **Theorem T1:**
  1. Equivalence between `𝒢_n` on `Ω_n` and submultiplicativity of `Φ(A) = per(A) / d_n`.
  2. Strict implication `𝒢_n(A) ∧ 𝒢_n(Aᵀ) → gyiresConj20 A` with exact equality propagation.
  3. Exact multinomial-expectation reformulation `d_n * per(A * Aᵀ) = ∑ c, w_c * q_c(A)^2`.
  4. Depth barrier: `(∀ B ∈ Ω_n, 𝒢_n(B)) → (∀ A ∈ Ω_n, d_n ≤ per(A))` (Van der Waerden).
  5. Strict block-direct-sum closure for `B ⊕ C`.
- **Lemma L3 & Theorem T2:**
  - Real Gram-permanent identity and Loewner PSD permanent monotonicity
    `H₁, H₂ ⪰ 0 → per(H₁) ≤ per(H₁ + H₂)`.
  - All-`n` permutation-equivalent symmetric PSD matrices `A.submatrix σ τ ⪰ 0` satisfy
    `per(A * Aᵀ) ≤ per(A)` (and `𝒢_n(A)` under `d_n ≤ per(A)`, unconditional for `n ≤ 2`).
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-! ## Section 1: Lemma L1 — All-`n` Cauchy–Binet & Bargmann–Fock SOS Identities -/

/-- The column-multiplicity profile `c_j = |{i : φ i = j}|` of a map `φ : Fin n → Fin n`. -/
def profile {n : ℕ} (φ : Fin n → Fin n) : Fin n → ℕ :=
  fun j => (Finset.univ.filter fun i : Fin n => φ i = j).card

/-- The finite set of all valid degree-`n` multi-indices `c : Fin n → ℕ` with `∑ j, c j = n`. -/
def profiles (n : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.image (profile (n := n))

/-- Multi-index factorial `c! = ∏ j, (c j)!`. -/
def profileFactorial {n : ℕ} (c : Fin n → ℕ) : ℕ :=
  ∏ j : Fin n, (c j).factorial

/-- Monomial coefficient `a_c(A) = [x^c] ∏ i, (Ax)_i` as a sum over maps with profile `c`. -/
def polyCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℕ) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin n → Fin n => profile φ = c), ∏ i : Fin n, A i (φ i)

/-- Derivative permanent `q_c(A) = c! * a_c(A) = per(A[· | c])`. -/
def q_profile {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℕ) : ℝ :=
  (profileFactorial c : ℝ) * polyCoeff A c

lemma profileFactorial_pos {n : ℕ} (c : Fin n → ℕ) : 0 < profileFactorial c :=
  Finset.prod_pos fun j _ => Nat.factorial_pos (c j)

lemma profileFactorial_ne_zero {n : ℕ} (c : Fin n → ℕ) : (profileFactorial c : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (profileFactorial_pos c).ne'

lemma profile_comp_perm {n : ℕ} (φ : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    profile (φ ∘ σ) = profile φ := by
  ext j
  unfold profile
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨σ.symm k, ?_, by simp⟩
    simp [hk]

/-- Every pair of maps `φ₀, φ : Fin n → Fin n` with the same profile has exactly `c!`
permutations `σ` satisfying `φ₀ ∘ σ = φ`. -/
lemma card_perm_comp_eq {n : ℕ} (φ₀ φ : Fin n → Fin n) (h : profile φ = profile φ₀) :
    Fintype.card {σ : Equiv.Perm (Fin n) // φ₀ ∘ σ = φ} = profileFactorial (profile φ₀) := by
  classical
  let eFiber : {σ : Equiv.Perm (Fin n) // φ₀ ∘ σ = φ} ≃
      (∀ j : Fin n, {i : Fin n // φ i = j} ≃ {i : Fin n // φ₀ i = j}) :=
    { toFun := fun ⟨σ, hσ⟩ j =>
        { toFun := fun ⟨i, hi⟩ =>
            ⟨σ i, by
              have h1 := congr_fun hσ i
              simpa [Function.comp_apply, hi] using h1⟩
          invFun := fun ⟨k, hk⟩ =>
            ⟨σ.symm k, by
              have h1 := congr_fun hσ (σ.symm k)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans hk⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (σ.apply_symm_apply k) }
      invFun := fun f =>
        ⟨{ toFun := fun i => (f (φ i) ⟨i, rfl⟩).1
           invFun := fun k => ((f (φ₀ k)).symm ⟨k, rfl⟩).1
           left_inv := fun i => by
             dsimp only
             have hcast : ∀ {j₁ j₂ : Fin n} (_hj : j₁ = j₂)
                 (x : {k // φ₀ k = j₁}) (y : {k // φ₀ k = j₂}),
                 x.1 = y.1 → ((f j₁).symm x).1 = ((f j₂).symm y).1 := by
               rintro j₁ _ rfl ⟨k, hk⟩ ⟨_, _⟩ rfl; rfl
             rw [hcast (f (φ i) ⟨i, rfl⟩).2 ⟨(f (φ i) ⟨i, rfl⟩).1, rfl⟩ (f (φ i) ⟨i, rfl⟩) rfl,
               Equiv.symm_apply_apply]
           right_inv := fun k => by
             dsimp only
             have hcast : ∀ {j₁ j₂ : Fin n} (_hj : j₁ = j₂)
                 (x : {i // φ i = j₁}) (y : {i // φ i = j₂}),
                 x.1 = y.1 → (f j₁ x).1 = (f j₂ y).1 := by
               rintro j₁ _ rfl ⟨i, hi⟩ ⟨_, _⟩ rfl; rfl
             rw [hcast ((f (φ₀ k)).symm ⟨k, rfl⟩).2 ⟨((f (φ₀ k)).symm ⟨k, rfl⟩).1, rfl⟩
               ((f (φ₀ k)).symm ⟨k, rfl⟩) rfl, Equiv.apply_symm_apply] },
         funext fun i => (f (φ i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext i
        rfl
      right_inv := fun f => by
        funext j
        ext ⟨i, hi⟩
        cases hi
        rfl }
  rw [Fintype.card_congr eFiber, Fintype.card_pi]
  unfold profileFactorial
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcard : Fintype.card {i : Fin n // φ i = j} = Fintype.card {i : Fin n // φ₀ i = j} := by
    simp only [Fintype.card_subtype]
    exact congr_fun h j
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), hcard, Fintype.card_subtype]
  rfl

/-- Lemma L1(1): For any map `φ₀ : Fin n → Fin n`, the permanent of the column-repetition
matrix `A[· | φ₀]` equals `q_{profile φ₀}(A)`. -/
lemma permanent_colMatrix_eq_q_profile {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (φ₀ : Fin n → Fin n) :
    (Matrix.of fun i j => A i (φ₀ j)).permanent = q_profile A (profile φ₀) := by
  classical
  rw [permanent_eq_sum_row]
  simp only [Matrix.of_apply]
  have hpart :
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (φ₀ (σ i)) =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin n → Fin n => profile φ = profile φ₀),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ₀ ∘ σ = φ),
          ∏ i : Fin n, A i (φ₀ (σ i)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => φ₀ ∘ σ)]
    intro σ _
    simp [profile_comp_perm]
  rw [hpart]
  unfold q_profile polyCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
  have hinner :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ₀ ∘ σ = φ),
        ∏ i : Fin n, A i (φ₀ (σ i)) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ₀ ∘ σ = φ),
        ∏ i : Fin n, A i (φ i) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← congr_fun hσ i]
    rfl
  rw [hinner, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ₀ ∘ σ = φ)).card =
      Fintype.card {σ : Equiv.Perm (Fin n) // φ₀ ∘ σ = φ} :=
    (Fintype.card_subtype _).symm
  rw [hcard, card_perm_comp_eq φ₀ φ hφ]

lemma profile_id {n : ℕ} : profile (id : Fin n → Fin n) = fun _ => 1 := by
  ext j
  simp [profile, Finset.filter_eq']

lemma q_profile_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    q_profile A (fun _ => 1) = A.permanent := by
  rw [← profile_id, ← permanent_colMatrix_eq_q_profile A id]
  rfl

/-- Lemma L1(2): All-`n` Cauchy–Binet permanent identity. -/
theorem cauchyBinet_permanent {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * Bᵀ).permanent =
      ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * q_profile A c * q_profile B c := by
  classical
  have hstep1 :
      (A * Bᵀ).permanent =
      ∑ φ : Fin n → Fin n,
        (∏ i : Fin n, A i (φ i)) * (Matrix.of fun i j => B i (φ j)).permanent := by
    rw [permanent_eq_sum_row]
    have hmul (σ : Equiv.Perm (Fin n)) :
        ∏ i : Fin n, (A * Bᵀ) i (σ i) =
        ∑ φ : Fin n → Fin n, ∏ i : Fin n, (A i (φ i) * B (σ i) (φ i)) := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact Fintype.prod_sum (fun i k => A i k * B (σ i) k)
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
    congr 1
  rw [hstep1]
  have hstep2 :
      ∑ φ : Fin n → Fin n,
        (∏ i : Fin n, A i (φ i)) * (Matrix.of fun i j => B i (φ j)).permanent =
      ∑ c ∈ profiles n,
        ∑ φ ∈ Finset.univ.filter (fun φ : Fin n → Fin n => profile φ = c),
          (∏ i : Fin n, A i (φ i)) * q_profile B c := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := profiles n)
      (g := profile (n := n)) (fun φ _ => Finset.mem_image_of_mem _ (Finset.mem_univ φ))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun φ hφ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    rw [permanent_colMatrix_eq_q_profile B φ, hφ]
  rw [hstep2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul]
  change polyCoeff A c * q_profile B c =
    (1 / (profileFactorial c : ℝ)) * q_profile A c * q_profile B c
  unfold q_profile
  have hfac : (profileFactorial c : ℝ) ≠ 0 := profileFactorial_ne_zero c
  field_simp [hfac]

/-- Lemma L1(3): Bargmann–Fock sum-of-squares expansion of `per(A * Aᵀ)`. -/
theorem permanent_mul_transpose_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A * Aᵀ).permanent =
      ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * (q_profile A c) ^ 2 := by
  rw [cauchyBinet_permanent A A]
  refine Finset.sum_congr rfl fun c _ => by ring

/-- Lemma L1(4): Exact sum-of-squares identity
`per(A * Aᵀ) + per(Aᵀ * A) - 2 * per(A * A) = ∑ c, (1 / c!) * (q_c(A) - q_c(Aᵀ))^2`. -/
theorem permanent_sos_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A * Aᵀ).permanent + (Aᵀ * A).permanent - 2 * (A * A).permanent =
      ∑ c ∈ profiles n,
        (1 / (profileFactorial c : ℝ)) * (q_profile A c - q_profile Aᵀ c) ^ 2 := by
  have h1 : (A * Aᵀ).permanent =
      ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * q_profile A c * q_profile A c :=
    cauchyBinet_permanent A A
  have h2 : (Aᵀ * A).permanent =
      ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * q_profile Aᵀ c * q_profile Aᵀ c := by
    simpa [Matrix.transpose_transpose] using cauchyBinet_permanent Aᵀ Aᵀ
  have h3 : (A * A).permanent =
      ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * q_profile A c * q_profile Aᵀ c := by
    simpa [Matrix.transpose_transpose] using cauchyBinet_permanent A Aᵀ
  rw [h1, h2, h3, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => by ring

theorem two_mul_permanent_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    2 * (A * A).permanent ≤ (A * Aᵀ).permanent + (Aᵀ * A).permanent := by
  have h : 0 ≤ (A * Aᵀ).permanent + (Aᵀ * A).permanent - 2 * (A * A).permanent := by
    rw [permanent_sos_identity]
    exact Finset.sum_nonneg fun c _ => by
      exact mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-! ## Section 2: Lemma L2 — Strict Super-Multiplicativity of `d_n` -/

/-- Lemma L2: For all `m, k ≥ 1`, `d_n (m + k) < d_n m * d_n k`. -/
theorem d_n_add_lt_mul {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    d_n (m + k) < d_n m * d_n k := by
  have hmk : 0 < m + k := Nat.add_pos_left hm k
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmkR : (0 : ℝ) < (m + k : ℕ) := Nat.cast_pos.mpr hmk
  set p : ℝ := (m : ℝ) / ((m + k : ℕ) : ℝ)
  set q : ℝ := (k : ℝ) / ((m + k : ℕ) : ℝ)
  have hp : 0 < p := div_pos hmR hmkR
  have hq : 0 < q := div_pos hkR hmkR
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, ← Nat.cast_add, div_self hmkR.ne']
  have hbinom :
      ∑ j ∈ Finset.range (m + k + 1), p ^ j * q ^ (m + k - j) * ((m + k).choose j : ℝ) = 1 := by
    rw [← add_pow, hpq, one_pow]
  have h0mem : 0 ∈ Finset.range (m + k + 1) := Finset.mem_range.mpr (by omega)
  have hmmem : m ∈ Finset.range (m + k + 1) := Finset.mem_range.mpr (by omega)
  have h0nem : (0 : ℕ) ≠ m := hm.ne
  have hpair_sub : ({0, m} : Finset ℕ) ⊆ Finset.range (m + k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have hsum_le :
      ∑ j ∈ ({0, m} : Finset ℕ), p ^ j * q ^ (m + k - j) * ((m + k).choose j : ℝ) ≤ 1 := by
    rw [← hbinom]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun j _ _ => by positivity
  rw [Finset.sum_pair h0nem] at hsum_le
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.add_sub_cancel_left] at hsum_le
  have hterm_lt : p ^ m * q ^ k * ((m + k).choose m : ℝ) < 1 := by
    have hqpow : 0 < q ^ (m + k) := pow_pos hq (m + k)
    linarith
  have hratio :
      d_n (m + k) / (d_n m * d_n k) = p ^ m * q ^ k * ((m + k).choose m : ℝ) := by
    unfold d_n
    dsimp only [p, q]
    have hchoose : ((m + k).choose m : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
        ((m + k).factorial : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
      rw [Nat.add_sub_cancel_left] at hc
      exact_mod_cast hc
    have hfac_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm_ne : (m : ℝ) ≠ 0 := hmR.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hkR.ne'
    have hmk_ne : ((m + k : ℕ) : ℝ) ≠ 0 := hmkR.ne'
    rw [div_pow, div_pow, pow_add]
    field_simp [hfac_m, hfac_k, hm_ne, hk_ne, hmk_ne]
    nlinarith [hchoose]
  rw [← hratio, div_lt_one (mul_pos (d_n_pos m) (d_n_pos k))] at hterm_lt
  exact hterm_lt

/-! ## Section 3: Theorem T1 — Equivalences, Implication, Depth Barrier, and Block Closure -/

/-- Normalized permanent `Φ(A) = per(A) / d_n`. -/
noncomputable def Phi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  A.permanent / d_n n

lemma Phi_nonneg_of_isDoublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) : 0 ≤ Phi A :=
  div_nonneg hA.permanent_nonneg (d_n_nonneg n)

lemma Phi_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Phi Aᵀ = Phi A := by
  simp [Phi]

lemma Phi_J_mat (n : ℕ) : Phi (J_mat n) = 1 := by
  simp [Phi, J_mat_permanent, div_self (d_n_ne_zero n)]

/-- Cauchy–Schwarz permanent inequality `per(A * B)^2 ≤ per(A * Aᵀ) * per(Bᵀ * B)`. -/
theorem permanent_mul_sq_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).permanent ^ 2 ≤ (A * Aᵀ).permanent * (Bᵀ * B).permanent := by
  have hAB : (A * B).permanent =
      ∑ c ∈ profiles n,
        ((1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile A c) *
        ((1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile Bᵀ c) := by
    have h0 : (A * B).permanent =
        ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * q_profile A c * q_profile Bᵀ c := by
      simpa [Matrix.transpose_transpose] using cauchyBinet_permanent A Bᵀ
    rw [h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsq : (1 / Real.sqrt (profileFactorial c : ℝ)) *
        (1 / Real.sqrt (profileFactorial c : ℝ)) = 1 / (profileFactorial c : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc (1 / (profileFactorial c : ℝ)) * q_profile A c * q_profile Bᵀ c
        = ((1 / Real.sqrt (profileFactorial c : ℝ)) * (1 / Real.sqrt (profileFactorial c : ℝ))) *
          q_profile A c * q_profile Bᵀ c := by rw [hsq]
      _ = ((1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile A c) *
          ((1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile Bᵀ c) := by ring
  have hAA : (A * Aᵀ).permanent =
      ∑ c ∈ profiles n, ((1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile A c) ^ 2 := by
    rw [permanent_mul_transpose_eq_sum_sq A]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hBB : (Bᵀ * B).permanent =
      ∑ c ∈ profiles n, ((1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile Bᵀ c) ^ 2 := by
    have hBB0 : (Bᵀ * B).permanent =
        ∑ c ∈ profiles n, (1 / (profileFactorial c : ℝ)) * (q_profile Bᵀ c) ^ 2 := by
      simpa [Matrix.transpose_transpose] using permanent_mul_transpose_eq_sum_sq Bᵀ
    rw [hBB0]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hAB, hAA, hBB]
  exact Finset.sum_mul_sq_le_sq_mul_sq (profiles n)
    (fun c => (1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile A c)
    (fun c => (1 / Real.sqrt (profileFactorial c : ℝ)) * q_profile Bᵀ c)

/-- Theorem T1(1): `𝒢_n` holds on all of `Ω_n` iff `Φ(A * B) ≤ Φ(A) * Φ(B)` on all of `Ω_n`. -/
theorem gyiresSingleTerm_iff_submultiplicative (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic A → gyiresSingleTerm A) ↔
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic A → IsDoublyStochastic B →
      Phi (A * B) ≤ Phi A * Phi B) := by
  have hd : 0 < d_n n := d_n_pos n
  constructor
  · intro hG A B hA hB
    have hGA : d_n n * (A * Aᵀ).permanent ≤ A.permanent ^ 2 := hG A hA
    have hGB : d_n n * (Bᵀ * B).permanent ≤ B.permanent ^ 2 := by
      simpa [gyiresSingleTerm, Matrix.transpose_transpose, Matrix.permanent_transpose]
        using hG Bᵀ hB.transpose
    have hCS := permanent_mul_sq_le A B
    have hsq : (d_n n * (A * B).permanent) ^ 2 ≤ (A.permanent * B.permanent) ^ 2 := by
      calc (d_n n * (A * B).permanent) ^ 2
          = (d_n n) ^ 2 * (A * B).permanent ^ 2 := by ring
        _ ≤ (d_n n) ^ 2 * ((A * Aᵀ).permanent * (Bᵀ * B).permanent) := by
            exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
        _ = (d_n n * (A * Aᵀ).permanent) * (d_n n * (Bᵀ * B).permanent) := by ring
        _ ≤ A.permanent ^ 2 * B.permanent ^ 2 := by
            exact mul_le_mul hGA hGB
              (mul_nonneg hd.le (hB.transpose.mul hB).permanent_nonneg)
              (sq_nonneg _)
        _ = (A.permanent * B.permanent) ^ 2 := by ring
    have hlhs : 0 ≤ d_n n * (A * B).permanent :=
      mul_nonneg hd.le (hA.mul hB).permanent_nonneg
    have hrhs : 0 ≤ A.permanent * B.permanent :=
      mul_nonneg hA.permanent_nonneg hB.permanent_nonneg
    have hlin : d_n n * (A * B).permanent ≤ A.permanent * B.permanent := by
      nlinarith [hsq, hlhs, hrhs]
    unfold Phi
    rw [div_mul_div_comm, div_le_div_iff₀ hd (mul_pos hd hd)]
    nlinarith [hlin, hd]
  · intro hSub A hA
    have h := hSub A Aᵀ hA hA.transpose
    unfold Phi at h
    rw [Matrix.permanent_transpose, div_mul_div_comm, div_le_div_iff₀ hd (mul_pos hd hd)] at h
    unfold gyiresSingleTerm
    nlinarith [h, hd]

/-- Theorem T1(2): `𝒢_n(A)` and `𝒢_n(Aᵀ)` imply Gyires Conjecture 20 at `A`. -/
theorem gyiresConj20_of_singleTerm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : gyiresSingleTerm A) (hAT : gyiresSingleTerm Aᵀ) : gyiresConj20 A := by
  unfold gyiresSingleTerm at hA hAT
  rw [Matrix.transpose_transpose, Matrix.permanent_transpose] at hAT
  have hSOS := two_mul_permanent_sq_le A
  have hd : 0 < d_n n := d_n_pos n
  unfold gyiresConj20
  nlinarith [hA, hAT, hSOS, hd]

/-- Theorem T1(2) (strict form): strict `𝒢_n(A)` and `𝒢_n(Aᵀ)` imply strict Gyires Conjecture 20. -/
theorem gyiresConj20_strict_of_singleTerm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : d_n n * (A * Aᵀ).permanent < A.permanent ^ 2) (hAT : gyiresSingleTerm Aᵀ) :
    d_n n * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) <
      4 * A.permanent ^ 2 := by
  unfold gyiresSingleTerm at hAT
  rw [Matrix.transpose_transpose, Matrix.permanent_transpose] at hAT
  have hSOS := two_mul_permanent_sq_le A
  have hd : 0 < d_n n := d_n_pos n
  nlinarith [hA, hAT, hSOS, hd]

/-- Theorem T1(2) (bundled equality characterization for `n = 3, 4` and general `n`). -/
theorem gyiresConj20_with_eq_of_singleTerm {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : gyiresSingleTerm A) (hAT : gyiresSingleTerm Aᵀ)
    (heq : d_n n * (A * Aᵀ).permanent = A.permanent ^ 2 ↔ A = J_mat n) :
    gyiresConj20 A ∧
      (d_n n * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) =
        4 * A.permanent ^ 2 ↔ A = J_mat n) := by
  refine ⟨gyiresConj20_of_singleTerm hA hAT, ⟨?_, ?_⟩⟩
  · intro h
    by_contra hne
    have hlt : d_n n * (A * Aᵀ).permanent < A.permanent ^ 2 :=
      lt_of_le_of_ne hA (fun he => hne (heq.mp he))
    exact (gyiresConj20_strict_of_singleTerm hlt hAT).ne h
  · rintro rfl
    exact gyiresConj20_J_mat_eq hn

/-- Multinomial weight `w_c = n! / (c! * n^n)` for `c ∈ profiles n`. -/
noncomputable def multinomialWeight (n : ℕ) (c : Fin n → ℕ) : ℝ :=
  (n.factorial : ℝ) / ((profileFactorial c : ℝ) * (n : ℝ) ^ n)

lemma multinomialWeight_pos (n : ℕ) (c : Fin n → ℕ) : 0 < multinomialWeight n c := by
  unfold multinomialWeight
  have h1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : (0 : ℝ) < (profileFactorial c : ℝ) := Nat.cast_pos.mpr (profileFactorial_pos c)
  have h3 : (0 : ℝ) < (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · positivity
  exact div_pos h1 (mul_pos h2 h3)

/-- The multinomial weights over `profiles n` sum to `1`. -/
lemma sum_multinomialWeight (n : ℕ) : ∑ c ∈ profiles n, multinomialWeight n c = 1 := by
  classical
  let onesMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
  have hq (c : Fin n → ℕ) (hc : c ∈ profiles n) : q_profile onesMat c = (n.factorial : ℝ) := by
    rcases Finset.mem_image.mp hc with ⟨φ₀, _, rfl⟩
    rw [← permanent_colMatrix_eq_q_profile onesMat φ₀]
    unfold Matrix.permanent
    simp [onesMat, Fintype.card_perm]
  have hsum :
      ∑ c ∈ profiles n, polyCoeff onesMat c = ((n : ℝ) ^ n) := by
    unfold polyCoeff
    have h1 :
        ∑ c ∈ profiles n,
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin n → Fin n => profile φ = c),
            ∏ i : Fin n, onesMat i (φ i) =
        ∑ φ : Fin n → Fin n, ∏ i : Fin n, onesMat i (φ i) := by
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := profiles n)
        (g := profile (n := n)) (f := fun φ : Fin n → Fin n => ∏ i : Fin n, onesMat i (φ i))
        (fun φ _ => Finset.mem_image_of_mem _ (Finset.mem_univ φ))
    rw [h1]
    simp [onesMat]
  have hrew :
      ∑ c ∈ profiles n, multinomialWeight n c =
      (∑ c ∈ profiles n, polyCoeff onesMat c) / (n : ℝ) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hqc := hq c hc
    unfold q_profile at hqc
    unfold multinomialWeight
    have hfac : (profileFactorial c : ℝ) ≠ 0 := profileFactorial_ne_zero c
    have hpow : (n : ℝ) ^ n ≠ 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · positivity
    rw [← hqc]
    field_simp [hfac, hpow]
  rw [hrew, hsum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · exact div_self (by positivity)

/-- Theorem T1(3): Exact multinomial-expectation identity
`d_n * per(A * Aᵀ) = ∑ c ∈ profiles n, w_c * q_c(A)^2`. -/
theorem d_n_mul_permanent_mul_transpose_eq_multinomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    d_n n * (A * Aᵀ).permanent =
      ∑ c ∈ profiles n, multinomialWeight n c * (q_profile A c) ^ 2 := by
  rw [permanent_mul_transpose_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold d_n multinomialWeight
  ring

/-! ### Theorem T1(4): Depth Barrier (`𝒢_n →` Van der Waerden) -/

private lemma continuous_permanent {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.permanent) := by
  unfold Matrix.permanent
  refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply i).comp (continuous_apply (σ i))

private lemma isDoublyStochastic_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDoublyStochastic M) : ∀ m : ℕ, 1 ≤ m → IsDoublyStochastic (M ^ m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hM
    · rw [pow_succ]
      exact (ih hk).mul hM

private lemma pow_convex_J_mat {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDoublyStochastic M) (r : ℝ) :
    ∀ m : ℕ, 1 ≤ m →
      ((1 - r) • J_mat n + r • M) ^ m = (1 - r ^ m) • J_mat n + r ^ m • M ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, ih hk]
      have hMk : IsDoublyStochastic (M ^ k) := isDoublyStochastic_pow hM k hk
      have hJJ : J_mat n * J_mat n = J_mat n := J_mat_mul_self hn
      have hJM : J_mat n * M = J_mat n := hM.J_mat_mul
      have hMkJ : M ^ k * J_mat n = J_mat n := hMk.mul_J_mat
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hJJ, hJM, hMkJ]
      rw [← pow_succ M k]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ r k]
      ring

/-- Theorem T1(4) (Depth Barrier): If `𝒢_n` holds on all of `Ω_n`, then Van der Waerden's
permanent lower bound `d_n ≤ per(A)` holds for every `A ∈ Ω_n`. -/
theorem vanDerWaerden_of_all_gyiresSingleTerm (n : ℕ)
    (hG : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic B → gyiresSingleTerm B) :
    ∀ A : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic A → d_n n ≤ A.permanent := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro A _
    rw [Matrix.permanent_isEmpty, d_n]
    norm_num
  have hd : 0 < d_n n := d_n_pos n
  have hPhi_sq : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic B →
      Phi (B * Bᵀ) ≤ (Phi B) ^ 2 := by
    intro B hB
    have h := hG B hB
    unfold gyiresSingleTerm at h
    unfold Phi
    rw [div_pow, div_le_div_iff₀ hd (pow_pos hd 2)]
    nlinarith [h, hd]
  -- Step 1: Show `1 ≤ Phi G₀` for every interior perturbation `G₀ = (1 - ε) A + ε J_n`, `0 < ε < 1`.
  have hInterior : ∀ A : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic A →
      ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ Phi ((1 - ε) • A + ε • J_mat n) := by
    intro A hA ε hε0 hε1
    set G₀ : Matrix (Fin n) (Fin n) ℝ := (1 - ε) • A + ε • J_mat n
    have hG₀ : IsDoublyStochastic G₀ :=
      hA.convex (J_mat_isDoublyStochastic hn) hε0.le hε1.le
    set G₁ : Matrix (Fin n) (Fin n) ℝ := G₀ * G₀ᵀ
    have hG₁ : IsDoublyStochastic G₁ := hG₀.mul hG₀.transpose
    have hG₁_symm : G₁ᵀ = G₁ := by
      simp [G₁, Matrix.transpose_mul, Matrix.transpose_transpose]
    -- Every entry of `G₁` is at least `ε^2 / n`.
    have hG₁_entry : ∀ i j : Fin n, ε ^ 2 / (n : ℝ) ≤ G₁ i j := by
      intro i j
      have hG₀_lb : ∀ l : Fin n, ε / (n : ℝ) ≤ G₀ i l ∧ ε / (n : ℝ) ≤ G₀ j l := by
        intro l
        have h1 : 0 ≤ (1 - ε) * A i l := mul_nonneg (by linarith) (hA.nonneg i l)
        have h2 : 0 ≤ (1 - ε) * A j l := mul_nonneg (by linarith) (hA.nonneg j l)
        simp only [G₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_mat_apply]
        constructor <;> linarith [mul_one_div ε (n : ℝ)]
      have hsum : ∑ l : Fin n, (ε / (n : ℝ)) * (ε / (n : ℝ)) ≤ G₁ i j := by
        simp only [G₁, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_le_sum fun l _ => ?_
        have ⟨hl1, hl2⟩ := hG₀_lb l
        exact mul_le_mul hl1 hl2 (by positivity) (hG₀.nonneg i l)
      have hval : ∑ _l : Fin n, (ε / (n : ℝ)) * (ε / (n : ℝ)) = ε ^ 2 / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hnR]
      linarith
    -- Decompose `G₁ = ε^2 • J_n + (1 - ε^2) • M` with `M ∈ Ω_n`.
    set r : ℝ := 1 - ε ^ 2
    have hr0 : 0 < r := by nlinarith
    have hr1 : r < 1 := by nlinarith
    set M : Matrix (Fin n) (Fin n) ℝ := (1 / r) • (G₁ - (ε ^ 2) • J_mat n)
    have hM : IsDoublyStochastic M := by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · simp only [M, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, J_mat_apply]
        have hdiff : 0 ≤ G₁ i j - ε ^ 2 * (1 / (n : ℝ)) := by
          have := hG₁_entry i j
          linarith [mul_one_div (ε ^ 2) (n : ℝ)]
        exact mul_nonneg (by positivity) hdiff
      · simp only [M, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hG₁.row_sum, (J_mat_isDoublyStochastic hn).row_sum, mul_one]
        field_simp [hr0.ne']
        rfl
      · simp only [M, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hG₁.col_sum, (J_mat_isDoublyStochastic hn).col_sum, mul_one]
        field_simp [hr0.ne']
        rfl
    have hG₁_decomp : G₁ = (1 - r) • J_mat n + r • M := by
      ext i j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp [hr0.ne']
      ring
    -- Define the iterated squaring sequence `G_seq k`: `G_seq 0 = G₀`, `G_seq (k + 1) = G₁ ^ (2 ^ k)`.
    let G_seq : ℕ → Matrix (Fin n) (Fin n) ℝ
      | 0 => G₀
      | k + 1 => G₁ ^ (2 ^ k)
    have hG_seq_ds : ∀ k, IsDoublyStochastic (G_seq k) := by
      intro k
      cases k with
      | zero => exact hG₀
      | succ k => exact isDoublyStochastic_pow hG₁ (2 ^ k) (Nat.one_le_two_pow)
    have hG_seq_step : ∀ k, G_seq (k + 1) = G_seq k * (G_seq k)ᵀ := by
      intro k
      cases k with
      | zero => simp [G_seq, G₁]
      | succ k =>
        simp only [G_seq]
        have hT : (G₁ ^ (2 ^ k))ᵀ = G₁ ^ (2 ^ k) := by
          rw [Matrix.transpose_pow, hG₁_symm]
        rw [hT, ← pow_add, ← two_mul, mul_comm, ← pow_succ]
    have hPhi_pow : ∀ k : ℕ, Phi (G_seq k) ≤ (Phi G₀) ^ (2 ^ k) := by
      intro k
      induction k with
      | zero => simp [G_seq]
      | succ k ih =>
        rw [hG_seq_step k]
        calc Phi (G_seq k * (G_seq k)ᵀ)
            ≤ (Phi (G_seq k)) ^ 2 := hPhi_sq (G_seq k) (hG_seq_ds k)
          _ ≤ ((Phi G₀) ^ (2 ^ k)) ^ 2 := by
              exact pow_le_pow_left₀ (Phi_nonneg_of_isDoublyStochastic (hG_seq_ds k)) ih 2
          _ = (Phi G₀) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
    -- Show `G_seq (k + 1) → J_mat n` as `k → ∞`.
    have hTendsto_mat : Filter.Tendsto (fun k : ℕ => G_seq (k + 1)) Filter.atTop (nhds (J_mat n)) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      have hr_pow : Filter.Tendsto (fun k : ℕ => r ^ (2 ^ k)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => r ^ m) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
        have h2 : Filter.Tendsto (fun k : ℕ => (2 : ℕ) ^ k) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_mono (fun k => Nat.le_of_lt (Nat.lt_two_pow_self)) Filter.tendsto_id
        exact h1.comp h2
      have hsub_zero : Filter.Tendsto (fun k : ℕ => G_seq (k + 1) i j - J_mat n i j)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun k => r ^ (2 ^ k)) ?_ hr_pow
        refine Filter.Eventually.of_forall fun k => ?_
        have hpow_eq : G_seq (k + 1) = (1 - r ^ (2 ^ k)) • J_mat n + r ^ (2 ^ k) • M ^ (2 ^ k) := by
          simp only [G_seq]
          rw [hG₁_decomp]
          exact pow_convex_J_mat hn hM r (2 ^ k) Nat.one_le_two_pow
        have hMpow := isDoublyStochastic_pow hM (2 ^ k) Nat.one_le_two_pow
        have hJds := J_mat_isDoublyStochastic hn
        have hdiff : G_seq (k + 1) i j - J_mat n i j =
            r ^ (2 ^ k) * ((M ^ (2 ^ k)) i j - J_mat n i j) := by
          rw [hpow_eq]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
        have hbound : |(M ^ (2 ^ k)) i j - J_mat n i j| ≤ 1 := by
          rw [abs_le]
          constructor
          · linarith [hMpow.nonneg i j, hJds.le_one i j]
          · linarith [hMpow.le_one i j, hJds.nonneg i j]
        nlinarith [pow_nonneg hr0.le (2 ^ k)]
      simpa [sub_add_cancel] using hsub_zero.add_const (J_mat n i j)
    have hTendsto_Phi : Filter.Tendsto (fun k : ℕ => Phi (G_seq (k + 1))) Filter.atTop (nhds 1) := by
      have hcont : Continuous (Phi (n := n)) := continuous_permanent.div_const (d_n n)
      have hcomp : Filter.Tendsto (fun k : ℕ => Phi (G_seq (k + 1)))
          Filter.atTop (nhds (Phi (J_mat n))) :=
        hcont.continuousAt.tendsto.comp hTendsto_mat
      rwa [Phi_J_mat n] at hcomp
    -- If `Phi G₀ < 1`, then `(Phi G₀) ^ (2 ^ (k + 1)) → 0`, contradicting `Phi (G_seq (k + 1)) → 1`.
    by_contra hlt
    push Not at hlt
    have hPhi_zero :
        Filter.Tendsto (fun k : ℕ => (Phi G₀) ^ (2 ^ (k + 1))) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (Phi_nonneg_of_isDoublyStochastic hG₀) hlt
      have h2 : Filter.Tendsto (fun k : ℕ => (2 : ℕ) ^ (k + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k => Nat.le_of_lt (Nat.lt_two_pow_self.trans_le
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))) Filter.tendsto_id
      exact h1.comp h2
    have hle : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hTendsto_Phi hPhi_zero
        (Filter.Eventually.of_forall fun k => hPhi_pow (k + 1))
    linarith
  -- Step 2: Let `ε = 1 / (m + 2) → 0` to recover `1 ≤ Phi A`, i.e., `d_n n ≤ A.permanent`.
  intro A hA
  let seq : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun m => (1 - (1 : ℝ) / (m + 2 : ℝ)) • A + ((1 : ℝ) / (m + 2 : ℝ)) • J_mat n
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds A) := by
    have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m + 2 : ℝ)) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      have hcomp : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnat
      simpa [one_div] using hcomp
    have h1 : Filter.Tendsto (fun m : ℕ => (1 - (1 : ℝ) / (m + 2 : ℝ)) • A)
        Filter.atTop (nhds ((1 - (0 : ℝ)) • A)) :=
      (tendsto_const_nhds.sub hinv).smul_const A
    have h2 : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / (m + 2 : ℝ)) • J_mat n)
        Filter.atTop (nhds ((0 : ℝ) • J_mat n)) :=
      hinv.smul_const (J_mat n)
    simpa [seq] using h1.add h2
  have hcont : Continuous (Phi (n := n)) := continuous_permanent.div_const (d_n n)
  have hPhi_tendsto : Filter.Tendsto (fun m : ℕ => Phi (seq m)) Filter.atTop (nhds (Phi A)) :=
    hcont.continuousAt.tendsto.comp hseq_tendsto
  have hge : ∀ m : ℕ, 1 ≤ Phi (seq m) := by
    intro m
    have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hε0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos one_pos hmpos
    have hε1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one hmpos]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hInterior A hA (1 / ((m : ℝ) + 2)) hε0 hε1
  have hPhiA : 1 ≤ Phi A := ge_of_tendsto hPhi_tendsto (Filter.Eventually.of_forall hge)
  unfold Phi at hPhiA
  rwa [one_le_div hd] at hPhiA

/-! ### Theorem T1(5): Strict Block-Direct-Sum Closure -/

/-- Block direct sum `B ⊕ C` of an `m × m` matrix and a `k × k` matrix, indexed by `Fin (m + k)`. -/
def blockDirectSum {m k : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  (Matrix.fromBlocks B 0 0 C).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma blockDirectSum_isDoublyStochastic {m k : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hB : IsDoublyStochastic B) (hC : IsDoublyStochastic C) :
    IsDoublyStochastic (blockDirectSum B C) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold blockDirectSum
    simp only [Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [Matrix.fromBlocks, hB.nonneg, hC.nonneg]
  · unfold blockDirectSum
    simp only [Matrix.submatrix_apply]
    rw [← Equiv.sum_comp finSumFinEquiv (fun x =>
      Matrix.fromBlocks B 0 0 C (finSumFinEquiv.symm i) (finSumFinEquiv.symm x))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases finSumFinEquiv.symm i with
    | inl a => simp [Matrix.fromBlocks, hB.row_sum a]
    | inr b => simp [Matrix.fromBlocks, hC.row_sum b]
  · unfold blockDirectSum
    simp only [Matrix.submatrix_apply]
    rw [← Equiv.sum_comp finSumFinEquiv (fun x =>
      Matrix.fromBlocks B 0 0 C (finSumFinEquiv.symm x) (finSumFinEquiv.symm j))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases finSumFinEquiv.symm j with
    | inl a => simp [Matrix.fromBlocks, hB.col_sum a]
    | inr b => simp [Matrix.fromBlocks, hC.col_sum b]

lemma permanent_fromBlocks_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (Matrix.fromBlocks B 0 0 C).permanent = B.permanent * C.permanent := by
  classical
  let emb : (Equiv.Perm α × Equiv.Perm β) ↪ Equiv.Perm (α ⊕ β) :=
    ⟨fun p => Equiv.sumCongr p.1 p.2, fun p q h => by
      ext a
      · have := Equiv.congr_fun h (Sum.inl a)
        simpa using this
      · have := Equiv.congr_fun h (Sum.inr a)
        simpa using this⟩
  have hzero : ∀ σ : Equiv.Perm (α ⊕ β), σ ∉ Finset.univ.map emb →
      ∏ x : α ⊕ β, Matrix.fromBlocks B 0 0 C (σ x) x = 0 := by
    intro σ hσ
    by_contra hne
    have hfac : ∀ x : α ⊕ β, Matrix.fromBlocks B 0 0 C (σ x) x ≠ 0 :=
      fun x => fun hx => hne (Finset.prod_eq_zero (Finset.mem_univ x) hx)
    have hL : ∀ a : α, ∃ a' : α, σ (Sum.inl a) = Sum.inl a' := by
      intro a
      cases h : σ (Sum.inl a) with
      | inl a' => exact ⟨a', rfl⟩
      | inr b' =>
        exfalso
        have := hfac (Sum.inl a)
        rw [h] at this
        simp [Matrix.fromBlocks] at this
    have hR : ∀ b : β, ∃ b' : β, σ (Sum.inr b) = Sum.inr b' := by
      intro b
      cases h : σ (Sum.inr b) with
      | inr b' => exact ⟨b', rfl⟩
      | inl a' =>
        exfalso
        have := hfac (Sum.inr b)
        rw [h] at this
        simp [Matrix.fromBlocks] at this
    have hLinv : ∀ a : α, ∃ a' : α, σ.symm (Sum.inl a) = Sum.inl a' := by
      intro a
      cases h : σ.symm (Sum.inl a) with
      | inl a' => exact ⟨a', rfl⟩
      | inr b' =>
        exfalso
        rcases hR b' with ⟨b'', hb''⟩
        have := congr_arg σ h
        rw [Equiv.apply_symm_apply, hb''] at this
        cases this
    have hRinv : ∀ b : β, ∃ b' : β, σ.symm (Sum.inr b) = Sum.inr b' := by
      intro b
      cases h : σ.symm (Sum.inr b) with
      | inr b' => exact ⟨b', rfl⟩
      | inl a' =>
        exfalso
        rcases hL a' with ⟨a'', ha''⟩
        have := congr_arg σ h
        rw [Equiv.apply_symm_apply, ha''] at this
        cases this
    let σ₁ : Equiv.Perm α :=
      { toFun := fun a => Classical.choose (hL a)
        invFun := fun a => Classical.choose (hLinv a)
        left_inv := fun a => by
          have h1 := Classical.choose_spec (hL a)
          have h2 := Classical.choose_spec (hLinv (Classical.choose (hL a)))
          have h3 : (Sum.inl a : α ⊕ β) =
              Sum.inl (Classical.choose (hLinv (Classical.choose (hL a)))) := by
            rw [← h2, ← h1, Equiv.symm_apply_apply]
          exact (Sum.inl.inj h3).symm
        right_inv := fun a => by
          have h1 := Classical.choose_spec (hLinv a)
          have h2 := Classical.choose_spec (hL (Classical.choose (hLinv a)))
          have h3 : (Sum.inl a : α ⊕ β) =
              Sum.inl (Classical.choose (hL (Classical.choose (hLinv a)))) := by
            rw [← h2, ← h1, Equiv.apply_symm_apply]
          exact (Sum.inl.inj h3).symm }
    let σ₂ : Equiv.Perm β :=
      { toFun := fun b => Classical.choose (hR b)
        invFun := fun b => Classical.choose (hRinv b)
        left_inv := fun b => by
          have h1 := Classical.choose_spec (hR b)
          have h2 := Classical.choose_spec (hRinv (Classical.choose (hR b)))
          have h3 : (Sum.inr b : α ⊕ β) =
              Sum.inr (Classical.choose (hRinv (Classical.choose (hR b)))) := by
            rw [← h2, ← h1, Equiv.symm_apply_apply]
          exact (Sum.inr.inj h3).symm
        right_inv := fun b => by
          have h1 := Classical.choose_spec (hRinv b)
          have h2 := Classical.choose_spec (hR (Classical.choose (hRinv b)))
          have h3 : (Sum.inr b : α ⊕ β) =
              Sum.inr (Classical.choose (hR (Classical.choose (hRinv b)))) := by
            rw [← h2, ← h1, Equiv.apply_symm_apply]
          exact (Sum.inr.inj h3).symm }
    apply hσ
    refine Finset.mem_map.mpr ⟨(σ₁, σ₂), Finset.mem_univ _, ?_⟩
    ext x
    cases x with
    | inl a => exact (Classical.choose_spec (hL a)).symm
    | inr b => exact (Classical.choose_spec (hR b)).symm
  unfold Matrix.permanent
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun σ _ hσ => hzero σ hσ)]
  rw [Finset.sum_map]
  have hemb : ∀ p : Equiv.Perm α × Equiv.Perm β, emb p = Equiv.sumCongr p.1 p.2 := fun _ => rfl
  simp_rw [hemb, Fintype.prod_sum_type, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

lemma permanent_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    (M.submatrix e.symm e.symm).permanent = M.permanent := by
  unfold Matrix.permanent
  let ePerm : Equiv.Perm β ≃ Equiv.Perm α :=
    { toFun := fun σ => e.trans (σ.trans e.symm)
      invFun := fun τ => e.symm.trans (τ.trans e)
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext x; simp }
  refine Fintype.sum_equiv ePerm _ _ fun σ => ?_
  refine Fintype.prod_equiv e.symm _ _ fun y => ?_
  simp [ePerm, Matrix.submatrix_apply]

lemma blockDirectSum_permanent {m k : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin k) (Fin k) ℝ) :
    (blockDirectSum B C).permanent = B.permanent * C.permanent := by
  unfold blockDirectSum
  rw [permanent_reindex finSumFinEquiv (Matrix.fromBlocks B 0 0 C), permanent_fromBlocks_zero]

lemma blockDirectSum_mul_transpose {m k : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin k) (Fin k) ℝ) :
    blockDirectSum B C * (blockDirectSum B C)ᵀ = blockDirectSum (B * Bᵀ) (C * Cᵀ) := by
  ext i j
  unfold blockDirectSum
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv (fun x =>
    Matrix.fromBlocks B 0 0 C (finSumFinEquiv.symm i) (finSumFinEquiv.symm x) *
    Matrix.fromBlocks B 0 0 C (finSumFinEquiv.symm j) (finSumFinEquiv.symm x))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply]

/-- Every doubly stochastic matrix of positive order satisfies `0 < per(B * Bᵀ)`
(elementary Cauchy–Schwarz on diagonal entries; requires neither Birkhoff nor Van der Waerden). -/
lemma IsDoublyStochastic.permanent_mul_transpose_pos {m : ℕ} (hm : 0 < m)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : IsDoublyStochastic B) :
    0 < (B * Bᵀ).permanent := by
  have hdiag : ∀ i : Fin m, 0 < (B * Bᵀ) i i := by
    intro i
    have hcs : (∑ j : Fin m, (1 : ℝ) * B i j) ^ 2 ≤
        (∑ _j : Fin m, (1 : ℝ) ^ 2) * (∑ j : Fin m, (B i j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun j => B i j)
    simp only [one_mul, one_pow, hB.row_sum i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsum_pos : 0 < ∑ j : Fin m, (B i j) ^ 2 := by nlinarith
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hsum_pos
  have hle : ∏ i : Fin m, (B * Bᵀ) i i ≤ (B * Bᵀ).permanent := by
    unfold Matrix.permanent
    exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin m) => ∏ i, (B * Bᵀ) (σ i) i)
      (fun σ _ => Finset.prod_nonneg fun i _ => (hB.mul hB.transpose).nonneg (σ i) i)
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  exact lt_of_lt_of_le (Finset.prod_pos fun i _ => hdiag i) hle

/-- Theorem T1(5): Strict block-direct-sum closure for `𝒢_{m+k}(B ⊕ C)`. -/
theorem blockDirectSum_gyiresSingleTerm_strict {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {B : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hB : IsDoublyStochastic B) (hC : IsDoublyStochastic C)
    (hGB : gyiresSingleTerm B) (hGC : gyiresSingleTerm C) :
    d_n (m + k) * (blockDirectSum B C * (blockDirectSum B C)ᵀ).permanent <
      (blockDirectSum B C).permanent ^ 2 := by
  rw [blockDirectSum_mul_transpose, blockDirectSum_permanent, blockDirectSum_permanent]
  have hBpos : 0 < (B * Bᵀ).permanent := hB.permanent_mul_transpose_pos hm
  have hCpos : 0 < (C * Cᵀ).permanent := hC.permanent_mul_transpose_pos hk
  have hd_lt : d_n (m + k) < d_n m * d_n k := d_n_add_lt_mul hm hk
  calc d_n (m + k) * ((B * Bᵀ).permanent * (C * Cᵀ).permanent)
      < (d_n m * d_n k) * ((B * Bᵀ).permanent * (C * Cᵀ).permanent) :=
        mul_lt_mul_of_pos_right hd_lt (mul_pos hBpos hCpos)
    _ = (d_n m * (B * Bᵀ).permanent) * (d_n k * (C * Cᵀ).permanent) := by ring
    _ ≤ B.permanent ^ 2 * C.permanent ^ 2 :=
        mul_le_mul hGB hGC (mul_nonneg (d_n_nonneg k) hCpos.le) (sq_nonneg _)
    _ = (B.permanent * C.permanent) ^ 2 := by ring

/-! ## Section 4: Lemma L3 & Theorem T2 — PSD Permanent Monotonicity & Symmetric PSD Matrices -/

/-- Real symmetrized Gram amplitude `S(U, f) = ∑ τ ∈ S_r, ∏ i, U (f (τ i)) i`. -/
def realGramSymSum {m r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (f : r → m) : ℝ :=
  ∑ τ : Equiv.Perm r, ∏ i : r, U (f (τ i)) i

/-- Real Gram-permanent identity: `|S_n| * per(Uᵀ * U) = ∑ f : n → m, (realGramSymSum U f)^2`. -/
lemma card_perm_mul_permanent_transpose_mul_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) :
    (Fintype.card (Equiv.Perm n) : ℝ) * (Uᵀ * U).permanent =
      ∑ f : n → m, (realGramSymSum U f) ^ 2 := by
  symm
  have h1 :
      ∑ f : n → m, (realGramSymSum U f) ^ 2 =
      ∑ τ : Equiv.Perm n, ∑ η : Equiv.Perm n, ∑ f : n → m,
        (∏ i : n, U (f (η i)) i) * (∏ i : n, U (f (τ i)) i) := by
    calc ∑ f : n → m, (realGramSymSum U f) ^ 2
        = ∑ f : n → m, ∑ η : Equiv.Perm n, ∑ τ : Equiv.Perm n,
            (∏ i : n, U (f (η i)) i) * (∏ i : n, U (f (τ i)) i) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [sq, realGramSymSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun η _ => Finset.mul_sum _ _ _
      _ = ∑ η : Equiv.Perm n, ∑ f : n → m, ∑ τ : Equiv.Perm n,
            (∏ i : n, U (f (η i)) i) * (∏ i : n, U (f (τ i)) i) := Finset.sum_comm
      _ = ∑ η : Equiv.Perm n, ∑ τ : Equiv.Perm n, ∑ f : n → m,
            (∏ i : n, U (f (η i)) i) * (∏ i : n, U (f (τ i)) i) := by
          refine Finset.sum_congr rfl fun η _ => Finset.sum_comm
      _ = ∑ τ : Equiv.Perm n, ∑ η : Equiv.Perm n, ∑ f : n → m,
            (∏ i : n, U (f (η i)) i) * (∏ i : n, U (f (τ i)) i) := Finset.sum_comm
  rw [h1]
  have hinner (τ : Equiv.Perm n) :
      ∑ η : Equiv.Perm n, ∑ f : n → m,
        (∏ i : n, U (f (η i)) i) * (∏ i : n, U (f (τ i)) i) =
      (Uᵀ * U).permanent := by
    let ePerm : Equiv.Perm n ≃ Equiv.Perm n :=
      (Equiv.inv (Equiv.Perm n)).trans (Equiv.mulLeft τ)
    rw [← Fintype.sum_equiv ePerm _ _ (fun _ => rfl)]
    unfold Matrix.permanent
    refine Finset.sum_congr rfl fun π _ => ?_
    have hePerm : ePerm π = τ * π⁻¹ := rfl
    simp only [hePerm]
    let eFun : (n → m) ≃ (n → m) :=
      { toFun := fun f i => f (τ i)
        invFun := fun g i => g (τ.symm i)
        left_inv := fun f => funext fun i => by simp
        right_inv := fun g => funext fun i => by simp }
    calc ∑ f : n → m, (∏ i : n, U (f ((τ * π⁻¹) i)) i) * (∏ i : n, U (f (τ i)) i)
        = ∑ f : n → m, ∏ i : n, (U (f (τ i)) (π i) * U (f (τ i)) i) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          have hp : ∏ i : n, U (f ((τ * π⁻¹) i)) i = ∏ i : n, U (f (τ i)) (π i) := by
            refine Fintype.prod_equiv π.symm _ _ fun i => ?_
            simp [Equiv.Perm.mul_apply]
          rw [hp, ← Finset.prod_mul_distrib]
      _ = ∑ g : n → m, ∏ i : n, (U (g i) (π i) * U (g i) i) :=
          Fintype.sum_equiv eFun _ _ (fun _ => rfl)
      _ = ∏ i : n, ∑ k : m, U k (π i) * U k i :=
          (Fintype.prod_sum (fun i k => U k (π i) * U k i)).symm
      _ = ∏ i : n, (Uᵀ * U) (π i) i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Real symmetric PSD Gram factorization `H = Vᵀ * V` via the spectral theorem. -/
lemma posSemidef_exists_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    ∃ V : Matrix n n ℝ, H = Vᵀ * V := by
  let U : Matrix n n ℝ := hH.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℝ := Matrix.diagonal fun i => Real.sqrt (hH.isHermitian.eigenvalues i)
  refine ⟨D * Uᵀ, ?_⟩
  have hspec := hH.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hDD : D * D = Matrix.diagonal hH.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)
  calc H = U * Matrix.diagonal hH.isHermitian.eigenvalues * Uᵀ := hspec
    _ = U * (D * D) * Uᵀ := by rw [hDD]
    _ = (U * Dᵀ) * (D * Uᵀ) := by rw [hDT]; simp only [Matrix.mul_assoc]
    _ = (D * Uᵀ)ᵀ * (D * Uᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Lemma L3(a): Every real symmetric PSD matrix has nonnegative permanent. -/
theorem posSemidef_permanent_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) : 0 ≤ H.permanent := by
  obtain ⟨U, rfl⟩ := posSemidef_exists_transpose_mul_self hH
  have h := card_perm_mul_permanent_transpose_mul_self U
  have hcard : (0 : ℝ) < (Fintype.card (Equiv.Perm n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 ≤ ∑ f : n → n, (realGramSymSum U f) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- Lemma L3(b): Loewner PSD permanent monotonicity:
if `H₁, H₂ ⪰ 0`, then `per(H₁) ≤ per(H₁ + H₂)`. -/
theorem posSemidef_permanent_add_ge {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℝ} (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) :
    H₁.permanent ≤ (H₁ + H₂).permanent := by
  obtain ⟨U, rfl⟩ := posSemidef_exists_transpose_mul_self hH₁
  obtain ⟨V, rfl⟩ := posSemidef_exists_transpose_mul_self hH₂
  let W : Matrix (n ⊕ n) n ℝ := Matrix.of fun k j =>
    match k with
    | Sum.inl a => U a j
    | Sum.inr b => V b j
  have hW : Wᵀ * W = Uᵀ * U + Vᵀ * V := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, W, Matrix.of_apply]
  have h1 := card_perm_mul_permanent_transpose_mul_self U
  have h2 := card_perm_mul_permanent_transpose_mul_self W
  rw [hW] at h2
  have hcard : (0 : ℝ) < (Fintype.card (Equiv.Perm n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let emb : (n → n) ↪ (n → n ⊕ n) :=
    ⟨fun g i => Sum.inl (g i), fun g₁ g₂ h => funext fun i => Sum.inl.inj (congr_fun h i)⟩
  have hsum_le :
      ∑ g : n → n, (realGramSymSum U g) ^ 2 ≤
      ∑ f : n → n ⊕ n, (realGramSymSum W f) ^ 2 := by
    calc ∑ g : n → n, (realGramSymSum U g) ^ 2
        = ∑ f ∈ Finset.univ.map emb, (realGramSymSum W f) ^ 2 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun g _ => rfl
      _ ≤ ∑ f : n → n ⊕ n, (realGramSymSum W f) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
  nlinarith

/-- Every eigenvalue of a symmetric PSD doubly stochastic matrix satisfies `λ_i ≤ 1`. -/
lemma isDoublyStochastic_posSemidef_eigenvalues_le_one {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsDoublyStochastic B) (hPSD : B.PosSemidef)
    (i : Fin n) : hPSD.isHermitian.eigenvalues i ≤ 1 := by
  let v : Fin n → ℝ := ⇑(hPSD.isHermitian.eigenvectorBasis i)
  have hv_eig : B *ᵥ v = (hPSD.isHermitian.eigenvalues i) • v :=
    hPSD.isHermitian.mulVec_eigenvectorBasis i
  have hv_norm : ‖hPSD.isHermitian.eigenvectorBasis i‖ = 1 :=
    hPSD.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := by
    intro h0
    have hzero : hPSD.isHermitian.eigenvectorBasis i = 0 := by
      ext j
      exact congr_fun h0 j
    rw [hzero, norm_zero] at hv_norm
    norm_num at hv_norm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
  have hvk_pos : 0 < |v k| := by
    by_contra hle
    push Not at hle
    have h0 : v = 0 := by
      funext j
      have hj : |v j| ≤ 0 := (hk_max j (Finset.mem_univ j)).trans hle
      exact abs_nonpos_iff.mp hj
    exact hv_ne h0
  have hlam_nonneg : 0 ≤ hPSD.isHermitian.eigenvalues i := hPSD.eigenvalues_nonneg i
  have hstep : hPSD.isHermitian.eigenvalues i * |v k| ≤ |v k| := by
    calc hPSD.isHermitian.eigenvalues i * |v k|
        = |hPSD.isHermitian.eigenvalues i * v k| := by
          rw [abs_mul, abs_of_nonneg hlam_nonneg]
      _ = |(B *ᵥ v) k| := by
          have := congr_fun hv_eig k
          simp only [Pi.smul_apply, smul_eq_mul] at this
          rw [this]
      _ = |∑ j : Fin n, B k j * v j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |B k j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, B k j * |v j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hB.nonneg k j)]
      _ ≤ ∑ j : Fin n, B k j * |v k| := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hk_max j (Finset.mem_univ j)) (hB.nonneg k j)
      _ = (∑ j : Fin n, B k j) * |v k| := (Finset.sum_mul _ _ _).symm
      _ = |v k| := by rw [hB.row_sum k, one_mul]
  nlinarith

/-- For a symmetric PSD doubly stochastic matrix `B`, `B - B * B` is PSD. -/
lemma isDoublyStochastic_posSemidef_sub_sq_posSemidef {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsDoublyStochastic B) (hPSD : B.PosSemidef) :
    (B - B * B).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := hPSD.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hPSD.isHermitian.eigenvalues
  have hspec : B = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPSD.isHermitian.spectral_theorem
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hPSD.isHermitian.eigenvectorUnitary
  have hBsq : B * B = U * Matrix.diagonal (fun i => lam i * lam i) * Uᵀ := by
    calc B * B = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by
          rw [hspec]
      _ = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => lam i * lam i) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
  have hsub : B - B * B = U * Matrix.diagonal (fun i => lam i - lam i * lam i) * Uᵀ := by
    calc B - B * B
        = U * Matrix.diagonal lam * Uᵀ - U * Matrix.diagonal (fun i => lam i * lam i) * Uᵀ := by
          conv_lhs => rw [hBsq]
          conv_lhs => lhs; rw [hspec]
      _ = U * (Matrix.diagonal lam - Matrix.diagonal (fun i => lam i * lam i)) * Uᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun i => lam i - lam i * lam i) * Uᵀ := by
          congr 2
          ext i j
          by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hsub]
  have hdiag : (Matrix.diagonal (fun i => lam i - lam i * lam i)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_nonneg fun i _ => ?_
      have h0 := hPSD.eigenvalues_nonneg i
      have h1 := isDoublyStochastic_posSemidef_eigenvalues_le_one hB hPSD i
      have hfac : x i * ((lam i - lam i * lam i) * x i) = (lam i - lam i * lam i) * (x i) ^ 2 := by
        ring
      rw [hfac]
      exact mul_nonneg (by nlinarith) (sq_nonneg _)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same U

/-- Theorem T2(1): Any doubly stochastic matrix `A ∈ Ω_n` permutation-equivalent to a symmetric
PSD matrix `B = A.submatrix σ τ ⪰ 0` satisfies `per(A * Aᵀ) ≤ per(A)`. -/
theorem permanent_mul_transpose_le_of_perm_equiv_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin n)) (hPSD : (A.submatrix σ τ).PosSemidef) :
    (A * Aᵀ).permanent ≤ A.permanent := by
  set B := A.submatrix σ τ
  have hB : IsDoublyStochastic B := hA.submatrix_perm σ τ
  have hBT : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPSD.isHermitian
  have hBsq_psd : (B * B).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        hBT]
    · simp only [star_trivial]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((B *ᵥ x) i)
  have hsub_psd : (B - B * B).PosSemidef :=
    isDoublyStochastic_posSemidef_sub_sq_posSemidef hB hPSD
  have hmono := posSemidef_permanent_add_ge hBsq_psd hsub_psd
  have hadd : B * B + (B - B * B) = B := by abel
  rw [hadd] at hmono
  have hpermB : B.permanent = A.permanent := permanent_submatrix_perm A σ τ
  have hpermBsq : (B * B).permanent = (A * Aᵀ).permanent := by
    calc (B * B).permanent = (B * Bᵀ).permanent := by rw [hBT]
      _ = (A * Aᵀ).permanent := permanent_mul_transpose_submatrix_perm A σ τ
  linarith

/-- Theorem T2(2): Under Van der Waerden `d_n ≤ per(A)`, every permutation-equivalent symmetric
PSD matrix `A ∈ Ω_n` satisfies `𝒢_n(A)` (and strictly whenever `d_n < per(A)`). -/
theorem gyiresSingleTerm_of_perm_equiv_posSemidef_of_vdw {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin n)) (hPSD : (A.submatrix σ τ).PosSemidef)
    (hVdW : d_n n ≤ A.permanent) : gyiresSingleTerm A := by
  have hcontr := permanent_mul_transpose_le_of_perm_equiv_posSemidef hA σ τ hPSD
  have hd : 0 < d_n n := d_n_pos n
  unfold gyiresSingleTerm
  nlinarith [hcontr, hVdW, hd]

theorem gyiresSingleTerm_strict_of_perm_equiv_posSemidef_of_vdw_strict {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin n)) (hPSD : (A.submatrix σ τ).PosSemidef)
    (hVdW : d_n n < A.permanent) : d_n n * (A * Aᵀ).permanent < A.permanent ^ 2 := by
  have hcontr := permanent_mul_transpose_le_of_perm_equiv_posSemidef hA σ τ hPSD
  have hd : 0 < d_n n := d_n_pos n
  nlinarith [hcontr, hVdW, hd]

/-! ## Section 5: Unconditional Low-Order Base Cases (`n = 1` and `n = 2`) -/

theorem gyires_single_term_order1 (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : IsDoublyStochastic A) :
    gyiresSingleTerm A ∧ (d_n 1 * (A * Aᵀ).permanent = A.permanent ^ 2 ↔ A = J_mat 1) := by
  have h00 : A 0 0 = 1 := by
    have := hA.row_sum 0
    simpa using this
  have hAJ : A = J_mat 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [h00, J_mat]
  subst hAJ
  exact ⟨(gyiresSingleTerm_J_mat_eq (by norm_num)).le,
    ⟨fun _ => rfl, fun _ => gyiresSingleTerm_J_mat_eq (by norm_num)⟩⟩

theorem gyires_single_term_order2 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsDoublyStochastic A) :
    gyiresSingleTerm A ∧ (d_n 2 * (A * Aᵀ).permanent = A.permanent ^ 2 ↔ A = J_mat 2) := by
  have hr0 : A 0 0 + A 0 1 = 1 := by simpa [Fin.sum_univ_two] using hA.row_sum 0
  have hr1 : A 1 0 + A 1 1 = 1 := by simpa [Fin.sum_univ_two] using hA.row_sum 1
  have hc0 : A 0 0 + A 1 0 = 1 := by simpa [Fin.sum_univ_two] using hA.col_sum 0
  have hc1 : A 0 1 + A 1 1 = 1 := by simpa [Fin.sum_univ_two] using hA.col_sum 1
  set a : ℝ := A 0 0
  have h01 : A 0 1 = 1 - a := by linarith
  have h10 : A 1 0 = 1 - a := by linarith
  have h11 : A 1 1 = a := by linarith
  have hpermA : A.permanent = a ^ 2 + (1 - a) ^ 2 := by
    have : A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
      unfold Matrix.permanent
      rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide]
      rw [Finset.sum_pair (by decide)]
      simp [Fin.prod_univ_two]
    rw [this, h01, h10, h11]; ring
  have hpermAAT : (A * Aᵀ).permanent = (a ^ 2 + (1 - a) ^ 2) ^ 2 + (2 * a * (1 - a)) ^ 2 := by
    have h00' : (A * Aᵀ) 0 0 = a ^ 2 + (1 - a) ^ 2 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01]; ring
    have h11' : (A * Aᵀ) 1 1 = a ^ 2 + (1 - a) ^ 2 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]; ring
    have h01' : (A * Aᵀ) 0 1 = 2 * a * (1 - a) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h11]; ring
    have h10' : (A * Aᵀ) 1 0 = 2 * a * (1 - a) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h11]; ring
    have h2 : (A * Aᵀ).permanent = (A * Aᵀ) 0 0 * (A * Aᵀ) 1 1 + (A * Aᵀ) 1 0 * (A * Aᵀ) 0 1 := by
      unfold Matrix.permanent
      rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide]
      rw [Finset.sum_pair (by decide)]
      simp [Fin.prod_univ_two]
    rw [h2, h00', h11', h01', h10']; ring
  have hgap : A.permanent ^ 2 - d_n 2 * (A * Aᵀ).permanent = (2 * a - 1) ^ 2 / 2 := by
    rw [hpermA, hpermAAT, d_n_two]; ring
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · unfold gyiresSingleTerm
    have hnn : 0 ≤ (2 * a - 1) ^ 2 / 2 := by positivity
    linarith
  · intro heq
    have h0 : (2 * a - 1) ^ 2 = 0 := by linarith
    have ha : a = 1 / 2 := by
      have : 2 * a - 1 = 0 := sq_eq_zero_iff.mp h0
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J_mat, a, h01, h10, h11] <;> linarith
  · rintro rfl
    exact gyiresSingleTerm_J_mat_eq (by norm_num)

theorem gyires_conjecture20_order2 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsDoublyStochastic A) :
    gyiresConj20 A ∧
      (d_n 2 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) =
        4 * A.permanent ^ 2 ↔ A = J_mat 2) :=
  gyiresConj20_with_eq_of_singleTerm (by norm_num)
    (gyires_single_term_order2 A hA).1
    (gyires_single_term_order2 Aᵀ hA.transpose).1
    (gyires_single_term_order2 A hA).2

end GyiresConjecture20
