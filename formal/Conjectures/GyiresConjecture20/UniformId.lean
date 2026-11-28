import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Structural
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20: Theorem T3 (Robin-Hood Core) & Corollary C3.1 (All Uniform-Plus-Identity)

This file formalizes:
1. **Theorem T3 (Robin-Hood Bargmann–Fock Core):** For any `S_n`-symmetric nonnegative function
   `q : (Fin n → ℕ) → ℝ` on degree-`n` profiles whose 2-coordinate slices are log-concave with
   no internal zeros (in particular, the derivative permanents `q_c = ∂^c P` of any `S_n`-symmetric
   Lorentzian polynomial `P ∈ L_n^n`), `q_c ≤ q_1` for every `c ∈ profiles n`, and
   `∑ c ∈ profiles n, multinomialWeight n c * (q c)^2 ≤ (q 1)^2` with equality iff `q` is constant.
2. **Corollary C3.1 (All-`n` Uniform-Plus-Identity Matrices, Including Negative Eigenvalues):**
   Self-contained proof (requiring zero external Brändén–Huh axioms) that for EVERY `n ≥ 2` and
   EVERY `β ∈ [-1 / (n - 1), 1]` (including the non-PSD derangement matrix `β = -1 / (n - 1)`),
   `A_β = (1 - β) J_n + β I_n ∈ Ω_n` satisfies BOTH `gyiresSingleTerm A_β` and `gyiresConj20 A_β`,
   with equality if and only if `β = 0` (`A_β = J_mat n`).
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-! ## Section 1: Characterization of `profiles n` and Robin-Hood Potential -/

/-- A function `c : Fin n → ℕ` belongs to `profiles n` iff `∑ j, c j = n`. -/
lemma mem_profiles_iff {n : ℕ} (c : Fin n → ℕ) :
    c ∈ profiles n ↔ ∑ j : Fin n, c j = n := by
  classical
  constructor
  · intro hc
    rcases Finset.mem_image.mp hc with ⟨φ, _, rfl⟩
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n))) (f := φ) (fun _ _ => Finset.mem_univ _)
    simpa [profile] using h.symm
  · intro hsum
    have hcard : Fintype.card (Fin n) = Fintype.card (Σ j : Fin n, Fin (c j)) := by
      simp [Fintype.card_sigma, hsum]
    let e : Fin n ≃ Σ j : Fin n, Fin (c j) := Fintype.equivOfCardEq hcard
    refine Finset.mem_image.mpr ⟨fun i => (e i).1, Finset.mem_univ _, ?_⟩
    ext j
    unfold profile
    rw [← Fintype.card_subtype]
    let efib : {i : Fin n // (e i).1 = j} ≃ Fin (c j) :=
      { toFun := fun ⟨i, hi⟩ => hi ▸ (e i).2
        invFun := fun k => ⟨e.symm ⟨j, k⟩, by simp⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext
          dsimp only
          have hpair : (⟨j, hi ▸ (e i).2⟩ : Σ j', Fin (c j')) = e i := by
            cases hi; rfl
          rw [hpair, Equiv.symm_apply_apply]
        right_inv := fun k => by
          have h1 : (e (e.symm ⟨j, k⟩)) = ⟨j, k⟩ := Equiv.apply_symm_apply e ⟨j, k⟩
          have hcast : ∀ (p : Σ j' : Fin n, Fin (c j')) (hp : p.1 = j) (heq : p = ⟨j, k⟩),
              (hp ▸ p.2 : Fin (c j)) = k := by
            rintro ⟨j', k'⟩ rfl heq
            cases heq
            rfl
          exact hcast (e (e.symm ⟨j, k⟩)) _ h1 }
    rw [Fintype.card_congr efib, Fintype.card_fin]

/-- Single Robin-Hood transfer: decrease coordinate `i` by `1` and increase coordinate `j` by `1`. -/
def robinHoodStep {n : ℕ} (c : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  Function.update (Function.update c i (c i - 1)) j (c j + 1)

/-- Potential `Ψ(c) = ∑ i, (c i)^2` which strictly decreases under every Robin-Hood transfer. -/
def profilePotential {n : ℕ} (c : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (c i) ^ 2

lemma robinHoodStep_apply_of_ne {n : ℕ} (c : Fin n → ℕ) {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) : robinHoodStep c i j k = c k := by
  simp [robinHoodStep, hki, hkj]

lemma robinHoodStep_apply_left {n : ℕ} (c : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    robinHoodStep c i j i = c i - 1 := by
  simp [robinHoodStep, hij]

lemma robinHoodStep_apply_right {n : ℕ} (c : Fin n → ℕ) {i j : Fin n} :
    robinHoodStep c i j j = c j + 1 := by
  simp [robinHoodStep]

lemma robinHoodStep_mem_profiles {n : ℕ} {c : Fin n → ℕ} (hc : c ∈ profiles n)
    {i j : Fin n} (hij : i ≠ j) (hge : c j + 2 ≤ c i) :
    robinHoodStep c i j ∈ profiles n := by
  rw [mem_profiles_iff] at hc ⊢
  have hsum : ∑ k : Fin n, robinHoodStep c i j k = ∑ k : Fin n, c k := by
    have hj_mem : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
    have hrest :
        ∑ x ∈ (Finset.univ.erase i).erase j, robinHoodStep c i j x =
        ∑ x ∈ (Finset.univ.erase i).erase j, c x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact robinHoodStep_apply_of_ne c hki hkj
    rw [hrest, robinHoodStep_apply_left c hij, robinHoodStep_apply_right c]
    omega
  rw [hsum, hc]

lemma profilePotential_robinHoodStep_lt {n : ℕ} {c : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hge : c j + 2 ≤ c i) :
    profilePotential (robinHoodStep c i j) < profilePotential c := by
  unfold profilePotential
  have hj_mem : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ hj_mem]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
  have hrest :
      ∑ x ∈ (Finset.univ.erase i).erase j, (robinHoodStep c i j x) ^ 2 =
      ∑ x ∈ (Finset.univ.erase i).erase j, (c x) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [robinHoodStep_apply_of_ne c hki hkj]
  rw [hrest, robinHoodStep_apply_left c hij, robinHoodStep_apply_right c]
  have hsq : (c i - 1) ^ 2 + (c j + 1) ^ 2 < (c i) ^ 2 + (c j) ^ 2 := by
    have h1 : 1 ≤ c i := by omega
    zify [h1]
    nlinarith
  omega

/-- Every non-uniform profile `c ∈ profiles n` (`c ≠ 1`) has coordinates `i ≠ j` with
`c j + 2 ≤ c i`. -/
lemma exists_robinHood_pair {n : ℕ} {c : Fin n → ℕ} (hc : c ∈ profiles n)
    (hne : c ≠ fun _ => 1) :
    ∃ i j : Fin n, i ≠ j ∧ c j + 2 ≤ c i := by
  rw [mem_profiles_iff] at hc
  have hex_ge2 : ∃ i : Fin n, 2 ≤ c i := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ i : Fin n, c i ≤ 1 := fun i => Nat.lt_succ_iff.mp (hall i)
    apply hne
    funext i
    by_contra hci
    have hci0 : c i = 0 := by have := hle1 i; omega
    have hlt : ∑ k : Fin n, c k < ∑ _k : Fin n, 1 := by
      refine Finset.sum_lt_sum (fun k _ => hle1 k) ⟨i, Finset.mem_univ i, by omega⟩
    simp at hlt
    omega
  rcases hex_ge2 with ⟨i, hi⟩
  have hex_eq0 : ∃ j : Fin n, c j = 0 := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ k : Fin n, 1 ≤ c k := fun k => Nat.pos_of_ne_zero (hall k)
    have hgt : ∑ _k : Fin n, 1 < ∑ k : Fin n, c k := by
      refine Finset.sum_lt_sum (fun k _ => hge1 k) ⟨i, Finset.mem_univ i, by omega⟩
    simp at hgt
    omega
  rcases hex_eq0 with ⟨j, hj⟩
  refine ⟨i, j, ?_, by omega⟩
  intro heq
  subst heq
  omega

/-! ## Section 2: Theorem T3 — Abstract Robin-Hood Bargmann–Fock Core -/

/-- 1D symmetric log-concave Robin-Hood monotonicity: if `f : ℕ → ℝ` is nonnegative, symmetric
around `m / 2`, has no internal zeros on `[0, m]`, and satisfies `f(k-1) f(k+1) ≤ f(k)^2`, then
`f a ≤ f (a - 1)` whenever `m + 2 ≤ 2 * a` and `a ≤ m`. -/
lemma symmetric_logConcave_robinHood {m a : ℕ} {f : ℕ → ℝ}
    (ha_le : a ≤ m) (ha_ge : m + 2 ≤ 2 * a)
    (hnn : ∀ k ≤ m, 0 ≤ f k)
    (hsym : ∀ k ≤ m, f k = f (m - k))
    (hMconv : ∀ k₁ k k₂, k₁ ≤ k → k ≤ k₂ → k₂ ≤ m → 0 < f k₁ → 0 < f k₂ → 0 < f k)
    (hLC : ∀ k, 1 ≤ k → k + 1 ≤ m → f (k - 1) * f (k + 1) ≤ (f k) ^ 2) :
    f a ≤ f (a - 1) := by
  rcases eq_or_lt_of_le (hnn a ha_le) with hfa0 | hfa_pos
  · rw [← hfa0]
    exact hnn (a - 1) (by omega)
  · set b := m - a
    have hba : b + 2 ≤ a := by omega
    have hfb_pos : 0 < f b := by rw [← hsym a ha_le]; exact hfa_pos
    have hpos : ∀ k, b ≤ k → k ≤ a → 0 < f k :=
      fun k hbk hka => hMconv b k a hbk hka ha_le hfb_pos hfa_pos
    -- Ratios `r k = f (k + 1) / f k` are antitone on `[b, a - 1]`.
    have hratio_step : ∀ k, b ≤ k → k + 2 ≤ a → f (k + 2) / f (k + 1) ≤ f (k + 1) / f k := by
      intro k hbk hka
      have hfk : 0 < f k := hpos k hbk (by omega)
      have hfk1 : 0 < f (k + 1) := hpos (k + 1) (by omega) (by omega)
      have hlc := hLC (k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hlc
      rw [div_le_div_iff₀ hfk1 hfk]
      nlinarith
    have hratio_anti : ∀ d : ℕ, b + d + 1 ≤ a →
        f (b + d + 1) / f (b + d) ≤ f (b + 1) / f b := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hratio_step (b + d) (by omega) (by omega)
        have h2 := ih (by omega)
        have heq1 : b + (d + 1) + 1 = b + d + 2 := by omega
        have heq2 : b + (d + 1) = b + d + 1 := by omega
        rw [heq1, heq2]
        exact h1.trans h2
    have hstep_end : f a / f (a - 1) ≤ f (b + 1) / f b := by
      have h := hratio_anti (a - 1 - b) (by omega)
      have h1 : b + (a - 1 - b) + 1 = a := by omega
      have h2 : b + (a - 1 - b) = a - 1 := by omega
      rw [h1, h2] at h
      exact h
    have hsym_ratio : f (b + 1) / f b = f (a - 1) / f a := by
      have h1 : f (b + 1) = f (a - 1) := by
        have := hsym (b + 1) (by omega)
        have heq : m - (b + 1) = a - 1 := by omega
        rw [heq] at this
        exact this
      have h2 : f b = f a := (hsym a ha_le).symm
      rw [h1, h2]
    rw [hsym_ratio] at hstep_end
    have hfa1_pos : 0 < f (a - 1) := hpos (a - 1) (by omega) (by omega)
    rw [div_le_div_iff₀ hfa1_pos hfa_pos] at hstep_end
    nlinarith [hfa_pos, hfa1_pos]

/-- Generic Robin-Hood induction: if `q` increases under every Robin-Hood transfer `c ↦ c'`,
then `q c ≤ q (fun _ => 1)` for every `c ∈ profiles n`. -/
lemma max_at_ones_of_robinHood {n : ℕ} (q : (Fin n → ℕ) → ℝ)
    (hRH : ∀ c ∈ profiles n, ∀ i j : Fin n, i ≠ j → c j + 2 ≤ c i →
      q c ≤ q (robinHoodStep c i j)) :
    ∀ c ∈ profiles n, q c ≤ q (fun _ => 1) := by
  have hstrong : ∀ P : ℕ, ∀ c ∈ profiles n, profilePotential c = P → q c ≤ q (fun _ => 1) := by
    intro P
    induction P using Nat.strongRecOn with
    | ind P ih =>
      intro c hc hP
      by_cases h1 : c = fun _ => 1
      · rw [h1]
      · obtain ⟨i, j, hij, hge⟩ := exists_robinHood_pair hc h1
        have hstep : q c ≤ q (robinHoodStep c i j) := hRH c hc i j hij hge
        have hmem' : robinHoodStep c i j ∈ profiles n := robinHoodStep_mem_profiles hc hij hge
        have hlt : profilePotential (robinHoodStep c i j) < P := by
          rw [← hP]
          exact profilePotential_robinHoodStep_lt hij hge
        exact hstep.trans (ih _ hlt _ hmem' rfl)
  exact fun c hc => hstrong (profilePotential c) c hc rfl

/-- Theorem T3 (Bargmann–Fock consequence of Robin-Hood maximum):
if `0 ≤ q c ≤ q 1` on `profiles n`, then `∑ c, w_c * (q c)^2 ≤ (q 1)^2`, with equality iff
`q c = q 1` for every `c ∈ profiles n`. -/
theorem robinHood_bargmann_fock {n : ℕ} (q : (Fin n → ℕ) → ℝ)
    (hnn : ∀ c ∈ profiles n, 0 ≤ q c)
    (hmax : ∀ c ∈ profiles n, q c ≤ q (fun _ => 1)) :
    ∑ c ∈ profiles n, multinomialWeight n c * (q c) ^ 2 ≤ (q (fun _ => 1)) ^ 2 ∧
      (∑ c ∈ profiles n, multinomialWeight n c * (q c) ^ 2 = (q (fun _ => 1)) ^ 2 ↔
        ∀ c ∈ profiles n, q c = q (fun _ => 1)) := by
  have hterm_le : ∀ c ∈ profiles n,
      multinomialWeight n c * (q c) ^ 2 ≤ multinomialWeight n c * (q (fun _ => 1)) ^ 2 := by
    intro c hc
    refine mul_le_mul_of_nonneg_left ?_ (multinomialWeight_pos n c).le
    exact pow_le_pow_left₀ (hnn c hc) (hmax c hc) 2
  have hsum_le :
      ∑ c ∈ profiles n, multinomialWeight n c * (q c) ^ 2 ≤ (q (fun _ => 1)) ^ 2 := by
    calc ∑ c ∈ profiles n, multinomialWeight n c * (q c) ^ 2
        ≤ ∑ c ∈ profiles n, multinomialWeight n c * (q (fun _ => 1)) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = (∑ c ∈ profiles n, multinomialWeight n c) * (q (fun _ => 1)) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = (q (fun _ => 1)) ^ 2 := by rw [sum_multinomialWeight n, one_mul]
  refine ⟨hsum_le, ⟨?_, ?_⟩⟩
  · intro heq c hc
    have hdiff0 :
        ∑ c' ∈ profiles n,
          multinomialWeight n c' * ((q (fun _ => 1)) ^ 2 - (q c') ^ 2) = 0 := by
      have h1 :
          ∑ c' ∈ profiles n,
            multinomialWeight n c' * ((q (fun _ => 1)) ^ 2 - (q c') ^ 2) =
          (∑ c' ∈ profiles n, multinomialWeight n c') * (q (fun _ => 1)) ^ 2 -
            ∑ c' ∈ profiles n, multinomialWeight n c' * (q c') ^ 2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [h1, sum_multinomialWeight n, one_mul, heq, sub_self]
    have hterm_nn : ∀ c' ∈ profiles n,
        0 ≤ multinomialWeight n c' * ((q (fun _ => 1)) ^ 2 - (q c') ^ 2) := by
      intro c' hc'
      have hle := hterm_le c' hc'
      linarith
    have hc0 : multinomialWeight n c * ((q (fun _ => 1)) ^ 2 - (q c) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0 c hc
    have hsq_eq : (q (fun _ => 1)) ^ 2 - (q c) ^ 2 = 0 :=
      (mul_eq_zero.mp hc0).resolve_left (multinomialWeight_pos n c).ne'
    have hqc_le := hmax c hc
    have hqc_nn := hnn c hc
    nlinarith
  · intro hall
    calc ∑ c ∈ profiles n, multinomialWeight n c * (q c) ^ 2
        = ∑ c ∈ profiles n, multinomialWeight n c * (q (fun _ => 1)) ^ 2 :=
          Finset.sum_congr rfl fun c hc => by rw [hall c hc]
      _ = (∑ c ∈ profiles n, multinomialWeight n c) * (q (fun _ => 1)) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = (q (fun _ => 1)) ^ 2 := by rw [sum_multinomialWeight n, one_mul]

/-! ## Section 3: Corollary C3.1 — Exact Formula & Unconditional Proof for `A_β = (1 - β) J_n + β I_n` -/

/-- The uniform-plus-identity doubly stochastic matrix `A_β = (1 - β) J_n + β I_n`. -/
noncomputable def uniformAddId (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - β) • J_mat n + β • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma uniformAddId_transpose (n : ℕ) (β : ℝ) : (uniformAddId n β)ᵀ = uniformAddId n β := by
  ext i j
  simp [uniformAddId, Matrix.one_apply, eq_comm]

lemma uniformAddId_isDoublyStochastic {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hlo : -(1 : ℝ) / ((n : ℝ) - 1) ≤ β) (hhi : β ≤ 1) :
    IsDoublyStochastic (uniformAddId n β) := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_mat_apply,
      Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos h, mul_one]
      have h1 : (1 - β) * (1 / (n : ℝ)) + β = (1 + ((n : ℝ) - 1) * β) / (n : ℝ) := by
        field_simp [hnR.ne']; ring
      rw [h1]
      refine div_nonneg ?_ hnR.le
      have : -(1 : ℝ) ≤ ((n : ℝ) - 1) * β := by
        have := mul_le_mul_of_nonneg_left hlo hn1.le
        have hmul : ((n : ℝ) - 1) * (-(1 : ℝ) / ((n : ℝ) - 1)) = -1 := by
          field_simp [hn1.ne']
        linarith
      linarith
    · rw [if_neg h, mul_zero, add_zero]
      exact mul_nonneg (by linarith) (by positivity)
  · simp only [uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, (J_mat_isDoublyStochastic hn_pos).row_sum,
      (IsDoublyStochastic.one n).row_sum]
    ring
  · simp only [uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, (J_mat_isDoublyStochastic hn_pos).col_sum,
      (IsDoublyStochastic.one n).col_sum]
    ring

/-- Exact permanent formula for any `d × d` matrix of the form
`M r k = α + (if f k = some r then β else 0)` where `f : Fin d → Option (Fin d)`. -/
lemma permanent_const_add_opt_diag {d : ℕ} (α β : ℝ) (f : Fin d → Option (Fin d)) :
    (Matrix.of fun r k : Fin d => α + if f k = some r then β else 0).permanent =
      ∑ T : Finset (Fin d),
        ((d - T.card).factorial : ℝ) * α ^ (d - T.card) * β ^ T.card *
          ∏ r ∈ T, ((Finset.univ.filter fun k : Fin d => f k = some r).card : ℝ) := by
  classical
  -- Step 1: Expand `∏ k, (if ... + α)` via `Finset.prod_add` and swap sums.
  have hexp :
      (Matrix.of fun r k : Fin d => α + if f k = some r then β else 0).permanent =
      ∑ p ∈ (Finset.univ : Finset (Finset (Fin d) × Equiv.Perm (Fin d))).filter
          (fun p => ∀ k ∈ p.1, f k = some (p.2 k)),
        α ^ (d - p.1.card) * β ^ p.1.card := by
    unfold Matrix.permanent
    simp only [Matrix.of_apply]
    have hprod (σ : Equiv.Perm (Fin d)) :
        ∏ k : Fin d, (α + if f k = some (σ k) then β else 0) =
        ∑ S : Finset (Fin d),
          (∏ k ∈ S, if f k = some (σ k) then β else 0) * ∏ _k ∈ Finset.univ \ S, α := by
      have hcomm : (∏ k : Fin d, (α + if f k = some (σ k) then β else 0)) =
          ∏ k ∈ (Finset.univ : Finset (Fin d)), ((if f k = some (σ k) then β else 0) + α) :=
        Finset.prod_congr rfl fun k _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      rfl
    simp_rw [hprod]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨S, σ⟩ _ => ?_
    simp only [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin]
    by_cases hgood : ∀ k ∈ S, f k = some (σ k)
    · rw [if_pos hgood]
      have hSprod : ∏ k ∈ S, (if f k = some (σ k) then β else 0) = β ^ S.card := by
        rw [Finset.prod_congr rfl fun k hk => if_pos (hgood k hk), Finset.prod_const]
      rw [hSprod, mul_comm]
    · rw [if_neg hgood]
      push Not at hgood
      rcases hgood with ⟨k₀, hk₀, hne⟩
      have h0 : ∏ k ∈ S, (if f k = some (σ k) then β else 0) = 0 :=
        Finset.prod_eq_zero hk₀ (if_neg hne)
      rw [h0, zero_mul]
  rw [hexp]
  -- Step 2: Partition good pairs `(S, σ)` by `T = S.image σ`.
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset (Fin d))))
    (g := fun p : Finset (Fin d) × Equiv.Perm (Fin d) => p.1.image p.2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hconst :
      ∑ p ∈ ((Finset.univ : Finset (Finset (Fin d) × Equiv.Perm (Fin d))).filter
          (fun p => ∀ k ∈ p.1, f k = some (p.2 k))).filter (fun p => p.1.image p.2 = T),
        α ^ (d - p.1.card) * β ^ p.1.card =
      (((((Finset.univ : Finset (Finset (Fin d) × Equiv.Perm (Fin d))).filter
          (fun p => ∀ k ∈ p.1, f k = some (p.2 k))).filter (fun p => p.1.image p.2 = T)).card : ℕ) : ℝ) *
        (α ^ (d - T.card) * β ^ T.card) := by
    have hterm : ∀ p ∈ (((Finset.univ : Finset (Finset (Fin d) × Equiv.Perm (Fin d))).filter
        (fun p => ∀ k ∈ p.1, f k = some (p.2 k))).filter (fun p => p.1.image p.2 = T)),
        α ^ (d - p.1.card) * β ^ p.1.card = α ^ (d - T.card) * β ^ T.card := by
      intro ⟨S, σ⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hcard : S.card = T.card := by
        rw [← hp.2, Finset.card_image_of_injective S σ.injective]
      rw [hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  -- Step 3: Count the fiber cardinality `(d - |T|)! * ∏ r ∈ T, |f⁻¹(some r)|`.
  have hcard_fiber :
      ((((Finset.univ : Finset (Finset (Fin d) × Equiv.Perm (Fin d))).filter
          (fun p => ∀ k ∈ p.1, f k = some (p.2 k))).filter (fun p => p.1.image p.2 = T)).card : ℕ) =
      (d - T.card).factorial *
        ∏ r ∈ T, (Finset.univ.filter fun k : Fin d => f k = some r).card := by
    rw [Finset.filter_filter, ← Fintype.card_subtype]
    -- Biject good pairs `(S, σ)` for `T` with `Σ choice : (∀ r : T, {k // f k = some r.1}),
    --   {k : Fin d // k ∉ S(choice)} ≃ {r : Fin d // r ∉ T}`.
    let choiceSet (ch : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1}) : Finset (Fin d) :=
      Finset.univ.image fun r : {r // r ∈ T} => (ch r).1
    have hch_inj (ch : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1}) :
        Function.Injective (fun r : {r // r ∈ T} => (ch r).1) := by
      intro r₁ r₂ h
      dsimp only at h
      have h1 : f (ch r₁).1 = some r₁.1 := (ch r₁).2
      have h2 : f (ch r₂).1 = some r₂.1 := (ch r₂).2
      rw [h] at h1
      exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
    have hch_card (ch : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1}) :
        (choiceSet ch).card = T.card := by
      rw [Finset.card_image_of_injective _ (hch_inj ch), Finset.card_univ, Fintype.card_coe]
    let ePair :
        {p : Finset (Fin d) × Equiv.Perm (Fin d) //
          (∀ k ∈ p.1, f k = some (p.2 k)) ∧ p.1.image p.2 = T} ≃
        (Σ ch : (∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1}),
          {k : Fin d // k ∉ choiceSet ch} ≃ {r : Fin d // r ∉ T}) :=
      { toFun := fun ⟨⟨S, σ⟩, hgood, himg⟩ =>
          let ch : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1} := fun r =>
            ⟨σ.symm r.1, by
              have hr : r.1 ∈ S.image σ := himg.symm ▸ r.2
              rcases Finset.mem_image.mp hr with ⟨k, hkS, hkσ⟩
              have hk_eq : σ.symm r.1 = k := by rw [← hkσ, Equiv.symm_apply_apply]
              rw [hk_eq, hgood k hkS, hkσ]⟩
          have hS_eq : choiceSet ch = S := by
            ext k
            simp only [choiceSet, Finset.mem_image, Finset.mem_univ, true_and, ch]
            constructor
            · rintro ⟨⟨r, hrT⟩, hrk⟩
              dsimp only at hrk
              have hr : r ∈ S.image σ := himg.symm ▸ hrT
              rcases Finset.mem_image.mp hr with ⟨k', hk'S, hk'σ⟩
              have : k' = k := by rw [← hrk, ← hk'σ, Equiv.symm_apply_apply]
              exact this ▸ hk'S
            · intro hkS
              have hσk : σ k ∈ T := himg ▸ Finset.mem_image_of_mem σ hkS
              exact ⟨⟨σ k, hσk⟩, Equiv.symm_apply_apply σ k⟩
          ⟨ch,
            { toFun := fun ⟨k, hk⟩ =>
                ⟨σ k, fun hmem => hk (by
                  rw [hS_eq]
                  have hr : σ k ∈ S.image σ := himg.symm ▸ hmem
                  rcases Finset.mem_image.mp hr with ⟨k', hk'S, hk'σ⟩
                  exact (σ.injective hk'σ) ▸ hk'S)⟩
              invFun := fun ⟨r, hr⟩ =>
                ⟨σ.symm r, fun hmem => hr (by
                  rw [hS_eq] at hmem
                  rw [← himg]
                  exact Finset.mem_image.mpr ⟨σ.symm r, hmem, Equiv.apply_symm_apply σ r⟩)⟩
              left_inv := fun ⟨k, _⟩ => Subtype.ext (Equiv.symm_apply_apply σ k)
              right_inv := fun ⟨r, _⟩ => Subtype.ext (Equiv.apply_symm_apply σ r) }⟩
        invFun := fun ⟨ch, eComp⟩ =>
          let S := choiceSet ch
          let σ_to : Fin d → Fin d := fun k =>
            if hk : k ∈ S then
              (f k).get (by
                rcases Finset.mem_image.mp hk with ⟨r, _, hrk⟩
                rw [← hrk, (ch r).2]; rfl)
            else (eComp ⟨k, hk⟩).1
          let σ_inv : Fin d → Fin d := fun r =>
            if hr : r ∈ T then (ch ⟨r, hr⟩).1
            else (eComp.symm ⟨r, hr⟩).1
          have hto_of_mem : ∀ (r : {r // r ∈ T}), σ_to (ch r).1 = r.1 := by
            intro r
            have hmem : (ch r).1 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ r)
            simp only [σ_to, dif_pos hmem]
            have hget : ∀ (o : Option (Fin d)) (y : Fin d) (ho : o = some y) (hp : o.isSome),
                o.get hp = y := by
              rintro _ y rfl _; rfl
            exact hget _ r.1 (ch r).2 _
          have hleft : Function.LeftInverse σ_inv σ_to := by
            intro k
            by_cases hk : k ∈ S
            · rcases Finset.mem_image.mp hk with ⟨r, _, hrk⟩
              rw [← hrk, hto_of_mem r]
              simp only [σ_inv, dif_pos r.2]
            · simp only [σ_to, dif_neg hk]
              have hr : (eComp ⟨k, hk⟩).1 ∉ T := (eComp ⟨k, hk⟩).2
              simp only [σ_inv, dif_neg hr]
              exact congr_arg Subtype.val (eComp.symm_apply_apply ⟨k, hk⟩)
          have hright : Function.RightInverse σ_inv σ_to := by
            intro r
            by_cases hr : r ∈ T
            · simp only [σ_inv, dif_pos hr]
              exact hto_of_mem ⟨r, hr⟩
            · simp only [σ_inv, dif_neg hr]
              have hk : (eComp.symm ⟨r, hr⟩).1 ∉ S := (eComp.symm ⟨r, hr⟩).2
              simp only [σ_to, dif_neg hk]
              exact congr_arg Subtype.val (eComp.apply_symm_apply ⟨r, hr⟩)
          let σ : Equiv.Perm (Fin d) := ⟨σ_to, σ_inv, hleft, hright⟩
          ⟨(S, σ),
            ⟨fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨r, _, hrk⟩
              rw [← hrk]
              change f (ch r).1 = some (σ_to (ch r).1)
              rw [hto_of_mem r, (ch r).2],
             by
              ext r
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨k, hk, rfl⟩
                rcases Finset.mem_image.mp hk with ⟨r', _, hrk⟩
                rw [← hrk]
                change σ_to (ch r').1 ∈ T
                rw [hto_of_mem r']
                exact r'.2
              · intro hr
                refine ⟨(ch ⟨r, hr⟩).1, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
                exact hto_of_mem ⟨r, hr⟩⟩⟩
        left_inv := fun ⟨⟨S, σ⟩, hgood, himg⟩ => by
          apply Subtype.ext
          let ch : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1} := fun r =>
            ⟨σ.symm r.1, by
              have hr : r.1 ∈ S.image σ := himg.symm ▸ r.2
              rcases Finset.mem_image.mp hr with ⟨k, hkS, hkσ⟩
              have hk_eq : σ.symm r.1 = k := by rw [← hkσ, Equiv.symm_apply_apply]
              rw [hk_eq, hgood k hkS, hkσ]⟩
          have hS_eq : choiceSet ch = S := by
            ext k
            simp only [choiceSet, Finset.mem_image, Finset.mem_univ, true_and, ch]
            constructor
            · rintro ⟨⟨r, hrT⟩, hrk⟩
              dsimp only at hrk
              have hr : r ∈ S.image σ := himg.symm ▸ hrT
              rcases Finset.mem_image.mp hr with ⟨k', hk'S, hk'σ⟩
              have : k' = k := by rw [← hrk, ← hk'σ, Equiv.symm_apply_apply]
              exact this ▸ hk'S
            · intro hkS
              exact ⟨⟨σ k, himg ▸ Finset.mem_image_of_mem σ hkS⟩, Equiv.symm_apply_apply σ k⟩
          refine Prod.ext hS_eq ?_
          ext k
          dsimp only [Equiv.coe_fn_mk]
          by_cases hk : k ∈ choiceSet ch
          · rw [dif_pos hk]
            have hkS : k ∈ S := hS_eq ▸ hk
            have hget : ∀ (o : Option (Fin d)) (y : Fin d) (ho : o = some y) (hp : o.isSome),
                o.get hp = y := by
              rintro _ y rfl _; rfl
            exact congr_arg Fin.val (hget _ (σ k) (hgood k hkS) _)
          · rw [dif_neg hk]
        right_inv := fun ⟨ch, eComp⟩ => by
          have hch_eq : (fun r : {r // r ∈ T} =>
              ⟨(if hr : r.1 ∈ T then (ch ⟨r.1, hr⟩).1 else (eComp.symm ⟨r.1, hr⟩).1), by
                simp only [dif_pos r.2]
                exact (ch ⟨r.1, r.2⟩).2⟩) = ch := by
            funext ⟨r, hr⟩
            apply Subtype.ext
            simp only [dif_pos hr]
          have heq_equiv : ∀ {ch₁ ch₂ : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1}}
              (hch : ch₁ = ch₂)
              (e₁ : {k : Fin d // k ∉ choiceSet ch₁} ≃ {r : Fin d // r ∉ T})
              (e₂ : {k : Fin d // k ∉ choiceSet ch₂} ≃ {r : Fin d // r ∉ T}),
              (∀ (k : Fin d) (hk₁ : k ∉ choiceSet ch₁) (hk₂ : k ∉ choiceSet ch₂),
                (e₁ ⟨k, hk₁⟩).1 = (e₂ ⟨k, hk₂⟩).1) →
              HEq e₁ e₂ := by
            rintro ch₁ _ rfl e₁ e₂ hval
            apply heq_of_eq
            exact Equiv.ext fun ⟨k, hk⟩ => Subtype.ext (hval k hk hk)
          refine Sigma.ext ?_ ?_
          · exact hch_eq
          · refine heq_equiv hch_eq _ _ fun k _ hk₂ => ?_
            dsimp only [Equiv.coe_fn_mk]
            rw [dif_neg hk₂] }
    rw [Fintype.card_congr ePair, Fintype.card_sigma]
    have hcomp_card (ch : ∀ r : {r // r ∈ T}, {k : Fin d // f k = some r.1}) :
        Fintype.card ({k : Fin d // k ∉ choiceSet ch} ≃ {r : Fin d // r ∉ T}) =
        (d - T.card).factorial := by
      have hc1 : Fintype.card {k : Fin d // k ∉ choiceSet ch} = d - T.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hch_card ch]
      have hc2 : Fintype.card {r : Fin d // r ∉ T} = d - T.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (hc1.trans hc2.symm)), hc1]
    simp_rw [hcomp_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ (d - T.card).factorial]
    congr 1
    rw [Fintype.card_pi]
    calc ∏ r : {r // r ∈ T}, Fintype.card {k : Fin d // f k = some r.1}
        = ∏ r ∈ T, Fintype.card {k : Fin d // f k = some r} :=
            Finset.prod_coe_sort T (fun r => Fintype.card {k : Fin d // f k = some r})
      _ = ∏ r ∈ T, (Finset.univ.filter fun k : Fin d => f k = some r).card := by
          refine Finset.prod_congr rfl fun r _ => Fintype.card_subtype _
  rw [hcard_fiber]
  push_cast
  ring

/-- Exact closed form for `q_c(A_β)` on every profile `c ∈ profiles n`. -/
lemma q_profile_uniformAddId {n : ℕ} (β : ℝ) {c : Fin n → ℕ} (hc : c ∈ profiles n) :
    q_profile (uniformAddId n β) c =
      ∑ T : Finset (Fin n),
        ((n - T.card).factorial : ℝ) * ((1 - β) / (n : ℝ)) ^ (n - T.card) * β ^ T.card *
          ∏ r ∈ T, (c r : ℝ) := by
  classical
  rcases Finset.mem_image.mp hc with ⟨φ₀, _, rfl⟩
  rw [← permanent_colMatrix_eq_q_profile (uniformAddId n β) φ₀]
  have hmat :
      (Matrix.of fun i j : Fin n => uniformAddId n β i (φ₀ j)) =
      (Matrix.of fun r k : Fin n =>
        ((1 - β) / (n : ℝ)) + if some (φ₀ k) = some r then β else 0) := by
    ext r k
    simp only [Matrix.of_apply, uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      J_mat_apply, Matrix.one_apply, Option.some.injEq]
    have h1 : (1 - β) * (1 / (n : ℝ)) = (1 - β) / (n : ℝ) := by ring
    rw [h1]
    by_cases h : r = φ₀ k
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  rw [hmat]
  simpa [profile] using permanent_const_add_opt_diag ((1 - β) / (n : ℝ)) β (fun k => some (φ₀ k))

/-- Helper: build `f : Fin d → Option (Fin d)` realizing prescribed nonnegative multiplicities
`w : Fin d → ℕ` with `∑ r, w r ≤ d`. -/
private lemma exists_opt_map_of_sum_le {d : ℕ} (w : Fin d → ℕ) (hsum : ∑ r : Fin d, w r ≤ d) :
    ∃ f : Fin d → Option (Fin d),
      ∀ r : Fin d, (Finset.univ.filter fun k : Fin d => f k = some r).card = w r := by
  classical
  have hcard :
      Fintype.card (Fin d) =
      Fintype.card ((Σ r : Fin d, Fin (w r)) ⊕ Fin (d - ∑ r : Fin d, w r)) := by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma]
    omega
  let e : Fin d ≃ (Σ r : Fin d, Fin (w r)) ⊕ Fin (d - ∑ r : Fin d, w r) :=
    Fintype.equivOfCardEq hcard
  let tag : (Σ r : Fin d, Fin (w r)) ⊕ Fin (d - ∑ r : Fin d, w r) → Option (Fin d) :=
    fun p => match p with | Sum.inl ⟨r, _⟩ => some r | Sum.inr _ => none
  let extract (r : Fin d) :
      ∀ (p : (Σ r : Fin d, Fin (w r)) ⊕ Fin (d - ∑ r : Fin d, w r)), tag p = some r → Fin (w r)
    | Sum.inl ⟨r', x⟩, hp => (Option.some.inj hp) ▸ x
    | Sum.inr _, hp => nomatch hp
  have hextract_inv (r : Fin d) :
      ∀ (p : (Σ r : Fin d, Fin (w r)) ⊕ Fin (d - ∑ r : Fin d, w r)) (hp : tag p = some r),
        Sum.inl ⟨r, extract r p hp⟩ = p
    | Sum.inl ⟨r', x⟩, hp => by
      have hr : r' = r := Option.some.inj hp
      subst hr; rfl
    | Sum.inr _, hp => nomatch hp
  refine ⟨fun k => tag (e k), fun r => ?_⟩
  rw [← Fintype.card_subtype]
  let efib : {k : Fin d // tag (e k) = some r} ≃ Fin (w r) :=
    { toFun := fun ⟨k, hk⟩ => extract r (e k) hk
      invFun := fun x => ⟨e.symm (Sum.inl ⟨r, x⟩), by simp [tag]⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        dsimp only
        rw [hextract_inv r (e k) hk, Equiv.symm_apply_apply]
      right_inv := fun x => by
        dsimp only
        have hcast : ∀ (p : (Σ r : Fin d, Fin (w r)) ⊕ Fin (d - ∑ r : Fin d, w r))
            (hp : tag p = some r) (heq : p = Sum.inl ⟨r, x⟩), extract r p hp = x := by
          rintro p hp rfl; rfl
        exact hcast (e (e.symm (Sum.inl ⟨r, x⟩))) _ (Equiv.apply_symm_apply e _) }
  rw [Fintype.card_congr efib, Fintype.card_fin]

/-- Exact Robin-Hood difference formula for `q_c(A_β)`:
`q_{c'}(A_β) - q_c(A_β) = (c i - c j - 1) * β^2 * per(M') ≥ 0` for every `β ∈ [-1/(n-1), 1]`. -/
lemma q_profile_uniformAddId_robinHood_diff {n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {c : Fin n → ℕ} (hc : c ∈ profiles n) {i j : Fin n} (hij : i ≠ j) (hge : c j + 2 ≤ c i) :
    let α := (1 - β) / (n : ℝ)
    let c' := robinHoodStep c i j
    q_profile (uniformAddId n β) c' - q_profile (uniformAddId n β) c =
      (((c i : ℝ) - (c j : ℝ) - 1) * β ^ 2) *
        ∑ S ∈ ((Finset.univ.erase i).erase j).powerset,
          ((n - 2 - S.card).factorial : ℝ) * α ^ (n - 2 - S.card) * β ^ S.card *
            ∏ r ∈ S, (c r : ℝ) := by
  classical
  intro α c'
  have hc' : c' ∈ profiles n := robinHoodStep_mem_profiles hc hij hge
  rw [q_profile_uniformAddId β hc', q_profile_uniformAddId β hc, ← Finset.sum_sub_distrib]
  -- Partition `T : Finset (Fin n)` into 4 classes based on `i ∈ T` and `j ∈ T`.
  let U : Finset (Fin n) := (Finset.univ.erase i).erase j
  let term (f : Fin n → ℕ) (T : Finset (Fin n)) : ℝ :=
    ((n - T.card).factorial : ℝ) * α ^ (n - T.card) * β ^ T.card * ∏ r ∈ T, (f r : ℝ)
  change ∑ T : Finset (Fin n), (term c' T - term c T) = _
  -- Reindex `T : Finset (Fin n)` by `S = T ∩ U` and the 4 subsets of `{i, j}`.
  have hsplit :
      ∑ T : Finset (Fin n), (term c' T - term c T) =
      ∑ S ∈ U.powerset,
        ((term c' S - term c S) +
         (term c' (insert i S) - term c (insert i S)) +
         (term c' (insert j S) - term c (insert j S)) +
         (term c' (insert i (insert j S)) - term c (insert i (insert j S)))) := by
    let eSub : Finset (Fin n) ≃ (U.powerset × Bool × Bool) :=
      { toFun := fun T => (⟨T ∩ U, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
          decide (i ∈ T), decide (j ∈ T))
        invFun := fun ⟨⟨S, _⟩, bi, bj⟩ =>
          cond bi (insert i) id (cond bj (insert j) id S)
        left_inv := fun T => by
          ext x
          by_cases hxi : x = i
          · rw [hxi]
            have hiU : i ∉ U := by simp [U]
            by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;>
              simp [hiT, hjT, hiU, hij]
          · by_cases hxj : x = j
            · rw [hxj]
              have hjU : j ∉ U := by simp [U]
              by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;>
                simp [hiT, hjT, hjU, hij.symm]
            · have hxU : x ∈ U := by simp [U, hxi, hxj]
              by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;>
                simp [hiT, hjT, hxU, hxi, hxj]
        right_inv := fun ⟨⟨S, hS⟩, bi, bj⟩ => by
          have hSU : S ⊆ U := Finset.mem_powerset.mp hS
          have hiS : i ∉ S := fun h => by have := hSU h; simp [U] at this
          have hjS : j ∉ S := fun h => by have := hSU h; simp [U] at this
          have hiU : i ∉ U := by simp [U]
          have hjU : j ∉ U := by simp [U]
          cases bi <;> cases bj <;>
          · refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
            · ext x
              by_cases hxU : x ∈ U
              · have hxi : x ≠ i := fun h => hiU (h ▸ hxU)
                have hxj : x ≠ j := fun h => hjU (h ▸ hxU)
                simp [hxU, hxi, hxj]
              · simp [hxU, show x ∉ S from fun h => hxU (hSU h)]
            · simp [hiS, hij]
            · simp [hjS, hij.symm] }
    rw [← Fintype.sum_equiv eSub.symm _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eSub, Equiv.coe_fn_symm_mk,
      cond_true, cond_false, id_eq]
    rw [← Finset.sum_coe_sort U.powerset]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp hS
  have hiS : i ∉ S := fun h => by have := hSU h; simp [U] at this
  have hjS : j ∉ S := fun h => by have := hSU h; simp [U] at this
  have hi_ins : i ∉ insert j S := by simp [hiS, hij]
  have hprod_eq : ∏ r ∈ S, (c' r : ℝ) = ∏ r ∈ S, (c r : ℝ) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrU := hSU hr
    have hrj : r ≠ j := (Finset.mem_erase.mp hrU).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hrU).2).1
    dsimp only [c']
    rw [robinHoodStep_apply_of_ne c hri hrj]
  have hS_le : S.card ≤ n - 2 := by
    have hUcard : U.card = n - 2 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      simp [U, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
      omega
    exact (Finset.card_le_card hSU).trans hUcard.le
  have hT0 : term c' S - term c S = 0 := by
    simp only [term, hprod_eq, sub_self]
  have hT1 : (term c' (insert i S) - term c (insert i S)) +
      (term c' (insert j S) - term c (insert j S)) = 0 := by
    simp only [term, Finset.card_insert_of_notMem hiS, Finset.card_insert_of_notMem hjS,
      Finset.prod_insert hiS, Finset.prod_insert hjS, hprod_eq, c',
      robinHoodStep_apply_left c hij, robinHoodStep_apply_right c]
    have hci_pos : 1 ≤ c i := by omega
    have hsum_cast : ((c i - 1 : ℕ) : ℝ) + ((c j + 1 : ℕ) : ℝ) = (c i : ℝ) + (c j : ℝ) := by
      rw [Nat.cast_sub hci_pos, Nat.cast_add, Nat.cast_one]
      ring
    linear_combination
      ((n - (S.card + 1)).factorial : ℝ) * α ^ (n - (S.card + 1)) * β ^ (S.card + 1) *
        (∏ r ∈ S, (c r : ℝ)) * hsum_cast
  have hT2 :
      term c' (insert i (insert j S)) - term c (insert i (insert j S)) =
      (((c i : ℝ) - (c j : ℝ) - 1) * β ^ 2) *
        (((n - 2 - S.card).factorial : ℝ) * α ^ (n - 2 - S.card) * β ^ S.card *
          ∏ r ∈ S, (c r : ℝ)) := by
    simp only [term, Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjS,
      Finset.prod_insert hi_ins, Finset.prod_insert hjS, hprod_eq, c',
      robinHoodStep_apply_left c hij, robinHoodStep_apply_right c]
    have hcard_eq : n - (S.card + 1 + 1) = n - 2 - S.card := by omega
    have hpow_eq : β ^ (S.card + 1 + 1) = β ^ 2 * β ^ S.card := by ring
    have hci_pos : 1 ≤ c i := by omega
    have hprod_cast :
        ((c i - 1 : ℕ) : ℝ) * ((c j + 1 : ℕ) : ℝ) - (c i : ℝ) * (c j : ℝ) =
        (c i : ℝ) - (c j : ℝ) - 1 := by
      rw [Nat.cast_sub hci_pos, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcard_eq, hpow_eq]
    linear_combination
      ((n - 2 - S.card).factorial : ℝ) * α ^ (n - 2 - S.card) * β ^ 2 * β ^ S.card *
        (∏ r ∈ S, (c r : ℝ)) * hprod_cast
  linarith

/-- Nonnegativity of the reduced `(n - 2)`-sum appearing in the Robin-Hood difference for `A_β`. -/
lemma uniformAddId_reduced_sum_nonneg {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hlo : -(1 : ℝ) / ((n : ℝ) - 1) ≤ β) (hhi : β ≤ 1)
    {c : Fin n → ℕ} (hc : c ∈ profiles n) {i j : Fin n} (hij : i ≠ j) (hge : c j + 2 ≤ c i) :
    let α := (1 - β) / (n : ℝ)
    0 ≤ ∑ S ∈ ((Finset.univ.erase i).erase j).powerset,
      ((n - 2 - S.card).factorial : ℝ) * α ^ (n - 2 - S.card) * β ^ S.card *
        ∏ r ∈ S, (c r : ℝ) := by
  classical
  intro α
  let U : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hUcard : U.card = n - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    simp [U, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
    omega
  let eU : Fin (n - 2) ≃ {r : Fin n // r ∈ U} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hUcard])
  let w : Fin (n - 2) → ℕ := fun a => c (eU a).1
  have hw_sum : ∑ a : Fin (n - 2), w a ≤ n - 2 := by
    have hc_sum : ∑ r : Fin n, c r = n := (mem_profiles_iff c).mp hc
    have hUsum : ∑ a : Fin (n - 2), w a = ∑ r ∈ U, c r := by
      rw [Fintype.sum_equiv eU w (fun r : {r // r ∈ U} => c r.1) (fun _ => rfl),
        Finset.sum_coe_sort U c]
    rw [hUsum]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit : ∑ r : Fin n, c r = c i + c j + ∑ r ∈ U, c r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj_mem]
      ring
    omega
  obtain ⟨f, hf⟩ := exists_opt_map_of_sum_le w hw_sum
  have hα_nn : 0 ≤ α := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have hαβ_nn : 0 ≤ α + β := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : α + β = (1 + ((n : ℝ) - 1) * β) / (n : ℝ) := by
      dsimp only [α]; field_simp [hnR.ne']; ring
    rw [h1]
    refine div_nonneg ?_ hnR.le
    have := mul_le_mul_of_nonneg_left hlo hn1.le
    have hmul : ((n : ℝ) - 1) * (-(1 : ℝ) / ((n : ℝ) - 1)) = -1 := by field_simp [hn1.ne']
    linarith
  have hperm_nn :
      0 ≤ (Matrix.of fun r k : Fin (n - 2) => α + if f k = some r then β else 0).permanent := by
    refine permanent_nonneg_of_nonneg fun r k => ?_
    simp only [Matrix.of_apply]
    split_ifs <;> linarith
  rw [permanent_const_add_opt_diag] at hperm_nn
  -- Match the `Finset (Fin (n - 2))` sum with the `U.powerset` sum via `eU`.
  have hmatch :
      ∑ T : Finset (Fin (n - 2)),
        ((n - 2 - T.card).factorial : ℝ) * α ^ (n - 2 - T.card) * β ^ T.card *
          ∏ a ∈ T, ((Finset.univ.filter fun k : Fin (n - 2) => f k = some a).card : ℝ) =
      ∑ S ∈ U.powerset,
        ((n - 2 - S.card).factorial : ℝ) * α ^ (n - 2 - S.card) * β ^ S.card *
          ∏ r ∈ S, (c r : ℝ) := by
    let ePow : Finset (Fin (n - 2)) ≃ {S : Finset (Fin n) // S ∈ U.powerset} :=
      { toFun := fun T => ⟨T.image (fun a => (eU a).1),
          Finset.mem_powerset.mpr fun r hr => by
            rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩; exact (eU a).2⟩
        invFun := fun ⟨S, hS⟩ => (Finset.univ.filter fun a : Fin (n - 2) => (eU a).1 ∈ S)
        left_inv := fun T => by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨a', ha', heq⟩
            exact (eU.injective (Subtype.ext heq)) ▸ ha'
          · intro ha; exact ⟨a, ha, rfl⟩
        right_inv := fun ⟨S, hS⟩ => by
          apply Subtype.ext
          ext r
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hr
            have hrU : r ∈ U := Finset.mem_powerset.mp hS hr
            exact ⟨eU.symm ⟨r, hrU⟩, by simpa using hr, by simp⟩ }
    rw [← Finset.sum_coe_sort U.powerset]
    refine Fintype.sum_equiv ePow _ _ fun T => ?_
    have hinj : Function.Injective (fun a : Fin (n - 2) => (eU a).1) :=
      fun a b h => eU.injective (Subtype.ext h)
    have hcard : (ePow T).1.card = T.card := Finset.card_image_of_injective T hinj
    rw [hcard]
    congr 1
    rw [show (ePow T).1 = T.image (fun a => (eU a).1) from rfl,
      Finset.prod_image (fun a _ b _ h => hinj h)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hf a]
  linarith

/-- Corollary C3.1 (All-`n` Uniform-Plus-Identity Single-Term Inequality):
for every `n ≥ 2` and every `β ∈ [-1/(n-1), 1]` (including negative eigenvalues and the
derangement matrix `β = -1/(n-1)`), `A_β = (1 - β) J_n + β I_n` satisfies `gyiresSingleTerm A_β`,
with equality if and only if `β = 0`. -/
theorem uniform_add_id_gyiresSingleTerm {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hlo : -(1 : ℝ) / ((n : ℝ) - 1) ≤ β) (hhi : β ≤ 1) :
    gyiresSingleTerm (uniformAddId n β) ∧
      (d_n n * (uniformAddId n β * (uniformAddId n β)ᵀ).permanent =
        (uniformAddId n β).permanent ^ 2 ↔ β = 0) := by
  classical
  have hn_pos : 0 < n := by omega
  have hds : IsDoublyStochastic (uniformAddId n β) := uniformAddId_isDoublyStochastic hn hlo hhi
  have hq_nn : ∀ c ∈ profiles n, 0 ≤ q_profile (uniformAddId n β) c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨φ₀, _, rfl⟩
    rw [← permanent_colMatrix_eq_q_profile]
    exact permanent_nonneg_of_nonneg fun i j => hds.nonneg i (φ₀ j)
  have hRH : ∀ c ∈ profiles n, ∀ i j : Fin n, i ≠ j → c j + 2 ≤ c i →
      q_profile (uniformAddId n β) c ≤ q_profile (uniformAddId n β) (robinHoodStep c i j) := by
    intro c hc i j hij hge
    have hdiff := q_profile_uniformAddId_robinHood_diff hn β hc hij hge
    have hsum_nn := uniformAddId_reduced_sum_nonneg hn hlo hhi hc hij hge
    have hcoef_nn : 0 ≤ (((c i : ℝ) - (c j : ℝ) - 1) * β ^ 2) := by
      have h1 : (c j : ℝ) + 2 ≤ (c i : ℝ) := by exact_mod_cast hge
      exact mul_nonneg (by linarith) (sq_nonneg β)
    have hprod_nn := mul_nonneg hcoef_nn hsum_nn
    linarith
  have hmax : ∀ c ∈ profiles n, q_profile (uniformAddId n β) c ≤
      q_profile (uniformAddId n β) (fun _ => 1) :=
    max_at_ones_of_robinHood (q_profile (uniformAddId n β)) hRH
  have ⟨hBF, hBF_eq⟩ := robinHood_bargmann_fock (q_profile (uniformAddId n β)) hq_nn hmax
  rw [← d_n_mul_permanent_mul_transpose_eq_multinomial, q_profile_ones] at hBF hBF_eq
  refine ⟨hBF, ⟨?_, ?_⟩⟩
  · intro heq
    have hall : ∀ c ∈ profiles n, q_profile (uniformAddId n β) c = (uniformAddId n β).permanent := by
      simpa [q_profile_ones] using hBF_eq.mp heq
    by_contra hβ0
    set α := (1 - β) / (n : ℝ)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hαβ_nn : 0 ≤ α + β := by
      have h1 : α + β = (1 + ((n : ℝ) - 1) * β) / (n : ℝ) := by
        dsimp only [α]; field_simp [hnR.ne']; ring
      rw [h1]
      refine div_nonneg ?_ hnR.le
      have := mul_le_mul_of_nonneg_left hlo hn1.le
      have hmul : ((n : ℝ) - 1) * (-(1 : ℝ) / ((n : ℝ) - 1)) = -1 := by field_simp [hn1.ne']
      linarith
    rcases eq_or_lt_of_le hαβ_nn with hαβ0 | hαβ_pos
    · -- Derangement case `α + β = 0`: `q_{(n, 0, ..., 0)} = 0 < per(A_β)`.
      let i0 : Fin n := ⟨0, hn_pos⟩
      let c0 : Fin n → ℕ := profile (fun _ : Fin n => i0)
      have hc0_mem : c0 ∈ profiles n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hq0 : q_profile (uniformAddId n β) c0 = 0 := by
        rw [← permanent_colMatrix_eq_q_profile (uniformAddId n β) (fun _ => i0)]
        unfold Matrix.permanent
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hzero_row : uniformAddId n β i0 i0 = 0 := by
          simp only [uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_mat_apply,
            Matrix.one_apply, if_true, mul_one]
          have : (1 - β) * (1 / (n : ℝ)) + β = α + β := by dsimp only [α]; ring
          linarith
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i0)) ?_
        simp [hzero_row]
      -- On the other hand `per(A_β) > 0` via the cyclic shift `i ↦ i + 1` (every entry is `α > 0`).
      have hα_pos : 0 < α := by
        have hβ_lt1 : β < 1 := by
          by_contra h1
          have hβ1 : β = 1 := le_antisymm hhi (by linarith)
          have : α + β = 1 := by dsimp only [α]; rw [hβ1]; ring
          linarith
        exact div_pos (by linarith) hnR
      let shift : Equiv.Perm (Fin n) :=
        { toFun := fun i => ⟨(i.1 + 1) % n, Nat.mod_lt _ hn_pos⟩
          invFun := fun i => ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn_pos⟩
          left_inv := fun i => by
            apply Fin.ext
            simp only [Nat.mod_add_mod]
            have : (i.1 + 1 + (n - 1)) = i.1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i => by
            apply Fin.ext
            simp only [Nat.mod_add_mod]
            have : (i.1 + (n - 1) + 1) = i.1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
      have hshift_ne : ∀ i : Fin n, shift i ≠ i := by
        intro i h
        have hval := congr_arg Fin.val h
        dsimp only [shift, Equiv.coe_fn_mk] at hval
        by_cases hlt : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have hi_last : i.1 = n - 1 := by omega
          have hmod : (i.1 + 1) % n = 0 := by rw [hi_last, Nat.sub_add_cancel hn_pos, Nat.mod_self]
          rw [hmod] at hval
          omega
      have hperm_pos : 0 < (uniformAddId n β).permanent := by
        have hterm_pos : 0 < ∏ i : Fin n, uniformAddId n β (shift i) i := by
          refine Finset.prod_pos fun i _ => ?_
          simp only [uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_mat_apply,
            Matrix.one_apply, if_neg (hshift_ne i), mul_zero, add_zero]
          have : (1 - β) * (1 / (n : ℝ)) = α := by dsimp only [α]; ring
          linarith
        have hle : ∏ i : Fin n, uniformAddId n β (shift i) i ≤ (uniformAddId n β).permanent := by
          unfold Matrix.permanent
          exact Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun i _ => hds.nonneg (σ i) i)
            (Finset.mem_univ shift)
        linarith
      linarith [hall c0 hc0_mem]
    · -- Non-derangement case `α + β > 0` and `β ≠ 0`: compare `c* = (2, 0, 1, ..., 1)` with `1`.
      let i0 : Fin n := ⟨0, hn_pos⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h; have := congr_arg Fin.val h; norm_num [i0, i1] at this
      let cStar : Fin n → ℕ := Function.update (Function.update (fun _ => 1) i0 2) i1 0
      have hcStar_mem : cStar ∈ profiles n := by
        rw [mem_profiles_iff]
        have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ hi1_mem]
        have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, cStar x =
            ∑ _x ∈ (Finset.univ.erase i0).erase i1, 1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have h1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have h0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [cStar, h0, h1]
        rw [hrest]
        have hcStar0 : cStar i0 = 2 := by simp [cStar, hi01]
        have hcStar1 : cStar i1 = 0 := by simp [cStar]
        rw [hcStar0, hcStar1, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hstep_eq : robinHoodStep cStar i0 i1 = fun _ => 1 := by
        funext k
        by_cases hk1 : k = i1
        · subst hk1; simp [robinHoodStep, cStar]
        · by_cases hk0 : k = i0
          · subst hk0; simp [robinHoodStep, cStar, hi01]
          · simp [robinHoodStep, cStar, hk0, hk1]
      have hge : cStar i1 + 2 ≤ cStar i0 := by simp [cStar, hi01]
      have hdiff := q_profile_uniformAddId_robinHood_diff hn β hcStar_mem hi01 hge
      dsimp only at hdiff
      rw [hstep_eq, q_profile_ones] at hdiff
      -- Identify the reduced sum as `per(M')` where `M'` has diagonal `α + β > 0` and off-diag `α ≥ 0`.
      let U : Finset (Fin n) := (Finset.univ.erase i0).erase i1
      have hUcard : U.card = n - 2 := by
        have hj_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
        simp [U, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i0)]
        omega
      let eU : Fin (n - 2) ≃ {r : Fin n // r ∈ U} :=
        Fintype.equivOfCardEq (by simp [Fintype.card_coe, hUcard])
      have hperm_eq :
          ∑ S ∈ U.powerset,
            ((n - 2 - S.card).factorial : ℝ) * α ^ (n - 2 - S.card) * β ^ S.card *
              ∏ r ∈ S, (cStar r : ℝ) =
          (Matrix.of fun r k : Fin (n - 2) => α + if (some k) = some r then β else 0).permanent := by
        rw [permanent_const_add_opt_diag]
        let ePow : Finset (Fin (n - 2)) ≃ {S : Finset (Fin n) // S ∈ U.powerset} :=
          { toFun := fun T => ⟨T.image (fun a => (eU a).1),
              Finset.mem_powerset.mpr fun r hr => by
                rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩; exact (eU a).2⟩
            invFun := fun ⟨S, _⟩ => Finset.univ.filter fun a : Fin (n - 2) => (eU a).1 ∈ S
            left_inv := fun T => by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨a', ha', heq⟩; exact (eU.injective (Subtype.ext heq)) ▸ ha'
              · intro ha; exact ⟨a, ha, rfl⟩
            right_inv := fun ⟨S, hS⟩ => by
              apply Subtype.ext; ext r
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hr
                exact ⟨eU.symm ⟨r, Finset.mem_powerset.mp hS hr⟩, by simpa using hr, by simp⟩ }
        symm
        rw [← Finset.sum_coe_sort U.powerset]
        refine Fintype.sum_equiv ePow _ _ fun T => ?_
        have hinj : Function.Injective (fun a : Fin (n - 2) => (eU a).1) :=
          fun a b h => eU.injective (Subtype.ext h)
        rw [show (ePow T).1.card = T.card from Finset.card_image_of_injective T hinj]
        congr 1
        rw [show (ePow T).1 = T.image (fun a => (eU a).1) from rfl,
          Finset.prod_image (fun a _ b _ h => hinj h)]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hcard1 : (Finset.univ.filter fun k : Fin (n - 2) => (some k : Option (Fin (n - 2))) = some a).card = 1 := by
          simp [Finset.filter_eq']
        have hca : cStar (eU a).1 = 1 := by
          have haU := (eU a).2
          have h1 : (eU a).1 ≠ i1 := (Finset.mem_erase.mp haU).1
          have h0 : (eU a).1 ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp haU).2).1
          simp [cStar, h0, h1]
        rw [hcard1, hca]
      have hα_nn : 0 ≤ α := div_nonneg (by linarith) (Nat.cast_nonneg n)
      have hperm_pos :
          0 < (Matrix.of fun r k : Fin (n - 2) => α + if (some k) = some r then β else 0).permanent := by
        have hdiag_pos : 0 < ∏ k : Fin (n - 2), (α + β) := Finset.prod_pos fun _ _ => hαβ_pos
        have hle : ∏ k : Fin (n - 2), (α + β) ≤
            (Matrix.of fun r k : Fin (n - 2) => α + if (some k) = some r then β else 0).permanent := by
          unfold Matrix.permanent
          have h1 : ∏ k : Fin (n - 2),
              (Matrix.of fun r k : Fin (n - 2) => α + if (some k) = some r then β else 0)
                ((1 : Equiv.Perm (Fin (n - 2))) k) k = ∏ _k : Fin (n - 2), (α + β) := by
            refine Finset.prod_congr rfl fun k _ => by simp
          rw [← h1]
          exact Finset.single_le_sum
            (f := fun σ : Equiv.Perm (Fin (n - 2)) =>
              ∏ k : Fin (n - 2),
                (Matrix.of fun r k : Fin (n - 2) => α + if (some k) = some r then β else 0) (σ k) k)
            (fun σ _ => Finset.prod_nonneg fun k _ => by
              simp only [Matrix.of_apply]
              split_ifs <;> linarith)
            (Finset.mem_univ (1 : Equiv.Perm (Fin (n - 2))))
        linarith
      have hdiff_pos : 0 < (uniformAddId n β).permanent - q_profile (uniformAddId n β) cStar := by
        rw [hdiff, hperm_eq]
        have hc0 : (cStar i0 : ℝ) = 2 := by simp [cStar, hi01]
        have hc1 : (cStar i1 : ℝ) = 0 := by simp [cStar]
        rw [hc0, hc1]
        have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ0
        nlinarith
      linarith [hall cStar hcStar_mem]
  · rintro rfl
    have hJ : uniformAddId n 0 = J_mat n := by
      ext i j; simp [uniformAddId]
    rw [hJ]
    exact gyiresSingleTerm_J_mat_eq hn_pos

/-- Corollary C3.1 (Gyires Conjecture 20 for all `A_β = (1 - β) J_n + β I_n`). -/
theorem uniform_add_id_gyiresConj20 {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hlo : -(1 : ℝ) / ((n : ℝ) - 1) ≤ β) (hhi : β ≤ 1) :
    gyiresConj20 (uniformAddId n β) ∧
      (d_n n * ((uniformAddId n β * (uniformAddId n β)ᵀ).permanent +
        ((uniformAddId n β)ᵀ * uniformAddId n β).permanent +
        2 * (uniformAddId n β * uniformAddId n β).permanent) =
        4 * (uniformAddId n β).permanent ^ 2 ↔ β = 0) := by
  have hn_pos : 0 < n := by omega
  have h1 := uniform_add_id_gyiresSingleTerm hn hlo hhi
  have hT : (uniformAddId n β)ᵀ = uniformAddId n β := uniformAddId_transpose n β
  have hAJ_iff : uniformAddId n β = J_mat n ↔ β = 0 := by
    constructor
    · intro h
      have h00 := congr_fun (congr_fun h ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
      simp only [uniformAddId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_mat_apply,
        Matrix.one_apply, if_true, mul_one] at h00
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hmul : ((n : ℝ) - 1) * β = 0 := by
        have := congr_arg (fun x => (n : ℝ) * x) h00
        field_simp [hnR] at this
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hn1
    · rintro rfl
      ext i j; simp [uniformAddId]
  have hG := gyiresConj20_with_eq_of_singleTerm hn_pos h1.1 (by rw [hT]; exact h1.1) (h1.2.trans hAJ_iff.symm)
  exact ⟨hG.1, hG.2.trans hAJ_iff⟩

end GyiresConjecture20
