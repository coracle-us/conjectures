import Conjectures.MincProblem14.Defs
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Minc Problem 14: Exact `S_{n-1}`-Invariant Stationary Point & `x_{11}=0` Gap (Theorem 1)

For every `n ≥ 4` (with `m = n - 1 ≥ 3`), this file proves:
1. Closed-form permanent of the parameterized Brualdi matrix `brualdiParam m t a b` in terms of
   `derangement` numbers (`brualdiParam_permanent`), specializing to `brualdiLine (m + 1) t`,
   the zero-diagonal cofactor `cofactor (XStar n) 1 1`, and the principal minor `P_k`.
2. Exact derivative factorization of `t ↦ (brualdiLine n t).permanent`, showing strict decrease on
   `[0, tStar n]` and strict increase on `[tStar n, 1]`, hence
   `(XStar n).permanent < (brualdiLine n 0).permanent = d_n / (n - 1)^n`.
3. Exact KKT cofactor equalities at `XStar n`:
   `c_{00} = c_{0,j} = c_{i,0} = c_{i,j} = (XStar n).permanent` for all `i ≠ j ≥ 1`,
   and strict diagonal gap `cofactor (XStar n) i i < (XStar n).permanent` for all `i ≥ 1`.
-/

open scoped Matrix BigOperators
open Matrix Finset Equiv

namespace MincProblem14

/-! ## Connection to Mathlib `numDerangements` and `derangements (Fin m)` -/

lemma derangement_eq_numDerangements (k : ℕ) : derangement k = numDerangements k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [derangement_succ_succ, numDerangements_add_two, ih (k + 1) (by omega),
        ih k (by omega), add_comm]
      ring

lemma card_derangements_fin (m : ℕ) : Fintype.card (derangements (Fin m)) = derangement m := by
  rw [card_derangements_fin_eq_numDerangements, derangement_eq_numDerangements]

lemma card_derangements_fin_compl {m : ℕ} (j : Fin m) :
    Fintype.card (derangements ({j}ᶜ : Set (Fin m))) = derangement (m - 1) := by
  rw [card_derangements_eq_numDerangements, derangement_eq_numDerangements]
  congr 1
  rw [Fintype.card_compl_set, Fintype.card_fin, Set.card_singleton]

/-! ## Permanent of Zero-Diagonal Scalar Matrix and Parameterized Brualdi Matrix -/

/-- The `m × m` zero-diagonal scalar matrix `b (J_m - I_m)`. -/
noncomputable def zeroDiagScalar (m : ℕ) (b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = j then 0 else b

lemma zeroDiagScalar_permanent (m : ℕ) (b : ℝ) :
    (zeroDiagScalar m b).permanent = b ^ m * (derangement m : ℝ) := by
  unfold Matrix.permanent zeroDiagScalar
  have hsum : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, (Matrix.of fun r c => if r = c then (0 : ℝ) else b) (σ i) i) =
      if σ ∈ derangements (Fin m) then b ^ m else 0 := by
    intro σ
    simp only [Matrix.of_apply]
    by_cases hσ : σ ∈ derangements (Fin m)
    · simp only [hσ, ↓reduceIte]
      have hne : ∀ i : Fin m, σ i ≠ i := hσ
      calc
        ∏ i : Fin m, (if σ i = i then (0 : ℝ) else b)
            = ∏ _i : Fin m, b := Finset.prod_congr rfl fun i _ => if_neg (hne i)
        _ = b ^ m := by simp
    · simp only [hσ, ↓reduceIte]
      have hfix : ∃ i : Fin m, σ i = i := by
        by_contra h
        push Not at h
        exact hσ h
      obtain ⟨i, hi⟩ := hfix
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
  simp_rw [hsum]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  rw [← Fintype.card_subtype]
  exact card_derangements_fin m

/-- Parameterized `(m + 1) × (m + 1)` Brualdi-type matrix with `t` at `(0,0)`, `a` in row/col `0`,
`0` on the remaining diagonal, and `b` elsewhere. -/
noncomputable def brualdiParam (m : ℕ) (t a b : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then t
    else if i = 0 ∨ j = 0 then a
    else if i = j then 0
    else b

lemma brualdiLine_eq_brualdiParam (m : ℕ) (t : ℝ) :
    brualdiLine (m + 1) t = brualdiParam m t (aLine (m + 1) t) (bLine (m + 1) t) := by
  ext i j
  simp only [brualdiLine, brualdiParam, Matrix.of_apply, Fin.val_eq_zero_iff]

lemma brualdiParam_zero_permanent (t a b : ℝ) :
    (brualdiParam 0 t a b).permanent = t := by
  unfold Matrix.permanent
  have : Subsingleton (Fin (0 + 1)) := ⟨fun x y => Fin.ext (by omega)⟩
  have : Subsingleton (Perm (Fin (0 + 1))) := ⟨fun a b => Equiv.ext fun x => Subsingleton.elim _ _⟩
  rw [Fintype.sum_subsingleton _ 1]
  simp [brualdiParam]

lemma decomposeFin_symm_snd_of_zero {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (h0 : σ 0 = 0) :
    Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) = σ := by
  have h1 : (Equiv.Perm.decomposeFin σ).1 = 0 := by simpa [Equiv.Perm.decomposeFin] using h0
  have hp : Equiv.Perm.decomposeFin σ = (0, (Equiv.Perm.decomposeFin σ).2) := Prod.ext h1 rfl
  rw [← hp, Equiv.symm_apply_apply Equiv.Perm.decomposeFin]

/-- Closed-form permanent of `brualdiParam m t a b` for `1 ≤ m`:
`per = b^(m - 1) * (t * b * d_m + m * a^2 * (d_{m - 1} + d_m))`. -/
lemma brualdiParam_permanent {m : ℕ} (hm : 1 ≤ m) (t a b : ℝ) :
    (brualdiParam m t a b).permanent =
      b ^ (m - 1) * (t * b * (derangement m : ℝ) +
        (m : ℝ) * a ^ 2 * ((derangement (m - 1) : ℝ) + (derangement m : ℝ))) := by
  unfold Matrix.permanent
  -- Partition σ : Perm (Fin (m + 1)) by σ 0
  have hpart : (∑ σ : Perm (Fin (m + 1)), ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) => σ 0 = 0),
        ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) +
      ∑ j : Fin m, ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) => σ 0 = j.succ),
        ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i := by
    have hsplit := Finset.sum_fiberwise (Finset.univ : Finset (Perm (Fin (m + 1))))
      (fun σ : Perm (Fin (m + 1)) => σ 0)
      (fun σ => ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i)
    rw [← hsplit, Fin.sum_univ_succ]
  rw [hpart]
  -- Part 1: σ 0 = 0
  have hzero : (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) => σ 0 = 0),
      ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
      t * b ^ m * (derangement m : ℝ) := by
    have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) => σ 0 = 0),
        ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
        ∑ τ : Perm (Fin m), t * ∏ k : Fin m, zeroDiagScalar m b (τ k) k := by
      refine Finset.sum_bij'
        (fun σ hσ => (Equiv.Perm.decomposeFin σ).2)
        (fun τ _ => Equiv.Perm.decomposeFin.symm (0, τ))
        (fun _ _ => Finset.mem_univ _)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun σ hσ => decomposeFin_symm_snd_of_zero (Finset.mem_filter.mp hσ).2)
        (fun τ _ => by simp)
        (fun σ hσ => ?_)
      have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
      have hσ_eq : σ = Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) :=
        (decomposeFin_symm_snd_of_zero h0).symm
      conv_lhs => rw [hσ_eq]
      rw [Fin.prod_univ_succ]
      simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
        Equiv.swap_self, Equiv.refl_apply, brualdiParam, zeroDiagScalar, Matrix.of_apply,
        Fin.succ_ne_zero, false_or, ↓reduceIte, Fin.succ_inj, and_self]
    rw [hbij, ← Finset.mul_sum]
    have hz := zeroDiagScalar_permanent m b
    unfold Matrix.permanent at hz
    rw [hz]
    ring
  -- Part 2: σ 0 = j.succ, split further by whether σ j.succ = 0 or σ j.succ ≠ 0
  have hj_term : ∀ j : Fin m,
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) => σ 0 = j.succ),
        ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
      a ^ 2 * b ^ (m - 1) * ((derangement (m - 1) : ℝ) + (derangement m : ℝ)) := by
    intro j
    let S := Finset.univ.filter (fun σ : Perm (Fin (m + 1)) => σ 0 = j.succ)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun σ => σ j.succ = 0)]
    -- Subcase A: σ 0 = j.succ ∧ σ j.succ = 0
    have hA : (∑ σ ∈ S.filter (fun σ => σ j.succ = 0),
        ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
        a ^ 2 * b ^ (m - 1) * (derangement (m - 1) : ℝ) := by
      -- Map σ ↦ τ ∈ Perm (Fin m) via swap 0 j.succ * σ, which fixes 0 and j.succ
      have hbij : (∑ σ ∈ S.filter (fun σ => σ j.succ = 0),
          ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
          ∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin m) => τ j = j),
            a ^ 2 * ∏ k ∈ Finset.univ.erase j, (if τ k = k then (0 : ℝ) else b) := by
        refine Finset.sum_bij'
          (fun σ _ => (Equiv.Perm.decomposeFin (Equiv.swap 0 j.succ * σ)).2)
          (fun τ _ => Equiv.swap 0 j.succ * Equiv.Perm.decomposeFin.symm (0, τ))
          (fun σ hσ => ?_)
          (fun τ hτ => ?_)
          (fun σ hσ => ?_)
          (fun τ _ => ?_)
          (fun σ hσ => ?_)
        · have hσ1 : σ 0 = j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hσ2 : σ j.succ = 0 := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hfix0 : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) 0 = 0 := by
            simp [Equiv.Perm.mul_apply, hσ1]
          have hfixj : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) j.succ = j.succ := by
            simp [Equiv.Perm.mul_apply, hσ2]
          have hdec2 := Equiv.Perm.decomposeFin_symm_apply_succ
            (Equiv.Perm.decomposeFin (Equiv.swap (0 : Fin (m + 1)) j.succ * σ)).2 0 j
          rw [decomposeFin_symm_snd_of_zero hfix0, hfixj] at hdec2
          simp only [Equiv.swap_self, Equiv.refl_apply, Fin.succ_inj] at hdec2
          exact hdec2.symm
        · have hτj : τ j = j := (Finset.mem_filter.mp hτ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [Equiv.Perm.mul_apply]
          · simp [Equiv.Perm.mul_apply, hτj]
        · have hσ1 : σ 0 = j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hfix0 : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) 0 = 0 := by
            simp [Equiv.Perm.mul_apply, hσ1]
          rw [decomposeFin_symm_snd_of_zero hfix0, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        · simp only [← mul_assoc, Equiv.swap_mul_self, one_mul, Equiv.Perm.decomposeFin.apply_symm_apply]
        · have hσ1 : σ 0 = j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hσ2 : σ j.succ = 0 := (Finset.mem_filter.mp hσ).2
          have hfix0 : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) 0 = 0 := by
            simp [Equiv.Perm.mul_apply, hσ1]
          let τ := (Equiv.Perm.decomposeFin (Equiv.swap (0 : Fin (m + 1)) j.succ * σ)).2
          have hσ_eq : σ = Equiv.swap 0 j.succ * Equiv.Perm.decomposeFin.symm (0, τ) := by
            rw [decomposeFin_symm_snd_of_zero hfix0, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [Fin.prod_univ_succ]
          rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin m => brualdiParam m t a b (σ k.succ) k.succ)
            (Finset.mem_univ j)]
          have hv0 : brualdiParam m t a b (σ 0) 0 = a := by simp [hσ1, brualdiParam]
          have hvj : brualdiParam m t a b (σ j.succ) j.succ = a := by simp [hσ2, brualdiParam]
          rw [hv0, hvj]
          have hmul_a : a * (a * ∏ k ∈ Finset.univ.erase j, brualdiParam m t a b (σ k.succ) k.succ) =
              a ^ 2 * ∏ k ∈ Finset.univ.erase j, brualdiParam m t a b (σ k.succ) k.succ := by ring
          rw [hmul_a]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hσk_ne0 : σ k.succ ≠ 0 := fun h =>
            (Fin.succ_inj.ne.mpr hkj) (σ.injective (h.trans hσ2.symm))
          have hτk : (τ k).succ = σ k.succ := by
            have hstep := congrArg (fun f => f k.succ) hσ_eq
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
              Equiv.swap_self, Equiv.refl_apply] at hstep
            rw [hstep]
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr ?_)]
            intro h
            have heq : (τ k).succ = j.succ := by rw [h]
            have hstep' : σ k.succ = Equiv.swap 0 j.succ (τ k).succ := hstep
            rw [heq, Equiv.swap_apply_right] at hstep'
            exact hσk_ne0 hstep'
          rw [← hτk]
          simp only [brualdiParam, Matrix.of_apply, Fin.succ_ne_zero, false_and, false_or,
            ↓reduceIte, Fin.succ_inj]
          rfl
      rw [hbij]
      have hprod_eval : ∀ τ ∈ Finset.univ.filter (fun τ : Perm (Fin m) => τ j = j),
          (a ^ 2 * ∏ k ∈ Finset.univ.erase j, if τ k = k then (0 : ℝ) else b) =
          if ∀ k ∈ Finset.univ.erase j, τ k ≠ k then a ^ 2 * b ^ (m - 1) else 0 := by
        intro τ _
        by_cases hder : ∀ k ∈ Finset.univ.erase j, τ k ≠ k
        · rw [if_pos hder]
          congr 1
          calc
            ∏ k ∈ Finset.univ.erase j, (if τ k = k then (0 : ℝ) else b)
                = ∏ _k ∈ Finset.univ.erase j, b := Finset.prod_congr rfl fun k hk => if_neg (hder k hk)
            _ = b ^ (Finset.univ.erase j).card := Finset.prod_const b
            _ = b ^ (m - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        · rw [if_neg hder]
          push Not at hder
          obtain ⟨k, hk, htk⟩ := hder
          have hp : (∏ k ∈ Finset.univ.erase j, if τ k = k then (0 : ℝ) else b) = 0 :=
            Finset.prod_eq_zero hk (if_pos htk)
          rw [hp, mul_zero]
      rw [Finset.sum_congr rfl hprod_eval, ← Finset.sum_filter, Finset.filter_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      norm_cast
      rw [← Fintype.card_subtype]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      let s : Perm (Fin (m' + 1)) := Equiv.swap 0 j
      have hs0 : s 0 = j := Equiv.swap_apply_left 0 j
      have hsj : s j = 0 := Equiv.swap_apply_right 0 j
      have hss : s * s = 1 := Equiv.swap_mul_self 0 j
      have hcard : Fintype.card { τ : Perm (Fin (m' + 1)) // τ j = j ∧ ∀ k ∈ Finset.univ.erase j, τ k ≠ k } =
          Fintype.card (derangements (Fin m')) := by
        refine Fintype.card_congr
          { toFun := fun ⟨τ, hτ⟩ =>
              ⟨(Equiv.Perm.decomposeFin (s * τ * s)).2, fun k hk => by
                have h0 : (s * τ * s) 0 = 0 := by
                  simp only [Equiv.Perm.mul_apply, hs0, hτ.1, hsj]
                have heq := decomposeFin_symm_snd_of_zero h0
                have hstep := congrArg (fun f => f k.succ) heq.symm
                simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
                  hk, Equiv.Perm.mul_apply] at hstep
                have hfix : τ (s k.succ) = s k.succ := by
                  have := congrArg s hstep
                  simpa [s] using this
                have hne : s k.succ ≠ j := fun h =>
                  Fin.succ_ne_zero k (s.injective (h.trans hs0.symm))
                exact hτ.2 (s k.succ) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hfix⟩
            invFun := fun ⟨d, hd⟩ =>
              ⟨s * Equiv.Perm.decomposeFin.symm (0, d) * s,
                by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsj,
                    Equiv.Perm.decomposeFin_symm_apply_zero, hs0],
                fun k hk hfix => by
                  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                  have hsk0 : s k ≠ 0 := fun h => hkj (s.injective (h.trans hsj.symm))
                  have hlt := (s k).isLt
                  have hval : (s k).val ≠ 0 := fun h => hsk0 (Fin.ext h)
                  obtain ⟨l, hl⟩ : ∃ l : Fin m', s k = l.succ :=
                    ⟨⟨(s k).val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
                  have h1 : Equiv.Perm.decomposeFin.symm (0, d) (s k) = s k := by
                    have hstep := congrArg s hfix
                    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hstep
                    simpa [s] using hstep
                  rw [hl, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply] at h1
                  exact hd l (Fin.succ_inj.mp h1)⟩
            left_inv := fun ⟨τ, hτ⟩ => Subtype.ext (by
              dsimp only
              have h0 : (s * τ * s) 0 = 0 := by
                rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs0, hτ.1, hsj]
              rw [decomposeFin_symm_snd_of_zero h0, ← mul_assoc, ← mul_assoc, hss, one_mul, mul_assoc, hss, mul_one])
            right_inv := fun ⟨d, _⟩ => Subtype.ext (by
              dsimp only
              calc
                (Equiv.Perm.decomposeFin (s * (s * Equiv.Perm.decomposeFin.symm (0, d) * s) * s)).2
                    = (Equiv.Perm.decomposeFin ((s * s) * Equiv.Perm.decomposeFin.symm (0, d) * (s * s))).2 := by
                        simp only [mul_assoc]
                _ = (Equiv.Perm.decomposeFin (Equiv.Perm.decomposeFin.symm (0, d))).2 := by
                        rw [hss, one_mul, mul_one]
                _ = d := by simp) }
      rw [hcard]
      exact card_derangements_fin m'
    -- Subcase B: σ 0 = j.succ ∧ σ j.succ ≠ 0
    have hB : (∑ σ ∈ S.filter (fun σ => ¬σ j.succ = 0),
        ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
        a ^ 2 * b ^ (m - 1) * (derangement m : ℝ) := by
      have hbij : (∑ σ ∈ S.filter (fun σ => ¬σ j.succ = 0),
          ∏ i : Fin (m + 1), brualdiParam m t a b (σ i) i) =
          ∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin m) => τ j ≠ j),
            a ^ 2 * ∏ k ∈ Finset.univ.erase (τ.symm j), (if τ k = k then (0 : ℝ) else b) := by
        refine Finset.sum_bij'
          (fun σ _ => (Equiv.Perm.decomposeFin (Equiv.swap 0 j.succ * σ)).2)
          (fun τ _ => Equiv.swap 0 j.succ * Equiv.Perm.decomposeFin.symm (0, τ))
          (fun σ hσ => ?_)
          (fun τ hτ => ?_)
          (fun σ hσ => ?_)
          (fun τ _ => ?_)
          (fun σ hσ => ?_)
        · have hσ1 : σ 0 = j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hσ2 : σ j.succ ≠ 0 := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hfix0 : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) 0 = 0 := by
            simp [Equiv.Perm.mul_apply, hσ1]
          have hneqj : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) j.succ ≠ j.succ := by
            intro h
            apply hσ2
            simp only [Equiv.Perm.mul_apply] at h
            have := congrArg (Equiv.swap (0 : Fin (m + 1)) j.succ) h
            simpa using this
          have hdec2 := Equiv.Perm.decomposeFin_symm_apply_succ
            (Equiv.Perm.decomposeFin (Equiv.swap (0 : Fin (m + 1)) j.succ * σ)).2 0 j
          rw [decomposeFin_symm_snd_of_zero hfix0] at hdec2
          intro heq
          apply hneqj
          rw [hdec2, heq]
          simp
        · have hτj : τ j ≠ j := (Finset.mem_filter.mp hτ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [Equiv.Perm.mul_apply]
          · simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
              Equiv.swap_self, Equiv.refl_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hτj)]
            exact Fin.succ_ne_zero _
        · have hσ1 : σ 0 = j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hfix0 : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) 0 = 0 := by
            simp [Equiv.Perm.mul_apply, hσ1]
          rw [decomposeFin_symm_snd_of_zero hfix0, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        · simp only [← mul_assoc, Equiv.swap_mul_self, one_mul, Equiv.Perm.decomposeFin.apply_symm_apply]
        · have hσ1 : σ 0 = j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hfix0 : (Equiv.swap (0 : Fin (m + 1)) j.succ * σ) 0 = 0 := by
            simp [Equiv.Perm.mul_apply, hσ1]
          let τ := (Equiv.Perm.decomposeFin (Equiv.swap (0 : Fin (m + 1)) j.succ * σ)).2
          have hσ_eq : σ = Equiv.swap 0 j.succ * Equiv.Perm.decomposeFin.symm (0, τ) := by
            rw [decomposeFin_symm_snd_of_zero hfix0, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [Fin.prod_univ_succ]
          rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin m => brualdiParam m t a b (σ k.succ) k.succ)
            (Finset.mem_univ (τ.symm j))]
          have hv0 : brualdiParam m t a b (σ 0) 0 = a := by simp [hσ1, brualdiParam]
          have hvk : σ (τ.symm j).succ = 0 := by
            have hstep := congrArg (fun f => f (τ.symm j).succ) hσ_eq
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
              Equiv.swap_self, Equiv.refl_apply, Equiv.apply_symm_apply] at hstep
            simpa using hstep
          have hv_mid : brualdiParam m t a b (σ (τ.symm j).succ) (τ.symm j).succ = a := by
            simp [hvk, brualdiParam]
          rw [hv0, hv_mid]
          have hmul_a : a * (a * ∏ k ∈ Finset.univ.erase (τ.symm j), brualdiParam m t a b (σ k.succ) k.succ) =
              a ^ 2 * ∏ k ∈ Finset.univ.erase (τ.symm j), brualdiParam m t a b (σ k.succ) k.succ := by ring
          rw [hmul_a]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ τ.symm j := (Finset.mem_erase.mp hk).1
          have hτk_ne : τ k ≠ j := fun h => hkj (τ.symm_apply_eq.mpr h.symm).symm
          have hσk : σ k.succ = (τ k).succ := by
            have hstep := congrArg (fun f => f k.succ) hσ_eq
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
              Equiv.swap_self, Equiv.refl_apply] at hstep
            rw [hstep, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hτk_ne)]
          rw [hσk]
          simp [brualdiParam, Fin.succ_ne_zero]
          rfl
      rw [hbij]
      have hprod_eval : ∀ τ ∈ Finset.univ.filter (fun τ : Perm (Fin m) => τ j ≠ j),
          (a ^ 2 * ∏ k ∈ Finset.univ.erase (τ.symm j), if τ k = k then (0 : ℝ) else b) =
          if τ ∈ derangements (Fin m) then a ^ 2 * b ^ (m - 1) else 0 := by
        intro τ hτ
        have hτj : τ j ≠ j := (Finset.mem_filter.mp hτ).2
        by_cases hder : τ ∈ derangements (Fin m)
        · simp only [hder, ↓reduceIte]
          congr 1
          calc
            ∏ k ∈ Finset.univ.erase (τ.symm j), (if τ k = k then (0 : ℝ) else b)
                = ∏ _k ∈ Finset.univ.erase (τ.symm j), b :=
                  Finset.prod_congr rfl fun k _ => if_neg (hder k)
            _ = b ^ (Finset.univ.erase (τ.symm j)).card := Finset.prod_const b
            _ = b ^ (m - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        · simp only [hder, ↓reduceIte]
          have hfix : ∃ k : Fin m, τ k = k := by
            by_contra h
            push Not at h
            exact hder h
          obtain ⟨k, hk⟩ := hfix
          have hne_sym : k ≠ τ.symm j := by
            intro h
            apply hτj
            have h1 : τ k = j := by rw [h, Equiv.apply_symm_apply]
            have h2 : k = j := hk.symm.trans h1
            rwa [← h2]
          have hp : (∏ k ∈ Finset.univ.erase (τ.symm j), if τ k = k then (0 : ℝ) else b) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_sym, Finset.mem_univ _⟩) (if_pos hk)
          rw [hp, mul_zero]
      have hfilt : (Finset.univ.filter (fun τ : Perm (Fin m) => τ j ≠ j)).filter (· ∈ derangements (Fin m)) =
          Finset.univ.filter (· ∈ derangements (Fin m)) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hder
        exact hder j
      rw [Finset.sum_congr rfl hprod_eval, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      congr 1
      norm_cast
      rw [← Fintype.card_subtype]
      exact card_derangements_fin m
    rw [hA, hB]
    ring
  rw [hzero]
  simp_rw [hj_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb_pow : b ^ m = b ^ (m - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hb_pow]
  ring

/-- Specialization to `brualdiLine (m + 1) t`. -/
theorem brualdiLine_permanent {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (brualdiLine (m + 1) t).permanent =
      (bLine (m + 1) t) ^ (m - 1) *
        (t * bLine (m + 1) t * (derangement m : ℝ) +
          (m : ℝ) * (aLine (m + 1) t) ^ 2 * ((derangement (m - 1) : ℝ) + (derangement m : ℝ))) := by
  rw [brualdiLine_eq_brualdiParam]
  exact brualdiParam_permanent hm t (aLine (m + 1) t) (bLine (m + 1) t)

/-! ## Exact Derivative Factorization & Monotonicity on `[0, 1]` -/

/-- Exact polynomial expression for `per(X(t))` when `n = m + 1 ≥ 4`. -/
noncomputable def brualdiLinePoly (n : ℕ) (t : ℝ) : ℝ :=
  (bLine n t) ^ (n - 2) *
    (t * bLine n t * (derangement (n - 1) : ℝ) +
      ((n - 1 : ℕ) : ℝ) * (aLine n t) ^ 2 *
        ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)))

lemma brualdiLine_permanent_eq_poly {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    (brualdiLine n t).permanent = brualdiLinePoly n t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsub1 : m + 1 - 1 = m := by omega
  have hsub2 : m + 1 - 2 = m - 1 := by omega
  rw [brualdiLine_permanent hm t, brualdiLinePoly, hsub1, hsub2]

lemma hasDerivAt_aLine {n : ℕ} (_hn : 4 ≤ n) (t : ℝ) :
    HasDerivAt (aLine n) (-1 / ((n - 1 : ℕ) : ℝ)) t := by
  unfold aLine
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  simpa using h1.div_const ((n - 1 : ℕ) : ℝ)

lemma hasDerivAt_bLine {n : ℕ} (_hn : 4 ≤ n) (t : ℝ) :
    HasDerivAt (bLine n) (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) t := by
  unfold bLine
  have h1 : HasDerivAt (fun x : ℝ => ((n - 2 : ℕ) : ℝ) + x) 1 t := by
    simpa using (hasDerivAt_const t _).fun_add (hasDerivAt_id t)
  simpa using h1.div_const (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))

/-- Exact closed-form derivative of `t ↦ (brualdiLine n t).permanent` for all `n ≥ 4`:
`d/dt per(X(t)) = ((m+1)t + (m-1)) / (m - 1 + t) * b(t)^(m-1) * (b(t)*d_m - a(t)*(d_{m-1} + d_m))`. -/
theorem hasDerivAt_brualdiLine_permanent {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => (brualdiLine n x).permanent)
      (((n : ℝ) * t + ((n - 2 : ℕ) : ℝ)) / (((n - 2 : ℕ) : ℝ) + t) *
        (bLine n t) ^ (n - 2) *
        (bLine n t * (derangement (n - 1) : ℝ) -
          aLine n t * ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)))) t := by
  have hm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hm2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
  have hmt : (((n - 2 : ℕ) : ℝ) + t) ≠ 0 := by
    have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    linarith
  have hn_rel : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  have hm_rel : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 2 + 1 = n - 1)
  have ha := hasDerivAt_aLine hn t
  have hb := hasDerivAt_bLine hn t
  have hbpow : HasDerivAt (fun x => (bLine n x) ^ (n - 2))
      (((n - 2 : ℕ) : ℝ) * (bLine n t) ^ (n - 3) *
        (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) t := by
    have hpow := (hasDerivAt_pow (n - 2) (bLine n t)).comp t hb
    have hexp : n - 2 - 1 = n - 3 := by omega
    rw [hexp] at hpow
    exact hpow
  have hterm1 : HasDerivAt (fun x => x * bLine n x * (derangement (n - 1) : ℝ))
      ((1 * bLine n t + t * (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) *
        (derangement (n - 1) : ℝ)) t := by
    have hxb := (hasDerivAt_id t).fun_mul hb
    simpa using hxb.mul_const (derangement (n - 1) : ℝ)
  have hterm2 : HasDerivAt
      (fun x => ((n - 1 : ℕ) : ℝ) * (aLine n x) ^ 2 *
        ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)))
      (((n - 1 : ℕ) : ℝ) * (2 * (aLine n t) ^ 1 * (-1 / ((n - 1 : ℕ) : ℝ))) *
        ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ))) t := by
    have ha2 := (hasDerivAt_pow 2 (aLine n t)).comp t ha
    simpa [mul_assoc] using (ha2.const_mul ((n - 1 : ℕ) : ℝ)).mul_const
      ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ))
  have hpoly := hbpow.fun_mul (hterm1.fun_add hterm2)
  have hfun_eq : (fun x => (brualdiLine n x).permanent) = brualdiLinePoly n := by
    ext x
    exact brualdiLine_permanent_eq_poly hn x
  rw [hfun_eq]
  have hpow_split : (bLine n t) ^ (n - 2) = (bLine n t) ^ (n - 3) * bLine n t := by
    rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
  have hderiv_eq :
      ((n - 2 : ℕ) : ℝ) * (bLine n t) ^ (n - 3) * (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
          (t * bLine n t * (derangement (n - 1) : ℝ) +
            ((n - 1 : ℕ) : ℝ) * (aLine n t) ^ 2 *
              ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ))) +
        (bLine n t) ^ (n - 2) *
          ((1 * bLine n t + t * (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) *
              (derangement (n - 1) : ℝ) +
            ((n - 1 : ℕ) : ℝ) * (2 * (aLine n t) ^ 1 * (-1 / ((n - 1 : ℕ) : ℝ))) *
              ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ))) =
      (((n : ℝ) * t + ((n - 2 : ℕ) : ℝ)) / (((n - 2 : ℕ) : ℝ) + t) *
        (bLine n t) ^ (n - 2) *
        (bLine n t * (derangement (n - 1) : ℝ) -
          aLine n t * ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)))) := by
    rw [hpow_split]
    unfold aLine bLine
    field_simp [hm1, hm2, hmt]
    rw [← hn_rel, ← hm_rel]
    ring
  rw [← hderiv_eq]
  exact hpoly

lemma brualdiDeriv_factor_sign {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) :
    0 < (((n : ℝ) * t + ((n - 2 : ℕ) : ℝ)) / (((n - 2 : ℕ) : ℝ) + t)) * (bLine n t) ^ (n - 2) := by
  have h1 : 0 < (n : ℝ) * t + ((n - 2 : ℕ) : ℝ) := by
    have hn0 : (0 : ℝ) < n := by positivity
    have hm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    nlinarith
  have h2 : 0 < ((n - 2 : ℕ) : ℝ) + t := by
    have hm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    linarith
  have h3 : 0 < (bLine n t) ^ (n - 2) := pow_pos (bLine_pos (by omega) ht0) (n - 2)
  exact mul_pos (div_pos h1 h2) h3

lemma brualdiLinearFactor_eq {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    bLine n t * (derangement (n - 1) : ℝ) -
      aLine n t * ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)) =
    ((D_denom (n - 1) : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) * (t - tStar n) := by
  unfold bLine aLine tStar tStarQ D_denom
  have hm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hm2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hD : (((n - 1 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) +
      ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ)) ≠ 0 := by
    have hDnat : 0 < D_denom (n - 1) := D_denom_pos (by omega)
    unfold D_denom at hDnat
    rw [hsub] at hDnat
    exact_mod_cast hDnat.ne'
  have hm_rel : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 2 + 1 = n - 1)
  rw [hsub]
  push_cast
  field_simp [hm1, hm2, hD]
  rw [← hm_rel]
  ring

/-- `t ↦ (brualdiLine n t).permanent` is strictly decreasing on `[0, tStar n]`. -/
theorem brualdiLine_permanent_strictAntiOn {n : ℕ} (hn : 4 ≤ n) :
    StrictAntiOn (fun t => (brualdiLine n t).permanent) (Set.Icc 0 (tStar n)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (tStar n)) ?_ ?_
  · have hcont : Continuous (fun t => (brualdiLine n t).permanent) := by
      have heq : (fun t => (brualdiLine n t).permanent) = brualdiLinePoly n := by
        ext t; exact brualdiLine_permanent_eq_poly hn t
      rw [heq]
      unfold brualdiLinePoly aLine bLine
      fun_prop
    exact hcont.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have hder := hasDerivAt_brualdiLine_permanent hn ht0
    rw [hder.deriv, brualdiLinearFactor_eq hn t]
    have hpref := brualdiDeriv_factor_sign hn ht0
    have hD : 0 < (D_denom (n - 1) : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
      have hDpos : (0 : ℝ) < D_denom (n - 1) := by exact_mod_cast D_denom_pos (by omega)
      have hm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      positivity
    have hts : t - tStar n < 0 := sub_neg.mpr ht.2
    exact mul_neg_of_pos_of_neg hpref (mul_neg_of_pos_of_neg hD hts)

/-- `t ↦ (brualdiLine n t).permanent` is strictly increasing on `[tStar n, 1]`. -/
theorem brualdiLine_permanent_strictMonoOn {n : ℕ} (hn : 4 ≤ n) :
    StrictMonoOn (fun t => (brualdiLine n t).permanent) (Set.Icc (tStar n) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (tStar n) 1) ?_ ?_
  · have hcont : Continuous (fun t => (brualdiLine n t).permanent) := by
      have heq : (fun t => (brualdiLine n t).permanent) = brualdiLinePoly n := by
        ext t; exact brualdiLine_permanent_eq_poly hn t
      rw [heq]
      unfold brualdiLinePoly aLine bLine
      fun_prop
    exact hcont.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := (tStar_pos hn).le.trans ht.1.le
    have hder := hasDerivAt_brualdiLine_permanent hn ht0
    rw [hder.deriv, brualdiLinearFactor_eq hn t]
    have hpref := brualdiDeriv_factor_sign hn ht0
    have hD : 0 < (D_denom (n - 1) : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
      have hDpos : (0 : ℝ) < D_denom (n - 1) := by exact_mod_cast D_denom_pos (by omega)
      have hm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      positivity
    have hts : 0 < t - tStar n := sub_pos.mpr ht.1
    exact mul_pos hpref (mul_pos hD hts)

/-- Permanent at the zero-diagonal barycenter `X(0) = (J_n - I_n)/(n - 1)` is `d_n / (n - 1)^n`. -/
lemma brualdiLine_zero_permanent {n : ℕ} (hn : 4 ≤ n) :
    (brualdiLine n 0).permanent = (derangement n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ n := by
  rw [brualdiLine_permanent_eq_poly hn 0]
  unfold brualdiLinePoly aLine bLine
  have hm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hm2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
  have hdn : ((n - 1 : ℕ) : ℝ) * ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)) =
      (derangement n : ℝ) := by
    have hrec := derangement_add_prev (n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 + 1 = n by omega] at hrec
    exact_mod_cast (by rw [add_comm]; exact hrec)
  have hdiv : (((n - 2 : ℕ) : ℝ) + 0) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) =
      1 / ((n - 1 : ℕ) : ℝ) := by
    rw [add_zero]
    field_simp [hm1, hm2]
  rw [hdiv]
  simp only [zero_mul, sub_zero, zero_add, div_pow, one_pow]
  have hpow : (((n - 1 : ℕ) : ℝ) ^ (n - 2) * ((n - 1 : ℕ) : ℝ) ^ 2) = ((n - 1 : ℕ) : ℝ) ^ n := by
    rw [← pow_add, show n - 2 + 2 = n by omega]
  field_simp [hm1]
  rw [← hdn, ← hpow]
  ring

/-- **All-`n` `x_{11}=0` Gap Theorem (Theorem 1(3)):** for every `n ≥ 4`,
`per(X*(n)) < per(X(0)) = d_n / (n - 1)^n`. -/
theorem XStar_permanent_lt_zeroDiag {n : ℕ} (hn : 4 ≤ n) :
    (XStar n).permanent < (derangement n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ n := by
  rw [← brualdiLine_zero_permanent hn]
  unfold XStar
  exact brualdiLine_permanent_strictAntiOn hn
    ⟨le_rfl, (tStar_pos hn).le⟩ ⟨(tStar_pos hn).le, le_rfl⟩ (tStar_pos hn)

/-! ## Exact KKT Cofactors and Diagonal Cofactor Gap at `XStar n` -/

lemma XStar_permanent_eq {n : ℕ} (hn : 4 ≤ n) :
    (XStar n).permanent = (bStar n) ^ (n - 1) * (derangement (n - 1) : ℝ) := by
  unfold XStar
  rw [brualdiLine_permanent_eq_poly hn (tStar n)]
  unfold brualdiLinePoly
  rw [aLine_tStar hn, bLine_tStar hn]
  have hlin := brualdiLinearFactor_eq hn (tStar n)
  rw [aLine_tStar hn, bLine_tStar hn, sub_self, mul_zero] at hlin
  have hb_eq : bStar n * (derangement (n - 1) : ℝ) =
      aStar n * ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)) := sub_eq_zero.mp hlin
  have hm1_rel : ((n - 1 : ℕ) : ℝ) * aStar n + tStar n = 1 := by
    unfold aStar aStarQ tStar tStarQ D_denom
    have hsub : n - 1 - 1 = n - 2 := by omega
    have hD : (D_denom (n - 1) : ℝ) ≠ 0 := by exact_mod_cast (D_denom_pos (by omega)).ne'
    unfold D_denom at hD
    rw [hsub] at hD ⊢
    push_cast at hD ⊢
    field_simp [hD]
  calc
    (bStar n) ^ (n - 2) *
        (tStar n * bStar n * (derangement (n - 1) : ℝ) +
          ((n - 1 : ℕ) : ℝ) * (aStar n) ^ 2 *
            ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)))
        = (bStar n) ^ (n - 2) *
          (tStar n * bStar n * (derangement (n - 1) : ℝ) +
            ((n - 1 : ℕ) : ℝ) * aStar n *
              (aStar n * ((derangement (n - 2) : ℝ) + (derangement (n - 1) : ℝ)))) := by ring
    _ = (bStar n) ^ (n - 2) *
          ((tStar n + ((n - 1 : ℕ) : ℝ) * aStar n) * (bStar n * (derangement (n - 1) : ℝ))) := by
        rw [← hb_eq]; ring
    _ = (bStar n) ^ (n - 2) * (1 * (bStar n * (derangement (n - 1) : ℝ))) := by
        have : tStar n + ((n - 1 : ℕ) : ℝ) * aStar n = 1 := by linarith
        rw [this]
    _ = (bStar n) ^ (n - 1) * (derangement (n - 1) : ℝ) := by
        rw [one_mul, ← mul_assoc, ← pow_succ, show n - 2 + 1 = n - 1 by omega]

lemma cofactor_XStar_00 {n : ℕ} (hn : 4 ≤ n) :
    cofactor (XStar n) ⟨0, by omega⟩ ⟨0, by omega⟩ = (XStar n).permanent := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
  rw [h0, cofactor_eq_submatrix_permanent]
  have hsub : (XStar (m + 1)).submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove =
      zeroDiagScalar m (bStar (m + 1)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, XStar, brualdiLine_eq_brualdiParam,
      brualdiParam, zeroDiagScalar, Matrix.of_apply, Fin.succ_ne_zero, false_and, false_or,
      ↓reduceIte, Fin.succ_inj, bLine_tStar hn]
  rw [hsub, zeroDiagScalar_permanent, XStar_permanent_eq hn, Nat.add_sub_cancel]

lemma cofactor_brualdiLine_0_sym {n : ℕ} (hn : 4 ≤ n) (t : ℝ) (j₁ j₂ : Fin n)
    (hj₁ : j₁.val ≠ 0) (hj₂ : j₂.val ≠ 0) :
    cofactor (brualdiLine n t) ⟨0, by omega⟩ j₁ =
      cofactor (brualdiLine n t) ⟨0, by omega⟩ j₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- Swap j₁ and j₂ in both rows and cols; brualdiLine is invariant under any perm fixing 0!
  let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₁ j₂
  have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne (fun h => hj₁ (congrArg Fin.val h).symm)
    (fun h => hj₂ (congrArg Fin.val h).symm)
  have hinv : (brualdiLine (m + 1) t).submatrix π π = brualdiLine (m + 1) t := by
    ext r c
    simp only [Matrix.submatrix_apply, brualdiLine, Matrix.of_apply, Fin.val_eq_zero_iff]
    have hr : π r = 0 ↔ r = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
    have hc : π c = 0 ↔ c = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
    have hrc : π r = π c ↔ r = c := π.injective.eq_iff
    simp only [hr, hc, hrc]
  unfold cofactor
  refine Equiv.sum_comp (Equiv.permCongr π) (fun σ =>
    if σ j₁ = ⟨0, by omega⟩ then ∏ k ∈ Finset.univ.erase j₁, brualdiLine (m + 1) t (σ k) k else 0)
    |>.symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hπj2 : π j₂ = j₁ := Equiv.swap_apply_right j₁ j₂
  have hπj1 : π.symm j₁ = j₂ := by
    apply π.injective
    rw [Equiv.apply_symm_apply, hπj2]
  have hperm : Equiv.permCongr π σ j₁ = ⟨0, by omega⟩ ↔ σ j₂ = ⟨0, by omega⟩ := by
    simp only [Equiv.permCongr_apply, hπj1]
    have h0_eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0_eq]
    exact ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
  by_cases hσ : σ j₂ = ⟨0, by omega⟩
  · have hσ' : Equiv.permCongr π σ j₁ = ⟨0, by omega⟩ := hperm.mpr hσ
    rw [if_pos hσ', if_pos hσ]
    refine Finset.prod_bij (fun k _ => π.symm k) (fun k hk => ?_)
      (fun k₁ _ k₂ _ h => π.symm.injective h) (fun l hl => ?_) (fun k _ => ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      intro h
      exact hk (π.symm.injective (h.trans hπj1.symm))
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      refine ⟨π l, Finset.mem_erase.mpr ⟨fun h => hl (by rw [← hπj2] at h; exact π.injective h),
        Finset.mem_univ _⟩, by simp⟩
    · have heq := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
          M (σ (π.symm k)) (π.symm k)) hinv
      simpa [Matrix.submatrix_apply, Equiv.permCongr_apply] using heq
  · have hσ' : Equiv.permCongr π σ j₁ ≠ ⟨0, by omega⟩ := fun h => hσ (hperm.mp h)
    rw [if_neg hσ', if_neg hσ]

/-- All active cofactors of `XStar n` equal `(XStar n).permanent`. -/
theorem cofactor_XStar_active_eq {n : ℕ} (hn : 4 ≤ n) (i j : Fin n)
    (hij : i.val = 0 ∨ j.val = 0 ∨ i ≠ j) :
    cofactor (XStar n) i j = (XStar n).permanent := by
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have ha_pos : 0 < aStar n := by
    unfold aStar aStarQ
    have hD : 0 < D_denom (n - 1) := D_denom_pos (by omega)
    have hd : 0 < derangement (n - 1) := derangement_pos (n - 1) (by omega)
    push_cast
    positivity
  have hb_pos : 0 < bStar n := by
    rw [← bLine_tStar hn]
    exact bLine_pos (by omega) (tStar_pos hn).le
  -- First show c_{0, j} = per(X*) for any j ≠ 0
  have hc0j : ∀ j : Fin n, j.val ≠ 0 → cofactor (XStar n) ⟨0, by omega⟩ j = (XStar n).permanent := by
    intro j hj0
    have hexp := permanent_eq_sum_row_cofactor (XStar n) ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hexp
    have h00 : XStar n ⟨0, by omega⟩ ⟨0, by omega⟩ = tStar n := by simp [XStar, brualdiLine]
    have hc00 := cofactor_XStar_00 hn
    have hrest : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        XStar n ⟨0, by omega⟩ k * cofactor (XStar n) ⟨0, by omega⟩ k =
        ((n - 1 : ℕ) : ℝ) * aStar n * cofactor (XStar n) ⟨0, by omega⟩ j := by
      have hconst : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          XStar n ⟨0, by omega⟩ k * cofactor (XStar n) ⟨0, by omega⟩ k =
          aStar n * cofactor (XStar n) ⟨0, by omega⟩ j := by
        intro k hk
        have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hxk : XStar n ⟨0, by omega⟩ k = aStar n := by
          simp [XStar, brualdiLine, hk0, aLine_tStar hn]
        have hck : cofactor (XStar n) ⟨0, by omega⟩ k =
            cofactor (XStar n) ⟨0, by omega⟩ j := by
          unfold XStar
          exact cofactor_brualdiLine_0_sym hn (tStar n) k j hk0 hj0
        rw [hxk, hck]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [h00, hc00, hrest] at hexp
    have hsum1 : tStar n + ((n - 1 : ℕ) : ℝ) * aStar n = 1 := by
      have hrow := (XStar_isInBrualdiFace hn).1.row_sum ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hrow
      have hr : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), XStar n ⟨0, by omega⟩ k =
          ((n - 1 : ℕ) : ℝ) * aStar n := by
        have hconst : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            XStar n ⟨0, by omega⟩ k = aStar n := fun k hk => by
          have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          simp [XStar, brualdiLine, hk0, aLine_tStar hn]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [h00, hr] at hrow
      exact hrow
    have hcoeff_ne : ((n - 1 : ℕ) : ℝ) * aStar n ≠ 0 := (mul_pos hm1_pos ha_pos).ne'
    have hdiff : ((n - 1 : ℕ) : ℝ) * aStar n *
        (cofactor (XStar n) ⟨0, by omega⟩ j - (XStar n).permanent) = 0 := by
      linear_combination -hexp - (XStar n).permanent * hsum1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff_ne)
  -- Next show c_{i, j} = per(X*) for i ≠ j, i ≠ 0, j ≠ 0 via symmetry + row expansion
  have hX_sym : (XStar n)ᵀ = XStar n := brualdiLine_transpose n (tStar n)
  have hc_sym : ∀ r c : Fin n, cofactor (XStar n) r c = cofactor (XStar n) c r := fun r c => by
    conv_lhs => rw [← hX_sym]
    exact cofactor_transpose (XStar n) r c
  -- Also all c_{i, j} for i ≠ j ≥ 1 are equal to each other!
  have hcij_offdiag : ∀ i₁ j₁ i₂ j₂ : Fin n,
      i₁.val ≠ 0 → j₁.val ≠ 0 → i₁ ≠ j₁ → i₂.val ≠ 0 → j₂.val ≠ 0 → i₂ ≠ j₂ →
      cofactor (XStar n) i₁ j₁ = cofactor (XStar n) i₂ j₂ := by
    -- Suffices to show cofactor(X*, i, j) = cofactor(X*, 1, 2) by permuting Fin n!
    -- Even simpler: compute row i expansion when we know symmetry in (k ≠ i, k ≠ 0)!
    -- Let's prove via permutation conjugation preserving XStar n!
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hij₁ hi₂ hj₂ hij₂
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    -- Build π : Perm (Fin (m+1)) fixing 0 and mapping i₂ ↦ i₁, j₂ ↦ j₁
    -- Wait: since i₁ ≠ j₁ and i₂ ≠ j₂ both avoid 0, there exists τ : Perm (Fin m) mapping i₂' ↦ i₁', j₂' ↦ j₁'!
    -- Equivalently, compose two swaps on Fin (m+1) fixing 0: first swap i₁ i₂, then swap (swap i₁ i₂ j₂) j₁!
    -- Actually prove a general lemma: for any π fixing 0, cofactor (X*) (π r) (π c) = cofactor (X*) r c!
    have hconj : ∀ (π : Equiv.Perm (Fin (m + 1))), π 0 = 0 →
        ∀ r c : Fin (m + 1), cofactor (XStar (m + 1)) (π r) (π c) = cofactor (XStar (m + 1)) r c := by
      intro π hπ0 r c
      have hinv : (XStar (m + 1)).submatrix π π = XStar (m + 1) := by
        ext x y
        simp only [Matrix.submatrix_apply, XStar, brualdiLine, Matrix.of_apply, Fin.val_eq_zero_iff]
        have hx : π x = 0 ↔ x = 0 := by
          conv_lhs => rw [← hπ0]
          exact π.injective.eq_iff
        have hy : π y = 0 ↔ y = 0 := by
          conv_lhs => rw [← hπ0]
          exact π.injective.eq_iff
        have hxy : π x = π y ↔ x = y := π.injective.eq_iff
        simp only [hx, hy, hxy]
      unfold cofactor
      refine (Equiv.sum_comp (Equiv.permCongr π) (fun σ =>
        if σ (π c) = π r then ∏ k ∈ Finset.univ.erase (π c), XStar (m + 1) (σ k) k else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hperm : Equiv.permCongr π σ (π c) = π r ↔ σ c = r := by
        simp [π.injective.eq_iff]
      by_cases hσ : σ c = r
      · have hσ' : Equiv.permCongr π σ (π c) = π r := hperm.mpr hσ
        simp only [hσ, hσ', ↓reduceIte]
        refine Finset.prod_bij (fun k _ => π.symm k) (fun k hk => ?_)
          (fun k₁ _ k₂ _ h => π.symm.injective h) (fun l hl => ?_) (fun k _ => ?_)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          intro h; exact hk (by rw [← h, Equiv.apply_symm_apply])
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
          refine ⟨π l, Finset.mem_erase.mpr ⟨fun h => hl (π.injective (by simpa using h)),
            Finset.mem_univ _⟩, by simp⟩
        · have heq := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
              M (σ (π.symm k)) (π.symm k)) hinv
          simpa [Matrix.submatrix_apply, Equiv.permCongr_apply] using heq
      · have hσ' : Equiv.permCongr π σ (π c) ≠ π r := fun h => hσ (hperm.mp h)
        simp only [hσ, hσ', ↓reduceIte]
    let π₁ := Equiv.swap i₂ i₁
    have hπ₁0 : π₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne
      (fun h => hi₂ (congrArg Fin.val h).symm) (fun h => hi₁ (congrArg Fin.val h).symm)
    let j₂' := π₁ j₂
    have hj₂'0 : j₂'.val ≠ 0 := by
      intro h
      have : π₁ j₂ = π₁ 0 := (Fin.ext h).trans hπ₁0.symm
      exact hj₂ (congrArg Fin.val (π₁.injective this))
    have hj₂'i₁ : j₂' ≠ i₁ := by
      intro h
      have : π₁ j₂ = π₁ i₂ := h.trans (Equiv.swap_apply_left i₂ i₁).symm
      exact hij₂ (π₁.injective this).symm
    let π₂ := Equiv.swap j₂' j₁
    have hπ₂0 : π₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne
      (fun h => hj₂'0 (congrArg Fin.val h).symm) (fun h => hj₁ (congrArg Fin.val h).symm)
    have hπ₂i₁ : π₂ i₁ = i₁ := Equiv.swap_apply_of_ne_of_ne hj₂'i₁.symm hij₁
    let π := π₂ * π₁
    have hπ0 : π 0 = 0 := by simp [π, hπ₁0, hπ₂0]
    have hπi : π i₂ = i₁ := by simp [π, π₁, hπ₂i₁]
    have hπj : π j₂ = j₁ := by simp [π, j₂', π₂]
    rw [← hπi, ← hπj]
    exact hconj π hπ0 i₂ j₂
  rcases hij with hi0 | hj0 | hij_ne
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hi_eq, hj_eq]; exact cofactor_XStar_00 hn
    · rw [hi_eq]; exact hc0j j hj0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hj_eq]; exact cofactor_XStar_00 hn
    · rw [hc_sym, hj_eq]; exact hc0j i hi0
  · by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]; exact hc0j j (fun h => hij_ne (Fin.ext (hi0.trans h.symm)))
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hc_sym, hj_eq]; exact hc0j i hi0
      · -- Row i expansion of per(X*) = a* c_{i,0} + (n - 2) * b* * c_{i,j}
        have hexp := permanent_eq_sum_row_cofactor (XStar n) i
        have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        have hi_mem : i ∈ Finset.univ.erase ⟨0, by omega⟩ :=
          Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Fin.val h), Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hi_mem] at hexp
        have hxi0 : XStar n i ⟨0, by omega⟩ = aStar n := by simp [XStar, brualdiLine, hi0, aLine_tStar hn]
        have hxii : XStar n i i = 0 := by simp [XStar, brualdiLine, hi0]
        have hci0 : cofactor (XStar n) i ⟨0, by omega⟩ = (XStar n).permanent := by
          rw [hc_sym]; exact hc0j i hi0
        have hrest : ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase i,
            XStar n i k * cofactor (XStar n) i k =
            ((n - 2 : ℕ) : ℝ) * bStar n * cofactor (XStar n) i j := by
          have hconst : ∀ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase i,
              XStar n i k * cofactor (XStar n) i k = bStar n * cofactor (XStar n) i j := by
            intro k hk
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            have hk0 : k.val ≠ 0 := fun h => hk2.1 (Fin.ext h)
            have hik : i ≠ k := hk1.1.symm
            have hxik : XStar n i k = bStar n := by
              simp [XStar, brualdiLine, hi0, hk0, hik, bLine_tStar hn]
            have hcik : cofactor (XStar n) i k = cofactor (XStar n) i j :=
              hcij_offdiag i k i j hi0 hk0 hik hi0 hj0 hij_ne
            rw [hxik, hcik]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const,
            Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem h0_mem,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsub : n - 1 - 1 = n - 2 := by omega
          rw [hsub]
          ring
        rw [hxi0, hxii, zero_mul, zero_add, hci0, hrest] at hexp
        have hsum1 : aStar n + ((n - 2 : ℕ) : ℝ) * bStar n = 1 := by
          have hrow := (XStar_isInBrualdiFace hn).1.row_sum i
          rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hi_mem] at hrow
          have hr : ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase i, XStar n i k =
              ((n - 2 : ℕ) : ℝ) * bStar n := by
            have hconst : ∀ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase i,
                XStar n i k = bStar n := fun k hk => by
              have hk1 := Finset.mem_erase.mp hk
              have hk2 := Finset.mem_erase.mp hk1.2
              have hk0 : k.val ≠ 0 := fun h => hk2.1 (Fin.ext h)
              have hik : i ≠ k := hk1.1.symm
              simp [XStar, brualdiLine, hi0, hk0, hik, bLine_tStar hn]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const,
              Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem h0_mem,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              show n - 1 - 1 = n - 2 by omega]
          rw [hxi0, hxii, zero_add, hr] at hrow
          exact hrow
        have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
        have hcoeff_ne : ((n - 2 : ℕ) : ℝ) * bStar n ≠ 0 := (mul_pos hm2_pos hb_pos).ne'
        have hdiff : ((n - 2 : ℕ) : ℝ) * bStar n *
            (cofactor (XStar n) i j - (XStar n).permanent) = 0 := by
          linear_combination -hexp - (XStar n).permanent * hsum1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff_ne)

/-- Exact zero-diagonal cofactor at `XStar n` for any `i ≥ 1` (`c_{ii} < per(X*)`). -/
lemma cofactor_XStar_diag_eq {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : i.val ≠ 0) :
    cofactor (XStar n) i i =
      (bStar n) ^ (n - 3) *
        (tStar n * bStar n * (derangement (n - 2) : ℝ) +
          (aStar n) ^ 2 * (derangement (n - 1) : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cofactor_eq_submatrix_permanent]
  -- Conjugate by swap (1) i? Even easier: show (XStar (m+1)).submatrix i.succAbove i.succAbove = brualdiParam (m-1) t* a* b*
  -- Wait: i.succAbove preserves 0 ONLY when i ≠ 0 (indeed i.val ≠ 0 implies i.succAbove 0 = 0!)
  have hi0 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  subst hm'
  have hsub_eq : (XStar (m' + 1 + 1)).submatrix i.succAbove i.succAbove =
      brualdiParam m' (tStar (m' + 1 + 1)) (aStar (m' + 1 + 1)) (bStar (m' + 1 + 1)) := by
    ext r c
    simp only [Matrix.submatrix_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
      Matrix.of_apply, aLine_tStar hn, bLine_tStar hn]
    have h0 : ∀ x : Fin (m' + 1), i.succAbove x = 0 ↔ x = 0 := by
      have hi_pos : (0 : Fin (m' + 1)).castSucc < i := Fin.pos_of_ne_zero hi0
      have h00 : i.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt i 0 hi_pos
      intro x
      conv_lhs => rw [← h00]
      exact i.succAbove_right_injective.eq_iff
    simp only [h0, i.succAbove_right_injective.eq_iff]
  rw [hsub_eq, brualdiParam_permanent (by omega : 1 ≤ m')]
  have hm'_eq1 : m' + 1 + 1 - 1 = m' + 1 := by omega
  have hm'_eq2 : m' + 1 + 1 - 2 = m' := by omega
  have hm'_eq3 : m' + 1 + 1 - 3 = m' - 1 := by omega
  rw [hm'_eq1, hm'_eq2, hm'_eq3]
  have hrec := derangement_add_prev m' (by omega : 1 ≤ m')
  have hrec_r : (m' : ℝ) * ((derangement (m' - 1) : ℝ) + (derangement m' : ℝ)) =
      (derangement (m' + 1) : ℝ) := by
    exact_mod_cast (by rw [add_comm]; exact hrec)
  rw [show (m' : ℝ) * aStar (m' + 1 + 1) ^ 2 * ((derangement (m' - 1) : ℝ) + (derangement m' : ℝ)) =
      aStar (m' + 1 + 1) ^ 2 * ((m' : ℝ) * ((derangement (m' - 1) : ℝ) + (derangement m' : ℝ))) by ring,
    hrec_r]

/-- **Theorem 1(4):** Strict diagonal cofactor gap `per(X*) - c_{ii}(X*) > 0` for all `n ≥ 4`,
with exact quantitative lower bound `((b*)^(n-3) / D_{n-1}^2) * (n - 2)^2 * d_{n-2}^3`. -/
theorem cofactor_XStar_diag_lt {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : i.val ≠ 0) :
    ((bStar n) ^ (n - 3) / (D_denom (n - 1) : ℝ) ^ 2) *
        ((n - 2 : ℕ) : ℝ) ^ 2 * (derangement (n - 2) : ℝ) ^ 3 ≤
      (XStar n).permanent - cofactor (XStar n) i i ∧
    cofactor (XStar n) i i < (XStar n).permanent := by
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hb_pos : 0 < bStar n := by
    rw [← bLine_tStar hn]
    exact bLine_pos (by omega) (tStar_pos hn).le
  have hD_pos : (0 : ℝ) < D_denom (n - 1) := by exact_mod_cast D_denom_pos (by omega)
  have hdm2_pos : (0 : ℝ) < derangement (n - 2) := by
    exact_mod_cast derangement_pos (n - 2) (by omega)
  have hnm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
  have h_ge : ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ) ≤ (derangement (n - 1) : ℝ) := by
    have hnat := derangement_ge_mul (n - 1) (by omega)
    rw [hsub1] at hnat
    exact_mod_cast hnat
  have h_quad : ((n - 2 : ℕ) : ℝ) ^ 2 * (derangement (n - 2) : ℝ) ^ 2 ≤
      2 * (derangement (n - 1) : ℝ) ^ 2 -
        ((n - 3 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) * (derangement (n - 2) : ℝ) -
        ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ) ^ 2 := by
    have hm1_rel : ((n - 3 : ℕ) : ℝ) + 1 = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 3 + 1 = n - 2)
    have hm_rel : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 2 + 1 = n - 1)
    have hfact :
        (2 * (derangement (n - 1) : ℝ) ^ 2 -
          ((n - 3 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) * (derangement (n - 2) : ℝ) -
          ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ) ^ 2) -
          ((n - 2 : ℕ) : ℝ) ^ 2 * (derangement (n - 2) : ℝ) ^ 2 =
        ((derangement (n - 1) : ℝ) - ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ)) *
          (2 * (derangement (n - 1) : ℝ) + ((n - 1 : ℕ) : ℝ) * (derangement (n - 2) : ℝ)) := by
      rw [← hm_rel, ← hm1_rel]
      ring
    have h1 : 0 ≤ (derangement (n - 1) : ℝ) - ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ) := by
      linarith
    have h2 : 0 ≤ 2 * (derangement (n - 1) : ℝ) + ((n - 1 : ℕ) : ℝ) * (derangement (n - 2) : ℝ) := by
      positivity
    linarith [mul_nonneg h1 h2]
  have h_id : (XStar n).permanent - cofactor (XStar n) i i =
      ((bStar n) ^ (n - 3) / (D_denom (n - 1) : ℝ) ^ 2) * (derangement (n - 2) : ℝ) *
        (2 * (derangement (n - 1) : ℝ) ^ 2 -
          ((n - 3 : ℕ) : ℝ) * (derangement (n - 1) : ℝ) * (derangement (n - 2) : ℝ) -
          ((n - 2 : ℕ) : ℝ) * (derangement (n - 2) : ℝ) ^ 2) := by
    rw [XStar_permanent_eq hn, cofactor_XStar_diag_eq hn i hi]
    have hpow : (bStar n) ^ (n - 1) = (bStar n) ^ (n - 3) * (bStar n) ^ 2 := by
      rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
    rw [hpow]
    have hD_ne : (D_denom (n - 1) : ℝ) ≠ 0 := hD_pos.ne'
    have hm_rel : ((n - 3 : ℕ) : ℝ) + 1 = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 3 + 1 = n - 2)
    unfold tStar tStarQ aStar aStarQ bStar bStarQ D_denom
    unfold D_denom at hD_ne
    rw [hsub1] at hD_ne ⊢
    push_cast at hD_ne ⊢
    field_simp [hD_ne]
    rw [← hm_rel]
    ring
  have hlb : ((bStar n) ^ (n - 3) / (D_denom (n - 1) : ℝ) ^ 2) *
      ((n - 2 : ℕ) : ℝ) ^ 2 * (derangement (n - 2) : ℝ) ^ 3 ≤
      (XStar n).permanent - cofactor (XStar n) i i := by
    rw [h_id]
    have hpre : 0 ≤ ((bStar n) ^ (n - 3) / (D_denom (n - 1) : ℝ) ^ 2) * (derangement (n - 2) : ℝ) := by
      positivity
    have := mul_le_mul_of_nonneg_left h_quad hpre
    linarith
  have hpos_lb : 0 < ((bStar n) ^ (n - 3) / (D_denom (n - 1) : ℝ) ^ 2) *
      ((n - 2 : ℕ) : ℝ) ^ 2 * (derangement (n - 2) : ℝ) ^ 3 := by positivity
  exact ⟨hlb, by linarith⟩

end MincProblem14
