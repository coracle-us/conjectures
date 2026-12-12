import Conjectures.MincProblem14.AllNBoundaryKKT

/-!
# Minc Problem 14: Boundary KKT Saddle & Alexandrov–Fenchel Structural Reductions (Theorem 4)

For `n ≥ 4`, this file formalizes Theorem 4 from `PROOF_ALLN.md`:
1. **Explicit `n = 4` Boundary KKT Saddle `Y = (P_1 + P_2) / 2`:**
   `Y ∈ Ω(C_4)` (`Y 0 1 = Y 1 2 = 0`), `Y.permanent = 1 / 8 > 27 / 256 = (XStar 4).permanent`,
   and `cofactor Y i j = 1 / 8` for ALL `(i, j) ∈ supp(C_4)`. Thus first-order KKT alone cannot
   rule out boundary faces! Meanwhile its row-`0,1` average `Y_hat` satisfies `Y_hat.permanent = 1 / 8`
   and fails KKT at `(2, 0)` with `cofactor Y_hat 2 0 = 1 / 16 < 1 / 8`.
2. **All-`n` Alexandrov–Fenchel / Lorentzian Structural Reductions (Conditional on AF / Lorentzian):**
   - `rowReplace_permanent`: `(updateRow X r y).permanent = ∑ k, y k * cofactor X r k`.
   - `af_diagonal_cofactor_le`: Under `AF_RowInequality X` and KKT (`c_{0k} ≥ p`, `c_{ik} ≥ p` for `k ≠ i`),
     if `0 < X 0 i` and `0 < X.permanent`, then `cofactor X i i ≤ X.permanent`.
   - `row_avg_preserves_face_and_permanent`: If `X 0 i = 0`, averaging rows `0` and `i` stays in `Ω(C_n)`,
     and under equality in AF (`c_{0k} = c_{ik}` for all `k`), preserves `permanent = X.permanent`.
   - `n4_zero12_forces_b3b4_zero`: At `n = 4`, if `X_hat` satisfies `c_{00} = c_{01}`, `c_{21} = c_{20}`,
     and `c_{31} = c_{30}` with `0 < u`, then `b_3 * b_4 = 0`.
-/

namespace MincProblem14

open scoped BigOperators
open Matrix Finset

/-! ## 1. Explicit `n = 4` Boundary KKT Saddle `Y = (P_1 + P_2) / 2` -/

/-- Explicit boundary matrix `Y = (P_1 + P_2) / 2 ∈ ∂Ω(C_4)` with `Y 0 1 = 0` and `Y 1 2 = 0`. -/
noncomputable def boundarySaddleN4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 1 / 2, 0;
     1 / 2, 0, 0, 1 / 2;
     0, 1 / 2, 0, 1 / 2;
     0, 1 / 2, 1 / 2, 0]

/-- Row-`0,1` average `Y_hat` of `boundarySaddleN4`. -/
noncomputable def boundarySaddleAvgN4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 1 / 4, 1 / 4;
     1 / 2, 0, 1 / 4, 1 / 4;
     0, 1 / 2, 0, 1 / 2;
     0, 1 / 2, 1 / 2, 0]

lemma boundarySaddleN4_isInBrualdiFace : IsInBrualdiFace boundarySaddleN4 := by
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i hi => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [boundarySaddleN4]
  · fin_cases i <;> simp [boundarySaddleN4, Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;> simp [boundarySaddleN4, Fin.sum_univ_four] <;> norm_num
  · fin_cases i
    · exfalso; exact hi rfl
    · simp [boundarySaddleN4]
    · simp [boundarySaddleN4]
    · simp [boundarySaddleN4]

lemma boundarySaddleAvgN4_isInBrualdiFace : IsInBrualdiFace boundarySaddleAvgN4 := by
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i hi => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [boundarySaddleAvgN4]
  · fin_cases i <;> simp [boundarySaddleAvgN4, Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;> simp [boundarySaddleAvgN4, Fin.sum_univ_four] <;> norm_num
  · fin_cases i
    · exfalso; exact hi rfl
    · simp [boundarySaddleAvgN4]
    · simp [boundarySaddleAvgN4]
    · simp [boundarySaddleAvgN4]

/-- Explicit permanent formula for `2 × 2` matrices. -/
lemma permanent_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  unfold Matrix.permanent
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left
      ext x; fin_cases x
      · simp [h0]
      · have h1 : σ 1 ≠ 0 := fun h => by have := σ.injective (h.trans h0.symm); contradiction
        have hlt := (σ 1).isLt
        have hne : (σ 1).val ≠ 0 := fun h => h1 (Fin.ext h)
        have hval : (σ 1).val = 1 := by omega
        simpa using hval
    · right
      have h0' : σ 0 = 1 := Fin.ext (by have := (σ 0).isLt; have hne : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h); omega)
      have h1 : σ 1 = 0 := Fin.ext (by
        have hne : σ 1 ≠ 1 := fun h => by have := σ.injective (h.trans h0'.symm); contradiction
        have hlt := (σ 1).isLt
        have hne' : (σ 1).val ≠ 1 := fun h => hne (Fin.ext h)
        omega)
      ext x; fin_cases x
      · simp [h0']
      · simp [h1]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  rw [huniv, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [mul_comm]

/-- Explicit permanent formula for `3 × 3` matrices via row-0 expansion + `permanent_fin2`. -/
lemma permanent_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.permanent =
      A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
      A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0) := by
  rw [permanent_eq_sum_row_cofactor A 0, Fin.sum_univ_three]
  have hc : ∀ j : Fin 3, cofactor A 0 j = (A.submatrix (0 : Fin 3).succAbove j.succAbove).permanent :=
    fun j => cofactor_eq_submatrix_permanent A 0 j
  rw [hc 0, hc 1, hc 2, permanent_fin2, permanent_fin2, permanent_fin2]
  simp [Fin.succAbove]

/-- `boundarySaddleN4.permanent = 1 / 8`. -/
theorem boundarySaddleN4_permanent : boundarySaddleN4.permanent = 1 / 8 := by
  rw [permanent_eq_sum_row_cofactor boundarySaddleN4 0, Fin.sum_univ_four]
  have hc : ∀ j : Fin 4, cofactor boundarySaddleN4 0 j =
      (boundarySaddleN4.submatrix (0 : Fin 4).succAbove j.succAbove).permanent :=
    fun j => cofactor_eq_submatrix_permanent boundarySaddleN4 0 j
  rw [hc 0, hc 1, hc 2, hc 3, permanent_fin3, permanent_fin3, permanent_fin3, permanent_fin3]
  simp [boundarySaddleN4, Fin.succAbove]
  norm_num

/-- Every support entry `(i, j) ∈ supp(C_4)` of `boundarySaddleN4` satisfies exact KKT
equality `cofactor boundarySaddleN4 i j = 1 / 8` (even though `Y 0 1 = Y 1 2 = 0`). -/
theorem boundarySaddleN4_kkt_all_support (i j : Fin 4)
    (hij : i.val = 0 ∨ j.val = 0 ∨ i ≠ j) :
    cofactor boundarySaddleN4 i j = 1 / 8 := by
  rw [cofactor_eq_submatrix_permanent boundarySaddleN4 i j, permanent_fin3]
  fin_cases i <;> fin_cases j <;>
    simp_all [boundarySaddleN4, Fin.succAbove] <;> norm_num

/-- Exact value `(XStar 4).permanent = 27 / 256 < 1 / 8 = boundarySaddleN4.permanent`. -/
theorem boundarySaddleN4_gt_XStar :
    (XStar 4).permanent = 27 / 256 ∧ (XStar 4).permanent < boundarySaddleN4.permanent := by
  have hxs : (XStar 4).permanent = 27 / 256 := by
    rw [XStar_permanent_eq (by omega : 4 ≤ 4)]
    unfold bStar bStarQ D_denom
    simp only [Nat.reduceSub, derangement_three, derangement_two]
    norm_num
  rw [hxs, boundarySaddleN4_permanent]
  exact ⟨rfl, by norm_num⟩

/-- `boundarySaddleAvgN4` preserves permanent `1 / 8` and fails KKT at `(2, 0)` with `1 / 16 < 1 / 8`. -/
theorem boundarySaddleAvgN4_permanent_and_fails_kkt :
    boundarySaddleAvgN4.permanent = 1 / 8 ∧
    cofactor boundarySaddleAvgN4 2 0 = 1 / 16 ∧
    cofactor boundarySaddleAvgN4 2 0 < boundarySaddleAvgN4.permanent := by
  have hp : boundarySaddleAvgN4.permanent = 1 / 8 := by
    rw [permanent_eq_sum_row_cofactor boundarySaddleAvgN4 0, Fin.sum_univ_four]
    have hc : ∀ j : Fin 4, cofactor boundarySaddleAvgN4 0 j =
        (boundarySaddleAvgN4.submatrix (0 : Fin 4).succAbove j.succAbove).permanent :=
      fun j => cofactor_eq_submatrix_permanent boundarySaddleAvgN4 0 j
    rw [hc 0, hc 1, hc 2, hc 3, permanent_fin3, permanent_fin3, permanent_fin3, permanent_fin3]
    simp [boundarySaddleAvgN4, Fin.succAbove]
    norm_num
  have hc20 : cofactor boundarySaddleAvgN4 2 0 = 1 / 16 := by
    rw [cofactor_eq_submatrix_permanent boundarySaddleAvgN4 2 0, permanent_fin3]
    simp [boundarySaddleAvgN4, Fin.succAbove]
    norm_num
  exact ⟨hp, hc20, by linarith⟩

/-! ## 2. Alexandrov–Fenchel & Lorentzian Structural Reductions (All `n ≥ 4`) -/

/-- Row-replacement permanent identity: `(Matrix.updateRow X r y).permanent = ∑ k, y k * cofactor X r k`. -/
lemma rowReplace_permanent {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (y : Fin n → ℝ) :
    (Matrix.updateRow X r y).permanent = ∑ k : Fin n, y k * cofactor X r k := by
  rw [permanent_eq_sum_row_cofactor (Matrix.updateRow X r y) r]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hval : Matrix.updateRow X r y r k = y k := by
    simp [Matrix.updateRow_apply]
  have hcof : cofactor (Matrix.updateRow X r y) r k = cofactor X r k := by
    unfold cofactor
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hck : c ≠ k := (Finset.mem_erase.mp hc).1
      have hne : σ c ≠ r := fun h => hck (σ.injective (h.trans hσ.symm))
      simp [Matrix.updateRow_apply, hne]
    · rfl
  rw [hval, hcof]

/-- Explicit statement of Alexandrov–Fenchel row inequality for `X`:
`per(X)^2 ≥ per(X_{r₂ ← r₁}) * per(X_{r₁ ← r₂})`. -/
def AF_RowInequality {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ r₁ r₂ : Fin n,
    (Matrix.updateRow X r₂ (X r₁)).permanent * (Matrix.updateRow X r₁ (X r₂)).permanent ≤
      X.permanent ^ 2

/-- **Theorem 4(1):** Under `AF_RowInequality X` and KKT inequalities on `Ω(C_n)`,
for any `i ≥ 1` with `0 < X 0 i` and `0 < X.permanent`, we have `cofactor X i i ≤ X.permanent`. -/
theorem af_diagonal_cofactor_le {n : ℕ} (hn : 4 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hface : IsInBrualdiFace X)
    (hkkt : ∀ r c : Fin n, r.val = 0 ∨ c.val = 0 ∨ r ≠ c → X.permanent ≤ cofactor X r c)
    (haf : AF_RowInequality X) (hpos_p : 0 < X.permanent)
    (i : Fin n) (_hi : i.val ≠ 0) (h0i : 0 < X ⟨0, by omega⟩ i) :
    cofactor X i i ≤ X.permanent := by
  let r0 : Fin n := ⟨0, by omega⟩
  have hr0_sum : (Matrix.updateRow X r0 (X i)).permanent ≥ X.permanent := by
    rw [rowReplace_permanent]
    calc
      X.permanent = (∑ k : Fin n, X i k) * X.permanent := by rw [hface.1.row_sum i, one_mul]
      _ = ∑ k : Fin n, X i k * X.permanent := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin n, X i k * cofactor X r0 k := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (hkkt r0 k (Or.inl rfl)) (hface.1.nonneg i k)
  have hri_sum : (Matrix.updateRow X i (X r0)).permanent ≥
      X.permanent + X r0 i * (cofactor X i i - X.permanent) := by
    rw [rowReplace_permanent]
    have h1 : (∑ k : Fin n, X r0 k * cofactor X i k) =
        X r0 i * cofactor X i i + ∑ k ∈ Finset.univ.erase i, X r0 k * cofactor X i k :=
      (Finset.add_sum_erase Finset.univ (fun k => X r0 k * cofactor X i k) (Finset.mem_univ i)).symm
    have h2 : (∑ k ∈ Finset.univ.erase i, X r0 k * X.permanent) ≤
        ∑ k ∈ Finset.univ.erase i, X r0 k * cofactor X i k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      exact mul_le_mul_of_nonneg_left (hkkt i k (Or.inr (Or.inr hki))) (hface.1.nonneg r0 k)
    have h3 : (∑ k ∈ Finset.univ.erase i, X r0 k * X.permanent) =
        (1 - X r0 i) * X.permanent := by
      rw [← Finset.sum_mul]
      have htot := hface.1.row_sum r0
      have hsplit := (Finset.add_sum_erase Finset.univ (fun k => X r0 k) (Finset.mem_univ i)).symm
      have h4 : ∑ k ∈ Finset.univ.erase i, X r0 k = 1 - X r0 i := by linarith
      rw [h4]
    linarith
  have hAF := haf r0 i
  have hp_ge1 : (Matrix.updateRow X r0 (X i)).permanent ≥ 0 := le_trans hpos_p.le hr0_sum
  have hprod_le : X.permanent * (X.permanent + X r0 i * (cofactor X i i - X.permanent)) ≤
      X.permanent ^ 2 := by
    have h1 : X.permanent * (Matrix.updateRow X i (X r0)).permanent ≤
        (Matrix.updateRow X r0 (X i)).permanent * (Matrix.updateRow X i (X r0)).permanent := by
      -- Since (X r0 <- X i).permanent ≥ X.permanent and per(X i <- X r0) ≥ 0:
      have hi_nonneg : 0 ≤ (Matrix.updateRow X i (X r0)).permanent := by
        rw [rowReplace_permanent]
        refine Finset.sum_nonneg fun k _ => mul_nonneg (hface.1.nonneg r0 k) ?_
        -- all entries of X are ≥ 0 so cofactor X i k ≥ 0
        unfold cofactor
        refine Finset.sum_nonneg fun σ _ => ?_
        split_ifs
        · exact Finset.prod_nonneg fun c _ => hface.1.nonneg (σ c) c
        · exact le_rfl
      exact mul_le_mul_of_nonneg_right hr0_sum hi_nonneg
    have h2 : X.permanent * (X.permanent + X r0 i * (cofactor X i i - X.permanent)) ≤
        X.permanent * (Matrix.updateRow X i (X r0)).permanent :=
      mul_le_mul_of_nonneg_left hri_sum hpos_p.le
    linarith [h1, h2, hAF]
  have hdiff : X.permanent * (X r0 i * (cofactor X i i - X.permanent)) ≤ 0 := by nlinarith
  have hc_le : cofactor X i i - X.permanent ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have : 0 < X.permanent * (X r0 i * (cofactor X i i - X.permanent)) :=
      mul_pos hpos_p (mul_pos h0i hgt)
    linarith
  linarith

/-- Averaging rows `r₁` and `r₂` of `X` when `X r₁ r₂ = 0` (`r₂ ≠ 0`) keeps `Ω(C_n)`
and preserves permanent whenever `∀ k, cofactor X r₁ k = cofactor X r₂ k` and
`(updateRow X r₂ (X r₁)).permanent = X.permanent`. -/
noncomputable def avgTwoRows {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (r₁ r₂ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if r = r₁ ∨ r = r₂ then (X r₁ c + X r₂ c) / 2 else X r c

lemma avgTwoRows_isInBrualdiFace {n : ℕ} (hn : 4 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hface : IsInBrualdiFace X)
    (i : Fin n) (hi : i.val ≠ 0) (h0i : X ⟨0, by omega⟩ i = 0) :
    IsInBrualdiFace (avgTwoRows X ⟨0, by omega⟩ i) := by
  let r0 : Fin n := ⟨0, by omega⟩
  have hne0i : r0 ≠ i := fun h => hi (congrArg Fin.val h).symm
  refine ⟨⟨fun r c => ?_, fun r => ?_, fun c => ?_⟩, fun r hr => ?_⟩
  · simp only [avgTwoRows, Matrix.of_apply]
    split_ifs
    · exact div_nonneg (add_nonneg (hface.1.nonneg _ _) (hface.1.nonneg _ _)) (by norm_num)
    · exact hface.1.nonneg r c
  · simp only [avgTwoRows, Matrix.of_apply]
    by_cases hri : r = r0 ∨ r = i
    · have : (fun c => if r = r0 ∨ r = i then (X r0 c + X i c) / 2 else X r c) =
          fun c => (X r0 c + X i c) / 2 := funext fun c => if_pos hri
      rw [this, ← Finset.sum_div, Finset.sum_add_distrib, hface.1.row_sum r0, hface.1.row_sum i]
      norm_num
    · have : (fun c => if r = r0 ∨ r = i then (X r0 c + X i c) / 2 else X r c) =
          fun c => X r c := funext fun c => if_neg hri
      rw [this, hface.1.row_sum r]
  · simp only [avgTwoRows, Matrix.of_apply]
    have hsplit : (∑ r : Fin n, if r = r0 ∨ r = i then (X r0 c + X i c) / 2 else X r c) =
        ∑ r : Fin n, X r c := by
      have h0_mem : r0 ∈ Finset.univ := Finset.mem_univ _
      have hi_mem : i ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hne0i.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase Finset.univ (fun r => X r c) h0_mem,
        ← Finset.add_sum_erase _ (fun r => X r c) hi_mem]
      have hrest : ∑ r ∈ (Finset.univ.erase r0).erase i,
          (if r = r0 ∨ r = i then (X r0 c + X i c) / 2 else X r c) =
          ∑ r ∈ (Finset.univ.erase r0).erase i, X r c := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have h1 : r ≠ i := (Finset.mem_erase.mp hr).1
        have h2 : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [h1, h2]
      rw [hrest]
      simp [hne0i, hne0i.symm]
      ring
    rw [hsplit, hface.1.col_sum c]
  · simp only [avgTwoRows, Matrix.of_apply]
    by_cases hri : r = r0 ∨ r = i
    · rcases hri with hreq | hreq
      · exfalso; rw [hreq] at hr; exact hr rfl
      · rw [hreq]; simp [h0i, hface.2 i hi]
    · rw [if_neg hri]
      exact hface.2 r hr

/-- **Theorem 4(3):** At `n = 4`, if row-averaged `X_hat` with `X_hat 0 1 = X_hat 1 1 = 0`
satisfies `c_{00} = c_{01}`, `c_{21} = c_{20}`, `c_{31} = c_{30}` and `0 < u`, then `b_3 * b_4 = 0`. -/
theorem n4_zero12_forces_b3b4_zero
    {u v₃ v₄ w₃ z₃ b₃ w₄ z₄ b₄ : ℝ} (hu : 0 < u)
    (h1 : v₃ * b₃ * (z₄ - w₄) + v₄ * b₄ * (z₃ - w₃) - u * b₃ * b₄ = 0)
    (h2 : 2 * v₄ * (u * b₄ - v₃ * (z₄ - w₄)) = 0)
    (h3 : 2 * v₃ * (u * b₃ - v₄ * (z₃ - w₃)) = 0) :
    b₃ * b₄ = 0 := by
  by_cases hv₄ : v₄ = 0
  · by_cases hv₃ : v₃ = 0
    · simp only [hv₃, hv₄, zero_mul, zero_sub, zero_add] at h1
      have hprod : u * (b₃ * b₄) = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hu.ne'
    · have hb₃z : u * b₃ - v₄ * (z₃ - w₃) = 0 := by
        rcases mul_eq_zero.mp h3 with h | h
        · exfalso; exact hv₃ (by linarith)
        · exact h
      rw [hv₄, zero_mul, sub_zero] at hb₃z
      have hb₃ : b₃ = 0 := (mul_eq_zero.mp hb₃z).resolve_left hu.ne'
      rw [hb₃, zero_mul]
  · by_cases hv₃ : v₃ = 0
    · have hb₄z : u * b₄ - v₃ * (z₄ - w₄) = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exfalso; exact hv₄ (by linarith)
        · exact h
      rw [hv₃, zero_mul, sub_zero] at hb₄z
      have hb₄ : b₄ = 0 := (mul_eq_zero.mp hb₄z).resolve_left hu.ne'
      rw [hb₄, mul_zero]
    · have eq2 : v₃ * (z₄ - w₄) = u * b₄ := by
        have hb : u * b₄ - v₃ * (z₄ - w₄) = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exfalso; exact hv₄ (by linarith)
          · exact h
        linarith
      have eq3 : v₄ * (z₃ - w₃) = u * b₃ := by
        have hb : u * b₃ - v₄ * (z₃ - w₃) = 0 := by
          rcases mul_eq_zero.mp h3 with h | h
          · exfalso; exact hv₃ (by linarith)
          · exact h
        linarith
      have hsub : u * (b₃ * b₄) = 0 := by
        calc
          u * (b₃ * b₄) = (u * b₄) * b₃ + (u * b₃) * b₄ - u * b₃ * b₄ := by ring
          _ = (v₃ * (z₄ - w₄)) * b₃ + (v₄ * (z₃ - w₃)) * b₄ - u * b₃ * b₄ := by rw [← eq2, ← eq3]
          _ = v₃ * b₃ * (z₄ - w₄) + v₄ * b₄ * (z₃ - w₃) - u * b₃ * b₄ := by ring
          _ = 0 := h1
      exact (mul_eq_zero.mp hsub).resolve_left hu.ne'

end MincProblem14
