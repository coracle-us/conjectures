import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Structural
import Conjectures.GyiresConjecture20.UniformId
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20: Submatrix Permanent Engine (Lemmas L6–L9)

This file establishes the zero-measure-theory finite-algebraic engine powering Theorem T5:
1. Submatrix permanent sums `T_k(M)` and exact expansion
   `Φ(J_n + M) = ∑ k ∈ range (n + 1), c_{n,k} T_k(M)`.
2. Generalized Cauchy–Binet / algebraic Wick identity
   `T_k(A * Bᵀ) = ∑ c ∈ profilesK n k, c! * g_c(A) * g_c(B)` and Cauchy–Schwarz
   `T_k(A * Bᵀ)^2 ≤ T_k(A * Aᵀ) * T_k(B * Bᵀ)`.
3. Discrete `(k + 1)`-torus Fourier orthogonality, Newton identities for `e_2, e_3, e_4`,
   and **Lemma L6** exact closed forms for `T_2(X), T_3(X), T_4(X)` + bounds `|T_3| ≤ (2/3) ρ^3`,
   `T_4 ≥ -(3/2) ρ^4`.
4. **Lemma L7** (Discrete Parseval–Jensen PSD bound):
   for every symmetric PSD `H ⪰ 0` with `H 1 = 0`,
   `T_k(H) ≤ (e / k)^k * k! * (tr H)^k ≤ e * √k * (tr H)^k`.
5. **Lemma L8**: `1 ≤ c_{n,k} ≤ e^k` for `1 ≤ k ≤ n`.
6. **Lemma L9**: Generating-function bound `c_{n,k} * T_k(I_n - J_n) ≤ (4 * e^(3/4) * n / k)^(k/2)`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-! ## Section 1: `c_nk`, `T_k`, and Expansion of `Φ(J_n + M)` -/

/-- Expansion coefficient `c_{n,k} = n^k * (n - k)! / n!`. -/
noncomputable def c_nk (n k : ℕ) : ℝ :=
  (n : ℝ) ^ k * ((n - k).factorial : ℝ) / (n.factorial : ℝ)

/-- Sum of all `k × k` submatrix permanents `T_k(M) = ∑_{|I|=|J|=k} per(M[I, J])`. -/
noncomputable def T_k {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ e : {x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J},
        ∏ x : {x : Fin n // x ∈ I}, M x.1 (e x).1

lemma c_nk_zero (n : ℕ) : c_nk n 0 = 1 := by
  unfold c_nk
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [hfac]

lemma c_nk_one {n : ℕ} (hn : 0 < n) : c_nk n 1 = 1 := by
  unfold c_nk
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred hn.ne'
    exact_mod_cast h.symm
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [pow_one, ← hfac, div_self hne]

lemma c_nk_two {n : ℕ} (hn : 2 ≤ n) : c_nk n 2 = (n : ℝ) / ((n : ℝ) - 1) := by
  unfold c_nk
  have h1 : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have ha := Nat.mul_factorial_pred (show n ≠ 0 by omega)
    have hb := Nat.mul_factorial_pred (show n - 1 ≠ 0 by omega)
    have hc : n - 1 - 1 = n - 2 := by omega
    rw [hc] at hb
    rw [← ha, ← hb]; ring
  have h1R : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1, Nat.cast_mul, Nat.cast_mul, hcast]
  have hfac2 : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h1R]
  field_simp [hfac2, hn0, hn1]

lemma c_nk_three {n : ℕ} (hn : 3 ≤ n) :
    c_nk n 3 = (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  unfold c_nk
  have h1 : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
    have ha := Nat.mul_factorial_pred (show n ≠ 0 by omega)
    have hb := Nat.mul_factorial_pred (show n - 1 ≠ 0 by omega)
    have hc := Nat.mul_factorial_pred (show n - 2 ≠ 0 by omega)
    have h12 : n - 1 - 1 = n - 2 := by omega
    have h23 : n - 2 - 1 = n - 3 := by omega
    rw [h12] at hb; rw [h23] at hc
    rw [← ha, ← hb, ← hc]; ring
  have h1R : (n.factorial : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) := by
    have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc1, hc2]
  have hfac3 : ((n - 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h1R]
  field_simp [hfac3, hn0, hn1, hn2]

lemma c_nk_four {n : ℕ} (hn : 4 ≤ n) :
    c_nk n 4 = (n : ℝ) ^ 3 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  unfold c_nk
  have h1 : n.factorial = n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by
    have ha := Nat.mul_factorial_pred (show n ≠ 0 by omega)
    have hb := Nat.mul_factorial_pred (show n - 1 ≠ 0 by omega)
    have hc := Nat.mul_factorial_pred (show n - 2 ≠ 0 by omega)
    have hd := Nat.mul_factorial_pred (show n - 3 ≠ 0 by omega)
    have h12 : n - 1 - 1 = n - 2 := by omega
    have h23 : n - 2 - 1 = n - 3 := by omega
    have h34 : n - 3 - 1 = n - 4 := by omega
    rw [h12] at hb; rw [h23] at hc; rw [h34] at hd
    rw [← ha, ← hb, ← hc, ← hd]; ring
  have h1R : (n.factorial : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n - 4).factorial : ℝ) := by
    have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hc3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc1, hc2, hc3]
  have hfac4 : ((n - 4).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h1R]
  field_simp [hfac4, hn0, hn1, hn2, hn3]

lemma T_k_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : T_k M 0 = 1 := by
  unfold T_k
  simp only [Finset.powersetCard_zero, Finset.sum_singleton]
  simp

lemma T_k_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    T_k M 1 = ∑ i : Fin n, ∑ j : Fin n, M i j := by
  classical
  unfold T_k
  rw [Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  let e0 : {x : Fin n // x ∈ ({i} : Finset (Fin n))} ≃ {y : Fin n // y ∈ ({j} : Finset (Fin n))} :=
    { toFun := fun _ => ⟨j, Finset.mem_singleton_self j⟩
      invFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_singleton.mp hy).symm }
  have huniq : ∀ e : {x : Fin n // x ∈ ({i} : Finset (Fin n))} ≃
      {y : Fin n // y ∈ ({j} : Finset (Fin n))}, e = e0 := by
    intro e
    exact Equiv.ext fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp (e ⟨x, hx⟩).2)
  have hsum :
      ∑ e : {x : Fin n // x ∈ ({i} : Finset (Fin n))} ≃ {y : Fin n // y ∈ ({j} : Finset (Fin n))},
        ∏ x : {x : Fin n // x ∈ ({i} : Finset (Fin n))}, M x.1 (e x).1 =
      ∏ x : {x : Fin n // x ∈ ({i} : Finset (Fin n))}, M x.1 (e0 x).1 :=
    Finset.sum_eq_single e0 (fun e _ he => (he (huniq e)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)
  refine hsum.trans ?_
  exact Finset.prod_eq_single
    (⟨i, Finset.mem_singleton_self i⟩ : {x : Fin n // x ∈ ({i} : Finset (Fin n))})
    (fun ⟨x, hx⟩ _ hne => (hne (Subtype.ext (Finset.mem_singleton.mp hx))).elim)
    (fun h => (h (Finset.mem_univ _)).elim)

lemma T_k_smul {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    T_k (r • M) k = r ^ k * T_k M k := by
  unfold T_k
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, hIcard]

/-- Exact expansion `Φ(J_n + M) = ∑ k ∈ range (n + 1), c_{n,k} * T_k(M)`. -/
theorem Phi_J_mat_add {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Phi (J_mat n + M) = ∑ k ∈ Finset.range (n + 1), c_nk n k * T_k M k := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  -- Step 1: Expand `per(J_n + M) = ∑ I, (1/n)^(n - |I|) * ∑ σ, ∏ i ∈ I, M i (σ i)`.
  have hper :
      (J_mat n + M).permanent =
      ∑ I : Finset (Fin n),
        ((1 / (n : ℝ)) ^ (n - I.card)) *
          ∑ σ : Equiv.Perm (Fin n), ∏ i ∈ I, M i (σ i) := by
    rw [permanent_eq_sum_row]
    have hprod (σ : Equiv.Perm (Fin n)) :
        ∏ i : Fin n, (J_mat n + M) i (σ i) =
        ∑ I : Finset (Fin n),
          (∏ i ∈ I, M i (σ i)) * (1 / (n : ℝ)) ^ (n - I.card) := by
      have hcomm : ∏ i : Fin n, (J_mat n + M) i (σ i) =
          ∏ i ∈ (Finset.univ : Finset (Fin n)), (M i (σ i) + 1 / (n : ℝ)) :=
        Finset.prod_congr rfl fun i _ => by simp [J_mat_apply, add_comm]
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [Finset.card_sdiff, Finset.inter_univ]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => mul_comm _ _
  -- Step 2: For each `I`, partition `σ` by `J = I.image σ`.
  have hinner (I : Finset (Fin n)) :
      ∑ σ : Equiv.Perm (Fin n), ∏ i ∈ I, M i (σ i) =
      ((n - I.card).factorial : ℝ) *
        ∑ J ∈ Finset.powersetCard I.card (Finset.univ : Finset (Fin n)),
          ∑ e : {x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J},
            ∏ x : {x : Fin n // x ∈ I}, M x.1 (e x).1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.powersetCard I.card (Finset.univ : Finset (Fin n)))
      (g := fun σ : Equiv.Perm (Fin n) => I.image σ)
      (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_image_of_injective I σ.injective⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJcard : J.card = I.card := (Finset.mem_powersetCard.mp hJ).2
    let ePerm :
        {σ : Equiv.Perm (Fin n) // I.image σ = J} ≃
        (({x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J}) ×
         ({x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ J})) :=
      { toFun := fun ⟨σ, hσ⟩ =>
          ({ toFun := fun ⟨x, hx⟩ => ⟨σ x, hσ ▸ Finset.mem_image_of_mem σ hx⟩
             invFun := fun ⟨y, hy⟩ =>
               ⟨σ.symm y, by
                 have hy' : y ∈ I.image σ := hσ.symm ▸ hy
                 rcases Finset.mem_image.mp hy' with ⟨x, hxI, hxσ⟩
                 have : σ.symm y = x := by rw [← hxσ, Equiv.symm_apply_apply]
                 exact this ▸ hxI⟩
             left_inv := fun ⟨x, _⟩ => Subtype.ext (Equiv.symm_apply_apply σ x)
             right_inv := fun ⟨y, _⟩ => Subtype.ext (Equiv.apply_symm_apply σ y) },
           { toFun := fun ⟨x, hx⟩ =>
               ⟨σ x, fun hmem => hx (by
                 have hmem' : σ x ∈ I.image σ := hσ.symm ▸ hmem
                 rcases Finset.mem_image.mp hmem' with ⟨x', hx'I, hx'σ⟩
                 exact (σ.injective hx'σ) ▸ hx'I)⟩
             invFun := fun ⟨y, hy⟩ =>
               ⟨σ.symm y, fun hmem => hy (by
                 rw [← hσ]
                 exact Finset.mem_image.mpr ⟨σ.symm y, hmem, Equiv.apply_symm_apply σ y⟩)⟩
             left_inv := fun ⟨x, _⟩ => Subtype.ext (Equiv.symm_apply_apply σ x)
             right_inv := fun ⟨y, _⟩ => Subtype.ext (Equiv.apply_symm_apply σ y) })
        invFun := fun ⟨e₁, e₂⟩ =>
          ⟨{ toFun := fun x => if hx : x ∈ I then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
             invFun := fun y => if hy : y ∈ J then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
             left_inv := fun x => by
               by_cases hx : x ∈ I
               · simp only [dif_pos hx, dif_pos (e₁ ⟨x, hx⟩).2]
                 exact congr_arg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
               · simp only [dif_neg hx, dif_neg (e₂ ⟨x, hx⟩).2]
                 exact congr_arg Subtype.val (e₂.symm_apply_apply ⟨x, hx⟩)
             right_inv := fun y => by
               by_cases hy : y ∈ J
               · simp only [dif_pos hy, dif_pos (e₁.symm ⟨y, hy⟩).2]
                 exact congr_arg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
               · simp only [dif_neg hy, dif_neg (e₂.symm ⟨y, hy⟩).2]
                 exact congr_arg Subtype.val (e₂.apply_symm_apply ⟨y, hy⟩) },
           by
             ext y
             simp only [Finset.mem_image, Equiv.coe_fn_mk]
             constructor
             · rintro ⟨x, hx, rfl⟩
               rw [dif_pos hx]; exact (e₁ ⟨x, hx⟩).2
             · intro hy
               refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
               rw [dif_pos (e₁.symm ⟨y, hy⟩).2]
               exact congr_arg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext; ext x
          by_cases hx : x ∈ I <;> simp
        right_inv := fun ⟨e₁, e₂⟩ => by
          refine Prod.ext ?_ ?_
          · ext ⟨x, hx⟩; simp
          · ext ⟨x, hx⟩; simp [hx] }
    have hcomp_card :
        Fintype.card ({x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ J}) = (n - I.card).factorial := by
      have hc1 : Fintype.card {x : Fin n // x ∉ I} = n - I.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have hc2 : Fintype.card {y : Fin n // y ∉ J} = n - I.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJcard]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (hc1.trans hc2.symm)), hc1]
    calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.image σ = J),
            ∏ i ∈ I, M i (σ i)
        = ∑ p : {σ : Equiv.Perm (Fin n) //
              σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.image σ = J)},
            ∏ i ∈ I, M i (p.1 i) :=
          (Finset.sum_coe_sort _ (fun σ : Equiv.Perm (Fin n) => ∏ i ∈ I, M i (σ i))).symm
      _ = ∑ p : {σ : Equiv.Perm (Fin n) // I.image σ = J},
            ∏ x : {x : Fin n // x ∈ I}, M x.1 (p.1 x.1) := by
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun σ => by simp) _ _ fun p => ?_
          exact (Finset.prod_coe_sort I (fun i => M i (p.1 i))).symm
      _ = ∑ q : ({x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J}) ×
              ({x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ J}),
            ∏ x : {x : Fin n // x ∈ I}, M x.1 (q.1 x).1 :=
          Fintype.sum_equiv ePerm _ _ (fun _ => rfl)
      _ = ∑ e₁ : {x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J},
            ∑ _e₂ : {x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ J},
              ∏ x : {x : Fin n // x ∈ I}, M x.1 (e₁ x).1 := Fintype.sum_prod_type _
      _ = ((n - I.card).factorial : ℝ) *
            ∑ e₁ : {x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J},
              ∏ x : {x : Fin n // x ∈ I}, M x.1 (e₁ x).1 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcomp_card, Finset.mul_sum]
  -- Step 3: Group `I : Finset (Fin n)` by `k = I.card ∈ range (n + 1)` and divide by `d_n n`.
  unfold Phi d_n
  rw [hper]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun I _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n))))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext I; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst_sum :
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (1 / (n : ℝ)) ^ (n - I.card) *
          (((n - I.card).factorial : ℝ) *
            ∑ J ∈ Finset.powersetCard I.card (Finset.univ : Finset (Fin n)),
              ∑ e : {x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J},
                ∏ x : {x : Fin n // x ∈ I}, M x.1 (e x).1) =
      ((1 / (n : ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) * T_k M k := by
    unfold T_k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
    rw [hIc, mul_assoc]
  rw [hconst_sum]
  unfold c_nk
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hpow, div_pow, one_pow]
  field_simp [hnR, hfac]

/-! ## Section 2: Generalized Cauchy–Binet & Algebraic Wick Bilinear Form -/

/-- Column-multiplicity profile of a map `φ : Fin k → Fin n`. -/
def profileK {n k : ℕ} (φ : Fin k → Fin n) : Fin n → ℕ :=
  fun j => (Finset.univ.filter fun i : Fin k => φ i = j).card

/-- Finite set of all degree-`k` profiles on `Fin n`. -/
def profilesK (n k : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.image (profileK (n := n) (k := k))

/-- Coefficient of `x^c` in `∏ a : Fin k, ∑ r : Fin n, u a r * x_r`. -/
def coeffProd {n k : ℕ} (u : Fin k → Fin n → ℝ) (c : Fin n → ℕ) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin n => profileK φ = c),
    ∏ a : Fin k, u a (φ a)

/-- Coefficient `g_c(A)` of `x^c` in the `k`-th elementary symmetric polynomial `e_k(A x)`. -/
noncomputable def g_profile {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℕ) : ℝ :=
  ∑ I ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
    coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c

lemma profileK_comp_perm {n k : ℕ} (φ : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    profileK (φ ∘ σ) = profileK φ := by
  ext j
  unfold profileK
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨σ.symm a, by simp [ha], by simp⟩

lemma card_perm_comp_eq_K {n k : ℕ} (φ₀ φ : Fin k → Fin n) (h : profileK φ = profileK φ₀) :
    Fintype.card {σ : Equiv.Perm (Fin k) // φ₀ ∘ σ = φ} = profileFactorial (profileK φ₀) := by
  classical
  let eFiber : {σ : Equiv.Perm (Fin k) // φ₀ ∘ σ = φ} ≃
      (∀ j : Fin n, {i : Fin k // φ i = j} ≃ {i : Fin k // φ₀ i = j}) :=
    { toFun := fun ⟨σ, hσ⟩ j =>
        { toFun := fun ⟨i, hi⟩ =>
            ⟨σ i, by simpa [Function.comp_apply, hi] using congr_fun hσ i⟩
          invFun := fun ⟨a, ha⟩ =>
            ⟨σ.symm a, by
              have h1 := congr_fun hσ (σ.symm a)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans ha⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨a, _⟩ => Subtype.ext (σ.apply_symm_apply a) }
      invFun := fun f =>
        ⟨{ toFun := fun i => (f (φ i) ⟨i, rfl⟩).1
           invFun := fun a => ((f (φ₀ a)).symm ⟨a, rfl⟩).1
           left_inv := fun i => by
             dsimp only
             have hcast : ∀ {j₁ j₂ : Fin n} (_hj : j₁ = j₂)
                 (x : {a // φ₀ a = j₁}) (y : {a // φ₀ a = j₂}),
                 x.1 = y.1 → ((f j₁).symm x).1 = ((f j₂).symm y).1 := by
               rintro j₁ _ rfl ⟨a, ha⟩ ⟨_, _⟩ rfl; rfl
             rw [hcast (f (φ i) ⟨i, rfl⟩).2 ⟨(f (φ i) ⟨i, rfl⟩).1, rfl⟩ (f (φ i) ⟨i, rfl⟩) rfl,
               Equiv.symm_apply_apply]
           right_inv := fun a => by
             dsimp only
             have hcast : ∀ {j₁ j₂ : Fin n} (_hj : j₁ = j₂)
                 (x : {i // φ i = j₁}) (y : {i // φ i = j₂}),
                 x.1 = y.1 → (f j₁ x).1 = (f j₂ y).1 := by
               rintro j₁ _ rfl ⟨i, hi⟩ ⟨_, _⟩ rfl; rfl
             rw [hcast ((f (φ₀ a)).symm ⟨a, rfl⟩).2 ⟨((f (φ₀ a)).symm ⟨a, rfl⟩).1, rfl⟩
               ((f (φ₀ a)).symm ⟨a, rfl⟩) rfl, Equiv.apply_symm_apply] },
         funext fun i => (f (φ i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ => by apply Subtype.ext; ext i; rfl
      right_inv := fun f => by funext j; ext ⟨i, hi⟩; cases hi; rfl }
  rw [Fintype.card_congr eFiber, Fintype.card_pi]
  unfold profileFactorial
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcard : Fintype.card {i : Fin k // φ i = j} = Fintype.card {i : Fin k // φ₀ i = j} := by
    simp only [Fintype.card_subtype]
    exact congr_fun h j
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), hcard, Fintype.card_subtype]
  rfl

/-- Algebraic Wick Contraction Formula (zero probability theory!):
`∑ c ∈ profilesK n k, c! * coeffProd u c * coeffProd v c = ∑ π ∈ S_k, ∏ a, ∑ r, u a r * v (π a) r`. -/
theorem bfInner_coeffProd {n k : ℕ} (u v : Fin k → Fin n → ℝ) :
    ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * coeffProd u c * coeffProd v c =
      ∑ π : Equiv.Perm (Fin k), ∏ a : Fin k, ∑ r : Fin n, u a r * v (π a) r := by
  classical
  have hstep1 :
      ∑ π : Equiv.Perm (Fin k), ∏ a : Fin k, ∑ r : Fin n, u a r * v (π a) r =
      ∑ φ : Fin k → Fin n,
        (∏ a : Fin k, u a (φ a)) * (∑ π : Equiv.Perm (Fin k), ∏ a : Fin k, v (π a) (φ a)) := by
    simp_rw [Fintype.prod_sum (fun a r => u a r * v _ r)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
  have hperm_fiber (φ₀ : Fin k → Fin n) :
      ∑ π : Equiv.Perm (Fin k), ∏ a : Fin k, v (π a) (φ₀ a) =
      (profileFactorial (profileK φ₀) : ℝ) * coeffProd v (profileK φ₀) := by
    have hreidx :
        ∑ π : Equiv.Perm (Fin k), ∏ a : Fin k, v (π a) (φ₀ a) =
        ∑ σ : Equiv.Perm (Fin k), ∏ a : Fin k, v a (φ₀ (σ a)) := by
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun π => ?_
      refine Fintype.prod_equiv π _ _ fun a => by simp
    rw [hreidx]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun φ : Fin k → Fin n => profileK φ = profileK φ₀))
      (g := fun σ : Equiv.Perm (Fin k) => φ₀ ∘ σ)
      (fun σ _ => by simp [profileK_comp_perm])]
    unfold coeffProd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    have hconst :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => φ₀ ∘ σ = φ),
          ∏ a : Fin k, v a (φ₀ (σ a)) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => φ₀ ∘ σ = φ),
          ∏ a : Fin k, v a (φ a) := by
      refine Finset.sum_congr rfl fun σ hσ => Finset.prod_congr rfl fun a _ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [← congr_fun hσ a]; rfl
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← Fintype.card_subtype, card_perm_comp_eq_K φ₀ φ hφ]
  rw [hstep1]
  simp_rw [hperm_fiber]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := profilesK n k)
    (g := profileK (n := n) (k := k))
    (fun φ _ => Finset.mem_image_of_mem _ (Finset.mem_univ φ))]
  symm
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst :
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin n => profileK φ = c),
        (∏ a : Fin k, u a (φ a)) * ((profileFactorial (profileK φ) : ℝ) * coeffProd v (profileK φ)) =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin n => profileK φ = c),
        (∏ a : Fin k, u a (φ a)) * ((profileFactorial c : ℝ) * coeffProd v c) := by
    refine Finset.sum_congr rfl fun φ hφ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    rw [hφ]
  rw [hconst, ← Finset.sum_mul]
  change coeffProd u c * ((profileFactorial c : ℝ) * coeffProd v c) =
    (profileFactorial c : ℝ) * coeffProd u c * coeffProd v c
  ring

/-- Generalized Cauchy–Binet for `T_k(A * Bᵀ)`:
`T_k(A * Bᵀ) = ∑ c ∈ profilesK n k, c! * g_c(A) * g_c(B)`. -/
theorem T_k_mul_transpose_eq_bfInner {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    T_k (A * Bᵀ) k =
      ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * g_profile k A c * g_profile k B c := by
  classical
  have hinner (I J : {s : Finset (Fin n) // s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))}) :
      ∑ e : {x : Fin n // x ∈ I.1} ≃ {y : Fin n // y ∈ J.1},
        ∏ x : {x : Fin n // x ∈ I.1}, (A * Bᵀ) x.1 (e x).1 =
      ∑ c ∈ profilesK n k,
        (profileFactorial c : ℝ) *
          coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c *
          coeffProd (fun b : Fin k => B (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 b)) c := by
    rw [bfInner_coeffProd]
    let eI : Fin k ≃ {x : Fin n // x ∈ I.1} :=
      (I.1.orderIsoOfFin (Finset.mem_powersetCard.mp I.2).2).toEquiv
    let eJ : Fin k ≃ {y : Fin n // y ∈ J.1} :=
      (J.1.orderIsoOfFin (Finset.mem_powersetCard.mp J.2).2).toEquiv
    let eEquiv : ({x : Fin n // x ∈ I.1} ≃ {y : Fin n // y ∈ J.1}) ≃ Equiv.Perm (Fin k) :=
      { toFun := fun e => (eI.trans e).trans eJ.symm
        invFun := fun π => (eI.symm.trans π).trans eJ
        left_inv := fun e => by ext x; simp
        right_inv := fun π => by ext a; simp }
    refine Fintype.sum_equiv eEquiv _ _ fun e => ?_
    refine Fintype.prod_equiv eI.symm _ _ fun x => ?_
    have hxI : I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 (eI.symm x) = x.1 :=
      congr_arg Subtype.val (eI.apply_symm_apply x)
    have hxJ : J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 (eEquiv e (eI.symm x)) = (e x).1 := by
      have h1 : eEquiv e (eI.symm x) = eJ.symm (e x) := by simp [eEquiv]
      rw [h1]
      exact congr_arg Subtype.val (eJ.apply_symm_apply (e x))
    rw [hxI, hxJ]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  unfold T_k g_profile
  rw [← Finset.sum_attach (Finset.powersetCard k (Finset.univ : Finset (Fin n)))]
  simp_rw [← Finset.sum_attach (Finset.powersetCard k (Finset.univ : Finset (Fin n)))]
  simp_rw [hinner]
  calc ∑ I ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
        ∑ J ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
          ∑ c ∈ profilesK n k,
            (profileFactorial c : ℝ) *
              coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c *
              coeffProd (fun b : Fin k => B (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 b)) c
      = ∑ I ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
          ∑ c ∈ profilesK n k,
            ∑ J ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
              (profileFactorial c : ℝ) *
                coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c *
                coeffProd (fun b : Fin k => B (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 b)) c := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ c ∈ profilesK n k,
          ∑ I ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
            ∑ J ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
              (profileFactorial c : ℝ) *
                coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c *
                coeffProd (fun b : Fin k => B (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 b)) c :=
          Finset.sum_comm
    _ = ∑ c ∈ profilesK n k,
          (profileFactorial c : ℝ) *
            (∑ I ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
              coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c) *
            (∑ J ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
              coeffProd (fun b : Fin k => B (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 b)) c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]

lemma T_k_mul_transpose_self_nonneg {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ T_k (A * Aᵀ) k := by
  rw [T_k_mul_transpose_eq_bfInner]
  refine Finset.sum_nonneg fun c _ => ?_
  have : (profileFactorial c : ℝ) * g_profile k A c * g_profile k A c =
      (profileFactorial c : ℝ) * (g_profile k A c) ^ 2 := by ring
  rw [this]
  positivity

/-- Cauchy–Schwarz for submatrix permanent sums: `T_k(A * Bᵀ)^2 ≤ T_k(A * Aᵀ) * T_k(B * Bᵀ)`. -/
theorem T_k_mul_transpose_sq_le {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (T_k (A * Bᵀ) k) ^ 2 ≤ T_k (A * Aᵀ) k * T_k (B * Bᵀ) k := by
  rw [T_k_mul_transpose_eq_bfInner k A B, T_k_mul_transpose_eq_bfInner k A A,
    T_k_mul_transpose_eq_bfInner k B B]
  have h1 :
      ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * g_profile k A c * g_profile k B c =
      ∑ c ∈ profilesK n k,
        (Real.sqrt (profileFactorial c : ℝ) * g_profile k A c) *
        (Real.sqrt (profileFactorial c : ℝ) * g_profile k B c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (profileFactorial c))
    calc (profileFactorial c : ℝ) * g_profile k A c * g_profile k B c
        = (Real.sqrt (profileFactorial c : ℝ) * Real.sqrt (profileFactorial c : ℝ)) *
            g_profile k A c * g_profile k B c := by rw [hsq]
      _ = (Real.sqrt (profileFactorial c : ℝ) * g_profile k A c) *
            (Real.sqrt (profileFactorial c : ℝ) * g_profile k B c) := by ring
  have h2 :
      ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * g_profile k A c * g_profile k A c =
      ∑ c ∈ profilesK n k, (Real.sqrt (profileFactorial c : ℝ) * g_profile k A c) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have h3 :
      ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * g_profile k B c * g_profile k B c =
      ∑ c ∈ profilesK n k, (Real.sqrt (profileFactorial c : ℝ) * g_profile k B c) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq (profilesK n k)
    (fun c => Real.sqrt (profileFactorial c : ℝ) * g_profile k A c)
    (fun c => Real.sqrt (profileFactorial c : ℝ) * g_profile k B c)

lemma T_k_posSemidef_nonneg {n : ℕ} (k : ℕ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    0 ≤ T_k H k := by
  obtain ⟨V, rfl⟩ := posSemidef_exists_transpose_mul_self hH
  simpa [Matrix.transpose_transpose] using T_k_mul_transpose_self_nonneg k Vᵀ

/-! ## Section 3: Discrete Torus Orthogonality, Newton Identities, and Lemma L6 -/

/-- `k`-th elementary symmetric sum on a finite set `s` for a complex vector `w`. -/
def elemSymOn {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) (w : α → ℂ) : ℂ :=
  ∑ I ∈ s.powersetCard k, ∏ i ∈ I, w i

/-- Complex primitive `m`-th root of unity `exp(2πi / m)`. -/
noncomputable def rootOfUnity (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

lemma rootOfUnity_norm (m : ℕ) : ‖rootOfUnity m‖ = 1 := by
  unfold rootOfUnity
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I / (m : ℂ)).re = 0 := by
    rw [div_eq_mul_inv, Complex.mul_re]
    have h1 : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ((m : ℂ)⁻¹).im = 0 := by simp
    rw [h1, h2]; ring
  rw [hre, Real.exp_zero]

lemma rootOfUnity_pow_eq_one {m : ℕ} (hm : 0 < m) : (rootOfUnity m) ^ m = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hmC]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma rootOfUnity_pow_ne_one {m d : ℕ} (hd0 : 0 < d) (hdm : d < m) :
    (rootOfUnity m) ^ d ≠ 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨z, hz⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcancel : ((d : ℂ) / (m : ℂ)) = (z : ℂ) := by
    have h1 : (d : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
        ((d : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) := by ring
    rw [h1] at hz
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hz
  have hreal : (d : ℝ) / (m : ℝ) = (z : ℝ) := by
    have := congr_arg Complex.re hcancel
    simpa using this
  have hlt1 : (d : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hdm)
  have hgt0 : 0 < (d : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hd0) hm_pos
  have hz0 : (0 : ℤ) < z := by exact_mod_cast (hreal ▸ hgt0)
  have hz1 : z < 1 := by exact_mod_cast (hreal ▸ hlt1)
  omega

/-- Discrete 1D Fourier orthogonality on `Fin m`:
for `0 ≤ a, b < m`, `∑ t : Fin m, (ζ^t)^a * star ((ζ^t)^b) = if a = b then m else 0`. -/
lemma discrete_fourier_orthog {m a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ t : Fin m, (rootOfUnity m ^ t.1) ^ a * star ((rootOfUnity m ^ t.1) ^ b) =
      if a = b then (m : ℂ) else 0 := by
  have hm : 0 < m := by omega
  have hstar_unit (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hpow_norm (t : Fin m) : ‖rootOfUnity m ^ t.1‖ = 1 := by
    rw [norm_pow, rootOfUnity_norm, one_pow]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hterm (t : Fin m) :
        (rootOfUnity m ^ t.1) ^ a * star ((rootOfUnity m ^ t.1) ^ a) = 1 := by
      exact hstar_unit _ (by rw [norm_pow, hpow_norm, one_pow])
    simp_rw [hterm]
    simp
  · rw [if_neg hab]
    -- Reduce to `∑ t ∈ range m, (rootOfUnity m ^ d) ^ t = 0` for `0 < d < m`.
    have hgeom (d : ℕ) (hd0 : 0 < d) (hdm : d < m) :
        ∑ t : Fin m, (rootOfUnity m ^ d) ^ t.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun t => (rootOfUnity m ^ d) ^ t) m,
        geom_sum_eq (rootOfUnity_pow_ne_one hd0 hdm) m, ← pow_mul, mul_comm d m, pow_mul,
        rootOfUnity_pow_eq_one hm, one_pow, sub_self, zero_div]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hterm (t : Fin m) :
          (rootOfUnity m ^ t.1) ^ a * star ((rootOfUnity m ^ t.1) ^ b) =
          star ((rootOfUnity m ^ (b - a)) ^ t.1) := by
        have hba : b = a + (b - a) := (Nat.add_sub_cancel' hlt.le).symm
        conv_lhs => rw [hba, pow_add, star_mul']
        rw [← mul_assoc, hstar_unit _ (by rw [norm_pow, hpow_norm, one_pow]), one_mul,
          ← pow_mul, ← pow_mul, mul_comm t.1 (b - a)]
      simp_rw [hterm, ← star_sum, hgeom (b - a) (by omega) (by omega), star_zero]
    · have hterm (t : Fin m) :
          (rootOfUnity m ^ t.1) ^ a * star ((rootOfUnity m ^ t.1) ^ b) =
          (rootOfUnity m ^ (a - b)) ^ t.1 := by
        have hab' : a = (a - b) + b := (Nat.sub_add_cancel hgt.le).symm
        conv_lhs => rw [hab', pow_add, mul_assoc]
        rw [hstar_unit _ (by rw [norm_pow, hpow_norm, one_pow]), mul_one,
          ← pow_mul, ← pow_mul, mul_comm t.1 (a - b)]
      simp_rw [hterm]
      exact hgeom (a - b) (by omega) (by omega)

lemma profileK_le {n k : ℕ} {c : Fin n → ℕ} (hc : c ∈ profilesK n k) (r : Fin n) : c r ≤ k := by
  rcases Finset.mem_image.mp hc with ⟨φ, _, rfl⟩
  unfold profileK
  exact (Finset.card_le_univ _).trans (by simp)

lemma profileK_sum {n k : ℕ} {c : Fin n → ℕ} (hc : c ∈ profilesK n k) :
    ∑ r : Fin n, c r = k := by
  rcases Finset.mem_image.mp hc with ⟨φ, _, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin n))) (f := φ) (fun _ _ => Finset.mem_univ _)
  simpa [profileK] using h.symm

/-- Discrete `(k + 1)`-torus Fourier orthogonality for multivariate monomials `∏ r, z_r^(c r)`. -/
lemma torus_fourier_orthog {n k : ℕ} {c c' : Fin n → ℕ}
    (hc : c ∈ profilesK n k) (hc' : c' ∈ profilesK n k) :
    ∑ α : Fin n → Fin (k + 1),
      (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
        star (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r) =
      if c = c' then ((k + 1 : ℂ) ^ n) else 0 := by
  have hprod_eq (α : Fin n → Fin (k + 1)) :
      (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
        star (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r) =
      ∏ r : Fin n,
        ((rootOfUnity (k + 1) ^ (α r).1) ^ c r *
          star ((rootOfUnity (k + 1) ^ (α r).1) ^ c' r)) := by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum (fun (r : Fin n) (t : Fin (k + 1)) =>
    (rootOfUnity (k + 1) ^ t.1) ^ c r * star ((rootOfUnity (k + 1) ^ t.1) ^ c' r))]
  have hinner (r : Fin n) :
      ∑ t : Fin (k + 1),
        (rootOfUnity (k + 1) ^ t.1) ^ c r * star ((rootOfUnity (k + 1) ^ t.1) ^ c' r) =
      if c r = c' r then (k + 1 : ℂ) else 0 := by
    simpa [Nat.cast_succ] using
      discrete_fourier_orthog (Nat.lt_succ_of_le (profileK_le hc r))
        (Nat.lt_succ_of_le (profileK_le hc' r))
  simp_rw [hinner]
  by_cases heq : c = c'
  · subst heq; simp
  · rw [if_neg heq]
    have hne : ∃ r : Fin n, c r ≠ c' r := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hne with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hr₀)

/-- Discrete torus coefficient extraction & Parseval identity for any function `p` on `profilesK n k`. -/
lemma torus_parseval {n k : ℕ} (p : (Fin n → ℕ) → ℝ) :
    ∑ α : Fin n → Fin (k + 1),
      ‖∑ c ∈ profilesK n k, (p c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r‖ ^ 2 =
    ((k + 1 : ℝ) ^ n) * ∑ c ∈ profilesK n k, (p c) ^ 2 := by
  have hC :
      ∑ α : Fin n → Fin (k + 1),
        (∑ c ∈ profilesK n k, (p c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
        star (∑ c' ∈ profilesK n k, (p c' : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r) =
      ((k + 1 : ℂ) ^ n) * ∑ c ∈ profilesK n k, ((p c : ℂ) ^ 2) := by
    have hexp (α : Fin n → Fin (k + 1)) :
        (∑ c ∈ profilesK n k, (p c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
        star (∑ c' ∈ profilesK n k, (p c' : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r) =
        ∑ c ∈ profilesK n k, ∑ c' ∈ profilesK n k,
          ((p c : ℂ) * (p c' : ℂ)) *
            ((∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
              star (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r)) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap :
        ∑ c ∈ profilesK n k, ∑ α : Fin n → Fin (k + 1), ∑ c' ∈ profilesK n k,
          ((p c : ℂ) * (p c' : ℂ)) *
            ((∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
              star (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r)) =
        ∑ c ∈ profilesK n k, ∑ c' ∈ profilesK n k,
          ((p c : ℂ) * (p c' : ℂ)) *
            ∑ α : Fin n → Fin (k + 1),
              ((∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
                star (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hinner :
        ∑ c' ∈ profilesK n k,
          ((p c : ℂ) * (p c' : ℂ)) *
            ∑ α : Fin n → Fin (k + 1),
              ((∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
                star (∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r)) =
        ∑ c' ∈ profilesK n k,
          ((p c : ℂ) * (p c' : ℂ)) * (if c = c' then ((k + 1 : ℂ) ^ n) else 0) :=
      Finset.sum_congr rfl fun c' hc' => by rw [torus_fourier_orthog hc hc']
    rw [hinner]
    rw [Finset.sum_eq_single c (fun c' _ hne => by rw [if_neg hne.symm, mul_zero])
      (fun h => (h hc).elim)]
    rw [if_pos rfl]
    ring
  have hre := congr_arg Complex.re hC
  have hlhs :
      (∑ α : Fin n → Fin (k + 1),
        (∑ c ∈ profilesK n k, (p c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r) *
        star (∑ c' ∈ profilesK n k, (p c' : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c' r)).re =
      ∑ α : Fin n → Fin (k + 1),
        ‖∑ c ∈ profilesK n k, (p c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs :
      (((k + 1 : ℂ) ^ n) * ∑ c ∈ profilesK n k, ((p c : ℂ) ^ 2)).re =
      ((k + 1 : ℝ) ^ n) * ∑ c ∈ profilesK n k, (p c) ^ 2 := by
    have h1 : ((k + 1 : ℂ) ^ n) * ∑ c ∈ profilesK n k, ((p c : ℂ) ^ 2) =
        ((((k + 1 : ℝ) ^ n) * ∑ c ∈ profilesK n k, (p c) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_re]
  linarith

/-- Uniqueness of polynomial coefficients on `profilesK n k` from agreement on the discrete torus. -/
lemma eq_of_torus_eval_eq {n k : ℕ} {p q : (Fin n → ℕ) → ℝ}
    (heval : ∀ z : Fin n → ℂ,
      ∑ c ∈ profilesK n k, (p c : ℂ) * ∏ r : Fin n, (z r) ^ (c r) =
      ∑ c ∈ profilesK n k, (q c : ℂ) * ∏ r : Fin n, (z r) ^ (c r)) :
    ∀ c ∈ profilesK n k, p c = q c := by
  have hP := torus_parseval (n := n) (k := k) (fun c => p c - q c)
  have hzero :
      ∑ α : Fin n → Fin (k + 1),
        ‖∑ c ∈ profilesK n k, ((p c - q c : ℝ) : ℂ) *
          ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hsub :
        ∑ c ∈ profilesK n k, ((p c - q c : ℝ) : ℂ) *
          ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r = 0 := by
      have h1 : ∀ c, ((p c - q c : ℝ) : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r =
          (p c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r -
          (q c : ℂ) * ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r := by
        intro c; push_cast; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      rw [heval (fun r => rootOfUnity (k + 1) ^ (α r).1), sub_self]
    rw [hsub, norm_zero, zero_pow (by norm_num)]
  rw [hzero] at hP
  have hsum0 : ∑ c ∈ profilesK n k, (p c - q c) ^ 2 = 0 :=
    (mul_eq_zero.mp hP.symm).resolve_left (by positivity)
  intro c hc
  have hsq0 : (p c - q c) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 c hc
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Expansion of `∏ a : Fin k, ∑ r, u a r * z r` in terms of `coeffProd u c`. -/
lemma prod_lin_eq_sum_coeffProd {n k : ℕ} (u : Fin k → Fin n → ℝ) (z : Fin n → ℂ) :
    ∏ a : Fin k, (∑ r : Fin n, (u a r : ℂ) * z r) =
      ∑ c ∈ profilesK n k, (coeffProd u c : ℂ) * ∏ r : Fin n, (z r) ^ (c r) := by
  classical
  rw [Fintype.prod_sum (fun a r => (u a r : ℂ) * z r)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := profilesK n k)
    (g := profileK (n := n) (k := k))
    (fun φ _ => Finset.mem_image_of_mem _ (Finset.mem_univ φ))]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold coeffProd
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := φ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hconst : ∏ a ∈ Finset.univ.filter (fun a : Fin k => φ a = r), z (φ a) =
      ∏ _a ∈ Finset.univ.filter (fun a : Fin k => φ a = r), z r :=
    Finset.prod_congr rfl fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; rw [ha]
  rw [hconst, Finset.prod_const]
  rw [← hφ]; rfl

/-- Expansion of `e_k(A z)` in terms of `g_profile k A c`. -/
lemma elemSym_mulVec_eq_sum_g_profile {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℂ) :
    elemSymOn (Finset.univ : Finset (Fin n)) k (fun i => ∑ r : Fin n, (A i r : ℂ) * z r) =
      ∑ c ∈ profilesK n k, (g_profile k A c : ℂ) * ∏ r : Fin n, (z r) ^ (c r) := by
  unfold elemSymOn g_profile
  rw [← Finset.sum_attach (Finset.powersetCard k (Finset.univ : Finset (Fin n)))]
  have hterm (I : {s : Finset (Fin n) // s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))}) :
      ∏ i ∈ I.1, (∑ r : Fin n, (A i r : ℂ) * z r) =
      ∑ c ∈ profilesK n k,
        (coeffProd (fun a : Fin k => A (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 a)) c : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) := by
    rw [← prod_lin_eq_sum_coeffProd]
    let eI : Fin k ≃ {i : Fin n // i ∈ I.1} :=
      (I.1.orderIsoOfFin (Finset.mem_powersetCard.mp I.2).2).toEquiv
    rw [← Finset.prod_coe_sort I.1]
    exact (Fintype.prod_equiv eI _ _ (fun _ => rfl)).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  rw [Finset.sum_mul]

/-! ### Newton's Identities for `e_2, e_3, e_4` and Lemma L6(2)–(3) -/

private lemma elemSymOn_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (k : ℕ) (w : α → ℂ) :
    elemSymOn (insert a s) (k + 1) w = elemSymOn s (k + 1) w + w a * elemSymOn s k w := by
  unfold elemSymOn
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image (fun I hI J hJ heq => by
      have haI : a ∉ I := fun h => ha ((Finset.mem_powersetCard.mp hI).1 h)
      have haJ : a ∉ J := fun h => ha ((Finset.mem_powersetCard.mp hJ).1 h)
      have := congr_arg (fun t => t.erase a) heq
      simpa [Finset.erase_insert haI, Finset.erase_insert haJ] using this)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have haI : a ∉ I := fun h => ha ((Finset.mem_powersetCard.mp hI).1 h)
    exact Finset.prod_insert haI
  · rw [Finset.disjoint_left]
    intro I hI1 hI2
    rcases Finset.mem_image.mp hI2 with ⟨J, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hI1).1 (Finset.mem_insert_self a J))

private lemma elemSymOn_zero {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℂ) :
    elemSymOn s 0 w = 1 := by simp [elemSymOn]

private lemma elemSymOn_one {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℂ) :
    elemSymOn s 1 w = ∑ i ∈ s, w i := by
  unfold elemSymOn
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

private lemma newton_e2 {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℂ) :
    2 * elemSymOn s 2 w = (∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 2 (∅ : Finset α) = ∅ := by
      ext I; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; simp
    simp [elemSymOn, h0]
  | @insert a s ha ih =>
    rw [elemSymOn_insert ha 1 w, elemSymOn_one, Finset.sum_insert ha, Finset.sum_insert ha]
    linear_combination ih

private lemma newton_e3 {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℂ) :
    6 * elemSymOn s 3 w =
      (∑ i ∈ s, w i) ^ 3 - 3 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i ^ 2) + 2 * ∑ i ∈ s, w i ^ 3 := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 3 (∅ : Finset α) = ∅ := by
      ext I; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; simp
    simp [elemSymOn, h0]
  | @insert a s ha ih =>
    rw [elemSymOn_insert ha 2 w, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := newton_e2 s w
    linear_combination ih + 3 * w a * h2

private lemma newton_e4 {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℂ) :
    24 * elemSymOn s 4 w =
      (∑ i ∈ s, w i) ^ 4 - 6 * (∑ i ∈ s, w i) ^ 2 * (∑ i ∈ s, w i ^ 2) +
        3 * (∑ i ∈ s, w i ^ 2) ^ 2 + 8 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i ^ 3) -
        6 * ∑ i ∈ s, w i ^ 4 := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 4 (∅ : Finset α) = ∅ := by
      ext I; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; simp
    simp [elemSymOn, h0]
  | @insert a s ha ih =>
    rw [elemSymOn_insert ha 3 w, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha]
    have h3 := newton_e3 s w
    linear_combination ih + 4 * w a * h3

/-- Helper: `g_profile` formulas for `k = 2, 3, 4` when `Aᵀ 1 = 0` (column sums are zero). -/
private lemma g_profile_two_of_col_sum_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = 0) :
    ∀ c ∈ profilesK n 2,
      g_profile 2 A c = -(1 / 2 : ℝ) * ∑ i : Fin n, coeffProd (fun _ : Fin 2 => A i) c := by
  refine eq_of_torus_eval_eq fun z => ?_
  rw [← elemSym_mulVec_eq_sum_g_profile 2 A z]
  have hp1 : ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul]
    have : (∑ i : Fin n, (A i r : ℂ)) = ((∑ i : Fin n, A i r : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hcol r]; simp
  have hN := newton_e2 (Finset.univ : Finset (Fin n)) (fun i => ∑ r : Fin n, (A i r : ℂ) * z r)
  rw [hp1] at hN
  have he2 : elemSymOn Finset.univ 2 (fun i => ∑ r : Fin n, (A i r : ℂ) * z r) =
      (-(1 / 2 : ℂ)) * ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) ^ 2 := by
    linear_combination hN / 2
  rw [he2]
  have hrhs :
      ∑ c ∈ profilesK n 2,
        ((-(1 / 2 : ℝ) * ∑ i : Fin n, coeffProd (fun _ : Fin 2 => A i) c : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) =
      (-(1 / 2 : ℂ)) * ∑ i : Fin n,
        ∑ c ∈ profilesK n 2, (coeffProd (fun _ : Fin 2 => A i) c : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) := by
    push_cast
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← prod_lin_eq_sum_coeffProd]
  simp [sq]

private lemma g_profile_three_of_col_sum_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = 0) :
    ∀ c ∈ profilesK n 3,
      g_profile 3 A c = (1 / 3 : ℝ) * ∑ i : Fin n, coeffProd (fun _ : Fin 3 => A i) c := by
  refine eq_of_torus_eval_eq fun z => ?_
  rw [← elemSym_mulVec_eq_sum_g_profile 3 A z]
  have hp1 : ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul]
    have : (∑ i : Fin n, (A i r : ℂ)) = ((∑ i : Fin n, A i r : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hcol r]; simp
  have hN := newton_e3 (Finset.univ : Finset (Fin n)) (fun i => ∑ r : Fin n, (A i r : ℂ) * z r)
  rw [hp1] at hN
  have he3 : elemSymOn Finset.univ 3 (fun i => ∑ r : Fin n, (A i r : ℂ) * z r) =
      (1 / 3 : ℂ) * ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) ^ 3 := by
    linear_combination hN / 6
  rw [he3]
  have hrhs :
      ∑ c ∈ profilesK n 3,
        (((1 / 3 : ℝ) * ∑ i : Fin n, coeffProd (fun _ : Fin 3 => A i) c : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) =
      (1 / 3 : ℂ) * ∑ i : Fin n,
        ∑ c ∈ profilesK n 3, (coeffProd (fun _ : Fin 3 => A i) c : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) := by
    push_cast
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← prod_lin_eq_sum_coeffProd]
  simp [pow_succ]

private def pair4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₁ i₂ : Fin n) : Fin 4 → Fin n → ℝ :=
  fun a => if a.1 < 2 then A i₁ else A i₂

private lemma g_profile_four_of_col_sum_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = 0) :
    ∀ c ∈ profilesK n 4,
      g_profile 4 A c =
        (1 / 8 : ℝ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 A i₁ i₂) c) -
        (1 / 4 : ℝ) * (∑ i : Fin n, coeffProd (fun _ : Fin 4 => A i) c) := by
  refine eq_of_torus_eval_eq fun z => ?_
  rw [← elemSym_mulVec_eq_sum_g_profile 4 A z]
  have hp1 : ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul]
    have : (∑ i : Fin n, (A i r : ℂ)) = ((∑ i : Fin n, A i r : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hcol r]; simp
  have hN := newton_e4 (Finset.univ : Finset (Fin n)) (fun i => ∑ r : Fin n, (A i r : ℂ) * z r)
  rw [hp1] at hN
  have he4 : elemSymOn Finset.univ 4 (fun i => ∑ r : Fin n, (A i r : ℂ) * z r) =
      (1 / 8 : ℂ) * (∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) ^ 2) ^ 2 -
      (1 / 4 : ℂ) * ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) ^ 4 := by
    linear_combination hN / 24
  rw [he4]
  have h1 :
      ∑ c ∈ profilesK n 4,
        ((∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 A i₁ i₂) c : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) =
      (∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) ^ 2) ^ 2 := by
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsw :
        ∑ i₁ : Fin n, ∑ c ∈ profilesK n 4, ∑ i₂ : Fin n,
          (coeffProd (pair4 A i₁ i₂) c : ℂ) * ∏ r : Fin n, (z r) ^ (c r) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          ∑ c ∈ profilesK n 4, (coeffProd (pair4 A i₁ i₂) c : ℂ) * ∏ r : Fin n, (z r) ^ (c r) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simp_rw [← prod_lin_eq_sum_coeffProd]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    simp [Fin.prod_univ_four, pair4, sq]
    ring
  have h2 :
      ∑ c ∈ profilesK n 4,
        ((∑ i : Fin n, coeffProd (fun _ : Fin 4 => A i) c : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) =
      ∑ i : Fin n, (∑ r : Fin n, (A i r : ℂ) * z r) ^ 4 := by
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← prod_lin_eq_sum_coeffProd]
    simp
  have hrhs :
      ∑ c ∈ profilesK n 4,
        (((1 / 8 : ℝ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 A i₁ i₂) c) -
          (1 / 4 : ℝ) * (∑ i : Fin n, coeffProd (fun _ : Fin 4 => A i) c) : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) =
      (1 / 8 : ℂ) *
        (∑ c ∈ profilesK n 4,
          ((∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 A i₁ i₂) c : ℝ) : ℂ) *
            ∏ r : Fin n, (z r) ^ (c r)) -
      (1 / 4 : ℂ) *
        (∑ c ∈ profilesK n 4,
          ((∑ i : Fin n, coeffProd (fun _ : Fin 4 => A i) c : ℝ) : ℂ) *
            ∏ r : Fin n, (z r) ^ (c r)) := by
    have hsplit : ∀ c,
        (((1 / 8 : ℝ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 A i₁ i₂) c) -
          (1 / 4 : ℝ) * (∑ i : Fin n, coeffProd (fun _ : Fin 4 => A i) c) : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r) =
        (1 / 8 : ℂ) * (((∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 A i₁ i₂) c : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r)) -
        (1 / 4 : ℂ) * (((∑ i : Fin n, coeffProd (fun _ : Fin 4 => A i) c : ℝ) : ℂ) *
          ∏ r : Fin n, (z r) ^ (c r)) := by
      intro c; push_cast; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrhs, h1, h2]

private lemma I_sub_J_row_col_zero {n : ℕ} (hn : 0 < n) :
    (∀ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n) i j = 0) ∧
    (∀ j : Fin n, ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n) i j = 0) := by
  have h1 := IsDoublyStochastic.one n
  have hJ := J_mat_isDoublyStochastic hn
  exact ⟨fun i => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, h1.row_sum, hJ.row_sum, sub_self],
         fun j => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, h1.col_sum, hJ.col_sum, sub_self]⟩

private lemma mul_I_sub_J_eq_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0) :
    X * ((1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n)ᵀ = X := by
  have hT : ((1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n)ᵀ = 1 - J_mat n := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, J_mat_transpose]
  rw [hT, Matrix.mul_sub, Matrix.mul_one]
  have hXJ : X * J_mat n = 0 := by
    ext i j
    simp [Matrix.mul_apply, J_mat_apply, ← Finset.sum_mul, hrow]
  rw [hXJ, sub_zero]

/-- Lemma L6(2a): `T_2(X) = (1 / 2) * ‖X‖_F^2` for zero-row/col-sum `X`. -/
theorem T_k_two_zeroSum {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    T_k X 2 = (1 / 2 : ℝ) * frobNormSq X := by
  set P := (1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n
  have hXP : X * Pᵀ = X := mul_I_sub_J_eq_self hrow
  have hPcol : ∀ j : Fin n, ∑ i : Fin n, P i j = 0 := (I_sub_J_row_col_zero hn).2
  conv_lhs => rw [← hXP]
  rw [T_k_mul_transpose_eq_bfInner]
  have hrew :
      ∑ c ∈ profilesK n 2, (profileFactorial c : ℝ) * g_profile 2 X c * g_profile 2 P c =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ∑ c ∈ profilesK n 2,
          (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 2 => X i) c *
            coeffProd (fun _ : Fin 2 => P j) c := by
    have h1 : ∀ c ∈ profilesK n 2,
        (profileFactorial c : ℝ) * g_profile 2 X c * g_profile 2 P c =
        (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 2 => X i) c *
            coeffProd (fun _ : Fin 2 => P j) c := by
      intro c hc
      calc (profileFactorial c : ℝ) * g_profile 2 X c * g_profile 2 P c
          = (1 / 4 : ℝ) * ((profileFactorial c : ℝ) *
              (∑ i : Fin n, coeffProd (fun _ : Fin 2 => X i) c) *
              (∑ j : Fin n, coeffProd (fun _ : Fin 2 => P j) c)) := by
            rw [g_profile_two_of_col_sum_zero hcol c hc, g_profile_two_of_col_sum_zero hPcol c hc]; ring
        _ = (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
              (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 2 => X i) c *
                coeffProd (fun _ : Fin 2 => P j) c := by
            congr 1
            rw [Finset.mul_sum (a := (profileFactorial c : ℝ)), Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hrew]
  simp_rw [bfInner_coeffProd]
  have hdot (i j : Fin n) : ∑ r : Fin n, X i r * P j r = X i j := by
    have := congr_fun (congr_fun hXP i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  have hpt (i j : Fin n) :
      ∑ _π : Equiv.Perm (Fin 2), ∏ _a : Fin 2, (∑ r : Fin n, X i r * P j r) = 2 * (X i j) ^ 2 := by
    simp only [hdot, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
    norm_num [Nat.factorial]
  simp_rw [hpt]
  unfold frobNormSq
  simp_rw [← Finset.mul_sum]
  ring

/-- Lemma L6(2b): `T_3(X) = (2 / 3) * ∑ i, ∑ j, X_{ij}^3` for zero-row/col-sum `X`. -/
theorem T_k_three_zeroSum {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    T_k X 3 = (2 / 3 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 3 := by
  set P := (1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n
  have hXP : X * Pᵀ = X := mul_I_sub_J_eq_self hrow
  have hPcol : ∀ j : Fin n, ∑ i : Fin n, P i j = 0 := (I_sub_J_row_col_zero hn).2
  conv_lhs => rw [← hXP]
  rw [T_k_mul_transpose_eq_bfInner]
  have hrew :
      ∑ c ∈ profilesK n 3, (profileFactorial c : ℝ) * g_profile 3 X c * g_profile 3 P c =
      (1 / 9 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ∑ c ∈ profilesK n 3,
          (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 3 => X i) c *
            coeffProd (fun _ : Fin 3 => P j) c := by
    have h1 : ∀ c ∈ profilesK n 3,
        (profileFactorial c : ℝ) * g_profile 3 X c * g_profile 3 P c =
        (1 / 9 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 3 => X i) c *
            coeffProd (fun _ : Fin 3 => P j) c := by
      intro c hc
      calc (profileFactorial c : ℝ) * g_profile 3 X c * g_profile 3 P c
          = (1 / 9 : ℝ) * ((profileFactorial c : ℝ) *
              (∑ i : Fin n, coeffProd (fun _ : Fin 3 => X i) c) *
              (∑ j : Fin n, coeffProd (fun _ : Fin 3 => P j) c)) := by
            rw [g_profile_three_of_col_sum_zero hcol c hc, g_profile_three_of_col_sum_zero hPcol c hc]; ring
        _ = (1 / 9 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
              (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 3 => X i) c *
                coeffProd (fun _ : Fin 3 => P j) c := by
            congr 1
            rw [Finset.mul_sum (a := (profileFactorial c : ℝ)), Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hrew]
  simp_rw [bfInner_coeffProd]
  have hdot (i j : Fin n) : ∑ r : Fin n, X i r * P j r = X i j := by
    have := congr_fun (congr_fun hXP i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  have hpt (i j : Fin n) :
      ∑ _π : Equiv.Perm (Fin 3), ∏ _a : Fin 3, (∑ r : Fin n, X i r * P j r) = 6 * (X i j) ^ 3 := by
    simp only [hdot, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
    norm_num [Nat.factorial]
  simp_rw [hpt, ← Finset.mul_sum]
  ring

/-- Helper: exact `4! = 24`-term contraction of `pair4` against `pair4`. -/
private lemma perm4_pair4_contraction (a b c d : ℝ) :
    ∑ π : Equiv.Perm (Fin 4),
      ∏ k : Fin 4,
        (if k.1 < 2 then (if (π k).1 < 2 then a else b)
         else (if (π k).1 < 2 then c else d)) =
      4 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) + 16 * (a * b * c * d) := by
  -- Classify `π : Perm (Fin 4)` by `(π 0 < 2, π 1 < 2)`.
  have hcard2 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => (π 0).1 < 2 ∧ (π 1).1 < 2)).card = 4 := by
    decide
  have hcard0 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ¬(π 0).1 < 2 ∧ ¬(π 1).1 < 2)).card = 4 := by
    decide
  have hcard10 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => (π 0).1 < 2 ∧ ¬(π 1).1 < 2)).card = 8 := by
    decide
  have hcard01 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ¬(π 0).1 < 2 ∧ (π 1).1 < 2)).card = 8 := by
    decide
  have hterm (π : Equiv.Perm (Fin 4)) :
      ∏ k : Fin 4,
        (if k.1 < 2 then (if (π k).1 < 2 then a else b)
         else (if (π k).1 < 2 then c else d)) =
      if (π 0).1 < 2 ∧ (π 1).1 < 2 then a ^ 2 * d ^ 2
      else if ¬(π 0).1 < 2 ∧ ¬(π 1).1 < 2 then b ^ 2 * c ^ 2
      else a * b * c * d := by
    -- By bijectivity of `π`, `#{k | (π k).1 < 2} = 2`.
    have hsum2 : (if (π 0).1 < 2 then 1 else 0) + (if (π 1).1 < 2 then 1 else 0) +
        (if (π 2).1 < 2 then 1 else 0) + (if (π 3).1 < 2 then 1 else 0) = (2 : ℕ) := by
      have h1 : (Finset.univ.filter fun k : Fin 4 => (π k).1 < 2).card =
          (Finset.univ.filter fun j : Fin 4 => j.1 < 2).card := by
        refine Finset.card_bij (fun k _ => π k) (fun k hk => by simpa using hk)
          (fun _ _ _ _ h => π.injective h) (fun j hj => ⟨π.symm j, by simpa using hj, by simp⟩)
      have h2 : (Finset.univ.filter fun j : Fin 4 => j.1 < 2).card = 2 := by decide
      rw [h2] at h1
      have h3 : (Finset.univ.filter fun k : Fin 4 => (π k).1 < 2).card =
          ∑ k : Fin 4, if (π k).1 < 2 then 1 else 0 := by
        rw [Finset.card_filter]
      rw [h3, Fin.sum_univ_four] at h1
      exact h1
    rw [Fin.prod_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide, ite_true, ite_false]
    by_cases h0 : (π 0).1 < 2 <;> by_cases h1 : (π 1).1 < 2 <;>
      by_cases h2 : (π 2).1 < 2 <;> by_cases h3 : (π 3).1 < 2 <;>
      simp only [h0, h1, h2, h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
        and_self, and_false, false_and] at hsum2 ⊢ <;>
      first | omega | ring
  simp_rw [hterm]
  have hpart :
      ∑ π : Equiv.Perm (Fin 4),
        (if (π 0).1 < 2 ∧ (π 1).1 < 2 then a ^ 2 * d ^ 2
         else if ¬(π 0).1 < 2 ∧ ¬(π 1).1 < 2 then b ^ 2 * c ^ 2
         else a * b * c * d) =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => (π 0).1 < 2 ∧ (π 1).1 < 2)).card * (a ^ 2 * d ^ 2) +
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ¬(π 0).1 < 2 ∧ ¬(π 1).1 < 2)).card * (b ^ 2 * c ^ 2) +
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => (π 0).1 < 2 ∧ ¬(π 1).1 < 2)).card +
       (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ¬(π 0).1 < 2 ∧ (π 1).1 < 2)).card) * (a * b * c * d) := by
    have hsum_ite : ∀ (P : Equiv.Perm (Fin 4) → Prop) [DecidablePred P] (v : ℝ),
        ∑ π : Equiv.Perm (Fin 4), (if P π then v else 0) =
        ((Finset.univ.filter P).card : ℝ) * v := by
      intro P _ v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsplit (π : Equiv.Perm (Fin 4)) :
        (if (π 0).1 < 2 ∧ (π 1).1 < 2 then a ^ 2 * d ^ 2
         else if ¬(π 0).1 < 2 ∧ ¬(π 1).1 < 2 then b ^ 2 * c ^ 2
         else a * b * c * d) =
        (if (π 0).1 < 2 ∧ (π 1).1 < 2 then a ^ 2 * d ^ 2 else 0) +
        (if ¬(π 0).1 < 2 ∧ ¬(π 1).1 < 2 then b ^ 2 * c ^ 2 else 0) +
        (if (π 0).1 < 2 ∧ ¬(π 1).1 < 2 then a * b * c * d else 0) +
        (if ¬(π 0).1 < 2 ∧ (π 1).1 < 2 then a * b * c * d else 0) := by
      by_cases h0 : (π 0).1 < 2 <;> by_cases h1 : (π 1).1 < 2 <;> simp [h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_ite]
    ring
  rw [hpart, hcard2, hcard0, hcard10, hcard01]
  push_cast
  ring

/-- Lemma L6(2c): Exact closed form for `T_4(X)` for zero-row/col-sum `X`. -/
theorem T_k_four_zeroSum {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    T_k X 4 =
      (1 / 8 : ℝ) * (frobNormSq X) ^ 2 +
      (1 / 4 : ℝ) * frobNormSq (X * Xᵀ) -
      (3 / 4 : ℝ) * (∑ i : Fin n, ((X * Xᵀ) i i) ^ 2) -
      (3 / 4 : ℝ) * (∑ j : Fin n, ((Xᵀ * X) j j) ^ 2) +
      (3 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 4) := by
  set P := (1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n
  have hXP : X * Pᵀ = X := mul_I_sub_J_eq_self hrow
  have hPcol : ∀ j : Fin n, ∑ i : Fin n, P i j = 0 := (I_sub_J_row_col_zero hn).2
  have hdot (i j : Fin n) : ∑ r : Fin n, X i r * P j r = X i j := by
    have := congr_fun (congr_fun hXP i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  conv_lhs => rw [← hXP]
  rw [T_k_mul_transpose_eq_bfInner]
  -- Expand the 4 bilinear cross-terms.
  let S_A2 (c : Fin n → ℕ) := ∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 X i₁ i₂) c
  let S_A4 (c : Fin n → ℕ) := ∑ i : Fin n, coeffProd (fun _ : Fin 4 => X i) c
  let S_B2 (c : Fin n → ℕ) := ∑ j₁ : Fin n, ∑ j₂ : Fin n, coeffProd (pair4 P j₁ j₂) c
  let S_B4 (c : Fin n → ℕ) := ∑ j : Fin n, coeffProd (fun _ : Fin 4 => P j) c
  have hsplit :
      ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * g_profile 4 X c * g_profile 4 P c =
      (1 / 64 : ℝ) * (∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A2 c * S_B2 c) -
      (1 / 32 : ℝ) * (∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A2 c * S_B4 c) -
      (1 / 32 : ℝ) * (∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A4 c * S_B2 c) +
      (1 / 16 : ℝ) * (∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A4 c * S_B4 c) := by
    have hpt (c : Fin n → ℕ) (hc : c ∈ profilesK n 4) :
        (profileFactorial c : ℝ) * g_profile 4 X c * g_profile 4 P c =
        (1 / 64 : ℝ) * ((profileFactorial c : ℝ) * S_A2 c * S_B2 c) -
        (1 / 32 : ℝ) * ((profileFactorial c : ℝ) * S_A2 c * S_B4 c) -
        (1 / 32 : ℝ) * ((profileFactorial c : ℝ) * S_A4 c * S_B2 c) +
        (1 / 16 : ℝ) * ((profileFactorial c : ℝ) * S_A4 c * S_B4 c) := by
      rw [g_profile_four_of_col_sum_zero hcol c hc, g_profile_four_of_col_sum_zero hPcol c hc]
      dsimp only [S_A2, S_A4, S_B2, S_B4]; ring
    rw [Finset.sum_congr rfl hpt]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Evaluate each of the 4 sums via `bfInner_coeffProd`.
  have h22 :
      ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A2 c * S_B2 c =
      8 * (frobNormSq X) ^ 2 + 16 * frobNormSq (X * Xᵀ) := by
    have hswap :
        ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A2 c * S_B2 c =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          ∑ c ∈ profilesK n 4,
            (profileFactorial c : ℝ) * coeffProd (pair4 X i₁ i₂) c * coeffProd (pair4 P j₁ j₂) c := by
      dsimp only [S_A2, S_B2]
      have h1 (c : Fin n → ℕ) :
          (profileFactorial c : ℝ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 X i₁ i₂) c) *
            (∑ j₁ : Fin n, ∑ j₂ : Fin n, coeffProd (pair4 P j₁ j₂) c) =
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (profileFactorial c : ℝ) * coeffProd (pair4 X i₁ i₂) c * coeffProd (pair4 P j₁ j₂) c := by
        rw [Finset.mul_sum (a := (profileFactorial c : ℝ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum (a := (profileFactorial c : ℝ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hswap]
    simp_rw [bfInner_coeffProd]
    have hinner (i₁ i₂ j₁ j₂ : Fin n) :
        ∑ π : Equiv.Perm (Fin 4),
          ∏ a : Fin 4, ∑ r : Fin n, pair4 X i₁ i₂ a r * pair4 P j₁ j₂ (π a) r =
        4 * ((X i₁ j₁) ^ 2 * (X i₂ j₂) ^ 2 + (X i₁ j₂) ^ 2 * (X i₂ j₁) ^ 2) +
          16 * (X i₁ j₁ * X i₁ j₂ * X i₂ j₁ * X i₂ j₂) := by
      have hpt (π : Equiv.Perm (Fin 4)) (a : Fin 4) :
          ∑ r : Fin n, pair4 X i₁ i₂ a r * pair4 P j₁ j₂ (π a) r =
          if a.1 < 2 then (if (π a).1 < 2 then X i₁ j₁ else X i₁ j₂)
          else (if (π a).1 < 2 then X i₂ j₁ else X i₂ j₂) := by
        unfold pair4
        by_cases ha : a.1 < 2 <;> by_cases hpa : (π a).1 < 2 <;> simp [ha, hpa, hdot]
      simp_rw [hpt]
      exact perm4_pair4_contraction (X i₁ j₁) (X i₁ j₂) (X i₂ j₁) (X i₂ j₂)
    simp_rw [hinner]
    -- Sum `4*(X_{i1,j1}^2 X_{i2,j2}^2 + X_{i1,j2}^2 X_{i2,j1}^2) + 16*(X_{i1,j1} X_{i1,j2} X_{i2,j1} X_{i2,j2})`.
    have hf1 :
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (X i₁ j₁) ^ 2 * (X i₂ j₂) ^ 2 = (frobNormSq X) ^ 2 := by
      unfold frobNormSq
      rw [sq]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    have hf2 :
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (X i₁ j₂) ^ 2 * (X i₂ j₁) ^ 2 = (frobNormSq X) ^ 2 := by
      calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
              (X i₁ j₂) ^ 2 * (X i₂ j₁) ^ 2
          = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n, ∑ j₁ : Fin n,
              (X i₁ j₂) ^ 2 * (X i₂ j₁) ^ 2 := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = (frobNormSq X) ^ 2 := hf1
    have hf3 :
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          X i₁ j₁ * X i₁ j₂ * X i₂ j₁ * X i₂ j₂ = frobNormSq (X * Xᵀ) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have hexp_sum :
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (4 * ((X i₁ j₁) ^ 2 * (X i₂ j₂) ^ 2 + (X i₁ j₂) ^ 2 * (X i₂ j₁) ^ 2) +
            16 * (X i₁ j₁ * X i₁ j₂ * X i₂ j₁ * X i₂ j₂)) =
        4 * (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, (X i₁ j₁) ^ 2 * (X i₂ j₂) ^ 2) +
        4 * (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, (X i₁ j₂) ^ 2 * (X i₂ j₁) ^ 2) +
        16 * (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          X i₁ j₁ * X i₁ j₂ * X i₂ j₁ * X i₂ j₂) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp_sum, hf1, hf2, hf3]
    ring
  have h24 :
      ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A2 c * S_B4 c =
      24 * ∑ j : Fin n, ((Xᵀ * X) j j) ^ 2 := by
    have hswap :
        ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A2 c * S_B4 c =
        ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          ∑ c ∈ profilesK n 4,
            (profileFactorial c : ℝ) * coeffProd (pair4 X i₁ i₂) c *
              coeffProd (fun _ : Fin 4 => P j) c := by
      dsimp only [S_A2, S_B4]
      have h1 (c : Fin n → ℕ) :
          (profileFactorial c : ℝ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, coeffProd (pair4 X i₁ i₂) c) *
            (∑ j : Fin n, coeffProd (fun _ : Fin 4 => P j) c) =
          ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            (profileFactorial c : ℝ) * coeffProd (pair4 X i₁ i₂) c *
              coeffProd (fun _ : Fin 4 => P j) c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    rw [hswap]
    simp_rw [bfInner_coeffProd]
    have hinner (j i₁ i₂ : Fin n) :
        ∑ π : Equiv.Perm (Fin 4),
          ∏ a : Fin 4, ∑ r : Fin n, pair4 X i₁ i₂ a r * P j r =
        24 * ((X i₁ j) ^ 2 * (X i₂ j) ^ 2) := by
      have hpt (a : Fin 4) : ∑ r : Fin n, pair4 X i₁ i₂ a r * P j r =
          if a.1 < 2 then X i₁ j else X i₂ j := by
        unfold pair4; by_cases ha : a.1 < 2 <;> simp [ha, hdot]
      simp_rw [hpt, Fin.prod_univ_four]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num [Nat.factorial]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring
  have h42 :
      ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A4 c * S_B2 c =
      24 * ∑ i : Fin n, ((X * Xᵀ) i i) ^ 2 := by
    have hswap :
        ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A4 c * S_B2 c =
        ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          ∑ c ∈ profilesK n 4,
            (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 4 => X i) c *
              coeffProd (pair4 P j₁ j₂) c := by
      dsimp only [S_A4, S_B2]
      have h1 (c : Fin n → ℕ) :
          (profileFactorial c : ℝ) * (∑ i : Fin n, coeffProd (fun _ : Fin 4 => X i) c) *
            (∑ j₁ : Fin n, ∑ j₂ : Fin n, coeffProd (pair4 P j₁ j₂) c) =
          ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 4 => X i) c *
              coeffProd (pair4 P j₁ j₂) c := by
        rw [Finset.mul_sum (a := (profileFactorial c : ℝ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hswap]
    simp_rw [bfInner_coeffProd]
    have hinner (i j₁ j₂ : Fin n) :
        ∑ π : Equiv.Perm (Fin 4),
          ∏ a : Fin 4, ∑ r : Fin n, X i r * pair4 P j₁ j₂ (π a) r =
        24 * ((X i j₁) ^ 2 * (X i j₂) ^ 2) := by
      have hpt (π : Equiv.Perm (Fin 4)) :
          ∏ a : Fin 4, ∑ r : Fin n, X i r * pair4 P j₁ j₂ (π a) r =
          (X i j₁) ^ 2 * (X i j₂) ^ 2 := by
        have hreidx :
            ∏ a : Fin 4, ∑ r : Fin n, X i r * pair4 P j₁ j₂ (π a) r =
            ∏ b : Fin 4, ∑ r : Fin n, X i r * pair4 P j₁ j₂ b r :=
          Fintype.prod_equiv π _ _ (fun _ => rfl)
        rw [hreidx, Fin.prod_univ_four]
        simp [pair4, hdot]; ring
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num [Nat.factorial]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  have h44 :
      ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A4 c * S_B4 c =
      24 * ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 4 := by
    have hswap :
        ∑ c ∈ profilesK n 4, (profileFactorial c : ℝ) * S_A4 c * S_B4 c =
        ∑ i : Fin n, ∑ j : Fin n,
          ∑ c ∈ profilesK n 4,
            (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 4 => X i) c *
              coeffProd (fun _ : Fin 4 => P j) c := by
      dsimp only [S_A4, S_B4]
      have h1 (c : Fin n → ℕ) :
          (profileFactorial c : ℝ) * (∑ i : Fin n, coeffProd (fun _ : Fin 4 => X i) c) *
            (∑ j : Fin n, coeffProd (fun _ : Fin 4 => P j) c) =
          ∑ i : Fin n, ∑ j : Fin n,
            (profileFactorial c : ℝ) * coeffProd (fun _ : Fin 4 => X i) c *
              coeffProd (fun _ : Fin 4 => P j) c := by
        rw [Finset.mul_sum (a := (profileFactorial c : ℝ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap]
    simp_rw [bfInner_coeffProd]
    have hpt (i j : Fin n) :
        ∑ _π : Equiv.Perm (Fin 4), ∏ _a : Fin 4, (∑ r : Fin n, X i r * P j r) = 24 * (X i j) ^ 4 := by
      simp only [hdot, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
      norm_num [Nat.factorial]
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hsplit, h22, h24, h42, h44]
  ring

/-- Lemma L6(3a): `|T_3(X)| ≤ (2 / 3) * ρ^3`. -/
lemma abs_T_k_three_le {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    |T_k X 3| ≤ (2 / 3 : ℝ) * (Real.sqrt (frobNormSq X)) ^ 3 := by
  rw [T_k_three_zeroSum hn hrow hcol, abs_mul, abs_of_nonneg (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set ρ := Real.sqrt (frobNormSq X)
  have hρsq : ρ ^ 2 = frobNormSq X := Real.sq_sqrt (frobNormSq_nonneg X)
  have hentry (i j : Fin n) : |X i j| ≤ ρ := by
    have hsq : (X i j) ^ 2 ≤ frobNormSq X := by
      unfold frobNormSq
      exact (Finset.single_le_sum (fun j' _ => sq_nonneg (X i j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (X i' j'))
          (Finset.mem_univ i))
    have hle : (X i j) ^ 2 ≤ ρ ^ 2 := hρsq.symm ▸ hsq
    exact abs_le_of_sq_le_sq hle (Real.sqrt_nonneg _)
  calc |∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 3|
      ≤ ∑ i : Fin n, |∑ j : Fin n, (X i j) ^ 3| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(X i j) ^ 3| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ρ * (X i j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(X i j) ^ 3| = |X i j| * (X i j) ^ 2 := by
          rw [abs_pow, pow_succ', sq_abs]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hentry i j) (sq_nonneg _)
    _ = ρ * frobNormSq X := by unfold frobNormSq; simp_rw [← Finset.mul_sum]
    _ = ρ ^ 3 := by rw [← hρsq]; ring

/-- Lemma L6(3b): `T_4(X) ≥ -(3 / 2) * ρ^4`. -/
lemma T_k_four_ge {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    -(3 / 2 : ℝ) * (frobNormSq X) ^ 2 ≤ T_k X 4 := by
  rw [T_k_four_zeroSum hn hrow hcol]
  have hsum_sq_le : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) →
      ∑ i : Fin n, (f i) ^ 2 ≤ (∑ i : Fin n, f i) ^ 2 := by
    intro f hf
    have hsq : (∑ i : Fin n, f i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f i * f j := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag : (f i) ^ 2 = f i * f i := sq (f i)
    rw [hdiag]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hf i) (hf j)) (Finset.mem_univ i)
  have hR_le : ∑ i : Fin n, ((X * Xᵀ) i i) ^ 2 ≤ (frobNormSq X) ^ 2 := by
    have htr : ∑ i : Fin n, (X * Xᵀ) i i = frobNormSq X := by
      rw [frobNormSq_eq_trace_mul_transpose]; rfl
    rw [← htr]
    exact hsum_sq_le _ fun i => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg (X i k)
  have hC_le : ∑ j : Fin n, ((Xᵀ * X) j j) ^ 2 ≤ (frobNormSq X) ^ 2 := by
    have htr : ∑ j : Fin n, (Xᵀ * X) j j = frobNormSq X := by
      rw [← frobNormSq_transpose, frobNormSq_eq_trace_mul_transpose, Matrix.transpose_transpose]
      rfl
    rw [← htr]
    exact hsum_sq_le _ fun j => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg (X k j)
  have h4_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 4 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hf1_nn : 0 ≤ (frobNormSq X) ^ 2 := sq_nonneg _
  have hf2_nn : 0 ≤ frobNormSq (X * Xᵀ) := frobNormSq_nonneg _
  linarith

/-! ## Section 4: Lemma L7 — Zero-Measure-Theory Parseval–Jensen PSD Bound -/

/-- Pointwise bound `‖(1 + ζ) * exp (-ζ)‖^2 ≤ exp (‖ζ‖^2)` for all `ζ ∈ ℂ`. -/
lemma norm_one_add_mul_exp_neg_sq_le (ζ : ℂ) :
    ‖(1 + ζ) * Complex.exp (-ζ)‖ ^ 2 ≤ Real.exp (‖ζ‖ ^ 2) := by
  rw [norm_mul, mul_pow, Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul]
  have h1 : ‖1 + ζ‖ ^ 2 = 1 + 2 * ζ.re + (ζ.re ^ 2 + ζ.im ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have h2 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2]
  have hexp_le : 1 + (2 * ζ.re + (ζ.re ^ 2 + ζ.im ^ 2)) ≤
      Real.exp (2 * ζ.re + (ζ.re ^ 2 + ζ.im ^ 2)) := by
    linarith [Real.add_one_le_exp (2 * ζ.re + (ζ.re ^ 2 + ζ.im ^ 2))]
  calc (1 + 2 * ζ.re + (ζ.re ^ 2 + ζ.im ^ 2)) * Real.exp ((2 : ℕ) * -ζ.re)
      ≤ Real.exp (2 * ζ.re + (ζ.re ^ 2 + ζ.im ^ 2)) * Real.exp ((2 : ℕ) * -ζ.re) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (ζ.re ^ 2 + ζ.im ^ 2) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Polynomial identity `∏ i, (1 + z * w_i) = ∑ j ∈ range (n + 1), e_j(w) * z^j`. -/
lemma prod_one_add_mul_eq_sum_elemSym {n : ℕ} (w : Fin n → ℂ) (z : ℂ) :
    ∏ i : Fin n, (1 + z * w i) =
      ∑ j ∈ Finset.range (n + 1), elemSymOn Finset.univ j w * z ^ j := by
  classical
  have hcomm : ∏ i : Fin n, (1 + z * w i) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (z * w i + 1) :=
    Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.powerset_univ]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun I _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card = j) =
      Finset.powersetCard j Finset.univ := by ext I; simp [Finset.mem_powersetCard]
  rw [hfilt]
  unfold elemSymOn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [(Finset.mem_powersetCard.mp hI).2, mul_comm]

/-- Pointwise Parseval bound on `‖e_k(w)‖^2` for any zero-sum complex vector `w : Fin n → ℂ`:
`‖e_k(w)‖^2 ≤ (e / k)^k * (∑ i, ‖w i‖^2)^k` for `1 ≤ k ≤ n`. -/
lemma elemSym_norm_sq_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (w : Fin n → ℂ) (hsum0 : ∑ i : Fin n, w i = 0) :
    ‖elemSymOn Finset.univ k w‖ ^ 2 ≤
      (Real.exp 1 / (k : ℝ)) ^ k * (∑ i : Fin n, ‖w i‖ ^ 2) ^ k := by
  set S := ∑ i : Fin n, ‖w i‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · -- If `S = 0`, then `w = 0`, so `e_k(w) = 0`.
    have hw0 : ∀ i : Fin n, w i = 0 := by
      intro i
      have h0 : ‖w i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hS0.symm i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have he0 : elemSymOn Finset.univ k w = 0 := by
      unfold elemSymOn
      refine Finset.sum_eq_zero fun I hI => ?_
      have hne : I.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hI).2]; omega)
      rcases hne with ⟨i, hi⟩
      exact Finset.prod_eq_zero hi (hw0 i)
    rw [he0, norm_zero, zero_pow (by norm_num)]
    positivity
  · -- `S > 0`: use discrete `(n + 1)`-st roots of unity at radius `r = √(k / S)`.
    set r : ℝ := Real.sqrt ((k : ℝ) / S)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) hSpos)
    have hr2 : r ^ 2 = (k : ℝ) / S := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) hS_nn)
    -- Pointwise bound at every `z ∈ ℂ` with `‖z‖ = r`: `‖∏ (1 + z w_i)‖^2 ≤ exp(r^2 S)`.
    have hpt (z : ℂ) (hz : ‖z‖ = r) :
        ‖∑ j ∈ Finset.range (n + 1), elemSymOn Finset.univ j w * z ^ j‖ ^ 2 ≤
        Real.exp (r ^ 2 * S) := by
      rw [← prod_one_add_mul_eq_sum_elemSym]
      have hexp1 : ∏ i : Fin n, Complex.exp (-(z * w i)) = 1 := by
        rw [← Complex.exp_sum]
        have h0 : ∑ i : Fin n, -(z * w i) = 0 := by
          simp_rw [← mul_neg, ← Finset.mul_sum, Finset.sum_neg_distrib, hsum0, neg_zero, mul_zero]
        rw [h0, Complex.exp_zero]
      have hmul :
          ‖∏ i : Fin n, (1 + z * w i)‖ ^ 2 =
          ∏ i : Fin n, ‖(1 + z * w i) * Complex.exp (-(z * w i))‖ ^ 2 := by
        conv_rhs => rw [Finset.prod_pow, ← norm_prod, Finset.prod_mul_distrib, hexp1, mul_one]
      rw [hmul]
      calc ∏ i : Fin n, ‖(1 + z * w i) * Complex.exp (-(z * w i))‖ ^ 2
          ≤ ∏ i : Fin n, Real.exp (‖z * w i‖ ^ 2) :=
            Finset.prod_le_prod (fun _ _ => sq_nonneg _)
              (fun i _ => norm_one_add_mul_exp_neg_sq_le (z * w i))
        _ = Real.exp (∑ i : Fin n, ‖z * w i‖ ^ 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (r ^ 2 * S) := by
            congr 1
            simp_rw [norm_mul, hz, mul_pow, ← Finset.mul_sum]
            rfl
    -- Discrete Parseval over `Fin (n + 1)`:
    -- `(n + 1) * ∑ j ∈ range (n + 1), r^(2j) ‖e_j(w)‖^2 = ∑ t : Fin (n + 1), ‖P(r ζ^t)‖^2`.
    have hparseval :
        ((n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 =
        ∑ t : Fin (n + 1),
          ‖∑ j ∈ Finset.range (n + 1),
            elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j‖ ^ 2 := by
      have hC :
          ∑ t : Fin (n + 1),
            (∑ j ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j) *
            star (∑ j' ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j' w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j') =
          ((n + 1 : ℂ)) * ∑ j ∈ Finset.range (n + 1),
            ((r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 : ℝ) : ℂ) := by
        have hexp (t : Fin (n + 1)) :
            (∑ j ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j) *
            star (∑ j' ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j' w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j') =
            ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
              (elemSymOn Finset.univ j w * star (elemSymOn Finset.univ j' w) * (r : ℂ) ^ (j + j')) *
                ((rootOfUnity (n + 1) ^ t.1) ^ j * star ((rootOfUnity (n + 1) ^ t.1) ^ j')) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [mul_pow, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, pow_add]
          ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hsw :
            ∑ j ∈ Finset.range (n + 1), ∑ t : Fin (n + 1), ∑ j' ∈ Finset.range (n + 1),
              (elemSymOn Finset.univ j w * star (elemSymOn Finset.univ j' w) * (r : ℂ) ^ (j + j')) *
                ((rootOfUnity (n + 1) ^ t.1) ^ j * star ((rootOfUnity (n + 1) ^ t.1) ^ j')) =
            ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
              (elemSymOn Finset.univ j w * star (elemSymOn Finset.univ j' w) * (r : ℂ) ^ (j + j')) *
                ∑ t : Fin (n + 1),
                  ((rootOfUnity (n + 1) ^ t.1) ^ j * star ((rootOfUnity (n + 1) ^ t.1) ^ j')) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
        rw [hsw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hinner :
            ∑ j' ∈ Finset.range (n + 1),
              (elemSymOn Finset.univ j w * star (elemSymOn Finset.univ j' w) * (r : ℂ) ^ (j + j')) *
                ∑ t : Fin (n + 1),
                  ((rootOfUnity (n + 1) ^ t.1) ^ j * star ((rootOfUnity (n + 1) ^ t.1) ^ j')) =
            ∑ j' ∈ Finset.range (n + 1),
              (elemSymOn Finset.univ j w * star (elemSymOn Finset.univ j' w) * (r : ℂ) ^ (j + j')) *
                (if j = j' then (n + 1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun j' hj' => by
            rw [discrete_fourier_orthog (Finset.mem_range.mp hj) (Finset.mem_range.mp hj')]
            push_cast; rfl
        rw [hinner, Finset.sum_eq_single j (fun j' _ hne => by rw [if_neg hne.symm, mul_zero])
          (fun h => (h hj).elim), if_pos rfl]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← two_mul]
        push_cast; ring
      have hre := congr_arg Complex.re hC
      have hlhs :
          (∑ t : Fin (n + 1),
            (∑ j ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j) *
            star (∑ j' ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j' w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j')).re =
          ∑ t : Fin (n + 1),
            ‖∑ j ∈ Finset.range (n + 1),
              elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hrhs :
          (((n + 1 : ℂ)) * ∑ j ∈ Finset.range (n + 1),
            ((r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 : ℝ) : ℂ)).re =
          ((n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 := by
        have h1 : ((n + 1 : ℂ)) * ∑ j ∈ Finset.range (n + 1),
            ((r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 : ℝ) : ℂ) =
            ((((n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1),
              r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.ofReal_re]
      linarith
    have hsum_le :
        ∑ t : Fin (n + 1),
          ‖∑ j ∈ Finset.range (n + 1),
            elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j‖ ^ 2 ≤
        ((n + 1 : ℝ)) * Real.exp (r ^ 2 * S) := by
      calc ∑ t : Fin (n + 1),
              ‖∑ j ∈ Finset.range (n + 1),
                elemSymOn Finset.univ j w * ((r : ℂ) * rootOfUnity (n + 1) ^ t.1) ^ j‖ ^ 2
          ≤ ∑ _t : Fin (n + 1), Real.exp (r ^ 2 * S) := by
            refine Finset.sum_le_sum fun t _ => hpt _ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              norm_pow, rootOfUnity_norm, one_pow, mul_one]
        _ = ((n + 1 : ℝ)) * Real.exp (r ^ 2 * S) := by simp
    have hterm_le :
        r ^ (2 * k) * ‖elemSymOn Finset.univ k w‖ ^ 2 ≤ Real.exp (r ^ 2 * S) := by
      have h1 : r ^ (2 * k) * ‖elemSymOn Finset.univ k w‖ ^ 2 ≤
          ∑ j ∈ Finset.range (n + 1), r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => r ^ (2 * j) * ‖elemSymOn Finset.univ j w‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      nlinarith [hparseval, hsum_le, h1, hn1_pos]
    have hr2k : r ^ (2 * k) = ((k : ℝ) / S) ^ k := by rw [pow_mul, hr2]
    have hr2S : r ^ 2 * S = (k : ℝ) := by rw [hr2]; field_simp [hSpos.ne']
    rw [hr2k, hr2S] at hterm_le
    have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexpk] at hterm_le
    have hdiv_pos : 0 < ((k : ℝ) / S) ^ k := pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) hSpos) k
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_pow] at hterm_le ⊢
    have hfinal := mul_le_mul_of_nonneg_right hterm_le (div_nonneg (pow_nonneg hS_nn k) (pow_nonneg (Nat.cast_nonneg k) k))
    have hcancel1 : ((k : ℝ) ^ k / S ^ k * ‖elemSymOn Finset.univ k w‖ ^ 2) * (S ^ k / (k : ℝ) ^ k) =
        ‖elemSymOn Finset.univ k w‖ ^ 2 := by
      field_simp [hk_ne, hSpos.ne']
    have hcancel2 : (Real.exp 1) ^ k * (S ^ k / (k : ℝ) ^ k) = (Real.exp 1) ^ k / (k : ℝ) ^ k * S ^ k := by
      ring
    linarith

/-- Elementary factorial product inequality `∏ r ∈ s, (c r)! ≤ (∑ r ∈ s, c r)!`. -/
lemma prod_factorial_le_factorial_sum {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℕ) :
    ∏ r ∈ s, (c r).factorial ≤ (∑ r ∈ s, c r).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := Nat.mul_le_mul_left (c a).factorial ih
    have h2 : (c a).factorial * (∑ r ∈ s, c r).factorial ≤ (c a + ∑ r ∈ s, c r).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (c a) (∑ r ∈ s, c r))
      rw [Nat.add_sub_cancel_left] at hc
      have hpos : 1 ≤ (c a + ∑ r ∈ s, c r).choose (c a) :=
        Nat.choose_pos (Nat.le_add_right _ _)
      nlinarith
    exact h1.trans h2

/-- Elementary Stirling upper bound `(e / k)^k * k! ≤ e * √k` for all `k ≥ 1`. -/
lemma stirling_upper_bound {k : ℕ} (hk : 1 ≤ k) :
    (Real.exp 1 / (k : ℝ)) ^ k * (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ) := by
  -- Step 1: Prove `2 / (2m + 1) < log ((m + 1) / m)` for all `m ≥ 1` via MVT on
  -- `f(t) = log((1 + t)/(1 - t)) - 2t` at `t = 1 / (2m + 1)`.
  have hlog_step : ∀ m : ℕ, 1 ≤ m →
      1 < ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
    intro m hm
    set t : ℝ := 1 / (2 * (m : ℝ) + 1)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    let f : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
    let f' : ℝ → ℝ := fun u => 2 * u ^ 2 / (1 - u ^ 2)
    have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (f' u) u := by
      intro u hu
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u < 1 := hu.2.trans_lt ht1
      have h1p : (1 + u) ≠ 0 := by linarith
      have h1m : (1 - u) ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u :=
        (((hasDerivAt_id u).const_add (1 : ℝ)).log h1p).congr_deriv (by dsimp only [id])
      have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - u)) u := by
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)
        exact (hlin.log h1m).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun x => 2 * x) 2 u :=
        ((hasDerivAt_id u).const_mul (2 : ℝ)).congr_deriv (by ring)
      refine ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv ?_
      dsimp only [f']
      have hsq : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
      rw [hsq]
      field_simp [h1p, h1m]
      ring
    have hcont : ContinuousOn f (Set.Icc 0 t) :=
      fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨c, hcIoo, hc⟩ := exists_hasDerivAt_eq_slope f f' ht0 hcont
      (fun u hu => hf_deriv u ⟨hu.1.le, hu.2.le⟩)
    have hf0 : f 0 = 0 := by dsimp only [f]; simp
    have hfc_pos : 0 < f' c := by
      dsimp only [f']
      have hc0 : 0 < c := hcIoo.1
      have hc1 : c < 1 := hcIoo.2.trans ht1
      have hden : 0 < 1 - c ^ 2 := by nlinarith
      positivity
    rw [hf0, sub_zero, sub_zero] at hc
    have hft_pos : 0 < f t := by
      have : 0 < f t / t := hc ▸ hfc_pos
      exact (div_pos_iff_of_pos_right ht0).mp this
    have hratio : (1 + t) / (1 - t) = ((m : ℝ) + 1) / (m : ℝ) := by
      dsimp only [t]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_ne, h2m1]
      ring
    have hlog_eq : Real.log (1 + t) - Real.log (1 - t) = Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
      rw [← Real.log_div (by linarith) (by linarith), hratio]
    have hgt : 2 * t < Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
      dsimp only [f] at hft_pos; linarith
    have hmul : ((m : ℝ) + 1 / 2) * (2 * t) = 1 := by
      dsimp only [t]
      have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h2m1]
    nlinarith [mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < (m : ℝ) + 1 / 2 by positivity), hmul]
  -- Step 2: Induct on `k ≥ 1` using `a_k := (e/k)^k * k! / (e * √k) ≤ 1`.
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have ih' := ih hm
      -- Show `(e / (m+1))^(m+1) * (m+1)! / (e * √(m+1)) ≤ (e/m)^m * m! / (e * √m)`.
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog := hlog_step m hm
      have hexp_lt : Real.exp 1 < (((m : ℝ) + 1) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) := by
        rw [Real.rpow_def_of_pos (div_pos hm1_pos hm_pos)]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hrpow_eq :
          (((m : ℝ) + 1) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) =
          (((m : ℝ) + 1) / (m : ℝ)) ^ m * (Real.sqrt ((m : ℝ) + 1) / Real.sqrt (m : ℝ)) := by
        rw [Real.rpow_add (div_pos hm1_pos hm_pos), Real.rpow_natCast,
          ← Real.sqrt_eq_rpow, Real.sqrt_div hm1_pos.le]
      rw [hrpow_eq] at hexp_lt
      have hstep :
          (Real.exp 1 / ((m : ℝ) + 1)) ^ (m + 1) * (((m + 1).factorial : ℝ)) /
            (Real.exp 1 * Real.sqrt ((m : ℝ) + 1)) ≤
          (Real.exp 1 / (m : ℝ)) ^ m * (m.factorial : ℝ) / (Real.exp 1 * Real.sqrt (m : ℝ)) := by
        have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac, pow_succ]
        have hsq_m : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hsq_m1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        -- Reduce to `e ≤ ((m+1)/m)^m * (√(m+1)/√m)`!
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlhs_rew :
            ((Real.exp 1 / ((m : ℝ) + 1)) ^ m * (Real.exp 1 / ((m : ℝ) + 1)) *
              (((m : ℝ) + 1) * (m.factorial : ℝ))) * (Real.exp 1 * Real.sqrt (m : ℝ)) =
            (Real.exp 1) ^ (m + 1) * (m.factorial : ℝ) * Real.sqrt (m : ℝ) / ((m : ℝ) + 1) ^ m *
              Real.exp 1 := by
          rw [div_pow, pow_succ]
          field_simp [hm1_pos.ne']
        have hrhs_rew :
            (Real.exp 1 / (m : ℝ)) ^ m * (m.factorial : ℝ) * (Real.exp 1 * Real.sqrt ((m : ℝ) + 1)) =
            (Real.exp 1) ^ (m + 1) * (m.factorial : ℝ) * Real.sqrt (m : ℝ) / ((m : ℝ) + 1) ^ m *
              ((((m : ℝ) + 1) / (m : ℝ)) ^ m * (Real.sqrt ((m : ℝ) + 1) / Real.sqrt (m : ℝ))) := by
          rw [div_pow, div_pow, pow_succ]
          field_simp [hm_pos.ne', hm1_pos.ne', hsq_m]
        rw [hlhs_rew, hrhs_rew]
        exact mul_le_mul_of_nonneg_left hexp_lt.le (by positivity)
      have hih_div : (Real.exp 1 / (m : ℝ)) ^ m * (m.factorial : ℝ) /
          (Real.exp 1 * Real.sqrt (m : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr ih'
      have hle1 : (Real.exp 1 / ((m : ℝ) + 1)) ^ (m + 1) * ((m + 1).factorial : ℝ) /
          (Real.exp 1 * Real.sqrt ((m : ℝ) + 1)) ≤ 1 := hstep.trans hih_div
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact (div_le_one (by positivity)).mp hle1

/-- Lemma L7 (Zero-Measure-Theory Parseval–Jensen PSD Bound):
For every `n × n` real symmetric PSD matrix `H ⪰ 0` with `H 1 = 0` and every `1 ≤ k ≤ n`,
`T_k(H) ≤ (e / k)^k * k! * (tr H)^k ≤ e * √k * (tr H)^k`. -/
theorem T_k_posSemidef_zeroSum_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, H i j = 0) :
    T_k H k ≤ (Real.exp 1 / (k : ℝ)) ^ k * (k.factorial : ℝ) * (H.trace) ^ k ∧
      T_k H k ≤ Real.exp 1 * Real.sqrt (k : ℝ) * (H.trace) ^ k := by
  -- Spectral factorization `H = U * Uᵀ` where `U = U_orth * diag(√λ)` and `Uᵀ * U = diag(λ)`.
  let Uorth : Matrix (Fin n) (Fin n) ℝ := hH.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.isHermitian.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun r => Real.sqrt (lam r)
  let U : Matrix (Fin n) (Fin n) ℝ := Uorth * D
  have hspec : H = Uorth * Matrix.diagonal lam * Uorthᵀ := by
    simpa [Uorth, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.isHermitian.spectral_theorem
  have hUU_orth : Uorthᵀ * Uorth = 1 := by
    simpa [Uorth, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hH_eq : H = U * Uᵀ := by
    have hDD : D * D = Matrix.diagonal lam := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext r; exact Real.mul_self_sqrt (hH.eigenvalues_nonneg r)
    calc H = Uorth * Matrix.diagonal lam * Uorthᵀ := hspec
      _ = Uorth * (D * D) * Uorthᵀ := by rw [hDD]
      _ = (Uorth * D) * (Dᵀ * Uorthᵀ) := by rw [hDT]; simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [Matrix.transpose_mul]
  have hUTU : Uᵀ * U = Matrix.diagonal lam := by
    calc Uᵀ * U = (Dᵀ * Uorthᵀ) * (Uorth * D) := by rw [Matrix.transpose_mul]
      _ = D * (Uorthᵀ * Uorth) * D := by rw [hDT]; simp only [Matrix.mul_assoc]
      _ = D * D := by rw [hUU_orth, Matrix.mul_one]
      _ = Matrix.diagonal lam := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext r; exact Real.mul_self_sqrt (hH.eigenvalues_nonneg r)
  have htr : H.trace = ∑ r : Fin n, lam r := by
    rw [hH_eq, Matrix.trace_mul_comm, hUTU, Matrix.trace_diagonal]
  -- Columns of `U` sum to zero since `∑ r, (∑ i, U i r)^2 = 1ᵀ H 1 = 0`.
  have hUcol : ∀ r : Fin n, ∑ i : Fin n, U i r = 0 := by
    have hsum0 : ∑ r : Fin n, (∑ i : Fin n, U i r) ^ 2 = 0 := by
      have h1 : ∑ r : Fin n, (∑ i : Fin n, U i r) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, H i j := by
        rw [hH_eq]
        simp only [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [h1]
      exact Finset.sum_eq_zero fun i _ => hrow i
    intro r
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r))
  -- For every discrete-torus point `ω_r = ζ^(α r)`, `w = U *ᵥ ω` has zero sum and `∑ ‖w_i‖^2 = tr H`.
  have htorus_pt (α : Fin n → Fin (k + 1)) :
      ‖∑ c ∈ profilesK n k, (g_profile k U c : ℂ) *
        ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r‖ ^ 2 ≤
      (Real.exp 1 / (k : ℝ)) ^ k * (H.trace) ^ k := by
    let z : Fin n → ℂ := fun r => rootOfUnity (k + 1) ^ (α r).1
    let w : Fin n → ℂ := fun i => ∑ r : Fin n, (U i r : ℂ) * z r
    rw [← elemSym_mulVec_eq_sum_g_profile k U z]
    have hw_sum : ∑ i : Fin n, w i = 0 := by
      dsimp only [w]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ i : Fin n, (U i r : ℂ)) = ((∑ i : Fin n, U i r : ℝ) : ℂ) := by push_cast; rfl
      rw [this, hUcol r]; simp
    have hw_norm : ∑ i : Fin n, ‖w i‖ ^ 2 = H.trace := by
      have hC : ∑ i : Fin n, w i * star (w i) = (H.trace : ℂ) := by
        have h1 (i : Fin n) : w i * star (w i) =
            ∑ r : Fin n, ∑ s : Fin n, ((U i r * U i s : ℝ) : ℂ) * (z r * star (z s)) := by
          dsimp only [w]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        have hsw :
            ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n,
              ((U i r * U i s : ℝ) : ℂ) * (z r * star (z s)) =
            ∑ r : Fin n, ∑ s : Fin n,
              ((∑ i : Fin n, U i r * U i s : ℝ) : ℂ) * (z r * star (z s)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => by push_cast; rw [Finset.sum_mul]
        rw [hsw]
        have hentry (r s : Fin n) : ∑ i : Fin n, U i r * U i s = if r = s then lam r else 0 := by
          have := congr_fun (congr_fun hUTU r) s
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal] using this
        simp_rw [hentry]
        rw [htr]
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r (fun s _ hne => by rw [if_neg hne.symm]; simp)
          (fun h => (h (Finset.mem_univ r)).elim), if_pos rfl]
        have hz1 : z r * star (z r) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have : ‖z r‖ = 1 := by dsimp only [z]; rw [norm_pow, rootOfUnity_norm, one_pow]
          rw [this]; simp
        rw [hz1, mul_one]
      have hre := congr_arg Complex.re hC
      rw [Complex.re_sum, Complex.ofReal_re] at hre
      have hlhs : ∑ i : Fin n, (w i * star (w i)).re = ∑ i : Fin n, ‖w i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      linarith
    rw [← hw_norm]
    exact elemSym_norm_sq_le hk1 hkn w hw_sum
  -- Average over the discrete `(k + 1)`-torus and multiply by `k!`.
  have hsum_g :
      ∑ c ∈ profilesK n k, (g_profile k U c) ^ 2 ≤ (Real.exp 1 / (k : ℝ)) ^ k * (H.trace) ^ k := by
    have hP := torus_parseval (n := n) (k := k) (g_profile k U)
    have hle :
        ((k + 1 : ℝ) ^ n) * ∑ c ∈ profilesK n k, (g_profile k U c) ^ 2 ≤
        ((k + 1 : ℝ) ^ n) * ((Real.exp 1 / (k : ℝ)) ^ k * (H.trace) ^ k) := by
      rw [← hP]
      calc ∑ α : Fin n → Fin (k + 1),
              ‖∑ c ∈ profilesK n k, (g_profile k U c : ℂ) *
                ∏ r : Fin n, (rootOfUnity (k + 1) ^ (α r).1) ^ c r‖ ^ 2
          ≤ ∑ _α : Fin n → Fin (k + 1), (Real.exp 1 / (k : ℝ)) ^ k * (H.trace) ^ k :=
            Finset.sum_le_sum fun α _ => htorus_pt α
        _ = ((k + 1 : ℝ) ^ n) * ((Real.exp 1 / (k : ℝ)) ^ k * (H.trace) ^ k) := by
            simp
    have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ n := by positivity
    nlinarith
  have hbound1 :
      T_k H k ≤ (Real.exp 1 / (k : ℝ)) ^ k * (k.factorial : ℝ) * (H.trace) ^ k := by
    conv_lhs => rw [hH_eq]
    rw [T_k_mul_transpose_eq_bfInner]
    calc ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * g_profile k U c * g_profile k U c
        = ∑ c ∈ profilesK n k, (profileFactorial c : ℝ) * (g_profile k U c) ^ 2 :=
          Finset.sum_congr rfl fun c _ => by ring
      _ ≤ ∑ c ∈ profilesK n k, (k.factorial : ℝ) * (g_profile k U c) ^ 2 := by
          refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hle : profileFactorial c ≤ k.factorial := by
            unfold profileFactorial
            rw [← profileK_sum hc]
            exact prod_factorial_le_factorial_sum Finset.univ c
          exact_mod_cast hle
      _ = (k.factorial : ℝ) * ∑ c ∈ profilesK n k, (g_profile k U c) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (k.factorial : ℝ) * ((Real.exp 1 / (k : ℝ)) ^ k * (H.trace) ^ k) :=
          mul_le_mul_of_nonneg_left hsum_g (Nat.cast_nonneg _)
      _ = (Real.exp 1 / (k : ℝ)) ^ k * (k.factorial : ℝ) * (H.trace) ^ k := by ring
  have htr_nn : 0 ≤ H.trace := hH.trace_nonneg
  have hbound2 : T_k H k ≤ Real.exp 1 * Real.sqrt (k : ℝ) * (H.trace) ^ k := by
    exact hbound1.trans (mul_le_mul_of_nonneg_right (stirling_upper_bound hk1) (pow_nonneg htr_nn k))
  exact ⟨hbound1, hbound2⟩

/-! ## Section 5: Lemma L8 (`1 ≤ c_{n,k} ≤ e^k`) & Lemma L9 (Generating-Function Bound) -/

/-- Helper product representation of `c_{n,k}`: `c_{n,k} = ∏ j ∈ range k, n / (n - j)`. -/
lemma c_nk_eq_prod {n k : ℕ} (hkn : k ≤ n) :
    c_nk n k = ∏ j ∈ Finset.range k, (n : ℝ) / ((n - j : ℕ) : ℝ) := by
  unfold c_nk
  have hprod_den :
      ((n - k).factorial : ℝ) * ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) = (n.factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hmn : m ≤ n := by omega
      rw [Finset.prod_range_succ]
      have hfac : ((n - m).factorial : ℝ) = ((n - m : ℕ) : ℝ) * ((n - (m + 1)).factorial : ℝ) := by
        have h := Nat.mul_factorial_pred (show n - m ≠ 0 by omega)
        have hsub : n - m - 1 = n - (m + 1) := by omega
        rw [hsub] at h
        exact_mod_cast h.symm
      calc ((n - (m + 1)).factorial : ℝ) *
              ((∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ)) * ((n - m : ℕ) : ℝ))
          = (((n - m : ℕ) : ℝ) * ((n - (m + 1)).factorial : ℝ)) *
              ∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ) := by ring
        _ = ((n - m).factorial : ℝ) * ∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ) := by rw [← hfac]
        _ = (n.factorial : ℝ) := ih hmn
  have hprod_num : ∏ _j ∈ Finset.range k, (n : ℝ) = (n : ℝ) ^ k := by simp
  rw [Finset.prod_div_distrib, hprod_num]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden_ne : ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have : j < k := Finset.mem_range.mp hj
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hfac_ne hden_ne]
  calc (n : ℝ) ^ k * ((n - k).factorial : ℝ) * ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)
      = (n : ℝ) ^ k * (((n - k).factorial : ℝ) * ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) := by ring
    _ = (n : ℝ) ^ k * (n.factorial : ℝ) := by rw [hprod_den]

/-- Lemma L8 (3-line elementary bound): For all `1 ≤ k ≤ n`, `1 ≤ c_{n,k} ≤ e^k`. -/
theorem c_nk_bounds {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ c_nk n k ∧ c_nk n k ≤ (Real.exp 1) ^ k := by
  rw [c_nk_eq_prod hkn]
  constructor
  · calc (1 : ℝ) = ∏ _j ∈ Finset.range k, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range k, (n : ℝ) / ((n - j : ℕ) : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          rw [one_le_div (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast Nat.sub_le n j
  · have hmono :
        ∏ j ∈ Finset.range k, (n : ℝ) / ((n - j : ℕ) : ℝ) ≤
        ∏ j ∈ Finset.range k, (k : ℝ) / ((k - j : ℕ) : ℝ) := by
      refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
      have hc1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by rw [Nat.cast_sub (by omega)]
      have hc2 : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [hc1, hc2]
      have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hkk : ∏ j ∈ Finset.range k, (k : ℝ) / ((k - j : ℕ) : ℝ) = (k : ℝ) ^ k / (k.factorial : ℝ) := by
      have h := c_nk_eq_prod (n := k) (k := k) le_rfl
      unfold c_nk at h
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at h
      exact h.symm
    have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
      have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
      linarith
    exact hmono.trans (hkk ▸ hexp_term)

/-- Elementary 1D bound `(1 - r) * exp (r / (1 - r)) ≤ exp ((3 / 2) * r^2)` for `r ∈ [0, 1/2]`. -/
private lemma one_sub_mul_exp_div_le {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    (1 - r) * Real.exp (r / (1 - r)) ≤ Real.exp ((3 / 2 : ℝ) * r ^ 2) := by
  -- Step 1: `(1 - r) * exp (r + r^2 / 2) ≤ 1` since its derivative is `-r^2 * exp(r + r^2/2) ≤ 0`.
  let g : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hg_le : g r ≤ g 0 := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · exact le_rfl
    · have hderiv : ∀ t : ℝ, HasDerivAt g (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := by
        intro t
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ => u + u ^ 2 / 2) (1 + t) t := by
          have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          exact ((hasDerivAt_id t).fun_add (hsq.div_const 2)).congr_deriv (by ring)
        exact (h1.fun_mul (h2.exp)).congr_deriv (by ring)
      have hcont : ContinuousOn g (Set.Icc 0 r) :=
        fun t _ => (hderiv t).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g
        (fun t => -(t ^ 2) * Real.exp (t + t ^ 2 / 2)) hrpos hcont (fun t _ => hderiv t)
      have hneg : -(c ^ 2) * Real.exp (c + c ^ 2 / 2) ≤ 0 := by
        have := Real.exp_pos (c + c ^ 2 / 2); nlinarith [sq_nonneg c]
      rw [hc, sub_zero, div_le_iff₀ hrpos, zero_mul] at hneg
      linarith
  have hg0 : g 0 = 1 := by dsimp only [g]; simp
  rw [hg0] at hg_le
  have h1r_le : 1 - r ≤ Real.exp (-(r + r ^ 2 / 2)) := by
    have := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (-(r + r ^ 2 / 2))).le
    dsimp only [g] at this
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at this
    exact this
  calc (1 - r) * Real.exp (r / (1 - r))
      ≤ Real.exp (-(r + r ^ 2 / 2)) * Real.exp (r / (1 - r)) :=
        mul_le_mul_of_nonneg_right h1r_le (Real.exp_pos _).le
    _ = Real.exp (r / (1 - r) - r - r ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((3 / 2 : ℝ) * r ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h1r_pos : 0 < 1 - r := by linarith
        have hdiff : (3 / 2 : ℝ) * r ^ 2 - (r / (1 - r) - r - r ^ 2 / 2) =
            r ^ 2 * (1 - 2 * r) / (1 - r) := by
          field_simp [h1r_pos.ne']
          ring
        have hnn : 0 ≤ r ^ 2 * (1 - 2 * r) / (1 - r) :=
          div_nonneg (mul_nonneg (sq_nonneg r) (by linarith)) h1r_pos.le
        linarith

/-- Lemma L9 (Generating-Function Bound): For all `1 ≤ k ≤ n`,
`c_{n,k} * T_k(I_n - J_n) ≤ (4 * e^(3/4) * n / k)^(k / 2)`. -/
theorem c_nk_mul_T_k_I_sub_J_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    c_nk n k * T_k ((1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n) k ≤
      (4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set P := (1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n
  -- Step 1: `P` is symmetric idempotent (`P * Pᵀ = P`), so `T_k P j ≥ 0` for all `j`.
  have hP_symm : Pᵀ = P := by rw [Matrix.transpose_sub, Matrix.transpose_one, J_mat_transpose]
  have hP_idem : P * Pᵀ = P := by
    rw [hP_symm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      J_mat_mul_self hn_pos]
    abel
  have hT_nn : ∀ j : ℕ, 0 ≤ T_k P j := fun j => by
    rw [← hP_idem]; exact T_k_mul_transpose_self_nonneg j P
  -- Step 2: For any `r ∈ (0, 1/2]`, `c_{n,k} T_k(P) r^k ≤ Φ(A_r) ≤ (1 - r)^n * exp(n r / (1 - r))`.
  set r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) / (n : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    have hle1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hkn)
    have hsq : Real.sqrt ((k : ℝ) / (n : ℝ)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hle1
    dsimp only [r]; linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hAr_eq : uniformAddId n r = J_mat n + r • P := by
    ext i j; simp only [uniformAddId, P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hPhi_exp :
      Phi (uniformAddId n r) = ∑ j ∈ Finset.range (n + 1), c_nk n j * T_k P j * r ^ j := by
    rw [hAr_eq, Phi_J_mat_add hn_pos (r • P)]
    refine Finset.sum_congr rfl fun j _ => by rw [T_k_smul]; ring
  have hterm_le_Phi : c_nk n k * T_k P k * r ^ k ≤ Phi (uniformAddId n r) := by
    rw [hPhi_exp]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (mul_nonneg (by unfold c_nk; positivity) (hT_nn j)) (pow_nonneg hr_pos.le j))
      (Finset.mem_range.mpr (by omega))
  -- Exact closed form for `Phi (uniformAddId n r)` via `q_profile_uniformAddId` at `c = 1`.
  have hPhi_closed :
      Phi (uniformAddId n r) =
      (1 - r) ^ n * ∑ j ∈ Finset.range (n + 1), ((n : ℝ) * r / (1 - r)) ^ j / (j.factorial : ℝ) := by
    have h1_mem : (fun _ : Fin n => (1 : ℕ)) ∈ profiles n := (mem_profiles_iff _).mpr (by simp)
    have hperm := q_profile_uniformAddId r h1_mem
    rw [q_profile_ones] at hperm
    unfold Phi d_n
    rw [hperm]
    simp only [Nat.cast_one, Finset.prod_const_one, mul_one]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
      (g := Finset.card)
      (fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))))]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = j) =
        Finset.powersetCard j Finset.univ := by ext T; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst :
        ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ((n - T.card).factorial : ℝ) * ((1 - r) / (n : ℝ)) ^ (n - T.card) * r ^ T.card =
        ((n.choose j : ℕ) : ℝ) * (((n - j).factorial : ℝ) * ((1 - r) / (n : ℝ)) ^ (n - j) * r ^ j) := by
      have hpt : ∀ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ((n - T.card).factorial : ℝ) * ((1 - r) / (n : ℝ)) ^ (n - T.card) * r ^ T.card =
          ((n - j).factorial : ℝ) * ((1 - r) / (n : ℝ)) ^ (n - j) * r ^ j := by
        intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    have hchoose : ((n.choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
    have hch_ne : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne'
    have hfac_nj : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hpow_n : (n : ℝ) ^ n = (n : ℝ) ^ j * (n : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    have hpow_1r : (1 - r) ^ n = (1 - r) ^ j * (1 - r) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [← hchoose, div_pow, div_pow, mul_pow, hpow_n, hpow_1r]
    field_simp [hnR.ne', h1r_pos.ne', hch_ne, hfac_j, hfac_nj]
    try ring
  -- Step 3: Upper bound `Phi (uniformAddId n r) ≤ ((1 - r) * exp(r / (1 - r)))^n ≤ exp((3/2) n r^2)`.
  have hPhi_ub : Phi (uniformAddId n r) ≤ Real.exp ((3 / 8 : ℝ) * (k : ℝ)) := by
    rw [hPhi_closed]
    have hsum_exp : ∑ j ∈ Finset.range (n + 1), ((n : ℝ) * r / (1 - r)) ^ j / (j.factorial : ℝ) ≤
        Real.exp ((n : ℝ) * r / (1 - r)) :=
      Real.sum_le_exp_of_nonneg (by positivity) (n + 1)
    have hpow_exp : (1 - r) ^ n * Real.exp ((n : ℝ) * r / (1 - r)) =
        ((1 - r) * Real.exp (r / (1 - r))) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hstep1 : Phi (uniformAddId n r) ≤ ((1 - r) * Real.exp (r / (1 - r))) ^ n := by
      rw [hPhi_closed, ← hpow_exp]
      exact mul_le_mul_of_nonneg_left hsum_exp (pow_nonneg h1r_pos.le n)
    have hstep2 : ((1 - r) * Real.exp (r / (1 - r))) ^ n ≤ Real.exp ((3 / 2 : ℝ) * (n : ℝ) * r ^ 2) := by
      have h1 := pow_le_pow_left₀ (mul_nonneg h1r_pos.le (Real.exp_pos _).le)
        (one_sub_mul_exp_div_le hr_pos.le hr_half) n
      rw [← Real.exp_nat_mul] at h1
      have harg : (n : ℝ) * ((3 / 2 : ℝ) * r ^ 2) = (3 / 2 : ℝ) * (n : ℝ) * r ^ 2 := by ring
      rwa [harg] at h1
    have hr2 : r ^ 2 = (1 / 4 : ℝ) * ((k : ℝ) / (n : ℝ)) := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have harg_eq : (3 / 2 : ℝ) * (n : ℝ) * r ^ 2 = (3 / 8 : ℝ) * (k : ℝ) := by
      rw [hr2]; field_simp [hnR.ne']; ring
    rw [hPhi_closed] at hstep1
    exact hstep1.trans (harg_eq ▸ hstep2)
  -- Step 4: Divide by `r^k = (k / (4n))^(k/2)`.
  have hdiv : c_nk n k * T_k P k ≤ Real.exp ((3 / 8 : ℝ) * (k : ℝ)) / r ^ k :=
    (le_div_iff₀ (pow_pos hr_pos k)).mpr (hterm_le_Phi.trans hPhi_ub)
  have hrhs_eq :
      Real.exp ((3 / 8 : ℝ) * (k : ℝ)) / r ^ k =
      (4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) := by
    have hr_rpow : r ^ k = ((k : ℝ) / (4 * (n : ℝ))) ^ ((k : ℝ) / 2) := by
      have hr2 : r ^ 2 = (k : ℝ) / (4 * (n : ℝ)) := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h1 : (k : ℝ) = 2 * ((k : ℝ) / 2) := by ring
      conv_lhs => rw [← Real.rpow_natCast r k, h1, Real.rpow_mul hr_pos.le, Real.rpow_two, hr2]
    have hexp_rpow : Real.exp ((3 / 8 : ℝ) * (k : ℝ)) =
        (Real.exp (3 / 4 : ℝ)) ^ ((k : ℝ) / 2) := by
      rw [← Real.exp_mul]
      congr 1; ring
    rw [hr_rpow, hexp_rpow, ← Real.div_rpow (Real.exp_pos _).le (by positivity)]
    congr 1
    field_simp [hnR.ne', hkR.ne']
  rwa [hrhs_eq] at hdiv

end GyiresConjecture20
