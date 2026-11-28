import Conjectures.LiebOrder5.Order5Complete
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): Complete Intransitive Resolution

This file proves Lieb's General Subgroup Permanental Dominance Conjecture unconditionally for
EVERY intransitive subgroup `H : Subgroup (Equiv.Perm (Fin 6))` (all 40 intransitive conjugacy
classes, 1,176 subgroups, 207 irreducible characters) and EVERY finite-dimensional irreducible
complex representation `ρ : Representation ℂ H V`:

1. **General Lieb Block Permanent Inequality & Slice Positivity (`lieb_slice_nonneg`,
   `lieb_block_sum`, `lieb_block_2_4`, `lieb_block_3_3`, `lieb_block_3_3_with_L3`):**
   Self-contained Gram-SOS proof of `L_s(A).re ≥ 0` for arbitrary block partition `(m, k)` and
   crossing count `s`, yielding `(1, 5)`, `(2, 4)`, `(3, 3)`, and `L_0 + L_3 ≤ per`.
2. **Self-Contained `3 × 3` Chollet Inequality (`chollet_3x3`):**
   Pure polynomial proof of `per(A₁ ⊙ A₂) ≤ per(A₁) * per(A₂)` for `3 × 3` Hermitian PSD matrices.
3. **Schur Nonnegativity for Order 3 (`order3_c3_immanant_re_nonneg`, `order3_s3_immanant_re_nonneg`).**
4. **Uniform Intransitive Dominance (`order6_intransitive_dominance`):**
   - Fixed point (`H ≤ S_1 × S_5`, 19 classes) via Lieb `(1, 5)` + `LiebOrder5.order5_all_subgroups`.
   - Invariant 2-set (`H ≤ S_2 × S_4`, 7 direct + 8 subdirect classes) uniformly via central
     involution or graph homomorphism `φ : H_4 →* S_2` + exact `½(per + ε·det)` indicator +
     Lieb `(2, 4)` + `LiebOrder5.order4_all_subgroups`.
   - Invariant 3-set (`H ≤ S_3 × S_3`, 3 direct + 3 subdirect classes `C_3^diag`, `S_3^diag`,
     `(S_3 × S_3)^+`) via Lieb `(3, 3)`, `chollet_3x3`, `order3_all_subgroups`, and explicit
     character tables for `S_3 × S_3` and `(S_3 × S_3)^+`.

Zero `sorry`, zero `native_decide`, zero external axioms.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

private lemma d_chi_H_eq {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n)) [Fintype H] (χ : H → ℂ) (A : Matrix n n ℂ) :
    d_chi_H H χ A = (χ 1)⁻¹ * ∑ σ : H, χ σ * permProd A σ.1 := by
  unfold d_chi_H
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl

private def sw01 : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
private def sw02 : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
private def sw12 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

/-! ## 1. General Lieb Block Permanent Inequality & Slice Positivity -/

/-- Involution on `Fin m ⊕ Fin k` swapping the first `s` elements of each summand. -/
def swapCross (m k s : ℕ) (hsm : s ≤ m) (hsk : s ≤ k) : Equiv.Perm (Fin m ⊕ Fin k) where
  toFun
    | Sum.inl i => if h : i.1 < s then Sum.inr ⟨i.1, by omega⟩ else Sum.inl i
    | Sum.inr j => if h : j.1 < s then Sum.inl ⟨j.1, by omega⟩ else Sum.inr j
  invFun
    | Sum.inl i => if h : i.1 < s then Sum.inr ⟨i.1, by omega⟩ else Sum.inl i
    | Sum.inr j => if h : j.1 < s then Sum.inl ⟨j.1, by omega⟩ else Sum.inr j
  left_inv x := by
    cases x with
    | inl i =>
      by_cases h : i.1 < s
      · simp [h]
      · simp [h]
    | inr j =>
      by_cases h : j.1 < s
      · simp [h]
      · simp [h]
  right_inv x := by
    cases x with
    | inl i =>
      by_cases h : i.1 < s
      · simp [h]
      · simp [h]
    | inr j =>
      by_cases h : j.1 < s
      · simp [h]
      · simp [h]

private lemma swapCross_mul_self (m k s : ℕ) (hsm : s ≤ m) (hsk : s ≤ k) :
    swapCross m k s hsm hsk * swapCross m k s hsm hsk = 1 := by
  ext x
  cases x with
  | inl i =>
    by_cases h : i.1 < s <;> simp [swapCross, h]
  | inr j =>
    by_cases h : j.1 < s <;> simp [swapCross, h]

/-- Split `Fin m` into its first `s` elements (`Fin s`) and remaining `m - s` elements. -/
private def finSplitEquiv (m s : ℕ) (hsm : s ≤ m) : Fin s ⊕ Fin (m - s) ≃ Fin m where
  toFun
    | Sum.inl r => ⟨r.1, by omega⟩
    | Sum.inr r => ⟨s + r.1, by omega⟩
  invFun i := if h : i.1 < s then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - s, by omega⟩
  left_inv x := by
    cases x with
    | inl r => simp [r.2]
    | inr r =>
      have h : ¬ (s + r.1 < s) := by omega
      simp only [h, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv i := by
    by_cases h : i.1 < s
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; dsimp; omega

/-- Number of elements of `Fin m` mapped into `Fin k` by `σ : Equiv.Perm (Fin m ⊕ Fin k)`. -/
def crossCount {m k : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin k)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (σ (Sum.inl i)).isRight).card

private lemma crossCount_eq_right_to_left {m k : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin k)) :
    (Finset.univ.filter fun j : Fin k => (σ (Sum.inr j)).isLeft).card = crossCount σ := by
  have htot :
      (Finset.univ.filter fun x : Fin m ⊕ Fin k => (σ x).isLeft).card =
        (Finset.univ.filter fun x : Fin m ⊕ Fin k => x.isLeft).card := by
    refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h; exact σ.injective h
    · intro y hy
      refine ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply σ y⟩
      simpa using (Finset.mem_filter.mp hy).2
  have hleft_card : (Finset.univ.filter fun x : Fin m ⊕ Fin k => x.isLeft).card = m := by
    have hbij : (Finset.univ.filter fun x : Fin m ⊕ Fin k => x.isLeft).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine (Finset.card_bij (fun (i : Fin m) _ => (Sum.inl i : Fin m ⊕ Fin k)) ?_ ?_ ?_).symm
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro i _ j _ h; exact Sum.inl.inj h
      · intro x hx
        cases x with
        | inl i => exact ⟨i, Finset.mem_univ _, rfl⟩
        | inr j => simp at hx
    simpa using hbij
  have hsum_split :
      (Finset.univ.filter fun x : Fin m ⊕ Fin k => (σ x).isLeft).card =
        (Finset.univ.filter fun i : Fin m => (σ (Sum.inl i)).isLeft).card +
        (Finset.univ.filter fun j : Fin k => (σ (Sum.inr j)).isLeft).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  have hpart_m :
      (Finset.univ.filter fun i : Fin m => (σ (Sum.inl i)).isLeft).card + crossCount σ = m := by
    unfold crossCount
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin m,
        (if (σ (Sum.inl i)).isLeft then 1 else 0) + (if (σ (Sum.inl i)).isRight then 1 else 0) = 1 := by
      intro i; cases σ (Sum.inl i) <;> rfl
    simp [h1]
  omega

private lemma card_perm_maps_prefix {m s : ℕ} (hsm : s ≤ m) (S : Finset (Fin m)) (hS : S.card = s) :
    (Finset.univ.filter fun β : Equiv.Perm (Fin m) => ∀ r : Fin m, r.1 < s ↔ β r ∈ S).card =
      (Finset.univ.filter fun γ : Equiv.Perm (Fin m) => ∀ r : Fin m, r.1 < s ↔ (γ r).1 < s).card := by
  let P : Finset (Fin m) := Finset.univ.filter fun r : Fin m => r.1 < s
  have hP_card : P.card = s := by
    have hbij : P.card = (Finset.univ : Finset (Fin s)).card := by
      refine (Finset.card_bij (fun (r : Fin s) _ => (⟨r.1, by omega⟩ : Fin m)) ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
      · intro a _ b _ h; exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h)
      · intro x hx
        have hlt : x.1 < s := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x.1, hlt⟩, Finset.mem_univ _, rfl⟩
    simpa using hbij
  have hcard1 : Fintype.card {x : Fin m // x ∈ P} = Fintype.card {x : Fin m // x ∈ S} := by
    simp [Fintype.card_coe, hP_card, hS]
  have hcard2 : Fintype.card {x : Fin m // x ∉ P} = Fintype.card {x : Fin m // x ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard1]
  let e1 : {x : Fin m // x ∈ P} ≃ {x : Fin m // x ∈ S} := Fintype.equivOfCardEq hcard1
  let e2 : {x : Fin m // x ∉ P} ≃ {x : Fin m // x ∉ S} := Fintype.equivOfCardEq hcard2
  let π : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ P)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  have hπ_iff : ∀ x : Fin m, x.1 < s ↔ π x ∈ S := by
    intro x
    have hxP : x.1 < s ↔ x ∈ P := by simp [P]
    rw [hxP]
    by_cases h : x ∈ P
    · simp only [h, true_iff, π, Equiv.trans_apply]
      have hsym : (Equiv.sumCompl (· ∈ P)).symm x = Sum.inl ⟨x, h⟩ := by
        apply (Equiv.sumCompl (· ∈ P)).injective
        simp
      rw [hsym]
      exact (e1 ⟨x, h⟩).2
    · simp only [h, false_iff, π, Equiv.trans_apply]
      have hsym : (Equiv.sumCompl (· ∈ P)).symm x = Sum.inr ⟨x, h⟩ := by
        apply (Equiv.sumCompl (· ∈ P)).injective
        simp
      rw [hsym]
      exact (e2 ⟨x, h⟩).2
  refine Finset.card_bij (fun β _ => π⁻¹ * β) ?_ ?_ ?_
  · intro β hβ
    have hβ' := (Finset.mem_filter.mp hβ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
    rw [hβ' r, hπ_iff ((π⁻¹ * β) r)]
    simp [Equiv.Perm.mul_apply]
  · intro a _ b _ hab; exact mul_left_cancel hab
  · intro γ hγ
    have hγ' := (Finset.mem_filter.mp hγ).2
    refine ⟨π * γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, by simp [← mul_assoc]⟩
    rw [hγ' r]
    exact hπ_iff (γ r)

private lemma perm_split_sumCongr {m k : ℕ} (τ : Equiv.Perm (Fin m ⊕ Fin k))
    (hl : ∀ i : Fin m, (τ (Sum.inl i)).isLeft) (hr : ∀ j : Fin k, (τ (Sum.inr j)).isRight) :
    ∃ (α₁ : Equiv.Perm (Fin m)) (β₂ : Equiv.Perm (Fin k)), Equiv.sumCongr α₁ β₂ = τ := by
  have hl_inv : ∀ i : Fin m, (τ⁻¹ (Sum.inl i)).isLeft := by
    intro i
    cases h : τ⁻¹ (Sum.inl i) with
    | inl a => rfl
    | inr b =>
      have h1 : τ (Sum.inr b) = Sum.inl i := by
        simpa using (congr_arg τ h).symm
      have h2 := hr b
      rw [h1] at h2
      simp at h2
  have hr_inv : ∀ j : Fin k, (τ⁻¹ (Sum.inr j)).isRight := by
    intro j
    cases h : τ⁻¹ (Sum.inr j) with
    | inr b => rfl
    | inl a =>
      have h1 : τ (Sum.inl a) = Sum.inr j := by
        simpa using (congr_arg τ h).symm
      have h2 := hl a
      rw [h1] at h2
      simp at h2
  let getL : (x : Fin m ⊕ Fin k) → x.isLeft → Fin m
    | Sum.inl a, _ => a
    | Sum.inr _, h => absurd h (by simp)
  let getR : (x : Fin m ⊕ Fin k) → x.isRight → Fin k
    | Sum.inr b, _ => b
    | Sum.inl _, h => absurd h (by simp)
  have hgetL : ∀ (x : Fin m ⊕ Fin k) (hx : x.isLeft), Sum.inl (getL x hx) = x := by
    intro x hx; cases x with | inl a => rfl | inr _ => simp at hx
  have hgetR : ∀ (x : Fin m ⊕ Fin k) (hx : x.isRight), Sum.inr (getR x hx) = x := by
    intro x hx; cases x with | inr b => rfl | inl _ => simp at hx
  let α₁ : Equiv.Perm (Fin m) :=
    { toFun := fun i => getL (τ (Sum.inl i)) (hl i)
      invFun := fun i => getL (τ⁻¹ (Sum.inl i)) (hl_inv i)
      left_inv := fun i => by
        apply Sum.inl.inj
        rw [hgetL, hgetL]
        exact Equiv.symm_apply_apply τ (Sum.inl i)
      right_inv := fun i => by
        apply Sum.inl.inj
        rw [hgetL, hgetL]
        exact Equiv.apply_symm_apply τ (Sum.inl i) }
  let β₂ : Equiv.Perm (Fin k) :=
    { toFun := fun j => getR (τ (Sum.inr j)) (hr j)
      invFun := fun j => getR (τ⁻¹ (Sum.inr j)) (hr_inv j)
      left_inv := fun j => by
        apply Sum.inr.inj
        rw [hgetR, hgetR]
        exact Equiv.symm_apply_apply τ (Sum.inr j)
      right_inv := fun j => by
        apply Sum.inr.inj
        rw [hgetR, hgetR]
        exact Equiv.apply_symm_apply τ (Sum.inr j) }
  refine ⟨α₁, β₂, ?_⟩
  ext x
  cases x with
  | inl i => exact hgetL (τ (Sum.inl i)) (hl i)
  | inr j => exact hgetR (τ (Sum.inr j)) (hr j)

/-- **General Lieb Slice Positivity (Lemma 2.1):**
For ANY `m, k, s : ℕ` with `s ≤ m` and `s ≤ k`, and ANY Hermitian PSD matrix
`A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ`, the `s`-crossing permanent slice
`L_s(A) = ∑_{σ : crossCount σ = s} permProd A σ` has nonnegative real part. -/
theorem lieb_slice_nonneg {m k s : ℕ} (hsm : s ≤ m) (hsk : s ≤ k)
    {A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = s),
          permProd A σ).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hA
  let sw := swapCross m k s hsm hsk
  let F : (Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) →
      (Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) → Equiv.Perm (Fin m ⊕ Fin k) :=
    fun α β => Equiv.sumCongr α.1 β.2 * sw * (Equiv.sumCongr β.1 α.2)⁻¹
  let v : (Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) →
      ((Fin (m - s) → Fin m ⊕ Fin k) × (Fin (k - s) → Fin m ⊕ Fin k)) → ℂ :=
    fun α pq =>
      (∏ r : Fin s, A (Sum.inl (α.1 ⟨r.1, by omega⟩)) (Sum.inr (α.2 ⟨r.1, by omega⟩))) *
      (∏ r : Fin (m - s), star (U (pq.1 r) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)))) *
      (∏ r : Fin (k - s), U (pq.2 r) (Sum.inr (α.2 ⟨s + r.1, by omega⟩)))
  have hgram : ∀ α β : Equiv.Perm (Fin m) × Equiv.Perm (Fin k),
      ∑ pq : (Fin (m - s) → Fin m ⊕ Fin k) × (Fin (k - s) → Fin m ⊕ Fin k),
        star (v α pq) * v β pq = permProd A (F α β) := by
    intro α β
    have hsum :
        ∑ pq : (Fin (m - s) → Fin m ⊕ Fin k) × (Fin (k - s) → Fin m ⊕ Fin k),
          star (v α pq) * v β pq =
        (∏ r : Fin s, A (Sum.inr (α.2 ⟨r.1, by omega⟩)) (Sum.inl (α.1 ⟨r.1, by omega⟩))) *
        (∏ r : Fin s, A (Sum.inl (β.1 ⟨r.1, by omega⟩)) (Sum.inr (β.2 ⟨r.1, by omega⟩))) *
        (∏ r : Fin (m - s), A (Sum.inl (β.1 ⟨s + r.1, by omega⟩)) (Sum.inl (α.1 ⟨s + r.1, by omega⟩))) *
        (∏ r : Fin (k - s), A (Sum.inr (α.2 ⟨s + r.1, by omega⟩)) (Sum.inr (β.2 ⟨s + r.1, by omega⟩))) := by
      let cα : ℂ := ∏ r : Fin s, A (Sum.inl (α.1 ⟨r.1, by omega⟩)) (Sum.inr (α.2 ⟨r.1, by omega⟩))
      let cβ : ℂ := ∏ r : Fin s, A (Sum.inl (β.1 ⟨r.1, by omega⟩)) (Sum.inr (β.2 ⟨r.1, by omega⟩))
      have hfactor :
          ∑ pq : (Fin (m - s) → Fin m ⊕ Fin k) × (Fin (k - s) → Fin m ⊕ Fin k),
            star (v α pq) * v β pq =
          (star cα * cβ) *
          (∑ p : Fin (m - s) → Fin m ⊕ Fin k,
            ∏ r : Fin (m - s),
              U (p r) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) *
              star (U (p r) (Sum.inl (β.1 ⟨s + r.1, by omega⟩)))) *
          (∑ q : Fin (k - s) → Fin m ⊕ Fin k,
            ∏ r : Fin (k - s),
              star (U (q r) (Sum.inr (α.2 ⟨s + r.1, by omega⟩))) *
              U (q r) (Sum.inr (β.2 ⟨s + r.1, by omega⟩))) := by
        calc
          ∑ pq : (Fin (m - s) → Fin m ⊕ Fin k) × (Fin (k - s) → Fin m ⊕ Fin k),
              star (v α pq) * v β pq
              = ∑ p : Fin (m - s) → Fin m ⊕ Fin k, ∑ q : Fin (k - s) → Fin m ⊕ Fin k,
                  ((star cα * cβ) *
                    (∏ r : Fin (m - s),
                      U (p r) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) *
                      star (U (p r) (Sum.inl (β.1 ⟨s + r.1, by omega⟩))))) *
                  (∏ r : Fin (k - s),
                    star (U (q r) (Sum.inr (α.2 ⟨s + r.1, by omega⟩))) *
                    U (q r) (Sum.inr (β.2 ⟨s + r.1, by omega⟩))) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                simp only [v, cα, cβ, star_mul', star_prod, star_star, Finset.prod_mul_distrib]
                ring
          _ = ∑ p : Fin (m - s) → Fin m ⊕ Fin k,
                ((star cα * cβ) *
                  (∏ r : Fin (m - s),
                    U (p r) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) *
                    star (U (p r) (Sum.inl (β.1 ⟨s + r.1, by omega⟩))))) *
                (∑ q : Fin (k - s) → Fin m ⊕ Fin k,
                  ∏ r : Fin (k - s),
                    star (U (q r) (Sum.inr (α.2 ⟨s + r.1, by omega⟩))) *
                    U (q r) (Sum.inr (β.2 ⟨s + r.1, by omega⟩))) := by
                refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
          _ = _ := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor]
      have hscα : star cα =
          ∏ r : Fin s, A (Sum.inr (α.2 ⟨r.1, by omega⟩)) (Sum.inl (α.1 ⟨r.1, by omega⟩)) := by
        simp only [cα, star_prod]
        refine Finset.prod_congr rfl fun r _ => star_gram_entry_eq hU _ _
      have hp_eq :
          (∑ p : Fin (m - s) → Fin m ⊕ Fin k,
            ∏ r : Fin (m - s),
              U (p r) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) *
              star (U (p r) (Sum.inl (β.1 ⟨s + r.1, by omega⟩)))) =
          ∏ r : Fin (m - s),
            A (Sum.inl (β.1 ⟨s + r.1, by omega⟩)) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) := by
        rw [← Fintype.prod_sum fun (r : Fin (m - s)) (u : Fin m ⊕ Fin k) =>
          U u (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) * star (U u (Sum.inl (β.1 ⟨s + r.1, by omega⟩)))]
        refine Finset.prod_congr rfl fun r _ => (gram_entry_swap_eq hU _ _).symm
      have hq_eq :
          (∑ q : Fin (k - s) → Fin m ⊕ Fin k,
            ∏ r : Fin (k - s),
              star (U (q r) (Sum.inr (α.2 ⟨s + r.1, by omega⟩))) *
              U (q r) (Sum.inr (β.2 ⟨s + r.1, by omega⟩))) =
          ∏ r : Fin (k - s),
            A (Sum.inr (α.2 ⟨s + r.1, by omega⟩)) (Sum.inr (β.2 ⟨s + r.1, by omega⟩)) := by
        rw [← Fintype.prod_sum fun (r : Fin (k - s)) (u : Fin m ⊕ Fin k) =>
          star (U u (Sum.inr (α.2 ⟨s + r.1, by omega⟩))) * U u (Sum.inr (β.2 ⟨s + r.1, by omega⟩))]
        refine Finset.prod_congr rfl fun r _ => (gram_entry_eq hU _ _).symm
      rw [hscα, hp_eq, hq_eq]
    rw [hsum]
    unfold permProd
    have hprod :
        ∏ x : Fin m ⊕ Fin k, A x ((F α β) x) =
          ∏ y : Fin m ⊕ Fin k, A (Equiv.sumCongr β.1 α.2 y) (Equiv.sumCongr α.1 β.2 (sw y)) := by
      refine (Fintype.prod_equiv (Equiv.sumCongr β.1 α.2) _ _ fun y => ?_).symm
      simp only [F, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hprod, Fintype.prod_sum_type,
      ← Fintype.prod_equiv (finSplitEquiv m s hsm) _ _ (fun _ => rfl),
      ← Fintype.prod_equiv (finSplitEquiv k s hsk) _ _ (fun _ => rfl),
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    have h1 :
        ∏ r : Fin s, A (Equiv.sumCongr β.1 α.2 (Sum.inl (finSplitEquiv m s hsm (Sum.inl r))))
            (Equiv.sumCongr α.1 β.2 (sw (Sum.inl (finSplitEquiv m s hsm (Sum.inl r))))) =
        ∏ r : Fin s, A (Sum.inl (β.1 ⟨r.1, by omega⟩)) (Sum.inr (β.2 ⟨r.1, by omega⟩)) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [finSplitEquiv, sw, swapCross, r.2]
    have h2 :
        ∏ r : Fin (m - s), A (Equiv.sumCongr β.1 α.2 (Sum.inl (finSplitEquiv m s hsm (Sum.inr r))))
            (Equiv.sumCongr α.1 β.2 (sw (Sum.inl (finSplitEquiv m s hsm (Sum.inr r))))) =
        ∏ r : Fin (m - s), A (Sum.inl (β.1 ⟨s + r.1, by omega⟩)) (Sum.inl (α.1 ⟨s + r.1, by omega⟩)) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      have hge : ¬ (s + r.1 < s) := by omega
      simp [finSplitEquiv, sw, swapCross, hge]
    have h3 :
        ∏ r : Fin s, A (Equiv.sumCongr β.1 α.2 (Sum.inr (finSplitEquiv k s hsk (Sum.inl r))))
            (Equiv.sumCongr α.1 β.2 (sw (Sum.inr (finSplitEquiv k s hsk (Sum.inl r))))) =
        ∏ r : Fin s, A (Sum.inr (α.2 ⟨r.1, by omega⟩)) (Sum.inl (α.1 ⟨r.1, by omega⟩)) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [finSplitEquiv, sw, swapCross, r.2]
    have h4 :
        ∏ r : Fin (k - s), A (Equiv.sumCongr β.1 α.2 (Sum.inr (finSplitEquiv k s hsk (Sum.inr r))))
            (Equiv.sumCongr α.1 β.2 (sw (Sum.inr (finSplitEquiv k s hsk (Sum.inr r))))) =
        ∏ r : Fin (k - s), A (Sum.inr (α.2 ⟨s + r.1, by omega⟩)) (Sum.inr (β.2 ⟨s + r.1, by omega⟩)) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      have hge : ¬ (s + r.1 < s) := by omega
      simp [finSplitEquiv, sw, swapCross, hge]
    rw [h1, h2, h3, h4]
    ring
  have hnonneg :
      0 ≤ (∑ α : Equiv.Perm (Fin m) × Equiv.Perm (Fin k),
            ∑ β : Equiv.Perm (Fin m) × Equiv.Perm (Fin k), permProd A (F α β)).re := by
    let eIdx := Fintype.equivFin (Equiv.Perm (Fin m) × Equiv.Perm (Fin k))
    have h := gram_sos_term_nonneg (m := Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin k)))
      (fun a pq => v (eIdx.symm a) pq)
      (fun _ => 1)
      (fun a b => permProd A (F (eIdx.symm a) (eIdx.symm b)))
      (fun a b => hgram _ _)
    have heq :
        ∑ a : Fin (Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin k))),
          ∑ b : Fin (Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin k))),
            star (1 : ℂ) * (1 : ℂ) * permProd A (F (eIdx.symm a) (eIdx.symm b)) =
        ∑ α : Equiv.Perm (Fin m) × Equiv.Perm (Fin k),
          ∑ β : Equiv.Perm (Fin m) × Equiv.Perm (Fin k), permProd A (F α β) := by
      simp only [star_one, one_mul]
      refine Fintype.sum_equiv eIdx.symm _ _ fun a => ?_
      exact Fintype.sum_equiv eIdx.symm _ _ fun b => rfl
    rwa [heq] at h
  -- Express double sum as `C * L_s(A)` where `C = C₁(m, s) * C₁(k, s) > 0`
  let stabM : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun γ : Equiv.Perm (Fin m) => ∀ r : Fin m, r.1 < s ↔ (γ r).1 < s
  let stabK : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun γ : Equiv.Perm (Fin k) => ∀ r : Fin k, r.1 < s ↔ (γ r).1 < s
  let C : ℕ := stabM.card * stabK.card
  have hC_pos : 0 < C := by
    have hm_pos : 0 < stabM.card := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Iff.rfl⟩⟩
    have hk_pos : 0 < stabK.card := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Iff.rfl⟩⟩
    exact Nat.mul_pos hm_pos hk_pos
  have hF_cross : ∀ α β, crossCount (F α β) = s := by
    intro α β
    unfold crossCount
    have hiff : ∀ i : Fin m, (F α β (Sum.inl i)).isRight ↔ (β.1⁻¹ i).1 < s := by
      intro i
      simp only [F, Equiv.Perm.mul_apply, sw, swapCross, Equiv.coe_fn_mk, Equiv.Perm.inv_def]
      by_cases h : (β.1.symm i).1 < s <;> simp [h]
    have hbij : (Finset.univ.filter fun i : Fin m => (F α β (Sum.inl i)).isRight).card =
        (Finset.univ : Finset (Fin s)).card := by
      refine (Finset.card_bij (fun (r : Fin s) _ => β.1 ⟨r.1, by omega⟩) ?_ ?_ ?_).symm
      · intro r _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩
        simp [r.2]
      · intro a _ b _ h
        have := β.1.injective h
        exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ) this)
      · intro i hi
        have hlt : (β.1⁻¹ i).1 < s := (hiff i).mp (Finset.mem_filter.mp hi).2
        refine ⟨⟨(β.1⁻¹ i).1, hlt⟩, Finset.mem_univ _, ?_⟩
        exact Equiv.apply_symm_apply β.1 i
    simpa using hbij
  have hcount :
      ∑ α : Equiv.Perm (Fin m) × Equiv.Perm (Fin k),
        ∑ β : Equiv.Perm (Fin m) × Equiv.Perm (Fin k), permProd A (F α β) =
      (C : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = s),
        permProd A σ := by
    let Fp : (Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) ×
        (Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) → Equiv.Perm (Fin m ⊕ Fin k) :=
      fun p => F p.1 p.2
    have hfib :
        ∑ p, permProd A (Fp p) =
          ∑ σ : Equiv.Perm (Fin m ⊕ Fin k),
            ((Finset.univ.filter (fun p => Fp p = σ)).card : ℂ) * permProd A σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Fp) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      calc
        ∑ p ∈ Finset.univ.filter (fun p => Fp p = σ), permProd A (Fp p)
            = ∑ _p ∈ Finset.univ.filter (fun p => Fp p = σ), permProd A σ :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ((Finset.univ.filter (fun p => Fp p = σ)).card : ℂ) * permProd A σ := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Fintype.sum_prod_type', hfib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · congr 1
      norm_cast
      let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (σ (Sum.inl i)).isRight
      let T : Finset (Fin k) := Finset.univ.filter fun j : Fin k => (σ (Sum.inr j)).isLeft
      have hS_card : S.card = s := hσ
      have hT_card : T.card = s := (crossCount_eq_right_to_left σ).trans hσ
      let BM : Finset (Equiv.Perm (Fin m)) :=
        Finset.univ.filter fun β₁ : Equiv.Perm (Fin m) => ∀ r : Fin m, r.1 < s ↔ β₁ r ∈ S
      let AK : Finset (Equiv.Perm (Fin k)) :=
        Finset.univ.filter fun α₂ : Equiv.Perm (Fin k) => ∀ r : Fin k, r.1 < s ↔ α₂ r ∈ T
      have hfib_bij : (Finset.univ.filter fun p => Fp p = σ).card = (BM ×ˢ AK).card := by
        refine Finset.card_bij (fun p _ => (p.2.1, p.1.2)) ?_ ?_ ?_
        · intro p hp
          have hFp : F p.1 p.2 = σ := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩⟩
          · rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, ← hFp, F, Equiv.Perm.mul_apply]
            have hinv : (Equiv.sumCongr p.2.1 p.1.2)⁻¹ (Sum.inl (p.2.1 r)) = Sum.inl r := by
              simp [Equiv.Perm.inv_def]
            rw [hinv]
            by_cases hr : r.1 < s <;> simp [sw, swapCross, hr]
          · rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, ← hFp, F, Equiv.Perm.mul_apply]
            have hinv : (Equiv.sumCongr p.2.1 p.1.2)⁻¹ (Sum.inr (p.1.2 r)) = Sum.inr r := by
              simp [Equiv.Perm.inv_def]
            rw [hinv]
            by_cases hr : r.1 < s <;> simp [sw, swapCross, hr]
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : F p₁.1 p₁.2 = σ := (Finset.mem_filter.mp hp₁).2
          have h2 : F p₂.1 p₂.2 = σ := (Finset.mem_filter.mp hp₂).2
          rcases Prod.mk.inj heq with ⟨hβ₁, hα₂⟩
          have hsc : Equiv.sumCongr p₁.1.1 p₁.2.2 = Equiv.sumCongr p₂.1.1 p₂.2.2 := by
            have he := h1.trans h2.symm
            dsimp only [F] at he
            rw [hβ₁, hα₂] at he
            exact mul_right_cancel (mul_right_cancel he)
          have hα₁ : p₁.1.1 = p₂.1.1 := by
            apply Equiv.ext; intro i
            have hi := congr_arg (fun e : Equiv.Perm (Fin m ⊕ Fin k) => e (Sum.inl i)) hsc
            simpa using hi
          have hβ₂ : p₁.2.2 = p₂.2.2 := by
            apply Equiv.ext; intro j
            have hj := congr_arg (fun e : Equiv.Perm (Fin m ⊕ Fin k) => e (Sum.inr j)) hsc
            simpa using hj
          exact Prod.ext (Prod.ext hα₁ hα₂) (Prod.ext hβ₁ hβ₂)
        · intro q hq
          rcases q with ⟨β₁, α₂⟩
          rw [Finset.mem_product] at hq
          have hβ₁ := (Finset.mem_filter.mp hq.1).2
          have hα₂ := (Finset.mem_filter.mp hq.2).2
          let τ : Equiv.Perm (Fin m ⊕ Fin k) := σ * Equiv.sumCongr β₁ α₂ * sw
          have hτl : ∀ i : Fin m, (τ (Sum.inl i)).isLeft := by
            intro i
            simp only [τ, Equiv.Perm.mul_apply, sw, swapCross, Equiv.coe_fn_mk]
            by_cases hi : i.1 < s
            · simp only [hi, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr]
              have hmem : α₂ ⟨i.1, by omega⟩ ∈ T := (hα₂ ⟨i.1, by omega⟩).mp (by simpa using hi)
              exact (Finset.mem_filter.mp hmem).2
            · simp only [hi, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl]
              have hnmem : β₁ i ∉ S := fun hm => hi ((hβ₁ i).mpr hm)
              have hnr : ¬ (σ (Sum.inl (β₁ i))).isRight := fun hr =>
                hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
              cases hval : σ (Sum.inl (β₁ i)) with
              | inl _ => rfl
              | inr _ => simp [hval] at hnr
          have hτr : ∀ j : Fin k, (τ (Sum.inr j)).isRight := by
            intro j
            simp only [τ, Equiv.Perm.mul_apply, sw, swapCross, Equiv.coe_fn_mk]
            by_cases hj : j.1 < s
            · simp only [hj, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl]
              have hmem : β₁ ⟨j.1, by omega⟩ ∈ S := (hβ₁ ⟨j.1, by omega⟩).mp (by simpa using hj)
              exact (Finset.mem_filter.mp hmem).2
            · simp only [hj, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr]
              have hnmem : α₂ j ∉ T := fun hm => hj ((hα₂ j).mpr hm)
              have hnl : ¬ (σ (Sum.inr (α₂ j))).isLeft := fun hl =>
                hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
              cases hval : σ (Sum.inr (α₂ j)) with
              | inr _ => rfl
              | inl _ => simp [hval] at hnl
          obtain ⟨α₁, β₂, hsc⟩ := perm_split_sumCongr τ hτl hτr
          refine ⟨((α₁, α₂), (β₁, β₂)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          change Equiv.sumCongr α₁ β₂ * sw * (Equiv.sumCongr β₁ α₂)⁻¹ = σ
          rw [hsc]
          simp only [τ, mul_assoc]
          rw [← mul_assoc sw sw, swapCross_mul_self, one_mul, mul_inv_cancel, mul_one]
      rw [hfib_bij, Finset.card_product]
      exact congr_arg₂ (· * ·) (card_perm_maps_prefix hsm S hS_card) (card_perm_maps_prefix hsk T hT_card)
    · have hemp : Finset.univ.filter (fun p => Fp p = σ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hp
        exact hσ (hp ▸ hF_cross p.1 p.2)
      rw [hemp]
      simp
  rw [hcount] at hnonneg
  have hre : ((C : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = s),
      permProd A σ).re =
      (C : ℝ) * (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = s),
        permProd A σ).re := by simp
  rw [hre] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg (Nat.cast_pos.mpr hC_pos)

private lemma crossCount_le_min {m k : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin k)) :
    crossCount σ ≤ min m k := by
  refine le_min ?_ ?_
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · rw [← crossCount_eq_right_to_left σ]
    exact le_trans (Finset.card_le_univ _) (by simp)

private lemma slice_zero_eq_prod_perm {m k : ℕ} (A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = 0), permProd A σ) =
      (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent := by
  rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Finset.sum_bij (fun (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) _ =>
      Equiv.sumCongr p.1 p.2) ?_ ?_ ?_ ?_).symm
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold crossCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp
  · intro p₁ _ p₂ _ h
    apply Prod.ext
    · apply Equiv.ext; intro i; have hi := congr_arg (fun e : Equiv.Perm (Fin m ⊕ Fin k) => e (Sum.inl i)) h; simpa using hi
    · apply Equiv.ext; intro j; have hj := congr_arg (fun e : Equiv.Perm (Fin m ⊕ Fin k) => e (Sum.inr j)) h; simpa using hj
  · intro σ hσ
    have h0 : crossCount σ = 0 := (Finset.mem_filter.mp hσ).2
    have h0' : (Finset.univ.filter fun j : Fin k => (σ (Sum.inr j)).isLeft).card = 0 :=
      (crossCount_eq_right_to_left σ).trans h0
    have hl : ∀ i : Fin m, (σ (Sum.inl i)).isLeft := by
      intro i
      have hnr : ¬ (σ (Sum.inl i)).isRight := by
        have hemp := Finset.card_eq_zero.mp h0
        intro hr
        have hmem : i ∈ Finset.univ.filter (fun x : Fin m => (σ (Sum.inl x)).isRight) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      cases h : σ (Sum.inl i) with | inl _ => rfl | inr _ => simp [h] at hnr
    have hr : ∀ j : Fin k, (σ (Sum.inr j)).isRight := by
      intro j
      have hnl : ¬ (σ (Sum.inr j)).isLeft := by
        have hemp := Finset.card_eq_zero.mp h0'
        intro hl'
        have hmem : j ∈ Finset.univ.filter (fun x : Fin k => (σ (Sum.inr x)).isLeft) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl'⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      cases h : σ (Sum.inr j) with | inr _ => rfl | inl _ => simp [h] at hnl
    obtain ⟨α₁, β₂, hsc⟩ := perm_split_sumCongr σ hl hr
    exact ⟨(α₁, β₂), Finset.mem_univ _, hsc⟩
  · intro p _
    unfold permProd
    rw [Fintype.prod_sum_type]
    rfl

/-- **General Lieb Block Permanent Inequality on `Fin m ⊕ Fin k`:**
`per(A_{inl}) * per(A_{inr}) ≤ per(A)` (on real parts) for ALL `m, k : ℕ` and PSD `A`. -/
theorem lieb_block_sum {m k : ℕ} {A : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ}
    (hA : A.PosSemidef) :
    ((A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent).re ≤
      A.permanent.re := by
  have hdecomp :
      A.permanent = ∑ s ∈ Finset.range (min m k + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = s),
          permProd A σ := by
    rw [permanent_eq_sum_permProd]
    exact (Finset.sum_fiberwise_of_maps_to (g := crossCount) (t := Finset.range (min m k + 1))
      (fun σ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (crossCount_le_min σ)))
      (fun σ => permProd A σ)).symm
  rw [hdecomp, Complex.re_sum, ← slice_zero_eq_prod_perm A]
  exact Finset.single_le_sum
    (f := fun s => (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m ⊕ Fin k) => crossCount σ = s),
      permProd A σ).re)
    (fun s hs => by
      have hlt : s ≤ min m k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact lieb_slice_nonneg (le_trans hlt (min_le_left m k)) (le_trans hlt (min_le_right m k)) hA)
    (Finset.mem_range.mpr (Nat.succ_pos _))

private lemma permanent_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix β β ℂ) (e : α ≃ β) :
    (A.submatrix e e).permanent = A.permanent := by
  rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  unfold permProd
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- **Lieb `(2, 4)` Block Permanent Inequality on `Fin 6`.** -/
private theorem lieb_block_2_4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent).re ≤ A.permanent.re := by
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  let B : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℂ := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have h1 := lieb_block_sum hB
  have hBperm : B.permanent = A.permanent := permanent_submatrix_equiv A e
  have hL : B.submatrix Sum.inl Sum.inl = A.submatrix ![0, 1] ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR : B.submatrix Sum.inr Sum.inr = A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rwa [hL, hR, hBperm] at h1

/-- **Lieb `(3, 3)` Block Permanent Inequality on `Fin 6`.** -/
private theorem lieb_block_3_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
      (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent).re ≤ A.permanent.re := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have h1 := lieb_block_sum hB
  have hBperm : B.permanent = A.permanent := permanent_submatrix_equiv A e
  have hL : B.submatrix Sum.inl Sum.inl = A.submatrix ![0, 1, 2] ![0, 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR : B.submatrix Sum.inr Sum.inr = A.submatrix ![3, 4, 5] ![3, 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rwa [hL, hR, hBperm] at h1

/-- **Lieb `(3, 3)` Block Inequality with `L_3 = |per(C)|^2` (Lemma 2.1(2)):**
`per(A_{0,1,2}) * per(A_{3,4,5}) + |per(A_{0..2, 3..5})|^2 ≤ per(A)`. -/
theorem lieb_block_3_3_with_L3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
      (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent +
      (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
      star (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent).re ≤ A.permanent.re := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have hBperm : B.permanent = A.permanent := permanent_submatrix_equiv A e
  have hdecomp :
      B.permanent = ∑ s ∈ Finset.range 4,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3 ⊕ Fin 3) => crossCount σ = s),
          permProd B σ := by
    rw [permanent_eq_sum_permProd]
    exact (Finset.sum_fiberwise_of_maps_to (g := crossCount) (t := Finset.range 4)
      (fun σ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (show crossCount σ ≤ 3 from by
        simpa using crossCount_le_min σ)))
      (fun σ => permProd B σ)).symm
  have hL0 := slice_zero_eq_prod_perm B
  have hL3 :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3 ⊕ Fin 3) => crossCount σ = 3), permProd B σ) =
        (B.submatrix Sum.inl Sum.inr).permanent * star (B.submatrix Sum.inl Sum.inr).permanent := by
    have hCstar : star (B.submatrix Sum.inl Sum.inr).permanent =
        (B.submatrix Sum.inr Sum.inl).permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, star_sum]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ fun τ => ?_
      unfold permProd
      rw [star_prod]
      refine Fintype.prod_equiv τ _ _ fun i => ?_
      have hH := hB.isHermitian.apply (Sum.inr (τ i)) (Sum.inl i)
      simpa [Matrix.submatrix_apply] using hH
    rw [hCstar, permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    let mkCross : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3 ⊕ Fin 3) :=
      fun p => Equiv.sumCongr p.2 p.1 * Equiv.sumComm (Fin 3) (Fin 3)
    refine (Finset.sum_bij (fun p _ => mkCross p) ?_ ?_ ?_ ?_).symm
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold crossCount
      have hall : (Finset.univ.filter fun i : Fin 3 => (mkCross p (Sum.inl i)).isRight) = Finset.univ := by
        ext i; simp [mkCross]
      rw [hall]; simp
    · intro p₁ _ p₂ _ h
      have hsc : Equiv.sumCongr p₁.2 p₁.1 = Equiv.sumCongr p₂.2 p₂.1 := mul_right_cancel h
      apply Prod.ext
      · apply Equiv.ext; intro i; have hi := congr_arg (fun e : Equiv.Perm (Fin 3 ⊕ Fin 3) => e (Sum.inr i)) hsc; simpa using hi
      · apply Equiv.ext; intro j; have hj := congr_arg (fun e : Equiv.Perm (Fin 3 ⊕ Fin 3) => e (Sum.inl j)) hsc; simpa using hj
    · intro σ hσ
      have h3 : crossCount σ = 3 := (Finset.mem_filter.mp hσ).2
      have h3c : (Finset.univ.filter (fun x : Fin 3 => (σ (Sum.inl x)).isRight)).card = 3 := h3
      have h3' : (Finset.univ.filter fun j : Fin 3 => (σ (Sum.inr j)).isLeft).card = 3 :=
        (crossCount_eq_right_to_left σ).trans h3
      have hfr : ∀ i : Fin 3, (σ (Sum.inl i)).isRight := by
        intro i
        have hall : Finset.univ.filter (fun x : Fin 3 => (σ (Sum.inl x)).isRight) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using h3c)
        have hm : i ∈ Finset.univ.filter (fun x : Fin 3 => (σ (Sum.inl x)).isRight) := by
          rw [hall]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hm).2
      have hfl : ∀ j : Fin 3, (σ (Sum.inr j)).isLeft := by
        intro j
        have hall : Finset.univ.filter (fun x : Fin 3 => (σ (Sum.inr x)).isLeft) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using h3')
        have hm : j ∈ Finset.univ.filter (fun x : Fin 3 => (σ (Sum.inr x)).isLeft) := by
          rw [hall]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hm).2
      let τ := σ * Equiv.sumComm (Fin 3) (Fin 3)
      have hτl : ∀ i : Fin 3, (τ (Sum.inl i)).isLeft := fun i => hfl i
      have hτr : ∀ j : Fin 3, (τ (Sum.inr j)).isRight := fun j => hfr j
      obtain ⟨q, p, hsc⟩ := perm_split_sumCongr τ hτl hτr
      refine ⟨(p, q), Finset.mem_univ _, ?_⟩
      change Equiv.sumCongr q p * Equiv.sumComm (Fin 3) (Fin 3) = σ
      rw [hsc]
      ext x; cases x <;> simp [τ]
    · intro p _
      unfold permProd
      rw [Fintype.prod_sum_type]
      rfl
  have h1nn := lieb_slice_nonneg (m := 3) (k := 3) (s := 1) (by omega) (by omega) hB
  have h2nn := lieb_slice_nonneg (m := 3) (k := 3) (s := 2) (by omega) (by omega) hB
  have hL : B.submatrix Sum.inl Sum.inl = A.submatrix ![0, 1, 2] ![0, 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR : B.submatrix Sum.inr Sum.inr = A.submatrix ![3, 4, 5] ![3, 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hC : B.submatrix Sum.inl Sum.inr = A.submatrix ![0, 1, 2] ![3, 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hBperm, hdecomp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hL0, hL3, hL, hR, hC]
  simp only [Complex.add_re] at *
  linarith

/-! ## 2. Self-Contained `3 × 3` Chollet Inequality (Lemma 2.2) -/

private lemma am_gm_three_cube_6 {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * u * v * w ≤ (u + v + w) ^ 3 := by
  have hid :
      (u + v + w) ^ 3 - 27 * u * v * w =
        (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 +
          3 * u * (v - w) ^ 2 + 3 * v * (w - u) ^ 2 + 3 * w * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ (u + v + w) ^ 3 - 27 * u * v * w := by rw [hid]; positivity
  linarith

private lemma per3_unit_ge_two_thirds {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 3, B i i = 1) :
    1 + (2 / 3 : ℝ) * (Complex.normSq (B 0 1) + Complex.normSq (B 1 2) + Complex.normSq (B 2 0)) ≤
      B.permanent.re := by
  have h10 : B 1 0 = star (B 0 1) := (hB.isHermitian.apply 1 0).symm
  have h21 : B 2 1 = star (B 1 2) := (hB.isHermitian.apply 2 1).symm
  have h02 : B 0 2 = star (B 2 0) := (hB.isHermitian.apply 0 2).symm
  let x1 := Complex.normSq (B 0 1)
  let x2 := Complex.normSq (B 1 2)
  let x3 := Complex.normSq (B 2 0)
  let s := x1 + x2 + x3
  let z : ℂ := B 0 1 * B 1 2 * B 2 0
  have hx1 : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2 : 0 ≤ x2 := Complex.normSq_nonneg _
  have hx3 : 0 ≤ x3 := Complex.normSq_nonneg _
  have hs : 0 ≤ s := by positivity
  have hz_bar : B 0 2 * B 2 1 * B 1 0 = star z := by
    simp only [z, star_mul', h10, h21, h02]; ring
  have hperm_re : B.permanent.re = 1 + s + 2 * z.re := by
    rw [permanent_fin_three, hdiag 0, hdiag 1, hdiag 2, hz_bar]
    have h01 : (B 0 1 * B 1 0).re = x1 := by
      rw [h10]; simp [x1, Complex.mul_re, Complex.normSq_apply]
    have h12 : (B 1 2 * B 2 1).re = x2 := by
      rw [h21]; simp [x2, Complex.mul_re, Complex.normSq_apply]
    have h20 : (B 0 2 * B 2 0).re = x3 := by
      rw [h02]; simp [x3, Complex.mul_re, Complex.normSq_apply]
    have hzb : (star z).re = z.re := by simp
    simp only [Complex.add_re, mul_one, one_mul, Complex.one_re, h01, h12, h20, hzb]
    change 1 + x2 + x1 + x3 + z.re + z.re = 1 + (x1 + x2 + x3) + 2 * z.re
    ring
  have hdet_re : 0 ≤ 1 - s + 2 * z.re := by
    have hdet : 0 ≤ B.det.re := (Complex.le_def.mp hB.det_nonneg).1
    have hdet_eq : B.det.re = 1 - s + 2 * z.re := by
      rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2]
      have h01 : (B 0 1 * B 1 0).re = x1 := by
        rw [h10]; simp [x1, Complex.mul_re, Complex.normSq_apply]
      have h12 : (B 1 2 * B 2 1).re = x2 := by
        rw [h21]; simp [x2, Complex.mul_re, Complex.normSq_apply]
      have h20 : (B 0 2 * B 2 0).re = x3 := by
        rw [h02]; simp [x3, Complex.mul_re, Complex.normSq_apply]
      have hz2 : (B 0 2 * B 1 0 * B 2 1).re = z.re := by
        have : B 0 2 * B 1 0 * B 2 1 = star z := by rw [← hz_bar]; ring
        rw [this]; simp
      simp only [Complex.add_re, Complex.sub_re, mul_one, one_mul, Complex.one_re, h01, h12, h20, hz2]
      change 1 - x2 - x1 + z.re + z.re - x3 = 1 - (x1 + x2 + x3) + 2 * z.re
      ring
    linarith
  have hz_sq : z.re ^ 2 ≤ x1 * x2 * x3 := by
    have h1 : z.re ^ 2 ≤ Complex.normSq z := by
      simp [Complex.normSq_apply, sq]; exact mul_self_nonneg z.im
    have h2 : Complex.normSq z = x1 * x2 * x3 := by simp [z, x1, x2, x3, map_mul]
    linarith
  have ham : 27 * x1 * x2 * x3 ≤ s ^ 3 := am_gm_three_cube_6 hx1 hx2 hx3
  rw [hperm_re]
  by_cases hcase : s ≤ 3 / 4
  · have hsq : (2 * z.re) ^ 2 ≤ (s / 3) ^ 2 := by nlinarith
    have hneg : -(s / 3) ≤ 2 * z.re := by nlinarith
    linarith
  · linarith

private lemma chollet_3x3_unit {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hd₁ : ∀ i : Fin 3, A₁ i i = 1) (hd₂ : ∀ i : Fin 3, A₂ i i = 1) :
    (A₁ ⊙ A₂).permanent.re ≤ (A₁.permanent * A₂.permanent).re := by
  let x1 := Complex.normSq (A₁ 0 1)
  let x2 := Complex.normSq (A₁ 1 2)
  let x3 := Complex.normSq (A₁ 2 0)
  let y1 := Complex.normSq (A₂ 0 1)
  let y2 := Complex.normSq (A₂ 1 2)
  let y3 := Complex.normSq (A₂ 2 0)
  let s1 := x1 + x2 + x3
  let s2 := y1 + y2 + y3
  have hx1_nn : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2_nn : 0 ≤ x2 := Complex.normSq_nonneg _
  have hx3_nn : 0 ≤ x3 := Complex.normSq_nonneg _
  have hy1_nn : 0 ≤ y1 := Complex.normSq_nonneg _
  have hy2_nn : 0 ≤ y2 := Complex.normSq_nonneg _
  have hy3_nn : 0 ≤ y3 := Complex.normSq_nonneg _
  have hx1_le : x1 ≤ 1 := by simpa [x1, hd₁ 0, hd₁ 1] using psd_2x2_det_re_nonneg hA₁ 0 1
  have hx2_le : x2 ≤ 1 := by simpa [x2, hd₁ 1, hd₁ 2] using psd_2x2_det_re_nonneg hA₁ 1 2
  have hx3_le : x3 ≤ 1 := by simpa [x3, hd₁ 2, hd₁ 0] using psd_2x2_det_re_nonneg hA₁ 2 0
  have hy1_le : y1 ≤ 1 := by simpa [y1, hd₂ 0, hd₂ 1] using psd_2x2_det_re_nonneg hA₂ 0 1
  have hy2_le : y2 ≤ 1 := by simpa [y2, hd₂ 1, hd₂ 2] using psd_2x2_det_re_nonneg hA₂ 1 2
  have hy3_le : y3 ≤ 1 := by simpa [y3, hd₂ 2, hd₂ 0] using psd_2x2_det_re_nonneg hA₂ 2 0
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs2_nn : 0 ≤ s2 := by positivity
  have hs1_le : s1 ≤ 3 := by linarith
  have hs2_le : s2 ≤ 3 := by linarith
  have hp1 := per3_unit_ge_two_thirds hA₁ hd₁
  have hp2 := per3_unit_ge_two_thirds hA₂ hd₂
  let z1 : ℂ := A₁ 0 1 * A₁ 1 2 * A₁ 2 0
  let z2 : ℂ := A₂ 0 1 * A₂ 1 2 * A₂ 2 0
  have h10_1 : A₁ 1 0 = star (A₁ 0 1) := (hA₁.isHermitian.apply 1 0).symm
  have h21_1 : A₁ 2 1 = star (A₁ 1 2) := (hA₁.isHermitian.apply 2 1).symm
  have h02_1 : A₁ 0 2 = star (A₁ 2 0) := (hA₁.isHermitian.apply 0 2).symm
  have h10_2 : A₂ 1 0 = star (A₂ 0 1) := (hA₂.isHermitian.apply 1 0).symm
  have h21_2 : A₂ 2 1 = star (A₂ 1 2) := (hA₂.isHermitian.apply 2 1).symm
  have h02_2 : A₂ 0 2 = star (A₂ 2 0) := (hA₂.isHermitian.apply 0 2).symm
  have hhad_re :
      (A₁ ⊙ A₂).permanent.re = 1 + (x1 * y1 + x2 * y2 + x3 * y3) + 2 * (z1 * z2).re := by
    rw [permanent_fin_three]
    have h00 : (A₁ ⊙ A₂) 0 0 = 1 := by simp [Matrix.hadamard_apply, hd₁ 0, hd₂ 0]
    have h11 : (A₁ ⊙ A₂) 1 1 = 1 := by simp [Matrix.hadamard_apply, hd₁ 1, hd₂ 1]
    have h22 : (A₁ ⊙ A₂) 2 2 = 1 := by simp [Matrix.hadamard_apply, hd₁ 2, hd₂ 2]
    have h01 : ((A₁ ⊙ A₂) 0 1 * (A₁ ⊙ A₂) 1 0).re = x1 * y1 := by
      rw [Matrix.hadamard_apply, Matrix.hadamard_apply, h10_1, h10_2]
      have hmul : A₁ 0 1 * A₂ 0 1 * (star (A₁ 0 1) * star (A₂ 0 1)) =
          (A₁ 0 1 * star (A₁ 0 1)) * (A₂ 0 1 * star (A₂ 0 1)) := by ring
      rw [hmul]; simp only [Complex.star_def, Complex.mul_conj]
      simp [x1, y1]
    have h12 : ((A₁ ⊙ A₂) 1 2 * (A₁ ⊙ A₂) 2 1).re = x2 * y2 := by
      rw [Matrix.hadamard_apply, Matrix.hadamard_apply, h21_1, h21_2]
      have hmul : A₁ 1 2 * A₂ 1 2 * (star (A₁ 1 2) * star (A₂ 1 2)) =
          (A₁ 1 2 * star (A₁ 1 2)) * (A₂ 1 2 * star (A₂ 1 2)) := by ring
      rw [hmul]; simp only [Complex.star_def, Complex.mul_conj]
      simp [x2, y2]
    have h20 : ((A₁ ⊙ A₂) 0 2 * (A₁ ⊙ A₂) 2 0).re = x3 * y3 := by
      rw [Matrix.hadamard_apply, Matrix.hadamard_apply, h02_1, h02_2]
      have hmul : star (A₁ 2 0) * star (A₂ 2 0) * (A₁ 2 0 * A₂ 2 0) =
          (A₁ 2 0 * star (A₁ 2 0)) * (A₂ 2 0 * star (A₂ 2 0)) := by ring
      rw [hmul]; simp only [Complex.star_def, Complex.mul_conj]
      simp [x3, y3]
    have hz12 : (A₁ ⊙ A₂) 0 1 * (A₁ ⊙ A₂) 1 2 * (A₁ ⊙ A₂) 2 0 = z1 * z2 := by
      simp only [Matrix.hadamard_apply, z1, z2]; ring
    have hz12_bar : (A₁ ⊙ A₂) 0 2 * (A₁ ⊙ A₂) 2 1 * (A₁ ⊙ A₂) 1 0 = star (z1 * z2) := by
      simp only [Matrix.hadamard_apply, h02_1, h02_2, h21_1, h21_2, h10_1, h10_2, z1, z2, star_mul']
      ring
    simp only [Complex.add_re, h00, h11, h22, mul_one, one_mul, h01, h12, h20, hz12, hz12_bar,
      Complex.one_re, Complex.star_def, Complex.conj_re]
    ring
  have hxy : x1 * y1 + x2 * y2 + x3 * y3 ≤ (s1 + s2) / 2 := by
    have h1 : x1 * y1 ≤ (x1 + y1) / 2 := by nlinarith only [hx1_nn, hy1_nn, hx1_le, hy1_le]
    have h2 : x2 * y2 ≤ (x2 + y2) / 2 := by nlinarith only [hx2_nn, hy2_nn, hx2_le, hy2_le]
    have h3 : x3 * y3 ≤ (x3 + y3) / 2 := by nlinarith only [hx3_nn, hy3_nn, hx3_le, hy3_le]
    linarith
  have hz_bound : 2 * (z1 * z2).re ≤ 2 / 9 * (s1 * s2) := by
    have hzsq : (z1 * z2).re ^ 2 ≤ Complex.normSq (z1 * z2) := by
      simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
    have hns : Complex.normSq (z1 * z2) = (x1 * x2 * x3) * (y1 * y2 * y3) := by
      simp [z1, z2, x1, x2, x3, y1, y2, y3, map_mul]
    have ham1 : 27 * x1 * x2 * x3 ≤ s1 ^ 3 := am_gm_three_cube_6 hx1_nn hx2_nn hx3_nn
    have ham2 : 27 * y1 * y2 * y3 ≤ s2 ^ 3 := am_gm_three_cube_6 hy1_nn hy2_nn hy3_nn
    have hprod : (27 * x1 * x2 * x3) * (27 * y1 * y2 * y3) ≤ s1 ^ 3 * s2 ^ 3 :=
      mul_le_mul ham1 ham2 (by positivity) (by positivity)
    have h729 : 729 * (z1 * z2).re ^ 2 ≤ (s1 * s2) ^ 3 := by
      have hid : 729 * ((x1 * x2 * x3) * (y1 * y2 * y3)) = (27 * x1 * x2 * x3) * (27 * y1 * y2 * y3) := by ring
      have hpow : (s1 * s2) ^ 3 = s1 ^ 3 * s2 ^ 3 := by ring
      nlinarith only [hzsq, hns, hprod, hid, hpow]
    have hle9 : s1 * s2 ≤ 9 := by nlinarith only [hs1_nn, hs2_nn, hs1_le, hs2_le]
    have hp_nn : 0 ≤ s1 * s2 := mul_nonneg hs1_nn hs2_nn
    have hcube : (s1 * s2) ^ 3 ≤ 9 * (s1 * s2) ^ 2 := by
      have : (s1 * s2) ^ 3 - 9 * (s1 * s2) ^ 2 = (s1 * s2) ^ 2 * (s1 * s2 - 9) := by ring
      nlinarith only [this, hle9, sq_nonneg (s1 * s2)]
    have hsq2 : (2 * (z1 * z2).re) ^ 2 ≤ (2 / 9 * (s1 * s2)) ^ 2 := by
      nlinarith only [h729, hcube]
    nlinarith only [hsq2, hp_nn]
  have hprod_re : (A₁.permanent * A₂.permanent).re = A₁.permanent.re * A₂.permanent.re := by
    simp [Complex.mul_re, permanent_im_eq_zero hA₁.isHermitian, permanent_im_eq_zero hA₂.isHermitian]
  rw [hhad_re, hprod_re]
  have hmul_ge : (1 + 2 / 3 * s1) * (1 + 2 / 3 * s2) ≤ A₁.permanent.re * A₂.permanent.re :=
    mul_le_mul hp1 hp2 (by positivity) (by linarith)
  nlinarith only [hmul_ge, hxy, hz_bound, hs1_nn, hs2_nn]

private noncomputable def normalizeDiag3 (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    ((1 / Real.sqrt (A i i).re : ℝ) : ℂ) * A i j * ((1 / Real.sqrt (A j j).re : ℝ) : ℂ)

private lemma normalizeDiag3_posSemidef {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (normalizeDiag3 A).PosSemidef := by
  have hH : (normalizeDiag3 A).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, normalizeDiag3, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (A j i) = A i j from hA.isHermitian.apply i j]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  let y : Fin 3 → ℂ := fun i => ((1 / Real.sqrt (A i i).re : ℝ) : ℂ) * x i
  have hy := hA.dotProduct_mulVec_nonneg y
  have heq : star x ⬝ᵥ normalizeDiag3 A *ᵥ x = star y ⬝ᵥ A *ᵥ y := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, normalizeDiag3,
      Matrix.of_apply, y, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rwa [heq]

private lemma normalizeDiag3_diag {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    (hpos : ∀ i : Fin 3, 0 < (A i i).re) (i : Fin 3) :
    normalizeDiag3 A i i = 1 := by
  have him : (A i i).im = 0 := psd_diag_im_eq_zero hA i
  set r : ℝ := (A i i).re
  have hAi : A i i = (r : ℂ) := Complex.ext rfl (by simp [him])
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (hpos i).le
  have hne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
  change ((1 / Real.sqrt r : ℝ) : ℂ) * A i i * ((1 / Real.sqrt r : ℝ) : ℂ) = 1
  rw [hAi, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  field_simp [hne]
  linarith [hsq]

private lemma permProd_diagScale3 (A : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ)
    (σ : Equiv.Perm (Fin 3)) :
    permProd (Matrix.of fun i j => d i * A i j * d j) σ =
      (d 0 * d 1 * d 2) ^ 2 * permProd A σ := by
  unfold permProd
  simp only [Matrix.of_apply]
  have h1 : ∏ i : Fin 3, (d i * A i (σ i) * d (σ i)) =
      (∏ i : Fin 3, d i) * (∏ i : Fin 3, d (σ i)) * (∏ i : Fin 3, A i (σ i)) := by
    simp only [Finset.prod_mul_distrib]; ring
  have h2 : ∏ i : Fin 3, d (σ i) = ∏ i : Fin 3, d i :=
    Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [h1, h2, Fin.prod_univ_three]
  ring

/-- **Self-Contained `3 × 3` Chollet Inequality (Lemma 2.2):**
For all `3 × 3` complex Hermitian PSD matrices `A₁, A₂`,
`(A₁ ⊙ A₂).permanent.re ≤ (A₁.permanent * A₂.permanent).re`. -/
theorem chollet_3x3 {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) :
    (A₁ ⊙ A₂).permanent.re ≤ (A₁.permanent * A₂.permanent).re := by
  have hprod_re : (A₁.permanent * A₂.permanent).re = A₁.permanent.re * A₂.permanent.re := by
    simp [Complex.mul_re, permanent_im_eq_zero hA₁.isHermitian, permanent_im_eq_zero hA₂.isHermitian]
  by_cases hpos1 : ∀ i : Fin 3, 0 < (A₁ i i).re
  · by_cases hpos2 : ∀ i : Fin 3, 0 < (A₂ i i).re
    · let B₁ := normalizeDiag3 A₁
      let B₂ := normalizeDiag3 A₂
      have hB₁ : B₁.PosSemidef := normalizeDiag3_posSemidef hA₁
      have hB₂ : B₂.PosSemidef := normalizeDiag3_posSemidef hA₂
      have hunit := chollet_3x3_unit hB₁ hB₂
        (normalizeDiag3_diag hA₁ hpos1) (normalizeDiag3_diag hA₂ hpos2)
      let p1 : ℝ := (A₁ 0 0).re * (A₁ 1 1).re * (A₁ 2 2).re
      let p2 : ℝ := (A₂ 0 0).re * (A₂ 1 1).re * (A₂ 2 2).re
      have hp1_pos : 0 < p1 := mul_pos (mul_pos (hpos1 0) (hpos1 1)) (hpos1 2)
      have hp2_pos : 0 < p2 := mul_pos (mul_pos (hpos2 0) (hpos2 1)) (hpos2 2)
      have hsq1 : ∀ i : Fin 3, (1 / Real.sqrt (A₁ i i).re) ^ 2 = ((A₁ i i).re)⁻¹ := fun i => by
        rw [div_pow, one_pow, Real.sq_sqrt (hpos1 i).le, one_div]
      have hsq2 : ∀ i : Fin 3, (1 / Real.sqrt (A₂ i i).re) ^ 2 = ((A₂ i i).re)⁻¹ := fun i => by
        rw [div_pow, one_pow, Real.sq_sqrt (hpos2 i).le, one_div]
      have hB1p : B₁.permanent = (p1⁻¹ : ℝ) * A₁.permanent := by
        rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := permProd_diagScale3 A₁ (fun i => ((1 / Real.sqrt (A₁ i i).re : ℝ) : ℂ)) σ
        rw [show B₁ = Matrix.of (fun i j => ((1 / Real.sqrt (A₁ i i).re : ℝ) : ℂ) * A₁ i j *
            ((1 / Real.sqrt (A₁ j j).re : ℝ) : ℂ)) from rfl, h]
        congr 1
        norm_cast
        rw [mul_pow, mul_pow, hsq1 0, hsq1 1, hsq1 2]
        simp only [p1, mul_inv]
      have hB2p : B₂.permanent = (p2⁻¹ : ℝ) * A₂.permanent := by
        rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := permProd_diagScale3 A₂ (fun i => ((1 / Real.sqrt (A₂ i i).re : ℝ) : ℂ)) σ
        rw [show B₂ = Matrix.of (fun i j => ((1 / Real.sqrt (A₂ i i).re : ℝ) : ℂ) * A₂ i j *
            ((1 / Real.sqrt (A₂ j j).re : ℝ) : ℂ)) from rfl, h]
        congr 1
        norm_cast
        rw [mul_pow, mul_pow, hsq2 0, hsq2 1, hsq2 2]
        simp only [p2, mul_inv]
      have hB12p : (B₁ ⊙ B₂).permanent = ((p1 * p2)⁻¹ : ℝ) * (A₁ ⊙ A₂).permanent := by
        rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hmat : B₁ ⊙ B₂ = Matrix.of fun i j =>
            (((1 / Real.sqrt (A₁ i i).re) * (1 / Real.sqrt (A₂ i i).re) : ℝ) : ℂ) *
              (A₁ ⊙ A₂) i j *
            (((1 / Real.sqrt (A₁ j j).re) * (1 / Real.sqrt (A₂ j j).re) : ℝ) : ℂ) := by
          ext i j; simp [B₁, B₂, normalizeDiag3, Matrix.hadamard_apply]; ring
        rw [hmat, permProd_diagScale3]
        congr 1
        norm_cast
        have hsq12 : ∀ i : Fin 3,
            ((1 / Real.sqrt (A₁ i i).re) * (1 / Real.sqrt (A₂ i i).re)) ^ 2 =
              ((A₁ i i).re)⁻¹ * ((A₂ i i).re)⁻¹ := fun i => by
          rw [mul_pow, hsq1 i, hsq2 i]
        rw [mul_pow, mul_pow, hsq12 0, hsq12 1, hsq12 2]
        simp only [p1, p2, mul_inv]; ring
      rw [hB12p, hB1p, hB2p] at hunit
      have hmul_rhs :
          ((p1⁻¹ : ℝ) * A₁.permanent * ((p2⁻¹ : ℝ) * A₂.permanent)) =
            (((p1 * p2)⁻¹ : ℝ) : ℂ) * (A₁.permanent * A₂.permanent) := by
        push_cast; rw [mul_inv]; ring
      rw [hmul_rhs, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hunit
      exact le_of_mul_le_mul_left hunit (inv_pos.mpr (mul_pos hp1_pos hp2_pos))
    · push Not at hpos2
      rcases hpos2 with ⟨i0, hi0⟩
      have h0 : (A₂ i0 i0).re = 0 := le_antisymm hi0 (psd_diag_re_nonneg hA₂ i0)
      have hrow : ∀ j : Fin 3, A₂ i0 j = 0 := fun j => by
        have hns := psd_2x2_det_re_nonneg hA₂ i0 j
        rw [h0, zero_mul] at hns
        exact Complex.normSq_eq_zero.mp (le_antisymm hns (Complex.normSq_nonneg _))
      have hp0 : (A₁ ⊙ A₂).permanent = 0 := by
        rw [permanent_eq_sum_permProd]
        refine Finset.sum_eq_zero fun σ _ => ?_
        unfold permProd
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [Matrix.hadamard_apply, hrow (σ i0)])
      rw [hp0, Complex.zero_re, hprod_re]
      exact mul_nonneg (order3_permanent_re_nonneg hA₁) (order3_permanent_re_nonneg hA₂)
  · push Not at hpos1
    rcases hpos1 with ⟨i0, hi0⟩
    have h0 : (A₁ i0 i0).re = 0 := le_antisymm hi0 (psd_diag_re_nonneg hA₁ i0)
    have hrow : ∀ j : Fin 3, A₁ i0 j = 0 := fun j => by
      have hns := psd_2x2_det_re_nonneg hA₁ i0 j
      rw [h0, zero_mul] at hns
      exact Complex.normSq_eq_zero.mp (le_antisymm hns (Complex.normSq_nonneg _))
    have hp0 : (A₁ ⊙ A₂).permanent = 0 := by
      rw [permanent_eq_sum_permProd]
      refine Finset.sum_eq_zero fun σ _ => ?_
      unfold permProd
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [Matrix.hadamard_apply, hrow (σ i0)])
    rw [hp0, Complex.zero_re, hprod_re]
    exact mul_nonneg (order3_permanent_re_nonneg hA₁) (order3_permanent_re_nonneg hA₂)

/-! ## 3. Order-3 Immanant Nonnegativity (Schur's Theorem for `C_3` and `S_3`) -/

private def c3Perm : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  | 2 => ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

private lemma c3Perm_even : ∀ k : Fin 3, Equiv.Perm.sign (c3Perm k) = 1 := by decide

private def c3Elem (k : Fin 3) : alternatingGroup (Fin 3) := ⟨c3Perm k, c3Perm_even k⟩

private def c3Idx (g : alternatingGroup (Fin 3)) : Fin 3 :=
  if g.1 0 = 0 then 0 else if g.1 0 = 1 then 1 else 2

private lemma c3Idx_left : ∀ k : Fin 3, c3Idx (c3Elem k) = k := by decide

private lemma c3Idx_right (g : alternatingGroup (Fin 3)) : c3Elem (c3Idx g) = g := by
  have hdec : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      c3Perm (if σ 0 = 0 then 0 else if σ 0 = 1 then 1 else 2) = σ := by decide
  exact Subtype.ext (hdec g.1 g.2)

private def c3Equiv : Fin 3 ≃ alternatingGroup (Fin 3) := ⟨c3Elem, c3Idx, c3Idx_left, c3Idx_right⟩

private lemma omegaA4_pow_mod3 (n : ℕ) : omegaA4 ^ n = omegaA4 ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omegaA4_cube, one_pow, one_mul]

/-- The 1D character `g ↦ ω^{k * idx g}` on `C_3 = alternatingGroup (Fin 3)`. -/
private noncomputable def c3CharHom (k : Fin 3) : alternatingGroup (Fin 3) →* ℂ where
  toFun g := omegaA4 ^ (k.1 * (c3Idx g).1)
  map_one' := by
    have h1 : c3Idx 1 = 0 := by decide
    simp [h1]
  map_mul' a b := by
    have hdec : ∀ i j : Fin 3, (c3Idx (c3Elem i * c3Elem j)).1 = (i.1 + j.1) % 3 := by decide
    have h := hdec (c3Idx a) (c3Idx b)
    rw [c3Idx_right a, c3Idx_right b] at h
    rw [h, ← pow_add, ← mul_add]
    have hmod : (k.1 * ((c3Idx a).1 + (c3Idx b).1)) % 3 =
        (k.1 * (((c3Idx a).1 + (c3Idx b).1) % 3)) % 3 := by simp [Nat.mul_mod]
    rw [omegaA4_pow_mod3 (k.1 * (((c3Idx a).1 + (c3Idx b).1) % 3)), ← hmod, ← omegaA4_pow_mod3]

/-- **Schur Nonnegativity for `C_3` (`k = 0, 1, 2`):**
`0 ≤ (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A).re` for every `3 × 3` PSD `A`. -/
lemma order3_c3_char_re_nonneg (k : Fin 3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A).re := by
  let M : alternatingGroup (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun g => Matrix.of fun _ _ => c3CharHom k g
      map_one' := by ext i j; fin_cases i; fin_cases j; simp
      map_mul' := fun a b => by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, map_mul] }
  have hunit : ∀ g : alternatingGroup (Fin 3), (M g)ᴴ = M g⁻¹ := by
    intro g
    ext i j; fin_cases i; fin_cases j
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, c3CharHom, MonoidHom.coe_mk,
      OneHom.coe_mk, star_pow, omegaA4_star, ← pow_mul]
    have hdec : ∀ r : Fin 3, (c3Idx (c3Elem r)⁻¹).1 = (2 * r.1) % 3 := by decide
    have hr := hdec (c3Idx g)
    rw [c3Idx_right g] at hr
    rw [hr, omegaA4_pow_mod3, omegaA4_pow_mod3 (k.1 * ((2 * (c3Idx g).1) % 3))]
    congr 1
    have h1 : (2 * (k.1 * (c3Idx g).1)) % 3 = (k.1 * (2 * (c3Idx g).1)) % 3 := by
      congr 1; ring
    rw [h1, Nat.mul_mod, Nat.mul_mod k.1 ((2 * (c3Idx g).1) % 3), Nat.mod_mod]
  have hsch := schur_unitary_nonneg (alternatingGroup (Fin 3)) M hunit hA
  have htr : ∀ g : alternatingGroup (Fin 3), (M g).trace = c3CharHom k g := fun g => by
    simp [M, Matrix.trace]
  simp_rw [htr] at hsch
  unfold d_chi_H
  simpa using hsch

lemma order3_c3_char_dominance (k : Fin 3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A).re ≤ A.permanent.re := by
  let ρ : Representation ℂ (alternatingGroup (Fin 3)) (Fin 1 → ℂ) := rep1D (c3CharHom k)
  have hIrr : Representation.IsIrreducible ρ := by
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hmem : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
        rw [← h] at hmem
        exact one_ne_zero (congr_fun hmem 0)⟩⟩
    refine ⟨fun s => ?_⟩
    by_cases h0 : ∀ v ∈ s.toSubmodule, v = 0
    · left; ext v; exact ⟨fun hv => h0 v hv, fun hv => by rw [hv]; exact s.toSubmodule.zero_mem⟩
    · right
      push Not at h0
      rcases h0 with ⟨v, hv, hne⟩
      have hv0 : v 0 ≠ 0 := fun h => hne (funext fun i => by fin_cases i; exact h)
      ext w
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hw : w = (w 0 / v 0) • v := funext fun i => by
        fin_cases i; simp [hv0]
      rw [hw]
      exact s.toSubmodule.smul_mem _ hv
  have hch : ρ.character = c3CharHom k := funext fun g => rep1D_character (c3CharHom k) g
  rw [← hch]
  exact order3_all_subgroups (alternatingGroup (Fin 3)) ρ hA

lemma order3_c3_char_im_eq_zero (k : Fin 3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A).im = 0 := by
  let ρ : Representation ℂ (alternatingGroup (Fin 3)) (Fin 1 → ℂ) := rep1D (c3CharHom k)
  have hch : ρ.character = c3CharHom k := funext fun g => rep1D_character (c3CharHom k) g
  rw [← hch]
  exact d_chi_H_im_eq_zero ρ hA.isHermitian

private def s3TrivHom : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℂ := 1

private def s3SgnHom : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℂ where
  toFun g := ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]

private def s3StdRep : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 2 → ℂ) :=
  (stdRep 2).comp Subgroup.topEquiv.toMonoidHom

private lemma s3_std2_eq_avg_c3 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A =
      (1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A +
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A) := by
  let f3 : Fin 6 → (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    | ⟨0, _⟩ => ⟨⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, trivial⟩
    | ⟨1, _⟩ => ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, trivial⟩
    | ⟨2, _⟩ => ⟨⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, trivial⟩
    | ⟨3, _⟩ => ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, trivial⟩
    | ⟨4, _⟩ => ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, trivial⟩
    | ⟨5, _⟩ => ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, trivial⟩
  let idx3 (g : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) : Fin 6 :=
    if g.1 0 = 0 then (if g.1 1 = 1 then 0 else 1)
    else if g.1 0 = 1 then (if g.1 1 = 0 then 2 else 3)
    else (if g.1 1 = 0 then 4 else 5)
  have hf3_r : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), f3 (idx3 g) = g := fun ⟨σ, _⟩ => by
    have hdec : ∀ τ : Equiv.Perm (Fin 3), (f3 (idx3 ⟨τ, trivial⟩)).1 = τ := by decide
    exact Subtype.ext (hdec σ)
  let e3 : Fin 6 ≃ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨f3, idx3, by decide, hf3_r⟩
  have hch_std : ∀ k : Fin 6, s3StdRep.character (f3 k) = ((![2, 0, 0, -1, -1, 0] : Fin 6 → ℤ) k : ℂ) := by
    intro k
    change (stdRep 2).character (f3 k).1 = _
    rw [stdRep_character]
    have hdec : ∀ k : Fin 6,
        ((Finset.univ.filter fun i : Fin 3 => (f3 k).1 i = i).card : ℤ) - 1 =
          (![2, 0, 0, -1, -1, 0] : Fin 6 → ℤ) k := by decide
    have hk := congr_arg (Int.cast : ℤ → ℂ) (hdec k)
    simpa using hk
  rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
  have h1s : s3StdRep.character 1 = 2 := by
    rw [show (1 : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) = f3 0 by decide, hch_std 0]; norm_num
  rw [h1s, map_one, map_one, inv_one, one_mul, one_mul,
    ← Fintype.sum_equiv e3 _ _ (fun _ => rfl),
    ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
    ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
    Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [e3, c3Equiv, Equiv.coe_fn_mk, hch_std, c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk,
    c3Idx_left, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [f3, c3Elem, c3Perm, permProd, Fin.prod_univ_three, Equiv.coe_fn_mk,
    Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hw2 := omegaA4_sq
  have hw4 : omegaA4 ^ 4 = omegaA4 := by
    calc omegaA4 ^ 4 = omegaA4 * omegaA4 ^ 3 := by ring
      _ = omegaA4 := by rw [omegaA4_cube, mul_one]
  linear_combination
    -(1 / 2 : ℂ) * (A 0 1 * A 1 2 * A 2 0) * (hw2)
    -(1 / 2 : ℂ) * (A 0 2 * A 1 0 * A 2 1) * (hw2)
    -(1 / 2 : ℂ) * (A 0 2 * A 1 0 * A 2 1) * (hw4)

lemma order3_s3_std2_re_nonneg {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A).re := by
  rw [s3_std2_eq_avg_c3]
  have h1 := order3_c3_char_re_nonneg 1 hA
  have h2 := order3_c3_char_re_nonneg 2 hA
  have hre : ((1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A +
      d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A)).re =
      ((d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A).re +
       (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A).re) / 2 := by
    simp [Complex.mul_re, Complex.add_re]; ring
  rw [hre]; linarith

/-- Complete `S_3` Schur nonnegativity for any irreducible representation `ρ` of `⊤ ≤ S_3`. -/
lemma order3_s3_irrep_re_nonneg
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρ.character A).re := by
  let cl : (⊤ : Subgroup (Equiv.Perm (Fin 3))) → Fin 3 := fun g =>
    if g.1 = 1 then 0 else if Equiv.Perm.sign g.1 = -1 then 1 else 2
  let rep : Fin 3 → (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    | 0 => ⟨1, trivial⟩
    | 1 => ⟨Equiv.swap 0 1, trivial⟩
    | 2 => ⟨c3Perm 1, trivial⟩
  have hconj : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro ⟨σ, _⟩
    have hdec : ∀ τ : Equiv.Perm (Fin 3), ∃ x : Equiv.Perm (Fin 3),
        x * τ * x⁻¹ = (rep (cl ⟨τ, trivial⟩)).1 := by decide
    rcases hdec σ with ⟨x, hx⟩
    exact ⟨⟨x, trivial⟩, Subtype.ext hx⟩
  let dims : Fin 3 → ℕ | 0 => 1 | 1 => 1 | 2 => 2
  let ρs : (i : Fin 3) → Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin (dims i) → ℂ)
    | 0 => rep1D s3TrivHom
    | 1 => rep1D s3SgnHom
    | 2 => s3StdRep
  let f3 : Fin 6 → (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    | ⟨0, _⟩ => ⟨⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, trivial⟩
    | ⟨1, _⟩ => ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, trivial⟩
    | ⟨2, _⟩ => ⟨⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, trivial⟩
    | ⟨3, _⟩ => ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, trivial⟩
    | ⟨4, _⟩ => ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, trivial⟩
    | ⟨5, _⟩ => ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, trivial⟩
  let idx3 (g : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) : Fin 6 :=
    if g.1 0 = 0 then (if g.1 1 = 1 then 0 else 1)
    else if g.1 0 = 1 then (if g.1 1 = 0 then 2 else 3)
    else (if g.1 1 = 0 then 4 else 5)
  have hf3_r : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), f3 (idx3 g) = g := fun ⟨σ, _⟩ => by
    have hdec : ∀ τ : Equiv.Perm (Fin 3), (f3 (idx3 ⟨τ, trivial⟩)).1 = τ := by decide
    exact Subtype.ext (hdec σ)
  let e3 : Fin 6 ≃ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨f3, idx3, by decide, hf3_r⟩
  let ch3 : Fin 3 → Fin 6 → ℤ
    | 0, _ => 1
    | 1, k => (Equiv.Perm.sign (f3 k).1 : ℤ)
    | 2, k => ((Finset.univ.filter fun m : Fin 3 => (f3 k).1 m = m).card : ℤ) - 1
  have hch3_eq : ∀ (i : Fin 3) (k : Fin 6), (ρs i).character (f3 k) = (ch3 i k : ℂ) := by
    intro i k; fin_cases i
    · change (rep1D s3TrivHom).character (f3 k) = _; rw [rep1D_character]; simp [s3TrivHom, ch3]
    · change (rep1D s3SgnHom).character (f3 k) = _; rw [rep1D_character]; simp [s3SgnHom, ch3]
    · change (stdRep 2).character (f3 k).1 = _; rw [stdRep_character]; simp [ch3]
  have hortho_int : ∀ i j : Fin 3,
      ∑ k : Fin 6, ch3 i k * ch3 j (idx3 (f3 k)⁻¹) = if i = j then 6 else 0 := by decide
  have hortho : ∀ i j : Fin 3,
      ((Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) : ℂ)⁻¹) *
        ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
      rw [← Fintype.card_congr e3]; simp
    rw [hcard, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 6, (ρs i).character (f3 k) * (ρs j).character (f3 k)⁻¹ =
        ((∑ k : Fin 6, ch3 i k * ch3 j (idx3 (f3 k)⁻¹) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (ρs j).character (f3 k)⁻¹ = (ch3 j (idx3 (f3 k)⁻¹) : ℂ) := by
        conv_lhs => rw [← hf3_r (f3 k)⁻¹]
        exact hch3_eq j (idx3 (f3 k)⁻¹)
      rw [hch3_eq i k, h2, Int.cast_mul]
    change (6 : ℂ)⁻¹ * ∑ k : Fin 6, (ρs i).character (f3 k) * (ρs j).character (f3 k)⁻¹ = _
    rw [hsum, hortho_int i j]
    split_ifs <;> norm_num
  obtain ⟨i0, hi0⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hi0]
  fin_cases i0
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) (ρs 0).character A = A.permanent := by
      rw [d_chi_H_eq]
      have hch0 : ∀ g, (ρs 0).character g = 1 := fun g => by
        change (rep1D s3TrivHom).character g = 1; rw [rep1D_character]; rfl
      simp only [hch0, inv_one, one_mul]
      rw [permanent_eq_sum_permProd]
      exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    rw [heq]; exact order3_permanent_re_nonneg hA
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) (ρs 1).character A = A.det := by
      rw [d_chi_H_eq]
      have hch1 : ∀ g, (ρs 1).character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := fun g => by
        change (rep1D s3SgnHom).character g = _; rw [rep1D_character]; rfl
      rw [← Matrix.det_transpose, Matrix.det_apply']
      simp only [hch1, Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, inv_one, one_mul]
      refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun g => ?_
      simp [permProd, Matrix.transpose_apply]
    rw [heq]; exact (Complex.le_def.mp hA.det_nonneg).1
  · exact order3_s3_std2_re_nonneg hA

lemma order3_c3_irrep_re_nonneg
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 3)) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H (alternatingGroup (Fin 3)) ρ.character A).re := by
  let c : alternatingGroup (Fin 3) := c3Elem 1
  have hc_center : c ∈ Submonoid.center (alternatingGroup (Fin 3)) := by
    rw [Submonoid.mem_center_iff]
    intro g
    have hdec : ∀ i : Fin 3, c3Elem i * c3Elem 1 = c3Elem 1 * c3Elem i := by decide
    have h := hdec (c3Idx g)
    rwa [c3Idx_right g] at h
  obtain ⟨ζ, hζ⟩ := central_elem_eq_smul_of_isIrreducible ρ hc_center
  have hc3 : c ^ 3 = 1 := by decide
  have hζ3 : ζ ^ 3 = 1 := by
    have hpow : ρ (c ^ 3) = (ζ ^ 3) • LinearMap.id := by
      rw [map_pow, hζ]
      ext v; simp [pow_succ, mul_smul]
    rw [hc3, map_one] at hpow
    have hpos := finrank_pos_of_isIrreducible ρ
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hpow
    change v = (ζ ^ 3) • v at hv'
    have hsub : (ζ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hv h0).elim
  have hζ_cases : ζ = 1 ∨ ζ = omegaA4 ∨ ζ = omegaA4 ^ 2 := by
    have hfac : (ζ - 1) * (ζ - omegaA4) * (ζ - omegaA4 ^ 2) = 0 := by
      linear_combination hζ3 - (ζ ^ 2 - ζ) * omegaA4_cyclotomic + (ζ - 1) * omegaA4_cube
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  have hpow_g : ∀ g : alternatingGroup (Fin 3), g = c ^ (c3Idx g).1 := fun g => by
    have hdec : ∀ r : Fin 3, c3Elem r = c3Elem 1 ^ r.1 := by decide
    have h := hdec (c3Idx g)
    rwa [c3Idx_right g] at h
  have hchar_eq : ∀ k : Fin 3, ζ = omegaA4 ^ k.1 →
      d_chi_H (alternatingGroup (Fin 3)) ρ.character A =
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A := by
    intro k hk
    have hch : ∀ g : alternatingGroup (Fin 3), ρ.character g = c3CharHom k g * ρ.character 1 := by
      intro g
      have hρpow : ρ (c ^ (c3Idx g).1) = (ζ ^ (c3Idx g).1) • LinearMap.id := by
        rw [map_pow, hζ]
        induction (c3Idx g).1 with
        | zero => ext v; simp
        | succ n ih =>
          rw [pow_succ, pow_succ, ih]
          ext v; simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      have h1 : (LinearMap.trace ℂ V) LinearMap.id = ρ.character 1 := by
        simp [Representation.character]
      conv_lhs => rw [hpow_g g]
      simp only [Representation.character, hρpow, map_smul, smul_eq_mul, hk, ← pow_mul,
        c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk, h1]
    have hdim_ne : ρ.character 1 ≠ 0 := by
      rw [Representation.char_one]
      exact Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρ).ne'
    rw [d_chi_H_eq, d_chi_H_eq]
    simp only [map_one, inv_one, one_mul]
    have hsum_eq : ∑ g : alternatingGroup (Fin 3), ρ.character g * permProd A g.1 =
        ∑ g : alternatingGroup (Fin 3), c3CharHom k g * ρ.character 1 * permProd A g.1 :=
      Finset.sum_congr rfl fun g _ => by rw [hch g]
    rw [hsum_eq]
    have hpull : ∑ g : alternatingGroup (Fin 3), c3CharHom k g * ρ.character 1 * permProd A g.1 =
        ρ.character 1 * ∑ g : alternatingGroup (Fin 3), c3CharHom k g * permProd A g.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
    rw [hpull, ← mul_assoc, inv_mul_cancel₀ hdim_ne, one_mul]
  rcases hζ_cases with h | h | h
  · rw [hchar_eq 0 (by rw [Fin.val_zero, pow_zero]; exact h)]; exact order3_c3_char_re_nonneg 0 hA
  · rw [hchar_eq 1 (by rw [Fin.val_one, pow_one]; exact h)]; exact order3_c3_char_re_nonneg 1 hA
  · rw [hchar_eq 2 h]; exact order3_c3_char_re_nonneg 2 hA

/-! ## 4. Case 1: Fixed-Point Subgroups (`H ≤ S_1 × S_5`) -/

private theorem dominance_of_fixes_zero_6
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 6))) (hfix : ∀ σ ∈ H, σ 0 = 0)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let restrictHom : H →* Equiv.Perm (Fin 5) :=
    { toFun := fun σ =>
        have h0 : σ.1 0 = 0 := hfix σ.1 σ.2
        have hne : ∀ i : Fin 5, σ.1 i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1.injective (hi.trans h0.symm))
        have hinv0 : σ.1⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ.1).mpr h0.symm
        have hinv_ne : ∀ i : Fin 5, σ.1⁻¹ i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1⁻¹.injective (hi.trans hinv0.symm))
        { toFun := fun i => (σ.1 i.succ).pred (hne i)
          invFun := fun i => (σ.1⁻¹ i.succ).pred (hinv_ne i)
          left_inv := fun i => by apply Fin.succ_injective; simp
          right_inv := fun i => by apply Fin.succ_injective; simp }
      map_one' := by apply Equiv.ext; intro i; apply Fin.succ_injective; simp
      map_mul' := fun σ τ => by
        apply Equiv.ext; intro i; apply Fin.succ_injective
        simp [Subgroup.coe_mul, Equiv.Perm.mul_apply] }
  have hlift : ∀ σ : H, liftPerm0 (restrictHom σ) = σ.1 := by
    intro σ; apply Equiv.ext; intro x
    refine Fin.cases (hfix σ.1 σ.2).symm (fun i => by simp [restrictHom]) x
  have hinj : Function.Injective restrictHom := by
    intro σ τ h
    apply Subtype.ext; apply Equiv.ext; intro x
    have h1 := congr_arg (fun α => liftPerm0 α x) h
    rwa [hlift σ, hlift τ] at h1
  let K : Subgroup (Equiv.Perm (Fin 5)) := restrictHom.range
  let e : H ≃* K := MulEquiv.ofBijective restrictHom.rangeRestrict
    ⟨fun σ τ h => hinj (congr_arg Subtype.val h), restrictHom.rangeRestrict_surjective⟩
  let ρ5 : Representation ℂ K V := transportRep e.symm ρ
  have : Representation.IsIrreducible ρ5 := transportRep_isIrreducible e.symm ρ
  let B : Matrix (Fin 5) (Fin 5) ℂ := A.submatrix Fin.succ Fin.succ
  have hB : B.PosSemidef := hA.submatrix Fin.succ
  have hdom5 := order5_all_subgroups K ρ5 hB
  have hfact : d_chi_H H ρ.character A = A 0 0 * d_chi_H K ρ5.character B := by
    rw [d_chi_H_eq, d_chi_H_eq]
    have h1 : ρ5.character 1 = ρ.character 1 := by
      change ρ.character (e.symm 1) = ρ.character 1; rw [map_one]
    rw [h1]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          A 0 0 * ∑ τ : K, ρ5.character τ * permProd B τ.1 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e.toEquiv _ _ fun σ => ?_
      have hch : ρ5.character (e σ) = ρ.character σ := by
        change ρ.character (e.symm (e σ)) = ρ.character σ; rw [MulEquiv.symm_apply_apply]
      have hpp : permProd A σ.1 = A 0 0 * permProd B (e σ).1 := by
        rw [← hlift σ]; change permProd A (liftPerm0 (e σ).1) = _
        unfold permProd; rw [Fin.prod_univ_succ]; simp [B, Matrix.submatrix_apply]
      change ρ.character σ * permProd A σ.1 = A 0 0 * (ρ5.character (e σ) * permProd B (e σ).1)
      rw [hch, hpp]; ring
    rw [hsum, mul_left_comm]
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have hd_im := d_chi_H_im_eq_zero ρ5 hB.isHermitian
  have hp_im := permanent_im_eq_zero hB.isHermitian
  have hre1 : (d_chi_H H ρ.character A).re = (A 0 0).re * (d_chi_H K ρ5.character B).re := by
    rw [hfact]; simp [Complex.mul_re, h0_im, hd_im]
  have hre2 : (A 0 0 * B.permanent).re = (A 0 0).re * B.permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  rw [hre1]
  exact le_trans (mul_le_mul_of_nonneg_left hdom5 h0_nn)
    (by rw [← hre2]; exact lieb_block_1_succ (k := 4) hA)

/-! ## 5. Case 2: Invariant 2-Set (`H ≤ S_2 × S_4`, Both Direct and Subdirect Uniformly) -/

/-- Embed `(α, β) ∈ S_2 × S_4` into `S_6` acting on `{0, 1}` and `{2, 3, 4, 5}`. -/
def embed24 (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun i :=
    if h : i.1 < 2 then ⟨(α ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  invFun i :=
    if h : i.1 < 2 then ⟨(α⁻¹ ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 2
    · have h' : (α ⟨i.1, h⟩).1 < 2 := (α ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.symm_apply_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 4) = β ⟨i.1 - 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; dsimp; omega
  right_inv i := by
    by_cases h : i.1 < 2
    · have h' : (α⁻¹ ⟨i.1, h⟩).1 < 2 := (α⁻¹ ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.apply_symm_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 4) = β⁻¹ ⟨i.1 - 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; dsimp; omega

private lemma embed24_mul (α₁ α₂ : Equiv.Perm (Fin 2)) (β₁ β₂ : Equiv.Perm (Fin 4)) :
    embed24 (α₁ * α₂) (β₁ * β₂) = embed24 α₁ β₁ * embed24 α₂ β₂ := by
  apply Equiv.ext; intro i
  by_cases h : i.1 < 2
  · have h2 : (α₂ ⟨i.1, h⟩).1 < 2 := (α₂ ⟨i.1, h⟩).2
    apply Fin.ext; simp only [embed24, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_pos h, dif_pos h2]
  · have h2 : ¬ ((β₂ ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
    apply Fin.ext; simp only [embed24, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_neg h, dif_neg h2]
    have : (⟨(β₂ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 4) = β₂ ⟨i.1 - 2, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [this]

private lemma embed24_one : embed24 1 1 = 1 := by ext i; fin_cases i <;> decide

private lemma embed24_injective {α₁ α₂ : Equiv.Perm (Fin 2)} {β₁ β₂ : Equiv.Perm (Fin 4)}
    (h : embed24 α₁ β₁ = embed24 α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨i.1, by omega⟩).1) h
    have hlt : i.1 < 2 := i.2
    simp only [embed24, Equiv.coe_fn_mk, dif_pos hlt] at hi
    exact Fin.ext hi
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨i.1 + 2, by omega⟩).1) h
    have hnot : ¬ (i.1 + 2 < 2) := by omega
    simp only [embed24, Equiv.coe_fn_mk, dif_neg hnot] at hi
    have heq : (⟨i.1 + 2 - 2, by omega⟩ : Fin 4) = i := by apply Fin.ext; dsimp; omega
    rw [heq] at hi; apply Fin.ext; omega

private def embed24Hom : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 6) where
  toFun p := embed24 p.1 p.2
  map_one' := embed24_one
  map_mul' p q := embed24_mul p.1 q.1 p.2 q.2

private lemma permProd_embed24 (A : Matrix (Fin 6) (Fin 6) ℂ)
    (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 4)) :
    permProd A (embed24 α β) =
      permProd (A.submatrix ![0, 1] ![0, 1]) α *
      permProd (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]) β := by
  unfold permProd
  rw [Fin.prod_univ_six, Fin.prod_univ_two, Fin.prod_univ_four]
  simp only [Matrix.submatrix_apply, embed24, Equiv.coe_fn_mk]
  have h01 : ∀ y : Fin 2, (⟨y.1, by omega⟩ : Fin 6) = ![0, 1] y := fun y => by fin_cases y <;> rfl
  have h25 : ∀ y : Fin 4, (⟨y.1 + 2, by omega⟩ : Fin 6) = ![2, 3, 4, 5] y := fun y => by
    fin_cases y <;> rfl
  simp only [show (0 : Fin 6).1 < 2 by decide, show (1 : Fin 6).1 < 2 by decide,
    show ¬ ((2 : Fin 6).1 < 2) by decide, show ¬ ((3 : Fin 6).1 < 2) by decide,
    show ¬ ((4 : Fin 6).1 < 2) by decide, show ¬ ((5 : Fin 6).1 < 2) by decide,
    dite_true, dite_false]
  change A 0 ⟨(α 0).1, _⟩ * A 1 ⟨(α 1).1, _⟩ * A 2 ⟨(β 0).1 + 2, _⟩ * A 3 ⟨(β 1).1 + 2, _⟩ *
      A 4 ⟨(β 2).1 + 2, _⟩ * A 5 ⟨(β 3).1 + 2, _⟩ =
    A 0 (![0, 1] (α 0)) * A 1 (![0, 1] (α 1)) *
      (A 2 (![2, 3, 4, 5] (β 0)) * A 3 (![2, 3, 4, 5] (β 1)) *
       A 4 (![2, 3, 4, 5] (β 2)) * A 5 (![2, 3, 4, 5] (β 3)))
  rw [h01 (α 0), h01 (α 1), h25 (β 0), h25 (β 1), h25 (β 2), h25 (β 3)]
  ring

private lemma perm2_cases_6 : ∀ α : Equiv.Perm (Fin 2), α = 1 ∨ α = Equiv.swap 0 1 := by decide
private lemma perm2_rel_6 : ∀ α α' : Equiv.Perm (Fin 2), α = α' ∨ α = Equiv.swap 0 1 * α' := by decide

private lemma order4_permanent_re_nonneg {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.permanent.re := by
  have h1 := lieb_block_1_3 hA
  have h2 := order3_permanent_re_nonneg (hA.submatrix Fin.succ)
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have hp_im := permanent_im_eq_zero (hA.submatrix Fin.succ).isHermitian
  have hmul : (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re =
      (A 0 0).re * (A.submatrix Fin.succ Fin.succ).permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  rw [hmul] at h1
  exact le_trans (mul_nonneg h0_nn h2) h1

/-- Twist any representation of a group `G` by a `{±1}`-valued character `ε : G →* ℂ`. -/
private def twistPM {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ε : G →* ℂ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := ε g • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul, LinearMap.smul_apply, Module.End.mul_apply, map_smul, mul_smul]
    rw [smul_comm]

private lemma twistPM_character {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ε : G →* ℂ) (ρ : Representation ℂ G V) (g : G) :
    (twistPM ε ρ).character g = ε g * ρ.character g := by
  simp [Representation.character, twistPM, map_smul, smul_eq_mul]

private lemma twistPM_isIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ε : G →* ℂ) (hε : ∀ g : G, ε g = 1 ∨ ε g = -1)
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (twistPM ε ρ) := by
  let iso : Subrepresentation (twistPM ε ρ) ≃o Subrepresentation ρ :=
    { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
        have h := s.apply_mem_toSubmodule g hv
        rcases hε g with hg | hg
        · simpa [twistPM, hg] using h
        · have hneg : -ρ g v ∈ s.toSubmodule := by simpa [twistPM, hg] using h
          simpa using s.toSubmodule.neg_mem hneg⟩
      invFun := fun s => ⟨s.toSubmodule, fun g v hv =>
        s.toSubmodule.smul_mem _ (s.apply_mem_toSubmodule g hv)⟩
      left_inv := fun s => by ext x; rfl
      right_inv := fun s => by ext x; rfl
      map_rel_iff' := Iff.rfl }
  exact iso.isSimpleOrder_iff.mpr inferInstance

/-- **Uniform Dominance for ALL Subgroups of `S_2 × S_4` (Both Direct and Subdirect!):**
Handles all 7 `DIR_24` classes and all 8 `SUBDIRECT_24` / `SUBDIRECT_222` classes uniformly! -/
private theorem dominance_of_le_S2xS4
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (hH : ∀ τ ∈ H, ∃ α : Equiv.Perm (Fin 2), ∃ β : Equiv.Perm (Fin 4), embed24 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let H4 : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {β | ∃ α : Equiv.Perm (Fin 2), embed24 α β ∈ H}
      one_mem' := ⟨1, by rw [embed24_one]; exact H.one_mem⟩
      mul_mem' := fun ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ => ⟨α₁ * α₂, by rw [embed24_mul]; exact H.mul_mem h₁ h₂⟩
      inv_mem' := fun {β} ⟨α, hα⟩ => ⟨α⁻¹, by
        have hinv : embed24 α⁻¹ β⁻¹ = (embed24 α β)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← embed24_mul, inv_mul_cancel, inv_mul_cancel, embed24_one]
        rw [hinv]; exact H.inv_mem hα⟩ }
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![0, 1] ![0, 1]
  let A4 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]
  have hA2 : A2.PosSemidef := hA.submatrix ![0, 1]
  have hA4 : A4.PosSemidef := hA.submatrix ![2, 3, 4, 5]
  have hA2_det := order2_det_nonneg_and_le_perm hA2
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hA4_pim := permanent_im_eq_zero hA4.isHermitian
  have hA4_pnn := order4_permanent_re_nonneg hA4
  have hblk := lieb_block_2_4 hA
  have hblk_re : (A2.permanent * A4.permanent).re = A2.permanent.re * A4.permanent.re := by
    simp [Complex.mul_re, hA2_pim, hA4_pim]
  have hA2p : A2.permanent = A2 0 0 * A2 1 1 + A2 0 1 * A2 1 0 := by
    rw [permanent_eq_sum_permProd]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [permProd, Fin.prod_univ_two]
  have hA2d : A2.det = A2 0 0 * A2 1 1 - A2 0 1 * A2 1 0 := Matrix.det_fin_two A2
  by_cases hsw : embed24 (Equiv.swap 0 1) 1 ∈ H
  · -- Subcase 2a: Direct product `S_2 × H_4`
    let eP : Equiv.Perm (Fin 2) × H4 ≃* H :=
      { toFun := fun p => ⟨embed24 p.1 p.2.1, by
          rcases p.2.2 with ⟨α', hα'⟩
          rcases perm2_rel_6 p.1 α' with h | h
          · rw [h]; exact hα'
          · rw [h]
            have : embed24 (Equiv.swap 0 1 * α') p.2.1 = embed24 (Equiv.swap 0 1) 1 * embed24 α' p.2.1 := by
              rw [← embed24_mul, one_mul]
            rw [this]; exact H.mul_mem hsw hα'⟩
        invFun := fun g =>
          let hmem := hH g.1 g.2
          let α := Classical.choose hmem
          let β := Classical.choose (Classical.choose_spec hmem)
          (α, ⟨β, ⟨α, (Classical.choose_spec (Classical.choose_spec hmem)).symm ▸ g.2⟩⟩)
        left_inv := fun p => by
          have hmem := hH (embed24 p.1 p.2.1) (by
            rcases p.2.2 with ⟨α', hα'⟩
            rcases perm2_rel_6 p.1 α' with h | h
            · rw [h]; exact hα'
            · rw [h]
              have : embed24 (Equiv.swap 0 1 * α') p.2.1 = embed24 (Equiv.swap 0 1) 1 * embed24 α' p.2.1 := by
                rw [← embed24_mul, one_mul]
              rw [this]; exact H.mul_mem hsw hα')
          have heq := embed24_injective (Classical.choose_spec (Classical.choose_spec hmem))
          exact Prod.ext heq.1 (Subtype.ext heq.2)
        right_inv := fun g => Subtype.ext (Classical.choose_spec (Classical.choose_spec (hH g.1 g.2)))
        map_mul' := fun p q => Subtype.ext (embed24_mul p.1 q.1 p.2.1 q.2.1) }
    let ρP : Representation ℂ (Equiv.Perm (Fin 2) × H4) V := transportRep eP ρ
    have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
    let z : Equiv.Perm (Fin 2) × H4 := (Equiv.swap 0 1, 1)
    have hz_center : z ∈ Submonoid.center (Equiv.Perm (Fin 2) × H4) := by
      rw [Submonoid.mem_center_iff]
      rintro ⟨α, β⟩
      apply Prod.ext
      · rcases perm2_cases_6 α with rfl | rfl <;> simp [z]
      · simp [z]
    have hz2 : z * z = 1 := Prod.ext (Equiv.swap_mul_self _ _) (one_mul 1)
    obtain ⟨c, hc_pm, hc_char, hc_act⟩ := central_involution_character ρP hz_center hz2
    let incl4 : H4 →* Equiv.Perm (Fin 2) × H4 := MonoidHom.inr (Equiv.Perm (Fin 2)) H4
    let ρ4 : Representation ℂ H4 V := ρP.comp incl4
    have hρ4_irr : Representation.IsIrreducible ρ4 := by
      let iso : Subrepresentation ρ4 ≃o Subrepresentation ρP :=
        { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
            rcases g with ⟨α, β⟩
            rcases perm2_cases_6 α with rfl | rfl
            · exact s.apply_mem_toSubmodule β hv
            · have hsplit : (Equiv.swap (0 : Fin 2) 1, β) = z * (1, β) := by ext1 <;> simp [z]
              rw [hsplit, map_mul, Module.End.mul_apply, hc_act, LinearMap.smul_apply,
                LinearMap.id_apply]
              exact s.toSubmodule.smul_mem c (s.apply_mem_toSubmodule β hv)⟩
          invFun := fun s => ⟨s.toSubmodule, fun β v hv => s.apply_mem_toSubmodule (1, β) hv⟩
          left_inv := fun s => by ext x; rfl
          right_inv := fun s => by ext x; rfl
          map_rel_iff' := Iff.rfl }
      exact iso.isSimpleOrder_iff.mpr inferInstance
    have hdom4 := order4_all_subgroups H4 ρ4 hA4
    have hfact : d_chi_H H ρ.character A =
        (if c = 1 then A2.permanent else A2.det) * d_chi_H H4 ρ4.character A4 := by
      rw [d_chi_H_eq, d_chi_H_eq]
      have h1 : ρ.character 1 = ρ4.character 1 := by
        have he1 : eP (1, 1) = 1 := map_one eP
        change ρ.character 1 = ρ.character (eP (1, 1)); rw [he1]
      rw [h1]
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (if c = 1 then A2.permanent else A2.det) *
              ∑ β : H4, ρ4.character β * permProd A4 β.1 := by
        rw [← Fintype.sum_equiv eP.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        have ht1 : ∑ β : H4, ρ.character (eP (1, β)) * permProd A (eP (1, β)).1 =
            permProd A2 1 * ∑ β : H4, ρ4.character β * permProd A4 β.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          change ρ4.character β * permProd A (embed24 1 β.1) = _
          rw [permProd_embed24 A 1 β.1]; ring
        have ht2 : ∑ β : H4, ρ.character (eP (Equiv.swap 0 1, β)) * permProd A (eP (Equiv.swap 0 1, β)).1 =
            (c * permProd A2 (Equiv.swap 0 1)) * ∑ β : H4, ρ4.character β * permProd A4 β.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          have hch : ρ.character (eP (Equiv.swap 0 1, β)) = c * ρ4.character β := by
            change ρP.character (Equiv.swap 0 1, β) = c * ρP.character (1, β)
            have hsp : (Equiv.swap (0 : Fin 2) 1, β) = z * (1, β) := by ext1 <;> simp [z]
            rw [hsp, hc_char]
          rw [hch]
          change c * ρ4.character β * permProd A (embed24 (Equiv.swap 0 1) β.1) = _
          rw [permProd_embed24 A (Equiv.swap 0 1) β.1]; ring
        change (∑ β : H4, ρ.character (eP (1, β)) * permProd A (eP (1, β)).1) +
            (∑ β : H4, ρ.character (eP (Equiv.swap 0 1, β)) * permProd A (eP (Equiv.swap 0 1, β)).1) = _
        rw [ht1, ht2, ← add_mul]; congr 1
        have hp1 : permProd A2 1 = A2 0 0 * A2 1 1 := by simp [permProd, Fin.prod_univ_two]
        have hp2 : permProd A2 (Equiv.swap 0 1) = A2 0 1 * A2 1 0 := by simp [permProd, Fin.prod_univ_two]
        rw [hp1, hp2]
        rcases hc_pm with rfl | rfl
        · simp [hA2p]
        · simp [show (-1 : ℂ) ≠ 1 by norm_num, hA2d, sub_eq_add_neg]
      rw [hsum]; ring
    have hd4_im := d_chi_H_im_eq_zero ρ4 hA4.isHermitian
    rw [hfact]
    split_ifs
    · have hre : (A2.permanent * d_chi_H H4 ρ4.character A4).re =
          A2.permanent.re * (d_chi_H H4 ρ4.character A4).re := by
        simp [Complex.mul_re, hA2_pim, hd4_im]
      rw [hre]
      have hle := mul_le_mul_of_nonneg_left hdom4 (order2_permanent_re_nonneg hA2)
      linarith [hblk, hblk_re]
    · have hre : (A2.det * d_chi_H H4 ρ4.character A4).re =
          A2.det.re * (d_chi_H H4 ρ4.character A4).re := by
        simp [Complex.mul_re, hA2_det.2.2, hd4_im]
      rw [hre]
      have hle1 := mul_le_mul_of_nonneg_left hdom4 hA2_det.1
      have hle2 := mul_le_mul_of_nonneg_right hA2_det.2.1 hA4_pnn
      linarith [hblk, hblk_re]
  · -- Subcase 2b: Subdirect graph `H = {(φ β, β) | β ∈ H4}` (covers ALL 8 subdirect classes!)
    have huniq : ∀ {α₁ α₂ β}, embed24 α₁ β ∈ H → embed24 α₂ β ∈ H → α₁ = α₂ := by
      intro α₁ α₂ β h1 h2
      have hmul : embed24 (α₁ * α₂⁻¹) 1 ∈ H := by
        have : embed24 (α₁ * α₂⁻¹) 1 = embed24 α₁ β * (embed24 α₂ β)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, ← embed24_mul, inv_mul_cancel_right, one_mul]
        rw [this]; exact H.mul_mem h1 (H.inv_mem h2)
      rcases perm2_cases_6 (α₁ * α₂⁻¹) with h | h
      · exact mul_inv_eq_one.mp h
      · rw [h] at hmul; exact (hsw hmul).elim
    let φ : H4 →* Equiv.Perm (Fin 2) :=
      { toFun := fun β => Classical.choose β.2
        map_one' := huniq (Classical.choose_spec (1 : H4).2) (by
          change embed24 1 1 ∈ H; rw [embed24_one]; exact H.one_mem)
        map_mul' := fun b1 b2 => huniq (Classical.choose_spec (b1 * b2).2) (by
          change embed24 _ (b1.1 * b2.1) ∈ H
          rw [embed24_mul]; exact H.mul_mem (Classical.choose_spec b1.2) (Classical.choose_spec b2.2)) }
    let eG : H4 ≃* H :=
      { toFun := fun β => ⟨embed24 (φ β) β.1, Classical.choose_spec β.2⟩
        invFun := fun g =>
          let hmem := hH g.1 g.2
          let α := Classical.choose hmem
          let β := Classical.choose (Classical.choose_spec hmem)
          ⟨β, ⟨α, (Classical.choose_spec (Classical.choose_spec hmem)).symm ▸ g.2⟩⟩
        left_inv := fun β => by
          have hmem := hH (embed24 (φ β) β.1) (Classical.choose_spec β.2)
          exact Subtype.ext (embed24_injective (Classical.choose_spec (Classical.choose_spec hmem))).2
        right_inv := fun g => by
          have hmem := hH g.1 g.2
          have hspec := Classical.choose_spec (Classical.choose_spec hmem)
          let α := Classical.choose hmem
          let β := Classical.choose (Classical.choose_spec hmem)
          have hβ : β ∈ H4 := ⟨α, hspec.symm ▸ g.2⟩
          have hα : φ ⟨β, hβ⟩ = α := huniq (Classical.choose_spec hβ) (hspec.symm ▸ g.2)
          apply Subtype.ext
          change embed24 (φ ⟨β, hβ⟩) β = g.1
          rw [hα]; exact hspec
        map_mul' := fun b1 b2 => Subtype.ext (by
          change embed24 (φ (b1 * b2)) (b1.1 * b2.1) = embed24 (φ b1) b1.1 * embed24 (φ b2) b2.1
          rw [map_mul, embed24_mul]) }
    let ε : H4 →* ℂ :=
      { toFun := fun β => ((Equiv.Perm.sign (φ β) : ℤ) : ℂ)
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul] }
    have hε_pm : ∀ β : H4, ε β = 1 ∨ ε β = -1 := fun β => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (φ β)) with h | h
      · left; simp [ε, h]
      · right; simp [ε, h]
    let ρ4 : Representation ℂ H4 V := transportRep eG ρ
    have : Representation.IsIrreducible ρ4 := transportRep_isIrreducible eG ρ
    let ρ4t : Representation ℂ H4 V := twistPM ε ρ4
    have : Representation.IsIrreducible ρ4t := twistPM_isIrreducible ε hε_pm ρ4
    have hdom1 := order4_all_subgroups H4 ρ4 hA4
    have hdom2 := order4_all_subgroups H4 ρ4t hA4
    have hfact :
        d_chi_H H ρ.character A =
          (1 / 2 : ℂ) * A2.permanent * d_chi_H H4 ρ4.character A4 +
          (1 / 2 : ℂ) * A2.det * d_chi_H H4 ρ4t.character A4 := by
      rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
      have h1a : ρ4.character 1 = ρ.character 1 := by
        change ρ.character (eG 1) = ρ.character 1; rw [map_one]
      have h1b : ρ4t.character 1 = ρ.character 1 := by
        rw [twistPM_character, map_one, one_mul, h1a]
      rw [h1a, h1b]
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (1 / 2 : ℂ) * A2.permanent * ∑ β : H4, ρ4.character β * permProd A4 β.1 +
            (1 / 2 : ℂ) * A2.det * ∑ β : H4, ρ4t.character β * permProd A4 β.1 := by
        rw [← Fintype.sum_equiv eG.toEquiv _ _ (fun _ => rfl),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        change ρ.character (eG β) * permProd A (eG β).1 = _
        have hpp : permProd A (eG β).1 = permProd A2 (φ β) * permProd A4 β.1 :=
          permProd_embed24 A (φ β) β.1
        have hch1 : ρ4.character β = ρ.character (eG β) := rfl
        have hch2 : ρ4t.character β = ε β * ρ.character (eG β) := twistPM_character ε ρ4 β
        rw [hpp, hch1, hch2]
        have h2ind : permProd A2 (φ β) = (1 / 2 : ℂ) * A2.permanent + (1 / 2 : ℂ) * A2.det * ε β := by
          rcases perm2_cases_6 (φ β) with h | h
          · have he1 : ε β = 1 := by simp [ε, h]
            rw [h, he1, hA2p, hA2d]; simp [permProd, Fin.prod_univ_two]; ring
          · have hem1 : ε β = -1 := by simp [ε, h]
            rw [h, hem1, hA2p, hA2d]; simp [permProd, Fin.prod_univ_two]; ring
        rw [h2ind]; ring
      rw [hsum]; ring
    have hd1_im := d_chi_H_im_eq_zero ρ4 hA4.isHermitian
    have hd2_im := d_chi_H_im_eq_zero ρ4t hA4.isHermitian
    have hre :
        (d_chi_H H ρ.character A).re =
          (1 / 2 : ℝ) * A2.permanent.re * (d_chi_H H4 ρ4.character A4).re +
          (1 / 2 : ℝ) * A2.det.re * (d_chi_H H4 ρ4t.character A4).re := by
      rw [hfact]
      simp [Complex.add_re, Complex.mul_re, hA2_pim, hA2_det.2.2, hd1_im, hd2_im]
    rw [hre]
    have hle1 : (1 / 2 : ℝ) * A2.permanent.re * (d_chi_H H4 ρ4.character A4).re ≤
        (1 / 2 : ℝ) * A2.permanent.re * A4.permanent.re :=
      mul_le_mul_of_nonneg_left hdom1 (by linarith [order2_permanent_re_nonneg hA2])
    have hle2 : (1 / 2 : ℝ) * A2.det.re * (d_chi_H H4 ρ4t.character A4).re ≤
        (1 / 2 : ℝ) * A2.det.re * A4.permanent.re :=
      mul_le_mul_of_nonneg_left hdom2 (by linarith [hA2_det.1])
    have hle3 : (1 / 2 : ℝ) * A2.det.re * A4.permanent.re ≤
        (1 / 2 : ℝ) * A2.permanent.re * A4.permanent.re := by
      have := mul_le_mul_of_nonneg_right hA2_det.2.1 hA4_pnn
      linarith
    linarith [hblk, hblk_re]

/-! ## 6. Case 3: Invariant 3-Set (`H ≤ S_3 × S_3`, All 3 Direct + All 3 Subdirect Classes) -/

/-- Embed `(α, β) ∈ S_3 × S_3` into `S_6` acting on `{0, 1, 2}` and `{3, 4, 5}`. -/
def embed33 (α β : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) where
  toFun i :=
    if h : i.1 < 3 then ⟨(α ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩
  invFun i :=
    if h : i.1 < 3 then ⟨(α⁻¹ ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β⁻¹ ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 3
    · have h' : (α ⟨i.1, h⟩).1 < 3 := (α ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.symm_apply_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β ⟨i.1 - 3, by omega⟩).1 + 3 < 3) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β ⟨i.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin 3) = β ⟨i.1 - 3, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; dsimp; omega
  right_inv i := by
    by_cases h : i.1 < 3
    · have h' : (α⁻¹ ⟨i.1, h⟩).1 < 3 := (α⁻¹ ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.apply_symm_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β⁻¹ ⟨i.1 - 3, by omega⟩).1 + 3 < 3) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β⁻¹ ⟨i.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin 3) = β⁻¹ ⟨i.1 - 3, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; dsimp; omega

private lemma embed33_mul (α₁ α₂ β₁ β₂ : Equiv.Perm (Fin 3)) :
    embed33 (α₁ * α₂) (β₁ * β₂) = embed33 α₁ β₁ * embed33 α₂ β₂ := by
  apply Equiv.ext; intro i
  by_cases h : i.1 < 3
  · have h2 : (α₂ ⟨i.1, h⟩).1 < 3 := (α₂ ⟨i.1, h⟩).2
    apply Fin.ext; simp only [embed33, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_pos h, dif_pos h2]
  · have h2 : ¬ ((β₂ ⟨i.1 - 3, by omega⟩).1 + 3 < 3) := by omega
    apply Fin.ext; simp only [embed33, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_neg h, dif_neg h2]
    have : (⟨(β₂ ⟨i.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin 3) = β₂ ⟨i.1 - 3, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [this]

private lemma embed33_one : embed33 1 1 = 1 := by ext i; fin_cases i <;> decide

private lemma embed33_inv (α β : Equiv.Perm (Fin 3)) :
    embed33 α⁻¹ β⁻¹ = (embed33 α β)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← embed33_mul, inv_mul_cancel, inv_mul_cancel, embed33_one]

private lemma embed33_injective {α₁ α₂ β₁ β₂ : Equiv.Perm (Fin 3)}
    (h : embed33 α₁ β₁ = embed33 α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨i.1, by omega⟩).1) h
    have hlt : i.1 < 3 := i.2
    simp only [embed33, Equiv.coe_fn_mk, dif_pos hlt] at hi
    exact Fin.ext hi
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨i.1 + 3, by omega⟩).1) h
    have hnot : ¬ (i.1 + 3 < 3) := by omega
    simp only [embed33, Equiv.coe_fn_mk, dif_neg hnot] at hi
    have heq : (⟨i.1 + 3 - 3, by omega⟩ : Fin 3) = i := by apply Fin.ext; dsimp; omega
    rw [heq] at hi; apply Fin.ext; omega

private lemma permProd_embed33 (A : Matrix (Fin 6) (Fin 6) ℂ) (α β : Equiv.Perm (Fin 3)) :
    permProd A (embed33 α β) =
      permProd (A.submatrix ![0, 1, 2] ![0, 1, 2]) α *
      permProd (A.submatrix ![3, 4, 5] ![3, 4, 5]) β := by
  unfold permProd
  rw [Fin.prod_univ_six, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.submatrix_apply, embed33, Equiv.coe_fn_mk]
  have h02 : ∀ y : Fin 3, (⟨y.1, by omega⟩ : Fin 6) = ![0, 1, 2] y := fun y => by fin_cases y <;> rfl
  have h35 : ∀ y : Fin 3, (⟨y.1 + 3, by omega⟩ : Fin 6) = ![3, 4, 5] y := fun y => by fin_cases y <;> rfl
  simp only [show (0 : Fin 6).1 < 3 by decide, show (1 : Fin 6).1 < 3 by decide,
    show (2 : Fin 6).1 < 3 by decide, show ¬ ((3 : Fin 6).1 < 3) by decide,
    show ¬ ((4 : Fin 6).1 < 3) by decide, show ¬ ((5 : Fin 6).1 < 3) by decide,
    dite_true, dite_false]
  change A 0 ⟨(α 0).1, _⟩ * A 1 ⟨(α 1).1, _⟩ * A 2 ⟨(α 2).1, _⟩ * A 3 ⟨(β 0).1 + 3, _⟩ *
      A 4 ⟨(β 1).1 + 3, _⟩ * A 5 ⟨(β 2).1 + 3, _⟩ =
    A 0 (![0, 1, 2] (α 0)) * A 1 (![0, 1, 2] (α 1)) * A 2 (![0, 1, 2] (α 2)) *
      (A 3 (![3, 4, 5] (β 0)) * A 4 (![3, 4, 5] (β 1)) * A 5 (![3, 4, 5] (β 2)))
  rw [h02 (α 0), h02 (α 1), h02 (α 2), h35 (β 0), h35 (β 1), h35 (β 2)]
  ring

/-- Helper: every fixed-point-free subgroup of `S_3` is `C_3` or `S_3`. -/
private lemma s3_nofix_eq_C3_or_top (K : Subgroup (Equiv.Perm (Fin 3)))
    (hnofix : ∀ i : Fin 3, ∃ σ ∈ K, σ i ≠ i) :
    K = alternatingGroup (Fin 3) ∨ K = ⊤ := by
  have hdvd : Fintype.card K ∣ 6 := by
    have h := Subgroup.card_subgroup_dvd_card K
    have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h6] at h; exact h
  have hne1 : Fintype.card K ≠ 1 := by
    intro h1
    have hbot : K = ⊥ := Subgroup.card_eq_one.mp (by rwa [Nat.card_eq_fintype_card])
    rcases hnofix 0 with ⟨σ, hσ, hne⟩
    rw [hbot, Subgroup.mem_bot] at hσ; exact hne (by simp [hσ])
  have hne2 : Fintype.card K ≠ 2 := by
    intro h2
    have hex : ∃ σ : K, σ ≠ 1 := by
      by_contra hall; push Not at hall
      have : Fintype.card K ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
      omega
    rcases hex with ⟨τ, hτne⟩
    have hτp := pow_card_eq_one (x := τ)
    rw [h2, sq] at hτp
    have hτ2 : τ.1 * τ.1 = 1 := congr_arg Subtype.val hτp
    have hinv_fix : ∀ σ : Equiv.Perm (Fin 3), σ * σ = 1 → ∃ i : Fin 3, σ i = i := by decide
    rcases hinv_fix τ.1 hτ2 with ⟨i, hi⟩
    have hall2 : ∀ g : K, g = 1 ∨ g = τ := fun g => by
      by_contra hne; push Not at hne
      have h3 : ({1, τ, g} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hτne.symm, hne.1.symm]),
          Finset.card_pair hne.2.symm]
      have := Finset.card_le_univ ({1, τ, g} : Finset K); omega
    rcases hnofix i with ⟨σ, hσ, hne⟩
    rcases hall2 ⟨σ, hσ⟩ with h | h
    · have h' : σ = 1 := congr_arg Subtype.val h; exact hne (by rw [h']; rfl)
    · have h' : σ = τ.1 := congr_arg Subtype.val h; exact hne (by rw [h']; exact hi)
  have h3or6 : Fintype.card K = 3 ∨ Fintype.card K = 6 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    interval_cases h : Fintype.card K <;> simp_all
  rcases h3or6 with h3 | h6
  · left
    have hleA3 : K ≤ alternatingGroup (Fin 3) := by
      intro σ hσ
      have hpow : (⟨σ, hσ⟩ : K) ^ 3 = 1 := (congrArg ((⟨σ, hσ⟩ : K) ^ ·) h3.symm).trans pow_card_eq_one
      have hσ3 : σ ^ 3 = 1 := by simpa using congr_arg Subtype.val hpow
      have hs : Equiv.Perm.sign σ ^ 3 = 1 := by rw [← map_pow, hσ3, map_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact h1
      · rw [hm1] at hs; exact absurd hs (by decide)
    have hcardA3 : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
      rw [← Fintype.card_congr c3Equiv]; simp
    exact Subgroup.eq_of_le_of_card_ge hleA3
      (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h3, hcardA3])
  · right
    apply Subgroup.eq_top_of_card_eq
    have h6' : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [Nat.card_eq_fintype_card, h6, Nat.card_eq_fintype_card, h6']

/-- No normal subgroup of `S_3` has order 2. -/
private lemma s3_normal_card_ne_two (N : Subgroup (Equiv.Perm (Fin 3)))
    (hnorm : ∀ g : Equiv.Perm (Fin 3), ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    Fintype.card N ≠ 2 := by
  intro h2
  have hex : ∃ n : N, n ≠ 1 := by
    by_contra hall; push Not at hall
    have : Fintype.card N ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  rcases hex with ⟨n, hn⟩
  have hnp := pow_card_eq_one (x := n)
  rw [h2, sq] at hnp
  have hn2 : n.1 * n.1 = 1 := congr_arg Subtype.val hnp
  have hdec : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ * σ = 1 →
      ∃ g : Equiv.Perm (Fin 3), g * σ * g⁻¹ ≠ 1 ∧ g * σ * g⁻¹ ≠ σ := by decide
  rcases hdec n.1 (fun h => hn (Subtype.ext h)) hn2 with ⟨g, hne1, hnen⟩
  let m : N := ⟨g * n.1 * g⁻¹, hnorm g n.1 n.2⟩
  have hm1 : m ≠ 1 := fun h => hne1 (congr_arg Subtype.val h)
  have hmn : m ≠ n := fun h => hnen (congr_arg Subtype.val h)
  have h3 : ({1, n, m} : Finset N).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hn.symm, hm1.symm]), Finset.card_pair hmn.symm]
  have := Finset.card_le_univ ({1, n, m} : Finset N); omega

/-- Every automorphism of `S_3` is inner! -/
private lemma perm3_aut_inner (φ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3)) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ σ : Equiv.Perm (Fin 3), φ σ = τ * σ * τ⁻¹ := by
  let s1 := φ sw01
  let s2 := φ sw02
  have hs1_sq : s1 * s1 = 1 := by
    rw [← map_mul, show sw01 * sw01 = 1 by decide, map_one]
  have hs2_sq : s2 * s2 = 1 := by
    rw [← map_mul, show sw02 * sw02 = 1 by decide, map_one]
  have hs1_ne1 : s1 ≠ 1 := fun h => by
    have := φ.injective (h.trans (map_one φ).symm); exact absurd this (by decide)
  have hs2_ne1 : s2 ≠ 1 := fun h => by
    have := φ.injective (h.trans (map_one φ).symm); exact absurd this (by decide)
  have hs1_ne2 : s1 ≠ s2 := fun h => by
    have := φ.injective h; exact absurd this (by decide)
  let f3 : Fin 6 → Equiv.Perm (Fin 3)
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => sw01
    | ⟨2, _⟩ => sw02
    | ⟨3, _⟩ => sw12
    | ⟨4, _⟩ => sw01 * sw02
    | ⟨5, _⟩ => sw02 * sw01
  let idx3 : Equiv.Perm (Fin 3) → Fin 6 := fun σ =>
    if σ = 1 then 0 else if σ = sw01 then 1 else if σ = sw02 then 2
    else if σ = sw12 then 3 else if σ = sw01 * sw02 then 4 else 5
  have hf3_r : ∀ σ : Equiv.Perm (Fin 3), f3 (idx3 σ) = σ := by decide
  let wit : Fin 6 → Fin 6 → Fin 6 := fun a b =>
    match a.1, b.1 with
    | 1, 2 => 0 | 1, 3 => 1 | 2, 1 => 3 | 2, 3 => 4 | 3, 1 => 5 | 3, 2 => 2 | _, _ => 0
  have hdec : ∀ a b : Fin 6, f3 a ≠ 1 → f3 b ≠ 1 → f3 a * f3 a = 1 → f3 b * f3 b = 1 → f3 a ≠ f3 b →
      f3 (wit a b) * sw01 * (f3 (wit a b))⁻¹ = f3 a ∧
      f3 (wit a b) * sw02 * (f3 (wit a b))⁻¹ = f3 b := by decide
  have hwit := hdec (idx3 s1) (idx3 s2) (by rwa [hf3_r]) (by rwa [hf3_r])
    (by rwa [hf3_r]) (by rwa [hf3_r]) (by rw [hf3_r, hf3_r]; exact hs1_ne2)
  rw [hf3_r, hf3_r] at hwit
  let τ := f3 (wit (idx3 s1) (idx3 s2))
  have hτ1 : τ * sw01 * τ⁻¹ = s1 := hwit.1
  have hτ2 : τ * sw02 * τ⁻¹ = s2 := hwit.2
  refine ⟨τ, fun σ => ?_⟩
  have hgen : ∀ x : Equiv.Perm (Fin 3),
      x = 1 ∨ x = sw01 ∨ x = sw02 ∨
      x = sw01 * sw02 ∨ x = sw02 * sw01 ∨
      x = sw01 * sw02 * sw01 := by decide
  rcases hgen σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact hτ1.symm
  · exact hτ2.symm
  · rw [map_mul, show φ sw01 = s1 from rfl, show φ sw02 = s2 from rfl, ← hτ1, ← hτ2]; group
  · rw [map_mul, show φ sw01 = s1 from rfl, show φ sw02 = s2 from rfl, ← hτ1, ← hτ2]; group
  · rw [map_mul, map_mul, show φ sw01 = s1 from rfl, show φ sw02 = s2 from rfl, ← hτ1, ← hτ2]; group

/-- Direct product `C_3 × H_2` (`H_2 ∈ {C_3, S_3}`) via central element of order 3! -/
private theorem dominance_of_direct_C3_H2
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H2 : Subgroup (Equiv.Perm (Fin 3))) (hH2 : H2 = alternatingGroup (Fin 3) ∨ H2 = ⊤)
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (heq : ∀ τ : Equiv.Perm (Fin 6),
      τ ∈ H ↔ ∃ α ∈ alternatingGroup (Fin 3), ∃ β ∈ H2, embed33 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let eP : alternatingGroup (Fin 3) × H2 ≃* H :=
    { toFun := fun p => ⟨embed33 p.1.1 p.2.1, (heq _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
      invFun := fun g =>
        let h := (heq g.1).mp g.2
        let α := Classical.choose h
        let hα := Classical.choose_spec h
        let β := Classical.choose hα.2
        let hβ := Classical.choose_spec hα.2
        (⟨α, hα.1⟩, ⟨β, hβ.1⟩)
      left_inv := fun p => by
        have h := (heq (embed33 p.1.1 p.2.1)).mp ((heq _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩)
        have hα := Classical.choose_spec h
        have hβ := Classical.choose_spec hα.2
        have hinj := embed33_injective hβ.2
        exact Prod.ext (Subtype.ext hinj.1) (Subtype.ext hinj.2)
      right_inv := fun g => by
        have h := (heq g.1).mp g.2
        have hα := Classical.choose_spec h
        have hβ := Classical.choose_spec hα.2
        exact Subtype.ext hβ.2
      map_mul' := fun p q => Subtype.ext (embed33_mul p.1.1 q.1.1 p.2.1 q.2.1) }
  let ρP : Representation ℂ (alternatingGroup (Fin 3) × H2) V := transportRep eP ρ
  have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
  let c : alternatingGroup (Fin 3) × H2 := (c3Elem 1, 1)
  have hc_center : c ∈ Submonoid.center (alternatingGroup (Fin 3) × H2) := by
    rw [Submonoid.mem_center_iff]
    rintro ⟨α, β⟩
    apply Prod.ext
    · have hdec : ∀ r : Fin 3, c3Elem r * c3Elem 1 = c3Elem 1 * c3Elem r := by decide
      have h := hdec (c3Idx α); rwa [c3Idx_right α] at h
    · simp [c]
  obtain ⟨ζ, hζ⟩ := central_elem_eq_smul_of_isIrreducible ρP hc_center
  have hc3 : c ^ 3 = 1 :=
    Prod.ext (by change c3Elem 1 ^ 3 = 1; decide) (by change (1 : H2) ^ 3 = 1; simp)
  have hζ3 : ζ ^ 3 = 1 := by
    have hpow : ρP (c ^ 3) = (ζ ^ 3) • LinearMap.id := by
      rw [map_pow, hζ]; ext v; simp [pow_succ, mul_smul]
    rw [hc3, map_one] at hpow
    have hpos := finrank_pos_of_isIrreducible ρP
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hpow
    change v = (ζ ^ 3) • v at hv'
    have hsub : (ζ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hv h0).elim
  have hζ_k : ∃ k : Fin 3, ζ = omegaA4 ^ k.1 := by
    have hfac : (ζ - 1) * (ζ - omegaA4) * (ζ - omegaA4 ^ 2) = 0 := by
      linear_combination hζ3 - (ζ ^ 2 - ζ) * omegaA4_cyclotomic + (ζ - 1) * omegaA4_cube
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
      · exact ⟨1, by simp [sub_eq_zero.mp h2]⟩
    · exact ⟨2, by simp [sub_eq_zero.mp h3]⟩
  rcases hζ_k with ⟨k, hk⟩
  have hpow_α : ∀ α : alternatingGroup (Fin 3), (α, (1 : H2)) = c ^ (c3Idx α).1 := fun α => by
    apply Prod.ext
    · have hdec : ∀ r : Fin 3, c3Elem r = c3Elem 1 ^ r.1 := by decide
      have h := hdec (c3Idx α); rwa [c3Idx_right α] at h
    · simp [c]
  have hact_α : ∀ α : alternatingGroup (Fin 3), ρP (α, 1) = (c3CharHom k α) • LinearMap.id := by
    intro α
    rw [hpow_α α, map_pow, hζ]
    have hpow_smul : ∀ n : ℕ, (ζ • (LinearMap.id : V →ₗ[ℂ] V)) ^ n = (ζ ^ n) • LinearMap.id := by
      intro n; induction n with
      | zero => ext v; simp
      | succ n ih => rw [pow_succ, pow_succ, ih]; ext v; simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [hpow_smul, hk, ← pow_mul]
    rfl
  let incl2 : H2 →* alternatingGroup (Fin 3) × H2 := MonoidHom.inr (alternatingGroup (Fin 3)) H2
  let ρ2 : Representation ℂ H2 V := ρP.comp incl2
  have hρ2_irr : Representation.IsIrreducible ρ2 := by
    let iso : Subrepresentation ρ2 ≃o Subrepresentation ρP :=
      { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
          rcases g with ⟨α, β⟩
          have hsp : (α, β) = (α, (1 : H2)) * (1, β) := by ext1 <;> simp
          rw [hsp, map_mul, Module.End.mul_apply, hact_α α, LinearMap.smul_apply, LinearMap.id_apply]
          exact s.toSubmodule.smul_mem _ (s.apply_mem_toSubmodule β hv)⟩
        invFun := fun s => ⟨s.toSubmodule, fun β v hv => s.apply_mem_toSubmodule (1, β) hv⟩
        left_inv := fun s => by ext x; rfl
        right_inv := fun s => by ext x; rfl
        map_rel_iff' := Iff.rfl }
    exact iso.isSimpleOrder_iff.mpr inferInstance
  let A1 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![0, 1, 2] ![0, 1, 2]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2]
  have hA2 : A2.PosSemidef := hA.submatrix ![3, 4, 5]
  have hfact : d_chi_H H ρ.character A =
      d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A1 * d_chi_H H2 ρ2.character A2 := by
    rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
    have h1 : ρ.character 1 = ρ2.character 1 := by
      have he1 : eP (1, 1) = 1 := map_one eP
      change ρ.character 1 = ρ.character (eP (1, 1)); rw [he1]
    rw [h1, map_one, inv_one, one_mul]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          (∑ α : alternatingGroup (Fin 3), c3CharHom k α * permProd A1 α.1) *
          (∑ β : H2, ρ2.character β * permProd A2 β.1) := by
      rw [← Fintype.sum_equiv eP.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      change ρ.character (eP (α, β)) * permProd A (eP (α, β)).1 = _
      have hch : ρ.character (eP (α, β)) = c3CharHom k α * ρ2.character β := by
        change ρP.character (α, β) = _
        have hsp : (α, β) = (α, (1 : H2)) * (1, β) := by ext1 <;> simp
        simp only [Representation.character, hsp, map_mul, hact_α α]
        have hmul : (c3CharHom k α • (LinearMap.id : V →ₗ[ℂ] V)) * ρP (1, β) =
            c3CharHom k α • ρP (1, β) := by ext v; simp
        rw [hmul, map_smul, smul_eq_mul]; rfl
      rw [hch]
      change c3CharHom k α * ρ2.character β * permProd A (embed33 α.1 β.1) = _
      rw [permProd_embed33 A α.1 β.1]; ring
    rw [hsum]; ring
  have hd1_nn := order3_c3_char_re_nonneg k hA1
  have hd1_le := order3_c3_char_dominance k hA1
  have hd1_im := order3_c3_char_im_eq_zero k hA1
  have hd2_le := order3_all_subgroups H2 ρ2 hA2
  have hd2_im := d_chi_H_im_eq_zero ρ2 hA2.isHermitian
  have hd2_nn : 0 ≤ (d_chi_H H2 ρ2.character A2).re := by
    rcases hH2 with rfl | rfl
    · exact order3_c3_irrep_re_nonneg ρ2 hA2
    · exact order3_s3_irrep_re_nonneg ρ2 hA2
  have hre1 : (d_chi_H H ρ.character A).re =
      (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A1).re *
      (d_chi_H H2 ρ2.character A2).re := by
    rw [hfact]; simp [Complex.mul_re, hd1_im, hd2_im]
  have hre2 : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, permanent_im_eq_zero hA1.isHermitian, permanent_im_eq_zero hA2.isHermitian]
  rw [hre1]
  have hmul : (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom k) A1).re *
        (d_chi_H H2 ρ2.character A2).re ≤ A1.permanent.re * A2.permanent.re :=
    mul_le_mul hd1_le hd2_le hd2_nn (order3_permanent_re_nonneg hA1)
  linarith [lieb_block_3_3 hA, hre2]

/-- External tensor product of two finite-dimensional complex matrix representations on `G × K`. -/
private def prodRep {G K : Type*} [Group G] [Group K] {d1 d2 : ℕ}
    (ρ1 : Representation ℂ G (Fin d1 → ℂ)) (ρ2 : Representation ℂ K (Fin d2 → ℂ)) :
    Representation ℂ (G × K) (Fin (d1 * d2) → ℂ) :=
  let e : Fin d1 × Fin d2 ≃ Fin (d1 * d2) := finProdFinEquiv
  let M : G × K →* Matrix (Fin (d1 * d2)) (Fin (d1 * d2)) ℂ :=
    { toFun := fun p => Matrix.of fun i j =>
        LinearMap.toMatrix' (ρ1 p.1) (e.symm i).1 (e.symm j).1 *
        LinearMap.toMatrix' (ρ2 p.2) (e.symm i).2 (e.symm j).2
      map_one' := by
        ext i j
        simp only [Prod.fst_one, Prod.snd_one, map_one, LinearMap.toMatrix'_one, Matrix.of_apply,
          Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
          by_cases h1 : (e.symm i).1 = (e.symm j).1
          · have h2 : (e.symm i).2 ≠ (e.symm j).2 := fun h2 => hne (Prod.ext h1 h2)
            simp [hij, h1, h2]
          · simp [hij, h1]
      map_mul' := fun p q => by
        ext i j
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, LinearMap.toMatrix'_mul, Matrix.of_apply,
          Matrix.mul_apply]
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring }
  repOfMatrixHom M

private lemma prodRep_character {G K : Type*} [Group G] [Group K] {d1 d2 : ℕ}
    (ρ1 : Representation ℂ G (Fin d1 → ℂ)) (ρ2 : Representation ℂ K (Fin d2 → ℂ))
    (g : G) (k : K) :
    (prodRep ρ1 ρ2).character (g, k) = ρ1.character g * ρ2.character k := by
  simp only [prodRep, repOfMatrixHom_character, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
    Matrix.diag, Matrix.of_apply]
  rw [← Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Finset.sum_mul_sum]
  have ht1 : ∑ a : Fin d1, LinearMap.toMatrix' (ρ1 g) a a = ρ1.character g := by
    change (LinearMap.toMatrix' (ρ1 g)).trace = LinearMap.trace ℂ (Fin d1 → ℂ) (ρ1 g)
    have hlin : Matrix.toLin' (LinearMap.toMatrix' (ρ1 g)) = ρ1 g :=
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d1)).apply_symm_apply (ρ1 g)
    conv_rhs => rw [← hlin]
    rw [Matrix.trace_toLin'_eq]
  have ht2 : ∑ b : Fin d2, LinearMap.toMatrix' (ρ2 k) b b = ρ2.character k := by
    change (LinearMap.toMatrix' (ρ2 k)).trace = LinearMap.trace ℂ (Fin d2 → ℂ) (ρ2 k)
    have hlin : Matrix.toLin' (LinearMap.toMatrix' (ρ2 k)) = ρ2 k :=
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d2)).apply_symm_apply (ρ2 k)
    conv_rhs => rw [← hlin]
    rw [Matrix.trace_toLin'_eq]
  rw [ht1, ht2]

/-- Direct product `S_3 × S_3` (order 36, 9 irreps `ρ₁ ⊠ ρ₂`). -/
private theorem dominance_of_direct_S3_S3
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (heq : ∀ τ : Equiv.Perm (Fin 6), τ ∈ H ↔ ∃ α β : Equiv.Perm (Fin 3), embed33 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let S3 := (⊤ : Subgroup (Equiv.Perm (Fin 3)))
  let eP : S3 × S3 ≃* H :=
    { toFun := fun p => ⟨embed33 p.1.1 p.2.1, (heq _).mpr ⟨p.1.1, p.2.1, rfl⟩⟩
      invFun := fun g =>
        let h := (heq g.1).mp g.2
        (⟨Classical.choose h, trivial⟩, ⟨Classical.choose (Classical.choose_spec h), trivial⟩)
      left_inv := fun p => by
        have h := (heq (embed33 p.1.1 p.2.1)).mp ((heq _).mpr ⟨p.1.1, p.2.1, rfl⟩)
        have hinj := embed33_injective (Classical.choose_spec (Classical.choose_spec h))
        exact Prod.ext (Subtype.ext hinj.1) (Subtype.ext hinj.2)
      right_inv := fun g => Subtype.ext (Classical.choose_spec (Classical.choose_spec ((heq g.1).mp g.2)))
      map_mul' := fun p q => Subtype.ext (embed33_mul p.1.1 q.1.1 p.2.1 q.2.1) }
  let ρP : Representation ℂ (S3 × S3) V := transportRep eP ρ
  have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
  let cl3 : S3 → Fin 3 := fun g => if g.1 = 1 then 0 else if Equiv.Perm.sign g.1 = -1 then 1 else 2
  let rep3 : Fin 3 → S3 | 0 => ⟨1, trivial⟩ | 1 => ⟨Equiv.swap 0 1, trivial⟩ | 2 => ⟨c3Perm 1, trivial⟩
  have hconj3 : ∀ g : S3, ∃ x : S3, x * g * x⁻¹ = rep3 (cl3 g) := by
    intro ⟨σ, _⟩
    have hdec : ∀ τ : Equiv.Perm (Fin 3), ∃ x : Equiv.Perm (Fin 3),
        x * τ * x⁻¹ = (rep3 (cl3 ⟨τ, trivial⟩)).1 := by decide
    rcases hdec σ with ⟨x, hx⟩; exact ⟨⟨x, trivial⟩, Subtype.ext hx⟩
  let cl : S3 × S3 → Fin 9 := fun p => finProdFinEquiv (cl3 p.1, cl3 p.2)
  let rep : Fin 9 → S3 × S3 := fun i =>
    let q := finProdFinEquiv.symm i; (rep3 q.1, rep3 q.2)
  have hconj : ∀ p : S3 × S3, ∃ x : S3 × S3, x * p * x⁻¹ = rep (cl p) := by
    rintro ⟨a, b⟩
    rcases hconj3 a with ⟨xa, hxa⟩; rcases hconj3 b with ⟨xb, hxb⟩
    refine ⟨(xa, xb), ?_⟩
    simp only [cl, rep, Equiv.symm_apply_apply]
    exact Prod.ext hxa hxb
  let d3 : Fin 3 → ℕ | 0 => 1 | 1 => 1 | 2 => 2
  let ρ3s : (i : Fin 3) → Representation ℂ S3 (Fin (d3 i) → ℂ)
    | 0 => rep1D s3TrivHom | 1 => rep1D s3SgnHom | 2 => s3StdRep
  let dims : Fin 9 → ℕ := fun i => d3 ((finProdFinEquiv (m := 3) (n := 3)).symm i).1 * d3 ((finProdFinEquiv (m := 3) (n := 3)).symm i).2
  let ρs : (i : Fin 9) → Representation ℂ (S3 × S3) (Fin (dims i) → ℂ) := fun i =>
    prodRep (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).1) (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).2)
  have hortho3 : ∀ i j : Fin 3,
      ((Fintype.card S3 : ℂ)⁻¹) * ∑ g : S3, (ρ3s i).character g * (ρ3s j).character g⁻¹ =
        if i = j then 1 else 0 := by
    let f3 : Fin 6 → S3
      | ⟨0, _⟩ => ⟨⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, trivial⟩
      | ⟨1, _⟩ => ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, trivial⟩
      | ⟨2, _⟩ => ⟨⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, trivial⟩
      | ⟨3, _⟩ => ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, trivial⟩
      | ⟨4, _⟩ => ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, trivial⟩
      | ⟨5, _⟩ => ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, trivial⟩
    let idx3 (g : S3) : Fin 6 :=
      if g.1 0 = 0 then (if g.1 1 = 1 then 0 else 1)
      else if g.1 0 = 1 then (if g.1 1 = 0 then 2 else 3)
      else (if g.1 1 = 0 then 4 else 5)
    have hf3_r : ∀ g : S3, f3 (idx3 g) = g := fun ⟨σ, _⟩ => by
      have hdec : ∀ τ : Equiv.Perm (Fin 3), (f3 (idx3 ⟨τ, trivial⟩)).1 = τ := by decide
      exact Subtype.ext (hdec σ)
    let e3 : Fin 6 ≃ S3 := ⟨f3, idx3, by decide, hf3_r⟩
    let ch3 : Fin 3 → Fin 6 → ℤ
      | 0, _ => 1
      | 1, k => (Equiv.Perm.sign (f3 k).1 : ℤ)
      | 2, k => ((Finset.univ.filter fun m : Fin 3 => (f3 k).1 m = m).card : ℤ) - 1
    have hch3_eq : ∀ (i : Fin 3) (k : Fin 6), (ρ3s i).character (f3 k) = (ch3 i k : ℂ) := by
      intro i k; fin_cases i
      · change (rep1D s3TrivHom).character (f3 k) = _; rw [rep1D_character]; simp [s3TrivHom, ch3]
      · change (rep1D s3SgnHom).character (f3 k) = _; rw [rep1D_character]; simp [s3SgnHom, ch3]
      · change (stdRep 2).character (f3 k).1 = _; rw [stdRep_character]; simp [ch3]
    have hortho_int : ∀ i j : Fin 3,
        ∑ k : Fin 6, ch3 i k * ch3 j (idx3 (f3 k)⁻¹) = if i = j then 6 else 0 := by decide
    intro i j
    have hcard : Fintype.card S3 = 6 := by rw [← Fintype.card_congr e3]; simp
    rw [hcard, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 6, (ρ3s i).character (f3 k) * (ρ3s j).character (f3 k)⁻¹ =
        ((∑ k : Fin 6, ch3 i k * ch3 j (idx3 (f3 k)⁻¹) : ℤ) : ℂ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (ρ3s j).character (f3 k)⁻¹ = (ch3 j (idx3 (f3 k)⁻¹) : ℂ) := by
        conv_lhs => rw [← hf3_r (f3 k)⁻¹]
        exact hch3_eq j (idx3 (f3 k)⁻¹)
      rw [hch3_eq i k, h2, Int.cast_mul]
    change (6 : ℂ)⁻¹ * ∑ k : Fin 6, (ρ3s i).character (f3 k) * (ρ3s j).character (f3 k)⁻¹ = _
    rw [hsum, hortho_int i j]; split_ifs <;> norm_num
  have hortho : ∀ i j : Fin 9,
      ((Fintype.card (S3 × S3) : ℂ)⁻¹) *
        ∑ p : S3 × S3, (ρs i).character p * (ρs j).character p⁻¹ = if i = j then 1 else 0 := by
    intro i j
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
    have hsum :
        ∑ a : S3, ∑ b : S3, (ρs i).character (a, b) * (ρs j).character (a, b)⁻¹ =
          (∑ a : S3, (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).1).character a *
              (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).1).character a⁻¹) *
          (∑ b : S3, (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).2).character b *
              (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).2).character b⁻¹) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h1 : (ρs i).character (a, b) =
          (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).1).character a *
          (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).2).character b :=
        prodRep_character _ _ a b
      have h2 : (ρs j).character (a, b)⁻¹ =
          (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).1).character a⁻¹ *
          (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).2).character b⁻¹ :=
        prodRep_character _ _ a⁻¹ b⁻¹
      rw [h1, h2]; ring
    rw [hsum]
    have hmul :
        (Fintype.card S3 : ℂ)⁻¹ * (Fintype.card S3 : ℂ)⁻¹ *
          ((∑ a : S3, (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).1).character a *
              (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).1).character a⁻¹) *
           (∑ b : S3, (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).2).character b *
              (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).2).character b⁻¹)) =
        ((Fintype.card S3 : ℂ)⁻¹ * ∑ a : S3, (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).1).character a *
            (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).1).character a⁻¹) *
        ((Fintype.card S3 : ℂ)⁻¹ * ∑ b : S3, (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm i).2).character b *
            (ρ3s ((finProdFinEquiv (m := 3) (n := 3)).symm j).2).character b⁻¹) := by ring
    rw [hmul, hortho3, hortho3]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (finProdFinEquiv (m := 3) (n := 3)).symm i ≠ (finProdFinEquiv (m := 3) (n := 3)).symm j := fun h =>
        hij ((finProdFinEquiv (m := 3) (n := 3)).symm.injective h)
      by_cases h1 : ((finProdFinEquiv (m := 3) (n := 3)).symm i).1 = ((finProdFinEquiv (m := 3) (n := 3)).symm j).1
      · have h2 : ((finProdFinEquiv (m := 3) (n := 3)).symm i).2 ≠ ((finProdFinEquiv (m := 3) (n := 3)).symm j).2 := fun h2 =>
          hne (Prod.ext h1 h2)
        simp [hij, h1, h2]
      · simp [hij, h1]
  obtain ⟨i0, hi0⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρP
  let i1 := ((finProdFinEquiv (m := 3) (n := 3)).symm i0).1
  let i2 := ((finProdFinEquiv (m := 3) (n := 3)).symm i0).2
  let A1 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![0, 1, 2] ![0, 1, 2]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2]
  have hA2 : A2.PosSemidef := hA.submatrix ![3, 4, 5]
  have hfact : d_chi_H H ρ.character A =
      d_chi_H S3 (ρ3s i1).character A1 * d_chi_H S3 (ρ3s i2).character A2 := by
    rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
    have hch : ∀ p : S3 × S3, ρ.character (eP p) = (ρ3s i1).character p.1 * (ρ3s i2).character p.2 := by
      intro p
      have h1 : ρ.character (eP p) = ρP.character p := rfl
      rw [h1, hi0]; exact prodRep_character (ρ3s i1) (ρ3s i2) p.1 p.2
    have h1 : ρ.character 1 = (ρ3s i1).character 1 * (ρ3s i2).character 1 := by
      have := hch 1; rwa [map_one] at this
    rw [h1, mul_inv]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          (∑ a : S3, (ρ3s i1).character a * permProd A1 a.1) *
          (∑ b : S3, (ρ3s i2).character b * permProd A2 b.1) := by
      rw [← Fintype.sum_equiv eP.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change ρ.character (eP (a, b)) * permProd A (eP (a, b)).1 = _
      rw [hch (a, b)]
      change (ρ3s i1).character a * (ρ3s i2).character b * permProd A (embed33 a.1 b.1) = _
      rw [permProd_embed33 A a.1 b.1]; ring
    rw [hsum]; ring
  have hs3_bounds : ∀ (j : Fin 3) {B : Matrix (Fin 3) (Fin 3) ℂ}, B.PosSemidef →
      0 ≤ (d_chi_H S3 (ρ3s j).character B).re ∧
      (d_chi_H S3 (ρ3s j).character B).re ≤ B.permanent.re ∧
      (d_chi_H S3 (ρ3s j).character B).im = 0 := by
    intro j B hB
    refine ⟨?_, ?_, d_chi_H_im_eq_zero (ρ3s j) hB.isHermitian⟩
    · fin_cases j
      · have heq : d_chi_H S3 (ρ3s 0).character B = B.permanent := by
          rw [d_chi_H_eq]
          have hch0 : ∀ g, (ρ3s 0).character g = 1 := fun g => by
            change (rep1D s3TrivHom).character g = 1; rw [rep1D_character]; rfl
          simp only [hch0, inv_one, one_mul, permanent_eq_sum_permProd]
          exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
        rw [heq]; exact order3_permanent_re_nonneg hB
      · have heq : d_chi_H S3 (ρ3s 1).character B = B.det := by
          rw [d_chi_H_eq]
          have hch1 : ∀ g, (ρ3s 1).character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := fun g => by
            change (rep1D s3SgnHom).character g = _; rw [rep1D_character]; rfl
          rw [← Matrix.det_transpose, Matrix.det_apply']
          simp only [hch1, Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, inv_one, one_mul]
          refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun g => ?_
          simp [permProd, Matrix.transpose_apply]
        rw [heq]; exact (Complex.le_def.mp hB.det_nonneg).1
      · exact order3_s3_std2_re_nonneg hB
    · fin_cases j
      · have heq : d_chi_H S3 (ρ3s 0).character B = B.permanent := by
          rw [d_chi_H_eq]
          have hch0 : ∀ g, (ρ3s 0).character g = 1 := fun g => by
            change (rep1D s3TrivHom).character g = 1; rw [rep1D_character]; rfl
          simp only [hch0, inv_one, one_mul, permanent_eq_sum_permProd]
          exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
        rw [heq]
      · have heq : d_chi_H S3 (ρ3s 1).character B = B.det := by
          rw [d_chi_H_eq]
          have hch1 : ∀ g, (ρ3s 1).character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := fun g => by
            change (rep1D s3SgnHom).character g = _; rw [rep1D_character]; rfl
          rw [← Matrix.det_transpose, Matrix.det_apply']
          simp only [hch1, Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, inv_one, one_mul]
          refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun g => ?_
          simp [permProd, Matrix.transpose_apply]
        rw [heq]; exact order3_det_le_permanent hB
      · rw [s3_std2_eq_avg_c3]
        have h1 := order3_c3_char_dominance 1 hB
        have h2 := order3_c3_char_dominance 2 hB
        have hre : ((1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) B +
            d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) B)).re =
            ((d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) B).re +
             (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) B).re) / 2 := by
          simp [Complex.mul_re, Complex.add_re]; ring
        rw [hre]; linarith
  have hb1 := hs3_bounds i1 hA1
  have hb2 := hs3_bounds i2 hA2
  have hre1 : (d_chi_H H ρ.character A).re =
      (d_chi_H S3 (ρ3s i1).character A1).re * (d_chi_H S3 (ρ3s i2).character A2).re := by
    rw [hfact]; simp [Complex.mul_re, hb1.2.2, hb2.2.2]
  have hre2 : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, permanent_im_eq_zero hA1.isHermitian, permanent_im_eq_zero hA2.isHermitian]
  rw [hre1]
  have hmul : (d_chi_H S3 (ρ3s i1).character A1).re * (d_chi_H S3 (ρ3s i2).character A2).re ≤
      A1.permanent.re * A2.permanent.re :=
    mul_le_mul hb1.2.1 hb2.2.1 hb2.1 (order3_permanent_re_nonneg hA1)
  linarith [lieb_block_3_3 hA, hre2]

/-- Subdirect `C_3^diag` (Prop 3.2 Case 1): graph of any isomorphism `φ : C_3 ≃* C_3`. -/
private theorem dominance_of_subdirect_C3Diag
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : alternatingGroup (Fin 3) ≃* alternatingGroup (Fin 3))
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (heq : ∀ τ : Equiv.Perm (Fin 6), τ ∈ H ↔ ∃ α : alternatingGroup (Fin 3), embed33 α.1 (φ α).1 = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let eC : alternatingGroup (Fin 3) ≃* H :=
    { toFun := fun α => ⟨embed33 α.1 (φ α).1, (heq _).mpr ⟨α, rfl⟩⟩
      invFun := fun g => Classical.choose ((heq g.1).mp g.2)
      left_inv := fun α => by
        have h := Classical.choose_spec ((heq (embed33 α.1 (φ α).1)).mp ((heq _).mpr ⟨α, rfl⟩))
        exact Subtype.ext (embed33_injective h).1
      right_inv := fun g => Subtype.ext (Classical.choose_spec ((heq g.1).mp g.2))
      map_mul' := fun a b => Subtype.ext (by
        change embed33 (a * b).1 (φ (a * b)).1 = embed33 a.1 (φ a).1 * embed33 b.1 (φ b).1
        rw [map_mul, ← embed33_mul]; rfl) }
  let ρC : Representation ℂ (alternatingGroup (Fin 3)) V := transportRep eC ρ
  have : Representation.IsIrreducible ρC := transportRep_isIrreducible eC ρ
  let c : alternatingGroup (Fin 3) := c3Elem 1
  have hc_center : c ∈ Submonoid.center (alternatingGroup (Fin 3)) := by
    rw [Submonoid.mem_center_iff]; intro g
    have hdec : ∀ r : Fin 3, c3Elem r * c3Elem 1 = c3Elem 1 * c3Elem r := by decide
    have h := hdec (c3Idx g); rwa [c3Idx_right g] at h
  obtain ⟨ζ, hζ⟩ := central_elem_eq_smul_of_isIrreducible ρC hc_center
  have hc3 : c ^ 3 = 1 := by decide
  have hζ3 : ζ ^ 3 = 1 := by
    have hpow : ρC (c ^ 3) = (ζ ^ 3) • LinearMap.id := by
      rw [map_pow, hζ]; ext v; simp [pow_succ, mul_smul]
    rw [hc3, map_one] at hpow
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (finrank_pos_of_isIrreducible ρC)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hpow
    change v = (ζ ^ 3) • v at hv'
    have hsub : (ζ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hv h0).elim
  have hζ_k : ∃ k : Fin 3, ζ = omegaA4 ^ k.1 := by
    have hfac : (ζ - 1) * (ζ - omegaA4) * (ζ - omegaA4 ^ 2) = 0 := by
      linear_combination hζ3 - (ζ ^ 2 - ζ) * omegaA4_cyclotomic + (ζ - 1) * omegaA4_cube
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
      · exact ⟨1, by simp [sub_eq_zero.mp h2]⟩
    · exact ⟨2, by simp [sub_eq_zero.mp h3]⟩
  rcases hζ_k with ⟨k, hk⟩
  -- Since `φ : C_3 ≃* C_3`, `c3Idx (φ (c3Elem 1)) ∈ {1, 2}` (`s ∈ {1, 2}`)
  have hφ_cases : (∀ α : alternatingGroup (Fin 3), φ α = α) ∨
      (∀ α : alternatingGroup (Fin 3), φ α = α⁻¹) := by
    have hne1 : φ (c3Elem 1) ≠ c3Elem 0 := fun h => by
      have := φ.injective (h.trans (map_one φ).symm); exact absurd this (by decide)
    have hpow : ∀ α : alternatingGroup (Fin 3), α = c3Elem 1 ^ (c3Idx α).1 := fun α => by
      have hdec : ∀ r : Fin 3, c3Elem r = c3Elem 1 ^ r.1 := by decide
      have h := hdec (c3Idx α); rwa [c3Idx_right α] at h
    have h12 : c3Idx (φ (c3Elem 1)) = 1 ∨ c3Idx (φ (c3Elem 1)) = 2 := by
      have h0 : c3Idx (φ (c3Elem 1)) ≠ 0 := fun h => hne1 (by rw [← c3Idx_right (φ (c3Elem 1)), h])
      generalize hx : c3Idx (φ (c3Elem 1)) = x
      fin_cases x
      · exact (h0 hx).elim
      · left; rfl
      · right; rfl
    rcases h12 with h1 | h2
    · left; intro α
      have hφ1 : φ (c3Elem 1) = c3Elem 1 := by rw [← c3Idx_right (φ (c3Elem 1)), h1]
      rw [hpow α, map_pow, hφ1]
    · right; intro α
      have hφ1 : φ (c3Elem 1) = (c3Elem 1)⁻¹ := by
        rw [← c3Idx_right (φ (c3Elem 1)), h2]; decide
      rw [hpow α, map_pow, hφ1, inv_pow]
  have hch_eq : ∀ α : alternatingGroup (Fin 3), ρ.character (eC α) = c3CharHom k α * ρ.character 1 := by
    intro α
    have hpow_α : α = c ^ (c3Idx α).1 := by
      have hdec : ∀ r : Fin 3, c3Elem r = c3Elem 1 ^ r.1 := by decide
      have h := hdec (c3Idx α); rwa [c3Idx_right α] at h
    have h1 : ρ.character (eC α) = ρC.character α := rfl
    have h1' : ρ.character 1 = ρC.character 1 := by
      change ρ.character 1 = ρ.character (eC 1); rw [map_one]
    have hpow_smul : ∀ n : ℕ, (ζ • (LinearMap.id : V →ₗ[ℂ] V)) ^ n = (ζ ^ n) • LinearMap.id := by
      intro n; induction n with
      | zero => ext v; simp
      | succ n ih => rw [pow_succ, pow_succ, ih]; ext v; simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    have hid : (LinearMap.trace ℂ V) LinearMap.id = ρC.character 1 := by simp [Representation.character]
    rw [h1, h1']
    conv_lhs => rw [hpow_α]
    change LinearMap.trace ℂ V (ρC (c ^ (c3Idx α).1)) = _
    rw [map_pow, hζ, hpow_smul, hk, ← pow_mul]
    simp only [map_smul, smul_eq_mul, c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk, hid]
  let A1 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![0, 1, 2] ![0, 1, 2]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2]
  have hA2 : A2.PosSemidef := hA.submatrix ![3, 4, 5]
  have hdim_ne : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρ).ne'
  -- Express `d_chi_H H ρ.character A` as `(1/3) ∑_{j:Fin 3} d_{k+j}^{C3}(A1) * d_{±j}^{C3}(A2)`
  let sgn2 : Fin 3 → Fin 3 := fun j =>
    if ∀ α : alternatingGroup (Fin 3), φ α = α then ⟨(3 - j.1) % 3, by omega⟩ else j
  have havg :
      d_chi_H H ρ.character A =
        (1 / 3 : ℂ) * ∑ j : Fin 3,
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩) A1 *
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom (sgn2 j)) A2 := by
    rw [d_chi_H_eq]
    simp_rw [d_chi_H_eq]
    simp only [map_one, inv_one, one_mul]
    rw [← Fintype.sum_equiv eC.toEquiv _ _ (fun _ => rfl)]
    have hsum_ch : ∑ α : alternatingGroup (Fin 3), ρ.character (eC.toEquiv α) * permProd A (eC.toEquiv α).1 =
        ∑ α : alternatingGroup (Fin 3), c3CharHom k α * ρ.character 1 * permProd A (eC α).1 :=
      Finset.sum_congr rfl fun α _ => by change ρ.character (eC α) * permProd A (eC α).1 = _; rw [hch_eq α]
    rw [hsum_ch]
    have hpull : (ρ.character 1)⁻¹ * ∑ α : alternatingGroup (Fin 3),
        c3CharHom k α * ρ.character 1 * permProd A (eC α).1 =
        ∑ α : alternatingGroup (Fin 3), c3CharHom k α * permProd A1 α.1 * permProd A2 (φ α).1 := by
      have hp : ∑ α : alternatingGroup (Fin 3), c3CharHom k α * ρ.character 1 * permProd A (eC α).1 =
          ρ.character 1 * ∑ α : alternatingGroup (Fin 3),
            c3CharHom k α * permProd A1 α.1 * permProd A2 (φ α).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        have hpp : permProd A (eC α).1 = permProd A1 α.1 * permProd A2 (φ α).1 :=
          permProd_embed33 A α.1 (φ α).1
        rw [hpp]; ring
      rw [hp, ← mul_assoc, inv_mul_cancel₀ hdim_ne, one_mul]
    rw [hpull]
    -- Expand RHS double sum over `(α, β) ∈ C_3 × C_3`
    have hrhs :
        (1 / 3 : ℂ) * ∑ j : Fin 3,
          (∑ α : alternatingGroup (Fin 3), c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩ α * permProd A1 α.1) *
          (∑ β : alternatingGroup (Fin 3), c3CharHom (sgn2 j) β * permProd A2 β.1) =
        ∑ α : alternatingGroup (Fin 3), ∑ β : alternatingGroup (Fin 3),
          ((1 / 3 : ℂ) * ∑ j : Fin 3,
            c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩ α * c3CharHom (sgn2 j) β) *
            (permProd A1 α.1 * permProd A2 β.1) := by
      simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrhs]
    have hmod_id : ∀ a b j : Fin 3,
        ((a.1 + j.1) % 3 * b.1 + (3 - j.1) % 3 * b.1) % 3 = (a.1 * b.1) % 3 := by decide
    have hmod_inv : ∀ a b j : Fin 3,
        ((a.1 + j.1) % 3 * b.1 + j.1 * ((3 - b.1) % 3)) % 3 = (a.1 * b.1) % 3 := by decide
    have hsum_zero_id : ∀ a b c : Fin 3, c ≠ b →
        omegaA4 ^ ((a.1 + 0) % 3 * b.1 + (3 - 0) % 3 * c.1) +
        omegaA4 ^ ((a.1 + 1) % 3 * b.1 + (3 - 1) % 3 * c.1) +
        omegaA4 ^ ((a.1 + 2) % 3 * b.1 + (3 - 2) % 3 * c.1) = 0 := by
      intro a b c hne
      rw [omegaA4_pow_mod3 ((a.1 + 0) % 3 * b.1 + (3 - 0) % 3 * c.1),
          omegaA4_pow_mod3 ((a.1 + 1) % 3 * b.1 + (3 - 1) % 3 * c.1),
          omegaA4_pow_mod3 ((a.1 + 2) % 3 * b.1 + (3 - 2) % 3 * c.1)]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | exact absurd rfl hne
        | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul];
           linear_combination omegaA4_cyclotomic)
    have hsum_zero_inv : ∀ a b c : Fin 3, c.1 ≠ (3 - b.1) % 3 →
        omegaA4 ^ ((a.1 + 0) % 3 * b.1 + 0 * c.1) +
        omegaA4 ^ ((a.1 + 1) % 3 * b.1 + 1 * c.1) +
        omegaA4 ^ ((a.1 + 2) % 3 * b.1 + 2 * c.1) = 0 := by
      intro a b c hne
      rw [omegaA4_pow_mod3 ((a.1 + 0) % 3 * b.1 + 0 * c.1),
          omegaA4_pow_mod3 ((a.1 + 1) % 3 * b.1 + 1 * c.1),
          omegaA4_pow_mod3 ((a.1 + 2) % 3 * b.1 + 2 * c.1)]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | exact absurd rfl hne
        | (simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul];
           linear_combination omegaA4_cyclotomic)
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single (φ α)]
    · have hind :
          (1 / 3 : ℂ) * ∑ j : Fin 3,
            c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩ α * c3CharHom (sgn2 j) (φ α) =
            c3CharHom k α := by
        rw [Fin.sum_univ_three]
        simp only [c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk, sgn2]
        rcases hφ_cases with hφid | hφinv
        · simp only [if_pos hφid, Fin.val_zero, Fin.val_one, Fin.val_two]
          rw [hφid α]
          have e0 := hmod_id k (c3Idx α) 0
          have e1 := hmod_id k (c3Idx α) 1
          have e2 := hmod_id k (c3Idx α) 2
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
          rw [← pow_add, ← pow_add, ← pow_add,
            omegaA4_pow_mod3 ((k.1 + 0) % 3 * (c3Idx α).1 + (3 - 0) % 3 * (c3Idx α).1),
            omegaA4_pow_mod3 ((k.1 + 1) % 3 * (c3Idx α).1 + (3 - 1) % 3 * (c3Idx α).1),
            omegaA4_pow_mod3 ((k.1 + 2) % 3 * (c3Idx α).1 + (3 - 2) % 3 * (c3Idx α).1),
            e0, e1, e2, ← omegaA4_pow_mod3 (k.1 * (c3Idx α).1)]
          ring
        · have hnotid : ¬ (∀ x : alternatingGroup (Fin 3), φ x = x) := fun hid => by
            have h1 := (hid (c3Elem 1)).symm.trans (hφinv (c3Elem 1))
            exact absurd h1 (by decide)
          simp only [if_neg hnotid, Fin.val_zero, Fin.val_one, Fin.val_two]
          rw [hφinv α]
          have hinv_idx : (c3Idx α⁻¹).1 = (3 - (c3Idx α).1) % 3 := by
            have hdec : ∀ r : Fin 3, (c3Idx (c3Elem r)⁻¹).1 = (3 - r.1) % 3 := by decide
            have h := hdec (c3Idx α); rwa [c3Idx_right α] at h
          rw [hinv_idx]
          have e0 := hmod_inv k (c3Idx α) 0
          have e1 := hmod_inv k (c3Idx α) 1
          have e2 := hmod_inv k (c3Idx α) 2
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
          rw [← pow_add, ← pow_add, ← pow_add,
            omegaA4_pow_mod3 ((k.1 + 0) % 3 * (c3Idx α).1 + 0 * ((3 - (c3Idx α).1) % 3)),
            omegaA4_pow_mod3 ((k.1 + 1) % 3 * (c3Idx α).1 + 1 * ((3 - (c3Idx α).1) % 3)),
            omegaA4_pow_mod3 ((k.1 + 2) % 3 * (c3Idx α).1 + 2 * ((3 - (c3Idx α).1) % 3)),
            e0, e1, e2, ← omegaA4_pow_mod3 (k.1 * (c3Idx α).1)]
          ring
      rw [hind]; ring
    · intro β _ hβ
      suffices hz : ∑ j : Fin 3, c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩ α * c3CharHom (sgn2 j) β = 0 by
        rw [hz, mul_zero, zero_mul]
      rw [Fin.sum_univ_three]
      simp only [c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk, sgn2]
      have hne_idx : c3Idx β ≠ c3Idx (φ α) := fun h => hβ (by rw [← c3Idx_right β, h, c3Idx_right])
      rcases hφ_cases with hφid | hφinv
      · simp only [if_pos hφid, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [hφid α] at hne_idx
        rw [← pow_add, ← pow_add, ← pow_add]
        exact hsum_zero_id k (c3Idx α) (c3Idx β) hne_idx
      · have hnotid : ¬ (∀ x : alternatingGroup (Fin 3), φ x = x) := fun hid => by
          have h1 := (hid (c3Elem 1)).symm.trans (hφinv (c3Elem 1))
          exact absurd h1 (by decide)
        simp only [if_neg hnotid, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [hφinv α] at hne_idx
        have hinv_idx : (c3Idx α⁻¹).1 = (3 - (c3Idx α).1) % 3 := by
          have hdec : ∀ r : Fin 3, (c3Idx (c3Elem r)⁻¹).1 = (3 - r.1) % 3 := by decide
          have h := hdec (c3Idx α); rwa [c3Idx_right α] at h
        have hne' : (c3Idx β).1 ≠ (3 - (c3Idx α).1) % 3 := fun h =>
          hne_idx (Fin.ext (h.trans hinv_idx.symm))
        rw [← pow_add, ← pow_add, ← pow_add]
        exact hsum_zero_inv k (c3Idx α) (c3Idx β) hne'
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [havg]
  have hre : ((1 / 3 : ℂ) * ∑ j : Fin 3,
      d_chi_H (alternatingGroup (Fin 3)) (c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩) A1 *
      d_chi_H (alternatingGroup (Fin 3)) (c3CharHom (sgn2 j)) A2).re =
      (1 / 3 : ℝ) * ∑ j : Fin 3,
        (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩) A1).re *
        (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom (sgn2 j)) A2).re := by
    have h1 : ((1 / 3 : ℂ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, order3_c3_char_im_eq_zero _ hA1, order3_c3_char_im_eq_zero _ hA2]
  rw [hre]
  have hsum_le : ∑ j : Fin 3,
      (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩) A1).re *
      (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom (sgn2 j)) A2).re ≤
      3 * (A1.permanent.re * A2.permanent.re) := by
    have hterm : ∀ j : Fin 3,
        (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom ⟨(k.1 + j.1) % 3, by omega⟩) A1).re *
        (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom (sgn2 j)) A2).re ≤
        A1.permanent.re * A2.permanent.re := fun j =>
      mul_le_mul (order3_c3_char_dominance _ hA1) (order3_c3_char_dominance _ hA2)
        (order3_c3_char_re_nonneg _ hA2) (order3_permanent_re_nonneg hA1)
    calc ∑ j : Fin 3, _ ≤ ∑ _j : Fin 3, (A1.permanent.re * A2.permanent.re) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * (A1.permanent.re * A2.permanent.re) := by simp
  have hre2 : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, permanent_im_eq_zero hA1.isHermitian, permanent_im_eq_zero hA2.isHermitian]
  linarith [lieb_block_3_3 hA, hre2]

/-- Subdirect `S_3^diag` (Prop 3.2 Case 2): `d_χ^{S_3^diag}(A) = d_{χ̃}^{S_3}(A₁ ⊙ A₂) ≤ per(A₁ ⊙ A₂) ≤ per(A₁) per(A₂) ≤ per(A)`. -/
private theorem dominance_of_subdirect_S3Diag
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (heq : ∀ τ : Equiv.Perm (Fin 6), τ ∈ H ↔ ∃ σ : Equiv.Perm (Fin 3), embed33 σ σ = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let S3 := (⊤ : Subgroup (Equiv.Perm (Fin 3)))
  let eD : S3 ≃* H :=
    { toFun := fun σ => ⟨embed33 σ.1 σ.1, (heq _).mpr ⟨σ.1, rfl⟩⟩
      invFun := fun g => ⟨Classical.choose ((heq g.1).mp g.2), trivial⟩
      left_inv := fun σ => by
        have h := Classical.choose_spec ((heq (embed33 σ.1 σ.1)).mp ((heq _).mpr ⟨σ.1, rfl⟩))
        exact Subtype.ext (embed33_injective h).1
      right_inv := fun g => Subtype.ext (Classical.choose_spec ((heq g.1).mp g.2))
      map_mul' := fun a b => Subtype.ext (embed33_mul a.1 b.1 a.1 b.1) }
  let ρ3 : Representation ℂ S3 V := transportRep eD ρ
  have : Representation.IsIrreducible ρ3 := transportRep_isIrreducible eD ρ
  let A1 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![0, 1, 2] ![0, 1, 2]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2]
  have hA2 : A2.PosSemidef := hA.submatrix ![3, 4, 5]
  have hHad : (A1 ⊙ A2).PosSemidef := hA1.hadamard hA2
  have hEq : d_chi_H H ρ.character A = d_chi_H S3 ρ3.character (A1 ⊙ A2) := by
    rw [d_chi_H_eq, d_chi_H_eq]
    have h1 : ρ.character 1 = ρ3.character 1 := by
      change ρ.character 1 = ρ.character (eD 1); rw [map_one]
    rw [h1]
    congr 1
    rw [← Fintype.sum_equiv eD.toEquiv _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ρ.character (eD σ) * permProd A (eD σ).1 = _
    have hpp : permProd A (eD σ).1 = permProd (A1 ⊙ A2) σ.1 := by
      change permProd A (embed33 σ.1 σ.1) = _
      rw [permProd_embed33 A σ.1 σ.1]
      unfold permProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => rfl
    rw [hpp]; rfl
  rw [hEq]
  exact le_trans (order3_all_subgroups S3 ρ3 hHad)
    (le_trans (chollet_3x3 hA1 hA2) (lieb_block_3_3 hA))

/-- Subdirect `(S_3 × S_3)^+ = {(α, β) | sign α = sign β}` (order 18, Prop 3.2 Case 3). -/
private def s3x3Plus : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {τ | ∃ α β : Equiv.Perm (Fin 3), Equiv.Perm.sign α = Equiv.Perm.sign β ∧ embed33 α β = τ}
  one_mem' := ⟨1, 1, rfl, embed33_one⟩
  mul_mem' := by
    rintro _ _ ⟨α₁, β₁, hs₁, rfl⟩ ⟨α₂, β₂, hs₂, rfl⟩
    exact ⟨α₁ * α₂, β₁ * β₂, by simp [map_mul, hs₁, hs₂], embed33_mul _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨α, β, hs, rfl⟩
    exact ⟨α⁻¹, β⁻¹, by simp [hs], embed33_inv α β⟩

private def s3Elem6 : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => c3Perm 1
  | ⟨2, _⟩ => c3Perm 2
  | ⟨3, _⟩ => sw12
  | ⟨4, _⟩ => sw12 * c3Perm 1
  | ⟨5, _⟩ => sw12 * c3Perm 2

private def s3Idx6 (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  if Equiv.Perm.sign σ = 1 then
    if σ 0 = 0 then 0 else if σ 0 = 1 then 1 else 2
  else
    if σ 0 = 0 then 3 else if σ 0 = 2 then 4 else 5

private lemma s3Idx6_left : ∀ k : Fin 6, s3Idx6 (s3Elem6 k) = k := by decide
private lemma s3Idx6_right : ∀ σ : Equiv.Perm (Fin 3), s3Elem6 (s3Idx6 σ) = σ := by decide
private lemma s3Elem6_even : ∀ k : Fin 6, Equiv.Perm.sign (s3Elem6 k) = 1 ↔ k.1 < 3 := by decide

private def p18Fst (i : Fin 18) : Fin 6 := ⟨3 * (i.1 / 9) + (i.1 % 9) / 3, by omega⟩
private def p18Snd (i : Fin 18) : Fin 6 := ⟨3 * (i.1 / 9) + (i.1 % 9) % 3, by omega⟩

private def p18Arr (i : Fin 18) : s3x3Plus :=
  let a := p18Fst i
  let b := p18Snd i
  ⟨embed33 (s3Elem6 a) (s3Elem6 b), ⟨s3Elem6 a, s3Elem6 b, by
    have ha := s3Elem6_even a; have hb := s3Elem6_even b
    rcases Int.units_eq_one_or (Equiv.Perm.sign (s3Elem6 a)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (s3Elem6 b)) with h2 | h2
    · exact h1.trans h2.symm
    · exfalso
      have hlt : a.1 < 3 := ha.mp h1
      have hge : ¬ (b.1 < 3) := fun h => by rw [hb.mpr h] at h2; exact absurd h2 (by decide)
      dsimp [a, b, p18Fst, p18Snd] at hlt hge; omega
    · exfalso
      have hlt : b.1 < 3 := hb.mp h2
      have hge : ¬ (a.1 < 3) := fun h => by rw [ha.mpr h] at h1; exact absurd h1 (by decide)
      dsimp [a, b, p18Fst, p18Snd] at hlt hge; omega
    · exact h1.trans h2.symm, rfl⟩⟩

private noncomputable def p18Idx (g : s3x3Plus) : Fin 18 :=
  let h := g.2
  let α := Classical.choose h
  let β := Classical.choose (Classical.choose_spec h)
  let ia := (s3Idx6 α).1
  let ib := (s3Idx6 β).1
  if h1 : ia < 3 then ⟨3 * ia + ib % 3, by omega⟩
  else ⟨9 + 3 * (ia - 3) + ib % 3, by omega⟩

private lemma p18Idx_left (i : Fin 18) : p18Idx (p18Arr i) = i := by
  dsimp only [p18Idx]
  have hspec := Classical.choose_spec (Classical.choose_spec (p18Arr i).2)
  have hinj := embed33_injective hspec.2
  have ha : s3Idx6 (Classical.choose (p18Arr i).2) = p18Fst i := by
    rw [hinj.1, s3Idx6_left]
  have hb : s3Idx6 (Classical.choose (Classical.choose_spec (p18Arr i).2)) = p18Snd i := by
    rw [hinj.2, s3Idx6_left]
  simp only [ha, hb, p18Fst, p18Snd]
  split_ifs with hlt <;> (ext; dsimp; omega)

private lemma p18Idx_right (g : s3x3Plus) : p18Arr (p18Idx g) = g := by
  have hspec := Classical.choose_spec (Classical.choose_spec g.2)
  let α := Classical.choose g.2
  let β := Classical.choose (Classical.choose_spec g.2)
  have hsign : Equiv.Perm.sign α = Equiv.Perm.sign β := hspec.1
  have hαeq : s3Elem6 (s3Idx6 α) = α := s3Idx6_right α
  have hβeq : s3Elem6 (s3Idx6 β) = β := s3Idx6_right β
  have hsame : (s3Idx6 α).1 < 3 ↔ (s3Idx6 β).1 < 3 := by
    rw [← s3Elem6_even, ← s3Elem6_even, hαeq, hβeq, hsign]
  apply Subtype.ext
  rw [← hspec.2]
  have hia := (s3Idx6 α).2; have hib := (s3Idx6 β).2
  by_cases hlt : (s3Idx6 α).1 < 3
  · have hltb : (s3Idx6 β).1 < 3 := hsame.mp hlt
    have hidx : p18Idx g = ⟨3 * (s3Idx6 α).1 + (s3Idx6 β).1 % 3, by omega⟩ := dif_pos hlt
    rw [hidx]
    change embed33 (s3Elem6 (p18Fst _)) (s3Elem6 (p18Snd _)) = embed33 α β
    have ha' : p18Fst ⟨3 * (s3Idx6 α).1 + (s3Idx6 β).1 % 3, by omega⟩ = s3Idx6 α := by
      ext; dsimp [p18Fst]; omega
    have hb' : p18Snd ⟨3 * (s3Idx6 α).1 + (s3Idx6 β).1 % 3, by omega⟩ = s3Idx6 β := by
      ext; dsimp [p18Snd]; omega
    rw [ha', hb', hαeq, hβeq]
  · have hgeb : ¬ ((s3Idx6 β).1 < 3) := fun h => hlt (hsame.mpr h)
    have hidx : p18Idx g = ⟨9 + 3 * ((s3Idx6 α).1 - 3) + (s3Idx6 β).1 % 3, by omega⟩ := dif_neg hlt
    rw [hidx]
    change embed33 (s3Elem6 (p18Fst _)) (s3Elem6 (p18Snd _)) = embed33 α β
    have ha' : p18Fst ⟨9 + 3 * ((s3Idx6 α).1 - 3) + (s3Idx6 β).1 % 3, by omega⟩ = s3Idx6 α := by
      ext; dsimp [p18Fst]; omega
    have hb' : p18Snd ⟨9 + 3 * ((s3Idx6 α).1 - 3) + (s3Idx6 β).1 % 3, by omega⟩ = s3Idx6 β := by
      ext; dsimp [p18Snd]; omega
    rw [ha', hb', hαeq, hβeq]

private noncomputable def p18Equiv : Fin 18 ≃ s3x3Plus := ⟨p18Arr, p18Idx, p18Idx_left, p18Idx_right⟩

private lemma card_s3x3Plus : Fintype.card s3x3Plus = 18 := by
  rw [← Fintype.card_congr p18Equiv]; simp

private def p18MulIdx (i j : Fin 18) : Fin 18 :=
  let ei := i.1 / 9; let ri := i.1 % 9; let a1 : Fin 6 := ⟨3 * ei + ri / 3, by omega⟩; let b1 : Fin 6 := ⟨3 * ei + ri % 3, by omega⟩
  let ej := j.1 / 9; let rj := j.1 % 9; let a2 : Fin 6 := ⟨3 * ej + rj / 3, by omega⟩; let b2 : Fin 6 := ⟨3 * ej + rj % 3, by omega⟩
  let ia := (s3Idx6 (s3Elem6 a1 * s3Elem6 a2)).1
  let ib := (s3Idx6 (s3Elem6 b1 * s3Elem6 b2)).1
  if ia < 3 then ⟨3 * ia + ib % 3, by omega⟩ else ⟨9 + 3 * (ia - 3) + ib % 3, by omega⟩

private def p18InvIdx (i : Fin 18) : Fin 18 :=
  let ei := i.1 / 9; let ri := i.1 % 9; let a1 : Fin 6 := ⟨3 * ei + ri / 3, by omega⟩; let b1 : Fin 6 := ⟨3 * ei + ri % 3, by omega⟩
  let ia := (s3Idx6 (s3Elem6 a1)⁻¹).1
  let ib := (s3Idx6 (s3Elem6 b1)⁻¹).1
  if ia < 3 then ⟨3 * ia + ib % 3, by omega⟩ else ⟨9 + 3 * (ia - 3) + ib % 3, by omega⟩

private lemma p18Arr_mul (i j : Fin 18) : p18Arr i * p18Arr j = p18Arr (p18MulIdx i j) := by
  apply Subtype.ext
  have hdec : ∀ i j : Fin 18, (p18Arr i).1 * (p18Arr j).1 = (p18Arr (p18MulIdx i j)).1 := by decide
  exact hdec i j

private lemma p18Arr_inv (i : Fin 18) : (p18Arr i)⁻¹ = p18Arr (p18InvIdx i) := by
  apply Subtype.ext
  have hdec : ∀ i : Fin 18, ((p18Arr i).1)⁻¹ = (p18Arr (p18InvIdx i)).1 := by decide
  exact hdec i

private def zOmAdd18 (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def zOmMul18 (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
private def zOmSum18 : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps => zOmAdd18 p (zOmSum18 ps)
private noncomputable def zOmC18 (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * omegaA4

private lemma zOmC18_add (p q : ℤ × ℤ) : zOmC18 (zOmAdd18 p q) = zOmC18 p + zOmC18 q := by
  dsimp [zOmC18, zOmAdd18]; push_cast; ring

private lemma zOmC18_mul (p q : ℤ × ℤ) : zOmC18 (zOmMul18 p q) = zOmC18 p * zOmC18 q := by
  dsimp [zOmC18, zOmMul18]; push_cast
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * omegaA4_sq

private lemma zOmC18_sum (l : List (ℤ × ℤ)) : zOmC18 (zOmSum18 l) = (l.map zOmC18).sum := by
  induction l with
  | nil => simp [zOmSum18, zOmC18]
  | cons p ps ih => simp [zOmSum18, zOmC18_add, ih]

private def zOmPow18 (n : ℕ) : ℤ × ℤ :=
  match n % 3 with | 0 => (1, 0) | 1 => (0, 1) | _ => (-1, -1)

private def zOmMM2 (A B : Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) :=
  Matrix.of fun i j => zOmAdd18 (zOmMul18 (A i 0) (B 0 j)) (zOmMul18 (A i 1) (B 1 j))

private lemma zOmMM2_toC (A B : Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) :
    (zOmMM2 A B).map zOmC18 = A.map zOmC18 * B.map zOmC18 := by
  ext i j
  simp only [Matrix.map_apply, zOmMM2, Matrix.of_apply, zOmC18_add, zOmC18_mul,
    Matrix.mul_apply, Fin.sum_univ_two]

private def psiMatZ (sgn : ℕ) (i : Fin 18) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) :=
  let e := i.1 / 9
  let r := i.1 % 9
  let a := r / 3
  let b := r % 3
  let k := (a + sgn * b) % 3
  let mk := (3 - k) % 3
  if e = 0 then ![![zOmPow18 k, (0, 0)], ![(0, 0), zOmPow18 mk]]
  else ![![(0, 0), zOmPow18 mk], ![zOmPow18 k, (0, 0)]]

private lemma psiMatZ_mul1 : ∀ i j : Fin 18,
    psiMatZ 1 (p18MulIdx i j) = zOmMM2 (psiMatZ 1 i) (psiMatZ 1 j) := by decide

private lemma psiMatZ_mul2 : ∀ i j : Fin 18,
    psiMatZ 2 (p18MulIdx i j) = zOmMM2 (psiMatZ 2 i) (psiMatZ 2 j) := by decide

private noncomputable def psiHom18 (sgn : ℕ)
    (hmul : ∀ i j : Fin 18, psiMatZ sgn (p18MulIdx i j) = zOmMM2 (psiMatZ sgn i) (psiMatZ sgn j)) :
    s3x3Plus →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := (psiMatZ sgn (p18Idx g)).map zOmC18
  map_one' := by
    have h1 : p18Idx 1 = 0 := by
      have : (1 : s3x3Plus) = p18Arr 0 := Subtype.ext (by decide)
      rw [this, p18Idx_left]
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> (dsimp [psiMatZ, zOmPow18, Matrix.map]; simp [zOmC18])
  map_mul' a b := by
    have hmul_idx : p18Idx (a * b) = p18MulIdx (p18Idx a) (p18Idx b) := by
      have h := p18Arr_mul (p18Idx a) (p18Idx b)
      rw [p18Idx_right a, p18Idx_right b] at h
      rw [h, p18Idx_left]
    rw [hmul_idx, hmul, zOmMM2_toC]

/-- Complete dominance for `(S_3 × S_3)^+` (order 18, all 6 irreps, Prop 3.2 Case 3). -/
private theorem dominance_of_s3x3Plus
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ s3x3Plus V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H s3x3Plus ρ.character A).re ≤ A.permanent.re := by
  let clIdx : Fin 18 → Fin 6 := fun i =>
    match i.1 with
    | 0 => 0
    | 1 | 2 => 1
    | 3 | 6 => 2
    | 4 | 8 => 3
    | 5 | 7 => 4
    | _ => 5
  let repIdx : Fin 6 → Fin 18
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 9
  have hconj18 : ∀ i : Fin 18, ∃ j : Fin 18,
      p18MulIdx (p18MulIdx j i) (p18InvIdx j) = repIdx (clIdx i) := by decide
  let cl : s3x3Plus → Fin 6 := fun g => clIdx (p18Idx g)
  let rep : Fin 6 → s3x3Plus := fun c => p18Arr (repIdx c)
  have hconj : ∀ g : s3x3Plus, ∃ x : s3x3Plus, x * g * x⁻¹ = rep (cl g) := by
    intro g
    rcases hconj18 (p18Idx g) with ⟨j, hj⟩
    refine ⟨p18Arr j, ?_⟩
    conv_lhs => rw [← p18Idx_right g]
    rw [p18Arr_mul, p18Arr_inv, p18Arr_mul, hj]
  -- Projections `proj1, proj2 : s3x3Plus →* S_3`
  let proj1 : s3x3Plus →* Equiv.Perm (Fin 3) :=
    { toFun := fun g => s3Elem6 (p18Fst (p18Idx g))
      map_one' := by
        have h1 : p18Idx 1 = 0 := by
          rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), p18Idx_left]
        rw [h1]; decide
      map_mul' := fun a b => by
        have hmul_idx : p18Idx (a * b) = p18MulIdx (p18Idx a) (p18Idx b) := by
          have h := p18Arr_mul (p18Idx a) (p18Idx b)
          rw [p18Idx_right a, p18Idx_right b] at h; rw [h, p18Idx_left]
        rw [hmul_idx]
        have hdec : ∀ i j : Fin 18,
            s3Elem6 (p18Fst (p18MulIdx i j)) = s3Elem6 (p18Fst i) * s3Elem6 (p18Fst j) := by decide
        exact hdec (p18Idx a) (p18Idx b) }
  let proj2 : s3x3Plus →* Equiv.Perm (Fin 3) :=
    { toFun := fun g => s3Elem6 (p18Snd (p18Idx g))
      map_one' := by
        have h1 : p18Idx 1 = 0 := by
          rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), p18Idx_left]
        rw [h1]; decide
      map_mul' := fun a b => by
        have hmul_idx : p18Idx (a * b) = p18MulIdx (p18Idx a) (p18Idx b) := by
          have h := p18Arr_mul (p18Idx a) (p18Idx b)
          rw [p18Idx_right a, p18Idx_right b] at h; rw [h, p18Idx_left]
        rw [hmul_idx]
        have hdec : ∀ i j : Fin 18,
            s3Elem6 (p18Snd (p18MulIdx i j)) = s3Elem6 (p18Snd i) * s3Elem6 (p18Snd j) := by decide
        exact hdec (p18Idx a) (p18Idx b) }
  let sgn18 : s3x3Plus →* ℂ :=
    { toFun := fun g => ((Equiv.Perm.sign (proj1 g) : ℤ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let dims : Fin 6 → ℕ | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2
  let ρs : (m : Fin 6) → Representation ℂ s3x3Plus (Fin (dims m) → ℂ)
    | 0 => rep1D 1
    | 1 => rep1D sgn18
    | 2 => (stdRep 2).comp proj1
    | 3 => (stdRep 2).comp proj2
    | 4 => repOfMatrixHom (psiHom18 1 psiMatZ_mul1)
    | 5 => repOfMatrixHom (psiHom18 2 psiMatZ_mul2)
  let chZ : Fin 6 → Fin 18 → ℤ × ℤ
    | 0, _ => (1, 0)
    | 1, i => if i.1 < 9 then (1, 0) else (-1, 0)
    | 2, i =>
      (((Finset.univ.filter fun x : Fin 3 => s3Elem6 (p18Fst i) x = x).card : ℤ) - 1, 0)
    | 3, i =>
      (((Finset.univ.filter fun x : Fin 3 => s3Elem6 (p18Snd i) x = x).card : ℤ) - 1, 0)
    | 4, i => zOmAdd18 (psiMatZ 1 i 0 0) (psiMatZ 1 i 1 1)
    | 5, i => zOmAdd18 (psiMatZ 2 i 0 0) (psiMatZ 2 i 1 1)
  have hchZ_eq : ∀ (m : Fin 6) (i : Fin 18), (ρs m).character (p18Arr i) = zOmC18 (chZ m i) := by
    intro m i
    fin_cases m
    · change (rep1D (1 : s3x3Plus →* ℂ)).character (p18Arr i) = _
      rw [rep1D_character]; simp [chZ, zOmC18]
    · change (rep1D sgn18).character (p18Arr i) = _
      rw [rep1D_character]
      simp only [sgn18, proj1, MonoidHom.coe_mk, OneHom.coe_mk, p18Idx_left, chZ]
      have hdec : ∀ i : Fin 18,
          (Equiv.Perm.sign (s3Elem6 (p18Fst i)) : ℤ) =
            if i.1 < 9 then 1 else -1 := by decide
      rw [hdec i]; split_ifs <;> simp [zOmC18]
    · change (stdRep 2).character (proj1 (p18Arr i)) = _
      rw [stdRep_character]
      simp only [proj1, MonoidHom.coe_mk, OneHom.coe_mk, p18Idx_left, chZ, zOmC18]
      simp
    · change (stdRep 2).character (proj2 (p18Arr i)) = _
      rw [stdRep_character]
      simp only [proj2, MonoidHom.coe_mk, OneHom.coe_mk, p18Idx_left, chZ, zOmC18]
      simp
    · change (repOfMatrixHom (psiHom18 1 psiMatZ_mul1)).character (p18Arr i) = _
      rw [repOfMatrixHom_character]
      simp only [psiHom18, MonoidHom.coe_mk, OneHom.coe_mk, p18Idx_left, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.map_apply, chZ, zOmC18_add]
    · change (repOfMatrixHom (psiHom18 2 psiMatZ_mul2)).character (p18Arr i) = _
      rw [repOfMatrixHom_character]
      simp only [psiHom18, MonoidHom.coe_mk, OneHom.coe_mk, p18Idx_left, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.map_apply, chZ, zOmC18_add]
  have hortho_Z : ∀ a b : Fin 6,
      zOmSum18 ((List.finRange 18).map fun i => zOmMul18 (chZ a i) (chZ b (p18InvIdx i))) =
        if a = b then (18, 0) else (0, 0) := by decide
  have hortho : ∀ a b : Fin 6,
      ((Fintype.card s3x3Plus : ℂ)⁻¹) *
        ∑ g : s3x3Plus, (ρs a).character g * (ρs b).character g⁻¹ = if a = b then 1 else 0 := by
    intro a b
    rw [card_s3x3Plus, ← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl)]
    have hsum : ∑ i : Fin 18, (ρs a).character (p18Arr i) * (ρs b).character (p18Arr i)⁻¹ =
        zOmC18 (zOmSum18 ((List.finRange 18).map fun i =>
          zOmMul18 (chZ a i) (chZ b (p18InvIdx i)))) := by
      rw [zOmC18_sum, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, zOmC18_mul, ← hchZ_eq a i, ← hchZ_eq b (p18InvIdx i), ← p18Arr_inv]
    change (18 : ℂ)⁻¹ * ∑ i : Fin 18, (ρs a).character (p18Arr i) * (ρs b).character (p18Arr i)⁻¹ = _
    rw [hsum, hortho_Z a b]
    split_ifs <;> simp [zOmC18]
  obtain ⟨m0, hm0⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hm0]
  let A1 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![0, 1, 2] ![0, 1, 2]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2]
  have hA2 : A2.PosSemidef := hA.submatrix ![3, 4, 5]
  have hre2 : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, permanent_im_eq_zero hA1.isHermitian, permanent_im_eq_zero hA2.isHermitian]
  have hA1_det_nn : 0 ≤ A1.det.re := (Complex.le_def.mp hA1.det_nonneg).1
  have hA2_det_nn : 0 ≤ A2.det.re := (Complex.le_def.mp hA2.det_nonneg).1
  have hA1_det_im : A1.det.im = 0 := (Complex.le_def.mp hA1.det_nonneg).2.symm
  have hA2_det_im : A2.det.im = 0 := (Complex.le_def.mp hA2.det_nonneg).2.symm
  have hA1_det_le : A1.det.re ≤ A1.permanent.re := order3_det_le_permanent hA1
  have hA2_det_le : A2.det.re ≤ A2.permanent.re := order3_det_le_permanent hA2
  -- Helper: expand `A1.permanent`, `A1.det`, `d_std2(A1)`, `d_{ω^k}(A1)` over `s3Elem6`!
  let eS3 : Fin 6 ≃ Equiv.Perm (Fin 3) := ⟨s3Elem6, s3Idx6, s3Idx6_left, s3Idx6_right⟩
  have hperm_eS3 : ∀ B : Matrix (Fin 3) (Fin 3) ℂ, B.permanent = ∑ a : Fin 6, permProd B (s3Elem6 a) :=
    fun B => by rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv eS3 _ _ (fun _ => rfl)]; rfl
  have hdet_eS3 : ∀ B : Matrix (Fin 3) (Fin 3) ℂ,
      B.det = ∑ a : Fin 6, (if a.1 < 3 then (1 : ℂ) else -1) * permProd B (s3Elem6 a) := fun B => by
    rw [← Matrix.det_transpose, Matrix.det_apply', ← Fintype.sum_equiv eS3 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : ((Equiv.Perm.sign (s3Elem6 a) : ℤ) : ℂ) = if a.1 < 3 then 1 else -1 := by
      have hdec : ∀ a : Fin 6, (Equiv.Perm.sign (s3Elem6 a) : ℤ) = if a.1 < 3 then 1 else -1 := by decide
      rw [hdec a]; split_ifs <;> simp
    simp only [eS3, Equiv.coe_fn_mk, hs]
    rfl
  have hstd_eS3 : ∀ B : Matrix (Fin 3) (Fin 3) ℂ,
      d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character B =
        (1 / 2 : ℂ) * ∑ a : Fin 6,
          (if a.1 = 0 then (2 : ℂ) else if a.1 < 3 then -1 else 0) * permProd B (s3Elem6 a) := fun B => by
    rw [d_chi_H_eq]
    have h1 : s3StdRep.character 1 = 2 := by
      change (stdRep 2).character 1 = 2; rw [stdRep_character]; simp; norm_num
    rw [h1, show (2 : ℂ)⁻¹ = 1 / 2 by ring]
    congr 1
    let eTop : Fin 6 ≃ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := eS3.trans Subgroup.topEquiv.symm.toEquiv
    rw [← Fintype.sum_equiv eTop _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    change (stdRep 2).character (s3Elem6 a) = _
    rw [stdRep_character]
    have hdec : ∀ a : Fin 6,
        ((Finset.univ.filter fun x : Fin 3 => s3Elem6 a x = x).card : ℤ) - 1 =
          if a.1 = 0 then 2 else if a.1 < 3 then -1 else 0 := by decide
    have hk := congr_arg (Int.cast : ℤ → ℂ) (hdec a)
    split_ifs at hk ⊢ <;> simpa using hk
  have h18_split : ∀ (f : Fin 18 → ℂ),
      ∑ i : Fin 18, f i * permProd A (p18Arr i).1 =
        (∑ a : Fin 3, ∑ b : Fin 3, f ⟨3 * a.1 + b.1, by omega⟩ *
          permProd A1 (s3Elem6 ⟨a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) +
        (∑ a : Fin 3, ∑ b : Fin 3, f ⟨9 + 3 * a.1 + b.1, by omega⟩ *
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩)) := by
    intro f
    let e18 : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ≃ Fin 18 :=
      { toFun
          | Sum.inl (a, b) => ⟨3 * a.1 + b.1, by omega⟩
          | Sum.inr (a, b) => ⟨9 + 3 * a.1 + b.1, by omega⟩
        invFun i :=
          if h : i.1 < 9 then Sum.inl (⟨i.1 / 3, by omega⟩, ⟨i.1 % 3, by omega⟩)
          else Sum.inr (⟨(i.1 - 9) / 3, by omega⟩, ⟨(i.1 - 9) % 3, by omega⟩)
        left_inv := by decide
        right_inv := by decide }
    rw [← Fintype.sum_equiv e18 _ _ (fun _ => rfl), Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hpp : permProd A (p18Arr ⟨3 * a.1 + b.1, by omega⟩).1 =
          permProd A1 (s3Elem6 ⟨a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨b.1, by omega⟩) := by
        have h1 : (p18Arr ⟨3 * a.1 + b.1, by omega⟩).1 =
            embed33 (s3Elem6 ⟨a.1, by omega⟩) (s3Elem6 ⟨b.1, by omega⟩) := by
          dsimp [p18Arr, p18Fst, p18Snd]
          congr 1 <;> (congr 1; ext; dsimp; omega)
        rw [h1]; exact permProd_embed33 A _ _
      simp only [e18, Equiv.coe_fn_mk, hpp]; ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hpp : permProd A (p18Arr ⟨9 + 3 * a.1 + b.1, by omega⟩).1 =
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩) := by
        have h1 : (p18Arr ⟨9 + 3 * a.1 + b.1, by omega⟩).1 =
            embed33 (s3Elem6 ⟨3 + a.1, by omega⟩) (s3Elem6 ⟨3 + b.1, by omega⟩) := by
          dsimp [p18Arr, p18Fst, p18Snd]
          congr 1 <;> (congr 1; ext; dsimp; omega)
        rw [h1]; exact permProd_embed33 A _ _
      simp only [e18, Equiv.coe_fn_mk, hpp]; ring
  have hsum6_split : ∀ (g : Fin 6 → ℂ),
      ∑ a : Fin 6, g a = (∑ a : Fin 3, g ⟨a.1, by omega⟩) + (∑ a : Fin 3, g ⟨3 + a.1, by omega⟩) := by
    intro g
    let e6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
      { toFun | Sum.inl a => ⟨a.1, by omega⟩ | Sum.inr a => ⟨3 + a.1, by omega⟩
        invFun x := if h : x.1 < 3 then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - 3, by omega⟩
        left_inv := by decide
        right_inv := by decide }
    rw [← Fintype.sum_equiv e6 _ _ (fun _ => rfl), Fintype.sum_sum_type]; rfl
  fin_cases m0
  · -- `m0 = 0`: trivial character `1` => `½ (per A1 * per A2 + det A1 * det A2)`
    have hval : d_chi_H s3x3Plus (ρs 0).character A =
        (1 / 2 : ℂ) * (A1.permanent * A2.permanent + A1.det * A2.det) := by
      rw [d_chi_H_eq]
      rw [← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl)]
      have h1 : (ρs 0).character 1 = 1 := by
        rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), hchZ_eq 0 0]; simp [chZ, zOmC18]
      rw [h1, inv_one, one_mul]
      simp_rw [show ∀ i : Fin 18, (ρs 0).character (p18Equiv i) = 1 from fun i => by
        change (ρs 0).character (p18Arr i) = 1; rw [hchZ_eq 0 i]; simp [chZ, zOmC18]]
      simp only [p18Equiv, Equiv.coe_fn_mk]
      rw [h18_split, hperm_eS3 A1, hperm_eS3 A2, hdet_eS3 A1, hdet_eS3 A2,
        hsum6_split, hsum6_split, hsum6_split, hsum6_split]
      have hs1 : ∀ a : Fin 3, (if (⟨a.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = 1 := fun a => by
        simp [a.2]
      have hs2 : ∀ a : Fin 3, (if (⟨3 + a.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = -1 := fun a => by
        have : ¬ (3 + a.1 < 3) := by omega
        simp [this]
      simp_rw [hs1, hs2, one_mul, neg_one_mul, Finset.sum_neg_distrib, ← Finset.sum_mul_sum]
      ring
    rw [hval]
    have hre : ((1 / 2 : ℂ) * (A1.permanent * A2.permanent + A1.det * A2.det)).re =
        (A1.permanent.re * A2.permanent.re + A1.det.re * A2.det.re) / 2 := by
      simp [Complex.mul_re, Complex.add_re, permanent_im_eq_zero hA1.isHermitian,
        permanent_im_eq_zero hA2.isHermitian, hA1_det_im, hA2_det_im]; ring
    rw [hre]
    have hdet_mul : A1.det.re * A2.det.re ≤ A1.permanent.re * A2.permanent.re :=
      mul_le_mul hA1_det_le hA2_det_le hA2_det_nn (order3_permanent_re_nonneg hA1)
    linarith [lieb_block_3_3 hA, hre2]
  · -- `m0 = 1`: sign character `sgn` => `½ (per A1 * det A2 + det A1 * per A2)`
    have hval : d_chi_H s3x3Plus (ρs 1).character A =
        (1 / 2 : ℂ) * (A1.permanent * A2.det + A1.det * A2.permanent) := by
      rw [d_chi_H_eq]
      rw [← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl)]
      have h1 : (ρs 1).character 1 = 1 := by
        rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), hchZ_eq 1 0]; simp [chZ, zOmC18]
      rw [h1, inv_one, one_mul]
      simp_rw [show ∀ i : Fin 18, (ρs 1).character (p18Equiv i) = if i.1 < 9 then 1 else -1 from fun i => by
        change (ρs 1).character (p18Arr i) = _; rw [hchZ_eq 1 i]; dsimp [chZ]; split_ifs <;> simp [zOmC18]]
      simp only [p18Equiv, Equiv.coe_fn_mk]
      rw [h18_split, hperm_eS3 A1, hperm_eS3 A2, hdet_eS3 A1, hdet_eS3 A2,
        hsum6_split, hsum6_split, hsum6_split, hsum6_split]
      have hlt9 : ∀ a b : Fin 3, (if (⟨3 * a.1 + b.1, by omega⟩ : Fin 18).1 < 9 then (1 : ℂ) else -1) = 1 :=
        fun a b => by dsimp; rw [if_pos (by omega)]
      have hge9 : ∀ a b : Fin 3, (if (⟨9 + 3 * a.1 + b.1, by omega⟩ : Fin 18).1 < 9 then (1 : ℂ) else -1) = -1 :=
        fun a b => by dsimp; rw [if_neg (by omega)]
      have hs1 : ∀ a : Fin 3, (if (⟨a.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = 1 := fun a => by
        simp [a.2]
      have hs2 : ∀ a : Fin 3, (if (⟨3 + a.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = -1 := fun a => by
        have : ¬ (3 + a.1 < 3) := by omega
        simp [this]
      simp_rw [hlt9, hge9, hs1, hs2, one_mul, neg_one_mul, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul_sum]
      ring
    rw [hval]
    have hre : ((1 / 2 : ℂ) * (A1.permanent * A2.det + A1.det * A2.permanent)).re =
        (A1.permanent.re * A2.det.re + A1.det.re * A2.permanent.re) / 2 := by
      simp [Complex.mul_re, Complex.add_re, permanent_im_eq_zero hA1.isHermitian,
        permanent_im_eq_zero hA2.isHermitian, hA1_det_im, hA2_det_im]; ring
    rw [hre]
    have hm1 : A1.permanent.re * A2.det.re ≤ A1.permanent.re * A2.permanent.re :=
      mul_le_mul_of_nonneg_left hA2_det_le (order3_permanent_re_nonneg hA1)
    have hm2 : A1.det.re * A2.permanent.re ≤ A1.permanent.re * A2.permanent.re :=
      mul_le_mul_of_nonneg_right hA1_det_le (order3_permanent_re_nonneg hA2)
    linarith [lieb_block_3_3 hA, hre2]
  · -- `m0 = 2`: `std_2 ⊠ 1` => `½ d_{std_2}(A1) * (per A2 + det A2)`
    have hval : d_chi_H s3x3Plus (ρs 2).character A =
        (1 / 2 : ℂ) * d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A1 *
          (A2.permanent + A2.det) := by
      rw [d_chi_H_eq, d_chi_H_eq]
      rw [← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl)]
      have h1 : (ρs 2).character 1 = 2 := by
        rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), hchZ_eq 2 0]
        have h20 : chZ 2 0 = (2, 0) := by decide
        rw [h20]; simp [zOmC18]
      rw [h1, show (2 : ℂ)⁻¹ = 1 / 2 by ring]
      have hch2 : ∀ i : Fin 18, (ρs 2).character (p18Equiv i) =
          if i.1 < 9 then (if i.1 / 3 = 0 then 2 else -1) else 0 := fun i => by
        change (ρs 2).character (p18Arr i) = _
        rw [hchZ_eq 2 i]
        have hdec : ∀ i : Fin 18, chZ 2 i =
            if i.1 < 9 then (if i.1 / 3 = 0 then (2, 0) else (-1, 0)) else (0, 0) := by decide
        rw [hdec i]; split_ifs <;> simp [zOmC18]
      simp_rw [hch2]
      simp only [p18Equiv, Equiv.coe_fn_mk]
      rw [h18_split]
      have hzero : ∑ a : Fin 3, ∑ b : Fin 3,
          (if (⟨9 + 3 * a.1 + b.1, by omega⟩ : Fin 18).1 < 9 then
            if (⟨9 + 3 * a.1 + b.1, by omega⟩ : Fin 18).1 / 3 = 0 then (2 : ℂ) else -1 else 0) *
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hge : ¬ (9 + 3 * a.1 + b.1 < 9) := by omega
        simp [hge]
      rw [hzero, add_zero]
      have hstd := hstd_eS3 A1
      rw [d_chi_H_eq] at hstd
      have h1s : s3StdRep.character 1 = 2 := by
        change (stdRep 2).character 1 = 2; rw [stdRep_character]; simp; norm_num
      rw [h1s, show (2 : ℂ)⁻¹ = 1 / 2 by ring] at hstd ⊢
      rw [hstd, hperm_eS3 A2, hdet_eS3 A2, hsum6_split, hsum6_split, hsum6_split]
      have h0a : ∑ a : Fin 3, (if (⟨3 + a.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
          else if (⟨3 + a.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) *
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have h2' : ¬ (3 + a.1 < 3) := by omega
        simp [h2']
      rw [h0a, add_zero]
      have hs1 : ∀ b : Fin 3, (if (⟨b.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = 1 := fun b => by
        simp [b.2]
      have hs2 : ∀ b : Fin 3, (if (⟨3 + b.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = -1 := fun b => by
        have : ¬ (3 + b.1 < 3) := by omega
        simp [this]
      simp_rw [hs1, hs2, one_mul, neg_one_mul, Finset.sum_neg_distrib]
      have hA2_even :
          (∑ b : Fin 3, permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) +
            (∑ b : Fin 3, permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩)) +
          ((∑ b : Fin 3, permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) +
            -(∑ b : Fin 3, permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩))) =
          2 * ∑ b : Fin 3, permProd A2 (s3Elem6 ⟨b.1, by omega⟩) := by ring
      rw [hA2_even]
      have hterm_eq : ∀ a b : Fin 3,
          (if (⟨3 * a.1 + b.1, by omega⟩ : Fin 18).1 < 9 then
            if (⟨3 * a.1 + b.1, by omega⟩ : Fin 18).1 / 3 = 0 then (2 : ℂ) else -1 else 0) =
          (if (⟨a.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
            else if (⟨a.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) := fun a b => by
        dsimp
        have hlt9 : 3 * a.1 + b.1 < 9 := by omega
        have hdiv : (3 * a.1 + b.1) / 3 = a.1 := by omega
        rw [if_pos hlt9, hdiv, if_pos a.2]
      simp_rw [hterm_eq]
      have hprod_sum :
          (∑ a : Fin 3, ∑ b : Fin 3,
            (if (⟨a.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
              else if (⟨a.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) *
            permProd A1 (s3Elem6 ⟨a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) =
          (∑ a : Fin 3, (if (⟨a.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
              else if (⟨a.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) *
            permProd A1 (s3Elem6 ⟨a.1, by omega⟩)) *
          (∑ b : Fin 3, permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) := by
        rw [Finset.sum_mul_sum]
      rw [hprod_sum]; ring
    rw [hval]
    have hstd_nn := order3_s3_std2_re_nonneg hA1
    have hstd_im := d_chi_H_im_eq_zero s3StdRep hA1.isHermitian
    have hstd_le : (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A1).re ≤ A1.permanent.re := by
      rw [s3_std2_eq_avg_c3]
      have h1 := order3_c3_char_dominance 1 hA1
      have h2 := order3_c3_char_dominance 2 hA1
      have hre : ((1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1 +
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1)).re =
          ((d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1).re +
           (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1).re) / 2 := by
        simp [Complex.mul_re, Complex.add_re]; ring
      rw [hre]; linarith
    have hre : ((1 / 2 : ℂ) * d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A1 *
        (A2.permanent + A2.det)).re =
        (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A1).re *
          ((A2.permanent.re + A2.det.re) / 2) := by
      simp [Complex.mul_re, Complex.add_re, hstd_im, permanent_im_eq_zero hA2.isHermitian, hA2_det_im]; ring
    rw [hre]
    have hle1 : (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A1).re *
        ((A2.permanent.re + A2.det.re) / 2) ≤ A1.permanent.re * A2.permanent.re :=
      mul_le_mul hstd_le (by linarith) (by linarith [order3_permanent_re_nonneg hA2])
        (order3_permanent_re_nonneg hA1)
    linarith [lieb_block_3_3 hA, hre2]
  · -- `m0 = 3`: `1 ⊠ std_2` => `½ (per A1 + det A1) * d_{std_2}(A2)`
    have hval : d_chi_H s3x3Plus (ρs 3).character A =
        (1 / 2 : ℂ) * (A1.permanent + A1.det) *
          d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A2 := by
      rw [d_chi_H_eq, d_chi_H_eq]
      rw [← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl)]
      have h1 : (ρs 3).character 1 = 2 := by
        rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), hchZ_eq 3 0]
        have h30 : chZ 3 0 = (2, 0) := by decide
        rw [h30]; simp [zOmC18]
      rw [h1, show (2 : ℂ)⁻¹ = 1 / 2 by ring]
      have hch3 : ∀ i : Fin 18, (ρs 3).character (p18Equiv i) =
          if i.1 < 9 then (if i.1 % 3 = 0 then 2 else -1) else 0 := fun i => by
        change (ρs 3).character (p18Arr i) = _
        rw [hchZ_eq 3 i]
        have hdec : ∀ i : Fin 18, chZ 3 i =
            if i.1 < 9 then (if i.1 % 3 = 0 then (2, 0) else (-1, 0)) else (0, 0) := by decide
        rw [hdec i]; split_ifs <;> simp [zOmC18]
      simp_rw [hch3]
      simp only [p18Equiv, Equiv.coe_fn_mk]
      rw [h18_split]
      have hzero : ∑ a : Fin 3, ∑ b : Fin 3,
          (if (⟨9 + 3 * a.1 + b.1, by omega⟩ : Fin 18).1 < 9 then
            if (⟨9 + 3 * a.1 + b.1, by omega⟩ : Fin 18).1 % 3 = 0 then (2 : ℂ) else -1 else 0) *
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hge : ¬ (9 + 3 * a.1 + b.1 < 9) := by omega
        simp [hge]
      rw [hzero, add_zero]
      have hstd := hstd_eS3 A2
      rw [d_chi_H_eq] at hstd
      have h1s : s3StdRep.character 1 = 2 := by
        change (stdRep 2).character 1 = 2; rw [stdRep_character]; simp; norm_num
      rw [h1s, show (2 : ℂ)⁻¹ = 1 / 2 by ring] at hstd ⊢
      rw [hstd, hperm_eS3 A1, hdet_eS3 A1, hsum6_split, hsum6_split, hsum6_split]
      have h0b : ∑ b : Fin 3, (if (⟨3 + b.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
          else if (⟨3 + b.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) *
          permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have h2' : ¬ (3 + b.1 < 3) := by omega
        simp [h2']
      rw [h0b, add_zero]
      have hs1 : ∀ a : Fin 3, (if (⟨a.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = 1 := fun a => by
        simp [a.2]
      have hs2 : ∀ a : Fin 3, (if (⟨3 + a.1, by omega⟩ : Fin 6).1 < 3 then (1 : ℂ) else -1) = -1 := fun a => by
        have : ¬ (3 + a.1 < 3) := by omega
        simp [this]
      simp_rw [hs1, hs2, one_mul, neg_one_mul, Finset.sum_neg_distrib]
      have hA1_even :
          (∑ a : Fin 3, permProd A1 (s3Elem6 ⟨a.1, by omega⟩)) +
            (∑ a : Fin 3, permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩)) +
          ((∑ a : Fin 3, permProd A1 (s3Elem6 ⟨a.1, by omega⟩)) +
            -(∑ a : Fin 3, permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩))) =
          2 * ∑ a : Fin 3, permProd A1 (s3Elem6 ⟨a.1, by omega⟩) := by ring
      rw [hA1_even]
      have hterm_eq : ∀ a b : Fin 3,
          (if (⟨3 * a.1 + b.1, by omega⟩ : Fin 18).1 < 9 then
            if (⟨3 * a.1 + b.1, by omega⟩ : Fin 18).1 % 3 = 0 then (2 : ℂ) else -1 else 0) =
          (if (⟨b.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
            else if (⟨b.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) := fun a b => by
        dsimp
        have hlt9 : 3 * a.1 + b.1 < 9 := by omega
        have hmod : (3 * a.1 + b.1) % 3 = b.1 := by omega
        rw [if_pos hlt9, hmod, if_pos b.2]
      simp_rw [hterm_eq]
      have hprod_sum :
          (∑ a : Fin 3, ∑ b : Fin 3,
            (if (⟨b.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
              else if (⟨b.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) *
            permProd A1 (s3Elem6 ⟨a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) =
          (∑ a : Fin 3, permProd A1 (s3Elem6 ⟨a.1, by omega⟩)) *
          (∑ b : Fin 3, (if (⟨b.1, by omega⟩ : Fin 6).1 = 0 then (2 : ℂ)
              else if (⟨b.1, by omega⟩ : Fin 6).1 < 3 then -1 else 0) *
            permProd A2 (s3Elem6 ⟨b.1, by omega⟩)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hprod_sum]; ring
    rw [hval]
    have hstd_nn := order3_s3_std2_re_nonneg hA2
    have hstd_im := d_chi_H_im_eq_zero s3StdRep hA2.isHermitian
    have hstd_le : (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A2).re ≤ A2.permanent.re := by
      rw [s3_std2_eq_avg_c3]
      have h1 := order3_c3_char_dominance 1 hA2
      have h2 := order3_c3_char_dominance 2 hA2
      have hre : ((1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2 +
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2)).re =
          ((d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2).re +
           (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2).re) / 2 := by
        simp [Complex.mul_re, Complex.add_re]; ring
      rw [hre]; linarith
    have hre : ((1 / 2 : ℂ) * (A1.permanent + A1.det) *
        d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A2).re =
        ((A1.permanent.re + A1.det.re) / 2) *
          (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A2).re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, hstd_im]
      ring
    rw [hre]
    have hle1 : ((A1.permanent.re + A1.det.re) / 2) *
        (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) s3StdRep.character A2).re ≤
        A1.permanent.re * A2.permanent.re :=
      mul_le_mul (by linarith) hstd_le hstd_nn (order3_permanent_re_nonneg hA1)
    linarith [lieb_block_3_3 hA, hre2]
  · -- `m0 = 4`: split 2D `ψ_+` => `½ (d_ω(A1) d_ω(A2) + d_{ω²}(A1) d_{ω²}(A2))`
    have hval : d_chi_H s3x3Plus (ρs 4).character A =
        (1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1 *
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2 +
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1 *
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2) := by
      rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
      have h1 : (ρs 4).character 1 = 2 := by
        rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), hchZ_eq 4 0]
        simp [chZ, psiMatZ, zOmPow18, zOmAdd18, zOmC18]
      rw [h1, map_one, map_one, inv_one, one_mul, one_mul, show (2 : ℂ)⁻¹ = 1 / 2 by ring]
      congr 1
      rw [← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl)]
      simp only [p18Equiv, Equiv.coe_fn_mk, one_mul]
      rw [h18_split]
      have hzero : ∑ a : Fin 3, ∑ b : Fin 3,
          (ρs 4).character (p18Arr ⟨9 + 3 * a.1 + b.1, by omega⟩) *
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [hchZ_eq 4]
        have hdec : ∀ a b : Fin 3, chZ 4 ⟨9 + 3 * a.1 + b.1, by omega⟩ = (0, 0) := by decide
        rw [hdec a b]; simp [zOmC18]
      rw [hzero, add_zero, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (ρs 4).character (p18Arr ⟨3 * a.1 + b.1, by omega⟩) *
          permProd A1 (s3Elem6 ⟨a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨b.1, by omega⟩) = _
      have hs3c : ∀ x : Fin 3, s3Elem6 ⟨x.1, by omega⟩ = (c3Equiv x).1 := fun x => by
        fin_cases x <;> rfl
      rw [hs3c a, hs3c b, hchZ_eq 4]
      have hch_ab : zOmC18 (chZ 4 ⟨3 * a.1 + b.1, by omega⟩) =
          c3CharHom 1 (c3Equiv a) * c3CharHom 1 (c3Equiv b) +
          c3CharHom 2 (c3Equiv a) * c3CharHom 2 (c3Equiv b) := by
        simp only [c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk, c3Equiv, Equiv.coe_fn_mk, c3Idx_left]
        have hpow : ∀ n : ℕ, omegaA4 ^ n = zOmC18 (zOmPow18 n) := fun n => by
          rw [omegaA4_pow_mod3 n]; dsimp [zOmPow18]
          have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
          interval_cases n % 3 <;> (simp [zOmC18, omegaA4_sq]; try ring)
        rw [hpow, hpow, hpow, hpow, ← zOmC18_mul, ← zOmC18_mul, ← zOmC18_add]
        congr 1
        have hdec : ∀ a b : Fin 3, chZ 4 ⟨3 * a.1 + b.1, by omega⟩ =
            zOmAdd18 (zOmMul18 (zOmPow18 (1 * a.1)) (zOmPow18 (1 * b.1)))
                     (zOmMul18 (zOmPow18 (2 * a.1)) (zOmPow18 (2 * b.1))) := by decide
        exact hdec a b
      rw [hch_ab]; ring
    rw [hval]
    have hre : ((1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1 *
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2 +
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1 *
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2)).re =
        ((d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1).re *
         (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2).re +
         (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1).re *
         (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re, order3_c3_char_im_eq_zero _ hA1,
        order3_c3_char_im_eq_zero _ hA2]; ring
    rw [hre]
    have hm1 := mul_le_mul (order3_c3_char_dominance 1 hA1) (order3_c3_char_dominance 1 hA2)
      (order3_c3_char_re_nonneg 1 hA2) (order3_permanent_re_nonneg hA1)
    have hm2 := mul_le_mul (order3_c3_char_dominance 2 hA1) (order3_c3_char_dominance 2 hA2)
      (order3_c3_char_re_nonneg 2 hA2) (order3_permanent_re_nonneg hA1)
    linarith [lieb_block_3_3 hA, hre2]
  · -- `m0 = 5`: split 2D `ψ_-` => `½ (d_ω(A1) d_{ω²}(A2) + d_{ω²}(A1) d_ω(A2))`
    have hval : d_chi_H s3x3Plus (ρs 5).character A =
        (1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1 *
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2 +
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1 *
          d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2) := by
      rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
      have h1 : (ρs 5).character 1 = 2 := by
        rw [show (1 : s3x3Plus) = p18Arr 0 from Subtype.ext (by decide), hchZ_eq 5 0]
        simp [chZ, psiMatZ, zOmPow18, zOmAdd18, zOmC18]
      rw [h1, map_one, map_one, inv_one, one_mul, one_mul, show (2 : ℂ)⁻¹ = 1 / 2 by ring]
      congr 1
      rw [← Fintype.sum_equiv p18Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c3Equiv _ _ (fun _ => rfl)]
      simp only [p18Equiv, Equiv.coe_fn_mk, one_mul]
      rw [h18_split]
      have hzero : ∑ a : Fin 3, ∑ b : Fin 3,
          (ρs 5).character (p18Arr ⟨9 + 3 * a.1 + b.1, by omega⟩) *
          permProd A1 (s3Elem6 ⟨3 + a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨3 + b.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [hchZ_eq 5]
        have hdec : ∀ a b : Fin 3, chZ 5 ⟨9 + 3 * a.1 + b.1, by omega⟩ = (0, 0) := by decide
        rw [hdec a b]; simp [zOmC18]
      rw [hzero, add_zero, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (ρs 5).character (p18Arr ⟨3 * a.1 + b.1, by omega⟩) *
          permProd A1 (s3Elem6 ⟨a.1, by omega⟩) * permProd A2 (s3Elem6 ⟨b.1, by omega⟩) = _
      have hs3c : ∀ x : Fin 3, s3Elem6 ⟨x.1, by omega⟩ = (c3Equiv x).1 := fun x => by
        fin_cases x <;> rfl
      rw [hs3c a, hs3c b, hchZ_eq 5]
      have hch_ab : zOmC18 (chZ 5 ⟨3 * a.1 + b.1, by omega⟩) =
          c3CharHom 1 (c3Equiv a) * c3CharHom 2 (c3Equiv b) +
          c3CharHom 2 (c3Equiv a) * c3CharHom 1 (c3Equiv b) := by
        simp only [c3CharHom, MonoidHom.coe_mk, OneHom.coe_mk, c3Equiv, Equiv.coe_fn_mk, c3Idx_left]
        have hpow : ∀ n : ℕ, omegaA4 ^ n = zOmC18 (zOmPow18 n) := fun n => by
          rw [omegaA4_pow_mod3 n]; dsimp [zOmPow18]
          have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
          interval_cases n % 3 <;> (simp [zOmC18, omegaA4_sq]; try ring)
        rw [hpow, hpow, hpow, hpow, ← zOmC18_mul, ← zOmC18_mul, ← zOmC18_add]
        congr 1
        have hdec : ∀ a b : Fin 3, chZ 5 ⟨3 * a.1 + b.1, by omega⟩ =
            zOmAdd18 (zOmMul18 (zOmPow18 (1 * a.1)) (zOmPow18 (2 * b.1)))
                     (zOmMul18 (zOmPow18 (2 * a.1)) (zOmPow18 (1 * b.1))) := by decide
        exact hdec a b
      rw [hch_ab]; ring
    rw [hval]
    have hre : ((1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1 *
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2 +
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1 *
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2)).re =
        ((d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A1).re *
         (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A2).re +
         (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 2) A1).re *
         (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom 1) A2).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re, order3_c3_char_im_eq_zero _ hA1,
        order3_c3_char_im_eq_zero _ hA2]; ring
    rw [hre]
    have hm1 := mul_le_mul (order3_c3_char_dominance 1 hA1) (order3_c3_char_dominance 2 hA2)
      (order3_c3_char_re_nonneg 2 hA2) (order3_permanent_re_nonneg hA1)
    have hm2 := mul_le_mul (order3_c3_char_dominance 2 hA1) (order3_c3_char_dominance 1 hA2)
      (order3_c3_char_re_nonneg 1 hA2) (order3_permanent_re_nonneg hA1)
    linarith [lieb_block_3_3 hA, hre2]

/-- **Uniform Dominance for ALL Fixed-Point-Free Subgroups of `S_3 × S_3` (3 Direct + 3 Subdirect)!** -/
private theorem dominance_of_le_S3xS3_nofix
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (hnofix : ∀ i : Fin 6, ∃ τ ∈ H, τ i ≠ i)
    (hH : ∀ τ ∈ H, ∃ α β : Equiv.Perm (Fin 3), embed33 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let H1 : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {α | ∃ β, embed33 α β ∈ H}
      one_mem' := ⟨1, by rw [embed33_one]; exact H.one_mem⟩
      mul_mem' := fun ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨b1 * b2, by rw [embed33_mul]; exact H.mul_mem h1 h2⟩
      inv_mem' := fun ⟨b, hb⟩ => ⟨b⁻¹, by rw [embed33_inv]; exact H.inv_mem hb⟩ }
  let H2 : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {β | ∃ α, embed33 α β ∈ H}
      one_mem' := ⟨1, by rw [embed33_one]; exact H.one_mem⟩
      mul_mem' := fun ⟨a1, h1⟩ ⟨a2, h2⟩ => ⟨a1 * a2, by rw [embed33_mul]; exact H.mul_mem h1 h2⟩
      inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by rw [embed33_inv]; exact H.inv_mem ha⟩ }
  let N1 : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {α | embed33 α 1 ∈ H}
      one_mem' := by change embed33 1 1 ∈ H; rw [embed33_one]; exact H.one_mem
      mul_mem' := fun {a b} h1 h2 => by
        change embed33 (a * b) 1 ∈ H
        have : embed33 (a * b) 1 = embed33 a 1 * embed33 b 1 := by rw [← embed33_mul, mul_one]
        rw [this]; exact H.mul_mem h1 h2
      inv_mem' := fun {a} ha => by
        change embed33 a⁻¹ 1 ∈ H
        have : embed33 a⁻¹ 1 = (embed33 a 1)⁻¹ := by rw [← embed33_inv, inv_one]
        rw [this]; exact H.inv_mem ha }
  let N2 : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {β | embed33 1 β ∈ H}
      one_mem' := by change embed33 1 1 ∈ H; rw [embed33_one]; exact H.one_mem
      mul_mem' := fun {a b} h1 h2 => by
        change embed33 1 (a * b) ∈ H
        have : embed33 1 (a * b) = embed33 1 a * embed33 1 b := by rw [← embed33_mul, mul_one]
        rw [this]; exact H.mul_mem h1 h2
      inv_mem' := fun {b} hb => by
        change embed33 1 b⁻¹ ∈ H
        have : embed33 1 b⁻¹ = (embed33 1 b)⁻¹ := by rw [← embed33_inv, inv_one]
        rw [this]; exact H.inv_mem hb }
  have hH1_nofix : ∀ i : Fin 3, ∃ α ∈ H1, α i ≠ i := by
    intro i
    rcases hnofix ⟨i.1, by omega⟩ with ⟨τ, hτ, hne⟩
    rcases hH τ hτ with ⟨α, β, rfl⟩
    refine ⟨α, ⟨β, hτ⟩, fun hi => hne ?_⟩
    apply Fin.ext; simp [embed33, i.2, hi]
  have hH2_nofix : ∀ j : Fin 3, ∃ β ∈ H2, β j ≠ j := by
    intro j
    rcases hnofix ⟨j.1 + 3, by omega⟩ with ⟨τ, hτ, hne⟩
    rcases hH τ hτ with ⟨α, β, rfl⟩
    refine ⟨β, ⟨α, hτ⟩, fun hj => hne ?_⟩
    apply Fin.ext
    have hge : ¬ (j.1 + 3 < 3) := by omega
    simp only [embed33, Equiv.coe_fn_mk, hge, ↓reduceDIte]
    have hsub : (⟨j.1 + 3 - 3, by omega⟩ : Fin 3) = j := by ext; dsimp; omega
    rw [hsub, hj]
  have hH1_cases := s3_nofix_eq_C3_or_top H1 hH1_nofix
  have hH2_cases := s3_nofix_eq_C3_or_top H2 hH2_nofix
  have hN1_le : N1 ≤ H1 := fun α hα => ⟨1, hα⟩
  have hN2_le : N2 ≤ H2 := fun β hβ => ⟨1, hβ⟩
  have hN1_norm : ∀ g ∈ H1, ∀ n ∈ N1, g * n * g⁻¹ ∈ N1 := by
    rintro g ⟨β, hβ⟩ n hn
    change embed33 (g * n * g⁻¹) 1 ∈ H
    have heq : embed33 (g * n * g⁻¹) 1 = embed33 g β * embed33 n 1 * (embed33 g β)⁻¹ := by
      rw [← embed33_inv, ← embed33_mul, ← embed33_mul]; simp
    rw [heq]; exact H.mul_mem (H.mul_mem hβ hn) (H.inv_mem hβ)
  have hN2_norm : ∀ g ∈ H2, ∀ n ∈ N2, g * n * g⁻¹ ∈ N2 := by
    rintro g ⟨α, hα⟩ n hn
    change embed33 1 (g * n * g⁻¹) ∈ H
    have heq : embed33 1 (g * n * g⁻¹) = embed33 α g * embed33 1 n * (embed33 α g)⁻¹ := by
      rw [← embed33_inv, ← embed33_mul, ← embed33_mul]; simp
    rw [heq]; exact H.mul_mem (H.mul_mem hα hn) (H.inv_mem hα)
  -- Projections `π1 : H →* H1`, `π2 : H →* H2` with kernels `≃ N2`, `≃ N1` => `|H| = |H1|*|N2| = |H2|*|N1|`
  let π1 : H →* H1 :=
    { toFun := fun g =>
        let h := hH g.1 g.2
        ⟨Classical.choose h, ⟨Classical.choose (Classical.choose_spec h),
          (Classical.choose_spec (Classical.choose_spec h)).symm ▸ g.2⟩⟩
      map_one' := by
        apply Subtype.ext
        have h := Classical.choose_spec (Classical.choose_spec (hH 1 H.one_mem))
        exact (embed33_injective (h.trans embed33_one.symm)).1
      map_mul' := fun a b => by
        apply Subtype.ext
        have ha := Classical.choose_spec (Classical.choose_spec (hH a.1 a.2))
        have hb := Classical.choose_spec (Classical.choose_spec (hH b.1 b.2))
        have hab := Classical.choose_spec (Classical.choose_spec (hH (a * b).1 (a * b).2))
        have hmul : embed33 (Classical.choose (hH a.1 a.2) * Classical.choose (hH b.1 b.2))
            (Classical.choose (Classical.choose_spec (hH a.1 a.2)) *
             Classical.choose (Classical.choose_spec (hH b.1 b.2))) = (a * b).1 := by
          rw [embed33_mul, ha, hb]; rfl
        exact (embed33_injective (hab.trans hmul.symm)).1 }
  let π2 : H →* H2 :=
    { toFun := fun g =>
        let h := hH g.1 g.2
        ⟨Classical.choose (Classical.choose_spec h), ⟨Classical.choose h,
          (Classical.choose_spec (Classical.choose_spec h)).symm ▸ g.2⟩⟩
      map_one' := by
        apply Subtype.ext
        have h := Classical.choose_spec (Classical.choose_spec (hH 1 H.one_mem))
        exact (embed33_injective (h.trans embed33_one.symm)).2
      map_mul' := fun a b => by
        apply Subtype.ext
        have ha := Classical.choose_spec (Classical.choose_spec (hH a.1 a.2))
        have hb := Classical.choose_spec (Classical.choose_spec (hH b.1 b.2))
        have hab := Classical.choose_spec (Classical.choose_spec (hH (a * b).1 (a * b).2))
        have hmul : embed33 (Classical.choose (hH a.1 a.2) * Classical.choose (hH b.1 b.2))
            (Classical.choose (Classical.choose_spec (hH a.1 a.2)) *
             Classical.choose (Classical.choose_spec (hH b.1 b.2))) = (a * b).1 := by
          rw [embed33_mul, ha, hb]; rfl
        exact (embed33_injective (hab.trans hmul.symm)).2 }
  have hπ1_surj : Function.Surjective π1 := by
    rintro ⟨α, ⟨β, hαβ⟩⟩
    refine ⟨⟨embed33 α β, hαβ⟩, Subtype.ext ?_⟩
    exact (embed33_injective (Classical.choose_spec (Classical.choose_spec (hH _ hαβ)))).1
  have hπ2_surj : Function.Surjective π2 := by
    rintro ⟨β, ⟨α, hαβ⟩⟩
    refine ⟨⟨embed33 α β, hαβ⟩, Subtype.ext ?_⟩
    exact (embed33_injective (Classical.choose_spec (Classical.choose_spec (hH _ hαβ)))).2
  have hcard_ker1 : Nat.card π1.ker = Fintype.card N2 := by
    let e : N2 ≃ π1.ker :=
      { toFun := fun β => ⟨⟨embed33 1 β.1, β.2⟩, by
          show π1 ⟨embed33 1 β.1, β.2⟩ = 1
          apply Subtype.ext
          exact (embed33_injective (Classical.choose_spec (Classical.choose_spec (hH _ β.2)))).1⟩
        invFun := fun g => ⟨(π2 g.1).1, by
          have h1 : (π1 g.1).1 = 1 := congr_arg Subtype.val (MonoidHom.mem_ker.mp g.2)
          have hspec := Classical.choose_spec (Classical.choose_spec (hH g.1.1 g.1.2))
          change embed33 1 (π2 g.1).1 ∈ H
          rw [← h1]; exact hspec.symm ▸ g.1.2⟩
        left_inv := fun β => by
          apply Subtype.ext
          exact (embed33_injective (Classical.choose_spec (Classical.choose_spec (hH _ β.2)))).2
        right_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext
          have h1 : (π1 g.1).1 = 1 := congr_arg Subtype.val (MonoidHom.mem_ker.mp g.2)
          have hspec := Classical.choose_spec (Classical.choose_spec (hH g.1.1 g.1.2))
          change embed33 1 (π2 g.1).1 = g.1.1
          rw [← h1]; exact hspec }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcard_ker2 : Nat.card π2.ker = Fintype.card N1 := by
    let e : N1 ≃ π2.ker :=
      { toFun := fun α => ⟨⟨embed33 α.1 1, α.2⟩, by
          show π2 ⟨embed33 α.1 1, α.2⟩ = 1
          apply Subtype.ext
          exact (embed33_injective (Classical.choose_spec (Classical.choose_spec (hH _ α.2)))).2⟩
        invFun := fun g => ⟨(π1 g.1).1, by
          have h2 : (π2 g.1).1 = 1 := congr_arg Subtype.val (MonoidHom.mem_ker.mp g.2)
          have hspec := Classical.choose_spec (Classical.choose_spec (hH g.1.1 g.1.2))
          change embed33 (π1 g.1).1 1 ∈ H
          rw [← h2]; exact hspec.symm ▸ g.1.2⟩
        left_inv := fun α => by
          apply Subtype.ext
          exact (embed33_injective (Classical.choose_spec (Classical.choose_spec (hH _ α.2)))).1
        right_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext
          have h2 : (π2 g.1).1 = 1 := congr_arg Subtype.val (MonoidHom.mem_ker.mp g.2)
          have hspec := Classical.choose_spec (Classical.choose_spec (hH g.1.1 g.1.2))
          change embed33 (π1 g.1).1 1 = g.1.1
          rw [← h2]; exact hspec }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hH_eq1 : Fintype.card H = Fintype.card N2 * Fintype.card H1 := by
    have hmul := π1.ker.card_mul_index
    have hidx : π1.ker.index = Fintype.card H1 := by
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π1 hπ1_surj).toEquiv,
        Nat.card_eq_fintype_card]
    rw [hcard_ker1, hidx, Nat.card_eq_fintype_card] at hmul; exact hmul.symm
  have hH_eq2 : Fintype.card H = Fintype.card N1 * Fintype.card H2 := by
    have hmul := π2.ker.card_mul_index
    have hidx : π2.ker.index = Fintype.card H2 := by
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π2 hπ2_surj).toEquiv,
        Nat.card_eq_fintype_card]
    rw [hcard_ker2, hidx, Nat.card_eq_fintype_card] at hmul; exact hmul.symm
  have hcardC3 : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
    rw [← Fintype.card_congr c3Equiv]; simp
  have hcardS3 : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    decide
  -- Check whether `N1 = H1` (direct product) or `N1 < H1` (proper subdirect product)
  by_cases hdir : N1 = H1
  · have hmem_dir : ∀ τ : Equiv.Perm (Fin 6), τ ∈ H ↔ ∃ α ∈ H1, ∃ β ∈ H2, embed33 α β = τ := by
      intro τ
      constructor
      · intro hτ
        rcases hH τ hτ with ⟨α, β, rfl⟩
        exact ⟨α, ⟨β, hτ⟩, β, ⟨α, hτ⟩, rfl⟩
      · rintro ⟨α, hα, β, ⟨α', hα'⟩, rfl⟩
        have h1 : embed33 (α * α'⁻¹) 1 ∈ H := by
          have : α * α'⁻¹ ∈ N1 := hdir.symm ▸ H1.mul_mem hα (H1.inv_mem ⟨β, hα'⟩)
          exact this
        have hmul : embed33 α β = embed33 (α * α'⁻¹) 1 * embed33 α' β := by
          rw [← embed33_mul, inv_mul_cancel_right, one_mul]
        rw [hmul]; exact H.mul_mem h1 hα'
    rcases hH1_cases with hH1C3 | hH1S3
    · rw [hH1C3] at hmem_dir
      exact dominance_of_direct_C3_H2 H2 hH2_cases H hmem_dir ρ hA
    · rcases hH2_cases with hH2C3 | hH2S3
      · -- `S_3 × C_3`: swap the two 3-blocks via `π = ![3, 4, 5, 0, 1, 2]` to get `C_3 × S_3`!
        let π : Equiv.Perm (Fin 6) :=
          ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
        refine dominance_of_conjSubgroup π H ?_ ρ hA
        intro ρ' _ B hB
        have hconj_eq : ∀ τ : Equiv.Perm (Fin 6),
            τ ∈ conjSubgroup π H ↔
              ∃ α ∈ alternatingGroup (Fin 3), ∃ β ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))),
                embed33 α β = τ := by
          intro τ
          have hsw : ∀ α β : Equiv.Perm (Fin 3), π * embed33 α β * π⁻¹ = embed33 β α := by
            have hπ_inv_lt : ∀ x : Fin 6, (hx : x.1 < 3) → π⁻¹ x = ⟨x.1 + 3, by omega⟩ := fun x hx => by
              fin_cases x <;> dsimp only at hx ⊢ <;> first | omega | rfl
            have hπ_inv_ge : ∀ x : Fin 6, (hx : ¬ x.1 < 3) → π⁻¹ x = ⟨x.1 - 3, by omega⟩ := fun x hx => by
              fin_cases x <;> dsimp only at hx ⊢ <;> first | omega | rfl
            have hπ_hi : ∀ y : Fin 3, π ⟨y.1 + 3, by omega⟩ = ⟨y.1, by omega⟩ := fun y => by
              fin_cases y <;> rfl
            have hπ_lo : ∀ y : Fin 3, π ⟨y.1, by omega⟩ = ⟨y.1 + 3, by omega⟩ := fun y => by
              fin_cases y <;> rfl
            intro α β; ext x
            by_cases hx : x.1 < 3
            · have h1 := hπ_inv_lt x hx
              have hge : ¬ (x.1 + 3 < 3) := by omega
              have hsub : (⟨x.1 + 3 - 3, by omega⟩ : Fin 3) = ⟨x.1, hx⟩ := by ext; dsimp; omega
              have h2 := hπ_hi (β ⟨x.1, hx⟩)
              simp only [Equiv.Perm.mul_apply, h1, embed33, Equiv.coe_fn_mk, hge, ↓reduceDIte, hsub,
                hx, h2]
            · have h1 := hπ_inv_ge x hx
              have hlt : x.1 - 3 < 3 := by omega
              have h2 := hπ_lo (α ⟨x.1 - 3, hlt⟩)
              simp only [Equiv.Perm.mul_apply, h1, embed33, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
                hx, h2]
          constructor
          · rintro ⟨σ, hσ, rfl⟩
            rcases (hmem_dir σ).mp hσ with ⟨α, _, β, hβ, rfl⟩
            exact ⟨β, hH2C3 ▸ hβ, α, trivial, (hsw α β).symm⟩
          · rintro ⟨β, hβ, α, _, rfl⟩
            exact ⟨embed33 α β, (hmem_dir _).mpr ⟨α, hH1S3.symm ▸ trivial, β, hH2C3.symm ▸ hβ, rfl⟩, hsw α β⟩
        exact dominance_of_direct_C3_H2 ⊤ (Or.inr rfl) (conjSubgroup π H) hconj_eq ρ' hB
      · refine dominance_of_direct_S3_S3 H ?_ ρ hA
        intro τ
        rw [hmem_dir τ]
        exact ⟨fun ⟨α, _, β, _, h⟩ => ⟨α, β, h⟩, fun ⟨α, β, h⟩ => ⟨α, hH1S3.symm ▸ trivial, β, hH2S3.symm ▸ trivial, h⟩⟩
  · -- Proper subdirect product (`N1 < H1`): `(C_3, ⊥, C_3, ⊥)`, `(S_3, ⊥, S_3, ⊥)`, or `(S_3, C_3, S_3, C_3)`
    have hN1_dvd : Fintype.card N1 ∣ Fintype.card H1 := by
      have := Subgroup.card_dvd_of_le hN1_le
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    have hN2_dvd : Fintype.card N2 ∣ Fintype.card H2 := by
      have := Subgroup.card_dvd_of_le hN2_le
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    have hN1_lt : Fintype.card N1 < Fintype.card H1 := by
      have hle := Nat.le_of_dvd Fintype.card_pos hN1_dvd
      refine lt_of_le_of_ne hle fun heq => hdir ?_
      exact Subgroup.eq_of_le_of_card_ge hN1_le
        (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, heq])
    rcases hH1_cases with hH1C3 | hH1S3
    · -- `H1 = C_3`, so `|N1| = 1`, `|H| = |H2|`, `|H2| = 3 * |N2|`
      have hH1_3 : Fintype.card H1 = 3 := by
        rw [← Nat.card_eq_fintype_card, hH1C3, Nat.card_eq_fintype_card, hcardC3]
      have hN1_1 : Fintype.card N1 = 1 := by
        have hpos : 0 < Fintype.card N1 := Fintype.card_pos
        rw [hH1_3] at hN1_dvd hN1_lt
        interval_cases h : Fintype.card N1 <;> simp_all
      rcases hH2_cases with hH2C3 | hH2S3
      · -- `H1 = C_3, H2 = C_3, N1 = ⊥, N2 = ⊥` => `C_3^diag`!
        have hH2_3 : Fintype.card H2 = 3 := by
          rw [← Nat.card_eq_fintype_card, hH2C3, Nat.card_eq_fintype_card, hcardC3]
        have hN2_1 : Fintype.card N2 = 1 := by
          rw [hH1_3] at hH_eq1; rw [hN1_1, hH2_3] at hH_eq2; omega
        have hN2_bot : N2 = ⊥ := Subgroup.card_eq_one.mp (by rwa [Nat.card_eq_fintype_card])
        have hN1_bot : N1 = ⊥ := Subgroup.card_eq_one.mp (by rwa [Nat.card_eq_fintype_card])
        have huniq2 : ∀ {α β₁ β₂}, embed33 α β₁ ∈ H → embed33 α β₂ ∈ H → β₁ = β₂ := by
          intro α β₁ β₂ h1 h2
          have hmem : β₁ * β₂⁻¹ ∈ N2 := by
            change embed33 1 (β₁ * β₂⁻¹) ∈ H
            have he : embed33 1 (β₁ * β₂⁻¹) = embed33 α β₁ * (embed33 α β₂)⁻¹ := by
              rw [← embed33_inv, ← embed33_mul, mul_inv_cancel]
            rw [he]; exact H.mul_mem h1 (H.inv_mem h2)
          rw [hN2_bot, Subgroup.mem_bot] at hmem
          exact mul_inv_eq_one.mp hmem
        have huniq1 : ∀ {α₁ α₂ β}, embed33 α₁ β ∈ H → embed33 α₂ β ∈ H → α₁ = α₂ := by
          intro α₁ α₂ β h1 h2
          have hmem : α₁ * α₂⁻¹ ∈ N1 := by
            change embed33 (α₁ * α₂⁻¹) 1 ∈ H
            have he : embed33 (α₁ * α₂⁻¹) 1 = embed33 α₁ β * (embed33 α₂ β)⁻¹ := by
              rw [← embed33_inv, ← embed33_mul, mul_inv_cancel]
            rw [he]; exact H.mul_mem h1 (H.inv_mem h2)
          rw [hN1_bot, Subgroup.mem_bot] at hmem
          exact mul_inv_eq_one.mp hmem
        let φ : alternatingGroup (Fin 3) ≃* alternatingGroup (Fin 3) :=
          { toFun := fun α =>
              let hα : α.1 ∈ H1 := (SetLike.ext_iff.mp hH1C3 α.1).mpr α.2
              ⟨Classical.choose hα, (SetLike.ext_iff.mp hH2C3 _).mp ⟨α.1, Classical.choose_spec hα⟩⟩
            invFun := fun β =>
              let hβ : β.1 ∈ H2 := (SetLike.ext_iff.mp hH2C3 β.1).mpr β.2
              ⟨Classical.choose hβ, (SetLike.ext_iff.mp hH1C3 _).mp ⟨β.1, Classical.choose_spec hβ⟩⟩
            left_inv := fun α => by
              have hα : α.1 ∈ H1 := (SetLike.ext_iff.mp hH1C3 α.1).mpr α.2
              have hβ : Classical.choose hα ∈ H2 := ⟨α.1, Classical.choose_spec hα⟩
              exact Subtype.ext (huniq1 (Classical.choose_spec hβ) (Classical.choose_spec hα))
            right_inv := fun β => by
              have hβ : β.1 ∈ H2 := (SetLike.ext_iff.mp hH2C3 β.1).mpr β.2
              have hα : Classical.choose hβ ∈ H1 := ⟨β.1, Classical.choose_spec hβ⟩
              exact Subtype.ext (huniq2 (Classical.choose_spec hα) (Classical.choose_spec hβ))
            map_mul' := fun a b => by
              have ha : a.1 ∈ H1 := (SetLike.ext_iff.mp hH1C3 a.1).mpr a.2
              have hb : b.1 ∈ H1 := (SetLike.ext_iff.mp hH1C3 b.1).mpr b.2
              have hab : (a * b).1 ∈ H1 := (SetLike.ext_iff.mp hH1C3 (a * b).1).mpr (a * b).2
              apply Subtype.ext
              exact huniq2 (Classical.choose_spec hab) (by
                change embed33 (a.1 * b.1) (Classical.choose ha * Classical.choose hb) ∈ H
                rw [embed33_mul]; exact H.mul_mem (Classical.choose_spec ha) (Classical.choose_spec hb)) }
        refine dominance_of_subdirect_C3Diag φ H ?_ ρ hA
        intro τ
        constructor
        · intro hτ
          rcases hH τ hτ with ⟨α, β, rfl⟩
          have hα : α ∈ alternatingGroup (Fin 3) := (SetLike.ext_iff.mp hH1C3 α).mp ⟨β, hτ⟩
          refine ⟨⟨α, hα⟩, ?_⟩
          have hβeq : (φ ⟨α, hα⟩).1 = β :=
            huniq2 (Classical.choose_spec ((SetLike.ext_iff.mp hH1C3 α).mpr hα : α ∈ H1)) hτ
          rw [hβeq]
        · rintro ⟨α, rfl⟩
          exact Classical.choose_spec ((SetLike.ext_iff.mp hH1C3 α.1).mpr α.2 : α.1 ∈ H1)
      · -- `H1 = C_3, H2 = S_3` => `|N2| = 2`, impossible because `N2 ⊴ S_3`!
        exfalso
        have hH2_6 : Fintype.card H2 = 6 := by
          rw [← Nat.card_eq_fintype_card, hH2S3, Nat.card_eq_fintype_card, hcardS3]
        have hN2_2 : Fintype.card N2 = 2 := by
          rw [hH1_3] at hH_eq1; rw [hN1_1, hH2_6] at hH_eq2; omega
        exact s3_normal_card_ne_two N2 (fun g n hn => hN2_norm g (hH2S3.symm ▸ trivial) n hn) hN2_2
    · -- `H1 = S_3`: `N1 ⊴ S_3` with `|N1| < 6` and `|N1| ≠ 2` => `|N1| = 1` or `|N1| = 3`!
      have hH1_6 : Fintype.card H1 = 6 := by
        rw [← Nat.card_eq_fintype_card, hH1S3, Nat.card_eq_fintype_card, hcardS3]
      have hN1_ne2 : Fintype.card N1 ≠ 2 :=
        s3_normal_card_ne_two N1 (fun g n hn => hN1_norm g (hH1S3.symm ▸ trivial) n hn)
      have hN1_1_or_3 : Fintype.card N1 = 1 ∨ Fintype.card N1 = 3 := by
        have hpos : 0 < Fintype.card N1 := Fintype.card_pos
        rw [hH1_6] at hN1_dvd hN1_lt
        interval_cases h : Fintype.card N1 <;> simp_all
      rcases hN1_1_or_3 with hN1_1 | hN1_3
      · -- `|N1| = 1`: `6 * |N2| = |H2|`, so `H2 = S_3` and `|N2| = 1` => `S_3^diag` (up to `Inn(S_3)`)!
        have hH2_6 : Fintype.card H2 = 6 := by
          rcases hH2_cases with h | h
          · exfalso
            have h3 : Fintype.card H2 = 3 := by
              rw [← Nat.card_eq_fintype_card, h, Nat.card_eq_fintype_card, hcardC3]
            have hpos : 0 < Fintype.card N2 := Fintype.card_pos
            rw [hH1_6] at hH_eq1; rw [hN1_1, h3] at hH_eq2; omega
          · rw [← Nat.card_eq_fintype_card, h, Nat.card_eq_fintype_card, hcardS3]
        have hH2S3 : H2 = ⊤ := by
          rcases hH2_cases with h | h
          · exfalso
            have h3 : Fintype.card H2 = 3 := by
              rw [← Nat.card_eq_fintype_card, h, Nat.card_eq_fintype_card, hcardC3]
            omega
          · exact h
        have hN2_1 : Fintype.card N2 = 1 := by
          rw [hH1_6] at hH_eq1; rw [hN1_1, hH2_6] at hH_eq2; omega
        have hN1_bot : N1 = ⊥ := Subgroup.card_eq_one.mp (by rwa [Nat.card_eq_fintype_card])
        have hN2_bot : N2 = ⊥ := Subgroup.card_eq_one.mp (by rwa [Nat.card_eq_fintype_card])
        have huniq2 : ∀ {α β₁ β₂}, embed33 α β₁ ∈ H → embed33 α β₂ ∈ H → β₁ = β₂ := by
          intro α β₁ β₂ h1 h2
          have hmem : β₁ * β₂⁻¹ ∈ N2 := by
            change embed33 1 (β₁ * β₂⁻¹) ∈ H
            have he : embed33 1 (β₁ * β₂⁻¹) = embed33 α β₁ * (embed33 α β₂)⁻¹ := by
              rw [← embed33_inv, ← embed33_mul, mul_inv_cancel]
            rw [he]; exact H.mul_mem h1 (H.inv_mem h2)
          rw [hN2_bot, Subgroup.mem_bot] at hmem; exact mul_inv_eq_one.mp hmem
        have huniq1 : ∀ {α₁ α₂ β}, embed33 α₁ β ∈ H → embed33 α₂ β ∈ H → α₁ = α₂ := by
          intro α₁ α₂ β h1 h2
          have hmem : α₁ * α₂⁻¹ ∈ N1 := by
            change embed33 (α₁ * α₂⁻¹) 1 ∈ H
            have he : embed33 (α₁ * α₂⁻¹) 1 = embed33 α₁ β * (embed33 α₂ β)⁻¹ := by
              rw [← embed33_inv, ← embed33_mul, mul_inv_cancel]
            rw [he]; exact H.mul_mem h1 (H.inv_mem h2)
          rw [hN1_bot, Subgroup.mem_bot] at hmem; exact mul_inv_eq_one.mp hmem
        let φ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
          { toFun := fun α => Classical.choose (show α ∈ H1 from hH1S3.symm ▸ trivial)
            invFun := fun β => Classical.choose (show β ∈ H2 from hH2S3.symm ▸ trivial)
            left_inv := fun α => by
              have hα : α ∈ H1 := hH1S3.symm ▸ trivial
              have hβ : Classical.choose hα ∈ H2 := hH2S3.symm ▸ trivial
              exact huniq1 (Classical.choose_spec hβ) (Classical.choose_spec hα)
            right_inv := fun β => by
              have hβ : β ∈ H2 := hH2S3.symm ▸ trivial
              have hα : Classical.choose hβ ∈ H1 := hH1S3.symm ▸ trivial
              exact huniq2 (Classical.choose_spec hα) (Classical.choose_spec hβ)
            map_mul' := fun a b => by
              have ha : a ∈ H1 := hH1S3.symm ▸ trivial
              have hb : b ∈ H1 := hH1S3.symm ▸ trivial
              have hab : a * b ∈ H1 := hH1S3.symm ▸ trivial
              exact huniq2 (Classical.choose_spec hab) (by
                rw [embed33_mul]; exact H.mul_mem (Classical.choose_spec ha) (Classical.choose_spec hb)) }
        obtain ⟨γ, hγ⟩ := perm3_aut_inner φ
        let π : Equiv.Perm (Fin 6) := embed33 1 γ⁻¹
        refine dominance_of_conjSubgroup π H ?_ ρ hA
        intro ρ' _ B hB
        refine dominance_of_subdirect_S3Diag (conjSubgroup π H) ?_ ρ' hB
        intro τ
        constructor
        · rintro ⟨σ, hσ, rfl⟩
          rcases hH σ hσ with ⟨α, β, rfl⟩
          have hβ : β = φ α := huniq2 hσ (Classical.choose_spec (show α ∈ H1 from hH1S3.symm ▸ trivial))
          refine ⟨α, ?_⟩
          rw [hβ, hγ α]
          change embed33 α α = embed33 1 γ⁻¹ * embed33 α (γ * α * γ⁻¹) * (embed33 1 γ⁻¹)⁻¹
          rw [← embed33_inv, ← embed33_mul, ← embed33_mul]
          simp [mul_assoc]
        · rintro ⟨α, rfl⟩
          refine ⟨embed33 α (φ α), Classical.choose_spec (show α ∈ H1 from hH1S3.symm ▸ trivial), ?_⟩
          rw [hγ α]
          change embed33 1 γ⁻¹ * embed33 α (γ * α * γ⁻¹) * (embed33 1 γ⁻¹)⁻¹ = embed33 α α
          rw [← embed33_inv, ← embed33_mul, ← embed33_mul]
          simp [mul_assoc]
      · -- `|N1| = 3`: `6 * |N2| = 3 * |H2|`, so `H2 = S_3` (since `|H2| ∈ {3, 6}`, if `|H2|=3` then `2*|N2|=3` impossible!) and `|N2| = 3`, hence `H = s3x3Plus`!
        have hH2S3 : H2 = ⊤ := by
          rcases hH2_cases with h | h
          · exfalso
            have h3 : Fintype.card H2 = 3 := by
              rw [← Nat.card_eq_fintype_card, h, Nat.card_eq_fintype_card, hcardC3]
            rw [hH1_6] at hH_eq1; rw [hN1_3, h3] at hH_eq2; omega
          · exact h
        have hH2_6 : Fintype.card H2 = 6 := by
          rw [← Nat.card_eq_fintype_card, hH2S3, Nat.card_eq_fintype_card, hcardS3]
        have hN2_3 : Fintype.card N2 = 3 := by
          rw [hH1_6] at hH_eq1; rw [hN1_3, hH2_6] at hH_eq2; omega
        have hN1_eq_C3 : N1 = alternatingGroup (Fin 3) := by
          have hle : N1 ≤ alternatingGroup (Fin 3) := by
            intro σ hσ
            have hpow : (⟨σ, hσ⟩ : N1) ^ 3 = 1 :=
              (congrArg ((⟨σ, hσ⟩ : N1) ^ ·) hN1_3.symm).trans pow_card_eq_one
            have hσ3 : σ ^ 3 = 1 := by simpa using congr_arg Subtype.val hpow
            have hs : Equiv.Perm.sign σ ^ 3 = 1 := by
              rw [← map_pow, hσ3, map_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · exact h1
            · rw [hm1] at hs; exact absurd hs (by decide)
          exact Subgroup.eq_of_le_of_card_ge hle
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hN1_3, hcardC3])
        have hN2_eq_C3 : N2 = alternatingGroup (Fin 3) := by
          have hle : N2 ≤ alternatingGroup (Fin 3) := by
            intro σ hσ
            have hpow : (⟨σ, hσ⟩ : N2) ^ 3 = 1 :=
              (congrArg ((⟨σ, hσ⟩ : N2) ^ ·) hN2_3.symm).trans pow_card_eq_one
            have hσ3 : σ ^ 3 = 1 := by simpa using congr_arg Subtype.val hpow
            have hs : Equiv.Perm.sign σ ^ 3 = 1 := by
              rw [← map_pow, hσ3, map_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · exact h1
            · rw [hm1] at hs; exact absurd hs (by decide)
          exact Subgroup.eq_of_le_of_card_ge hle
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hN2_3, hcardC3])
        have hH_le : H ≤ s3x3Plus := by
          intro τ hτ
          rcases hH τ hτ with ⟨α, β, rfl⟩
          refine ⟨α, β, ?_, rfl⟩
          have hiff : α ∈ alternatingGroup (Fin 3) ↔ β ∈ alternatingGroup (Fin 3) := by
            conv_lhs => rw [← hN1_eq_C3]
            conv_rhs => rw [← hN2_eq_C3]
            constructor
            · intro hα
              change embed33 1 β ∈ H
              have : embed33 1 β = (embed33 α 1)⁻¹ * embed33 α β := by
                rw [← embed33_inv, ← embed33_mul, inv_mul_cancel, inv_one, one_mul]
              rw [this]; exact H.mul_mem (H.inv_mem hα) hτ
            · intro hβ
              change embed33 α 1 ∈ H
              have : embed33 α 1 = embed33 α β * (embed33 1 β)⁻¹ := by
                rw [← embed33_inv, ← embed33_mul, inv_one, mul_one, mul_inv_cancel]
              rw [this]; exact H.mul_mem hτ (H.inv_mem hβ)
          rcases Int.units_eq_one_or (Equiv.Perm.sign α) with h1 | h1 <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign β) with h2 | h2
          · exact h1.trans h2.symm
          · exfalso; have hb : Equiv.Perm.sign β = 1 := hiff.mp h1; rw [hb] at h2; exact absurd h2 (by decide)
          · exfalso; have ha : Equiv.Perm.sign α = 1 := hiff.mpr h2; rw [ha] at h1; exact absurd h1 (by decide)
          · exact h1.trans h2.symm
        have hH_eq : H = s3x3Plus :=
          Subgroup.eq_of_le_of_card_ge hH_le
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hH_eq1, hN2_3, hH1_6, card_s3x3Plus])
        exact dominance_of_eq hH_eq ρ fun ρ' _ => dominance_of_s3x3Plus ρ' hA

/-! ## 7. Main Intransitive Theorem (`order6_intransitive_dominance`) -/

/-- **Complete Intransitive Subgroup Permanental Dominance for `S_6` (All 40 Classes, 207 Irreps):**
For EVERY intransitive subgroup `H : Subgroup (Equiv.Perm (Fin 6))`, EVERY finite-dimensional
irreducible complex representation `ρ : Representation ℂ H V`, and EVERY `6 × 6` Hermitian PSD
matrix `A`, `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. -/
theorem order6_intransitive_dominance
    (H : Subgroup (Equiv.Perm (Fin 6)))
    (hintrans : ¬ ∀ i j : Fin 6, ∃ σ ∈ H, σ i = j)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  by_cases hfix : ∃ i : Fin 6, ∀ σ ∈ H, σ i = i
  · -- Case 1: Fixed point (`H ≤ S_1 × S_5`, 19 classes)
    rcases hfix with ⟨i, hi⟩
    let π : Equiv.Perm (Fin 6) := Equiv.swap 0 i
    refine dominance_of_conjSubgroup π H ?_ ρ hA
    intro ρ' _ B hB
    refine dominance_of_fixes_zero_6 (conjSubgroup π H) ?_ ρ' hB
    rintro τ ⟨σ, hσ, rfl⟩
    simp [π, hi σ hσ]
  · -- No fixed point: pick an orbit `O` of size `2, 3, or 4`
    push Not at hfix hintrans
    rcases hintrans with ⟨i0, j0, hij0⟩
    let O : Finset (Fin 6) := Finset.univ.filter fun y => ∃ σ ∈ H, σ i0 = y
    have hi0_mem : i0 ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, H.one_mem, rfl⟩⟩
    have hj0_nmem : j0 ∉ O := fun h => by
      rcases (Finset.mem_filter.mp h).2 with ⟨σ, hσ, heq⟩; exact hij0 σ hσ heq
    have hO_inv : ∀ σ ∈ H, ∀ y ∈ O, σ y ∈ O := by
      intro σ hσ y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨τ, hτ, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ * τ, H.mul_mem hσ hτ, rfl⟩⟩
    have hO_gt1 : 1 < O.card := by
      rcases hfix i0 with ⟨σ, hσ, hne⟩
      have hsub : ({i0, σ i0} : Finset (Fin 6)) ⊆ O := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hi0_mem
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, hσ, rfl⟩⟩
      have h2 : ({i0, σ i0} : Finset (Fin 6)).card = 2 := Finset.card_pair hne.symm
      have := Finset.card_le_card hsub; omega
    have hO_lt6 : O.card < 6 := by
      have hlt : O ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hj0_nmem (h ▸ Finset.mem_univ j0)
      simpa using Finset.card_lt_card hlt
    have hO_ne5 : O.card ≠ 5 := by
      intro h5
      have hc1 : (Finset.univ \ O).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
        simp [h5] at hadd; omega
      rcases Finset.card_eq_one.mp hc1 with ⟨z, hz⟩
      rcases hfix z with ⟨σ, hσ, hne⟩
      have hz_nmem : z ∉ O := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).2
      have hσz_nmem : σ z ∉ O := fun h => by
        have := hO_inv σ⁻¹ (H.inv_mem hσ) (σ z) h
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this; exact hz_nmem this
      have hσz_mem : σ z ∈ ({z} : Finset (Fin 6)) := by
        rw [← hz, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hσz_nmem⟩
      exact hne (Finset.mem_singleton.mp hσz_mem)
    by_cases hO3 : O.card = 3
    · -- Case 3: Invariant 3-set `O` (`H ≤ S_3 × S_3`, 3 direct + 3 subdirect classes)
      have hcard_O : Fintype.card {x : Fin 6 // x ∈ O} = Fintype.card {x : Fin 6 // x.1 < 3} := by
        have h3 : (Finset.univ.filter fun x : Fin 6 => x.1 < 3).card = 3 := by decide
        rw [Fintype.card_coe, hO3, Fintype.card_subtype, h3]
      have hcard_Oc : Fintype.card {x : Fin 6 // x ∉ O} = Fintype.card {x : Fin 6 // ¬ (x.1 < 3)} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_O]
      let e1 : {x : Fin 6 // x.1 < 3} ≃ {x : Fin 6 // x ∈ O} := (Fintype.equivOfCardEq hcard_O).symm
      let e2 : {x : Fin 6 // ¬ (x.1 < 3)} ≃ {x : Fin 6 // x ∉ O} := (Fintype.equivOfCardEq hcard_Oc).symm
      let π : Equiv.Perm (Fin 6) :=
        (Equiv.sumCompl (fun x : Fin 6 => x.1 < 3)).symm.trans
          ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ O)))
      have hπ_iff : ∀ x : Fin 6, x.1 < 3 ↔ π x ∈ O := by
        intro x
        by_cases h : x.1 < 3
        · simp only [h, true_iff, π, Equiv.trans_apply]
          have hsym : (Equiv.sumCompl (fun y : Fin 6 => y.1 < 3)).symm x = Sum.inl ⟨x, h⟩ := by
            apply (Equiv.sumCompl _).injective; simp
          rw [hsym]; exact (e1 ⟨x, h⟩).2
        · simp only [h, false_iff, π, Equiv.trans_apply]
          have hsym : (Equiv.sumCompl (fun y : Fin 6 => y.1 < 3)).symm x = Sum.inr ⟨x, h⟩ := by
            apply (Equiv.sumCompl _).injective; simp
          rw [hsym]; exact (e2 ⟨x, h⟩).2
      refine dominance_of_conjSubgroup π⁻¹ H ?_ ρ hA
      intro ρ' _ B hB
      let H' := conjSubgroup π⁻¹ H
      have hH'_nofix : ∀ i : Fin 6, ∃ τ ∈ H', τ i ≠ i := by
        intro i; rcases hfix (π i) with ⟨σ, hσ, hne⟩
        refine ⟨π⁻¹ * σ * π⁻¹⁻¹, ⟨σ, hσ, rfl⟩, fun heq => hne ?_⟩
        simpa [Equiv.Perm.mul_apply] using congr_arg π heq
      have hH'_le : ∀ τ ∈ H', ∃ α β : Equiv.Perm (Fin 3), embed33 α β = τ := by
        rintro τ ⟨σ, hσ, rfl⟩
        let τ0 : Equiv.Perm (Fin 6) := π⁻¹ * σ * π⁻¹⁻¹
        have hpres : ∀ x : Fin 6, (τ0 x).1 < 3 ↔ x.1 < 3 := by
          intro x
          rw [hπ_iff (τ0 x), hπ_iff x]
          have hval : π (τ0 x) = σ (π x) := by simp [τ0, Equiv.Perm.mul_apply]
          rw [hval]
          exact ⟨fun h => by
            have := hO_inv σ⁻¹ (H.inv_mem hσ) (σ (π x)) h
            rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this, hO_inv σ hσ (π x)⟩
        have hpres_inv : ∀ x : Fin 6, (τ0⁻¹ x).1 < 3 ↔ x.1 < 3 := fun x => by
          have := (hpres (τ0⁻¹ x)).symm
          rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        let α : Equiv.Perm (Fin 3) :=
          { toFun := fun i => ⟨(τ0 ⟨i.1, by omega⟩).1, (hpres ⟨i.1, by omega⟩).mpr i.2⟩
            invFun := fun i => ⟨(τ0⁻¹ ⟨i.1, by omega⟩).1, (hpres_inv ⟨i.1, by omega⟩).mpr i.2⟩
            left_inv := fun i => by
              apply Fin.ext; dsimp
              exact congr_arg (Fin.val : Fin 6 → ℕ) (Equiv.symm_apply_apply τ0 ⟨i.1, by omega⟩)
            right_inv := fun i => by
              apply Fin.ext; dsimp
              exact congr_arg (Fin.val : Fin 6 → ℕ) (Equiv.apply_symm_apply τ0 ⟨i.1, by omega⟩) }
        let β : Equiv.Perm (Fin 3) :=
          { toFun := fun i => ⟨(τ0 ⟨i.1 + 3, by omega⟩).1 - 3, by
              have h := mt (hpres ⟨i.1 + 3, by omega⟩).mp (by dsimp; omega); omega⟩
            invFun := fun i => ⟨(τ0⁻¹ ⟨i.1 + 3, by omega⟩).1 - 3, by
              have h := mt (hpres_inv ⟨i.1 + 3, by omega⟩).mp (by dsimp; omega); omega⟩
            left_inv := fun i => by
              apply Fin.ext; dsimp
              have h := mt (hpres ⟨i.1 + 3, by omega⟩).mp (by dsimp; omega)
              have hsub : (⟨(τ0 ⟨i.1 + 3, by omega⟩).1 - 3 + 3, by omega⟩ : Fin 6) = τ0 ⟨i.1 + 3, by omega⟩ := by
                ext; dsimp; omega
              rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun i => by
              apply Fin.ext; dsimp
              have h := mt (hpres_inv ⟨i.1 + 3, by omega⟩).mp (by dsimp; omega)
              have hsub : (⟨(τ0.symm ⟨i.1 + 3, by omega⟩).1 - 3 + 3, by omega⟩ : Fin 6) = τ0.symm ⟨i.1 + 3, by omega⟩ := by
                ext; dsimp
                change ¬ (τ0.symm ⟨i.1 + 3, by omega⟩).1 < 3 at h
                omega
              rw [hsub, Equiv.apply_symm_apply]; dsimp; omega }
        refine ⟨α, β, ?_⟩
        ext x
        by_cases hx : x.1 < 3
        · simp only [embed33, Equiv.coe_fn_mk, hx, ↓reduceDIte, α]
          rfl
        · simp only [embed33, Equiv.coe_fn_mk, hx, ↓reduceDIte, β]
          have h1 : (⟨x.1 - 3 + 3, by omega⟩ : Fin 6) = x := by ext; dsimp; omega
          have h2 := mt (hpres x).mp hx
          change (τ0 ⟨x.1 - 3 + 3, by omega⟩).1 - 3 + 3 = (τ0 x).1
          rw [h1]; omega
      exact dominance_of_le_S3xS3_nofix H' hH'_nofix hH'_le ρ' hB
    · -- Case 2: `O.card ∈ {2, 4}` => invariant 2-set `P` (`H ≤ S_2 × S_4`)
      let P : Finset (Fin 6) := if O.card = 2 then O else Finset.univ \ O
      have hP_card : P.card = 2 := by
        dsimp only [P]; split_ifs with h2
        · exact h2
        · have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
          simp at hadd; omega
      have hP_inv : ∀ σ ∈ H, ∀ y ∈ P, σ y ∈ P := by
        intro σ hσ y hy
        dsimp only [P] at hy ⊢; split_ifs at hy ⊢ with h2
        · exact hO_inv σ hσ y hy
        · rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨Finset.mem_univ _, fun h => hy.2 ?_⟩
          have := hO_inv σ⁻¹ (H.inv_mem hσ) (σ y) h
          rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
      have hcard_P : Fintype.card {x : Fin 6 // x ∈ P} = Fintype.card {x : Fin 6 // x.1 < 2} := by
        have h2 : (Finset.univ.filter fun x : Fin 6 => x.1 < 2).card = 2 := by decide
        rw [Fintype.card_coe, hP_card, Fintype.card_subtype, h2]
      have hcard_Pc : Fintype.card {x : Fin 6 // x ∉ P} = Fintype.card {x : Fin 6 // ¬ (x.1 < 2)} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_P]
      let e1 : {x : Fin 6 // x.1 < 2} ≃ {x : Fin 6 // x ∈ P} := (Fintype.equivOfCardEq hcard_P).symm
      let e2 : {x : Fin 6 // ¬ (x.1 < 2)} ≃ {x : Fin 6 // x ∉ P} := (Fintype.equivOfCardEq hcard_Pc).symm
      let π : Equiv.Perm (Fin 6) :=
        (Equiv.sumCompl (fun x : Fin 6 => x.1 < 2)).symm.trans
          ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ P)))
      have hπ_iff : ∀ x : Fin 6, x.1 < 2 ↔ π x ∈ P := by
        intro x
        by_cases h : x.1 < 2
        · simp only [h, true_iff, π, Equiv.trans_apply]
          have hsym : (Equiv.sumCompl (fun y : Fin 6 => y.1 < 2)).symm x = Sum.inl ⟨x, h⟩ := by
            apply (Equiv.sumCompl _).injective; simp
          rw [hsym]; exact (e1 ⟨x, h⟩).2
        · simp only [h, false_iff, π, Equiv.trans_apply]
          have hsym : (Equiv.sumCompl (fun y : Fin 6 => y.1 < 2)).symm x = Sum.inr ⟨x, h⟩ := by
            apply (Equiv.sumCompl _).injective; simp
          rw [hsym]; exact (e2 ⟨x, h⟩).2
      refine dominance_of_conjSubgroup π⁻¹ H ?_ ρ hA
      intro ρ' _ B hB
      refine dominance_of_le_S2xS4 (conjSubgroup π⁻¹ H) ?_ ρ' hB
      rintro τ ⟨σ, hσ, rfl⟩
      let τ0 : Equiv.Perm (Fin 6) := π⁻¹ * σ * π⁻¹⁻¹
      have hpres : ∀ x : Fin 6, (τ0 x).1 < 2 ↔ x.1 < 2 := by
        intro x
        rw [hπ_iff (τ0 x), hπ_iff x]
        have hval : π (τ0 x) = σ (π x) := by simp [τ0, Equiv.Perm.mul_apply]
        rw [hval]
        exact ⟨fun h => by
          have := hP_inv σ⁻¹ (H.inv_mem hσ) (σ (π x)) h
          rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this, hP_inv σ hσ (π x)⟩
      have hpres_inv : ∀ x : Fin 6, (τ0⁻¹ x).1 < 2 ↔ x.1 < 2 := fun x => by
        have := (hpres (τ0⁻¹ x)).symm
        rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      let α : Equiv.Perm (Fin 2) :=
        { toFun := fun i => ⟨(τ0 ⟨i.1, by omega⟩).1, (hpres ⟨i.1, by omega⟩).mpr i.2⟩
          invFun := fun i => ⟨(τ0⁻¹ ⟨i.1, by omega⟩).1, (hpres_inv ⟨i.1, by omega⟩).mpr i.2⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp
            exact congr_arg (Fin.val : Fin 6 → ℕ) (Equiv.symm_apply_apply τ0 ⟨i.1, by omega⟩)
          right_inv := fun i => by
            apply Fin.ext; dsimp
            exact congr_arg (Fin.val : Fin 6 → ℕ) (Equiv.apply_symm_apply τ0 ⟨i.1, by omega⟩) }
      let β : Equiv.Perm (Fin 4) :=
        { toFun := fun i => ⟨(τ0 ⟨i.1 + 2, by omega⟩).1 - 2, by
            have h := mt (hpres ⟨i.1 + 2, by omega⟩).mp (by dsimp; omega); omega⟩
          invFun := fun i => ⟨(τ0⁻¹ ⟨i.1 + 2, by omega⟩).1 - 2, by
            have h := mt (hpres_inv ⟨i.1 + 2, by omega⟩).mp (by dsimp; omega); omega⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp
            have h := mt (hpres ⟨i.1 + 2, by omega⟩).mp (by dsimp; omega)
            have hsub : (⟨(τ0 ⟨i.1 + 2, by omega⟩).1 - 2 + 2, by omega⟩ : Fin 6) = τ0 ⟨i.1 + 2, by omega⟩ := by
              ext; dsimp; omega
            rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
          right_inv := fun i => by
            apply Fin.ext; dsimp
            have h := mt (hpres_inv ⟨i.1 + 2, by omega⟩).mp (by dsimp; omega)
            have hsub : (⟨(τ0.symm ⟨i.1 + 2, by omega⟩).1 - 2 + 2, by omega⟩ : Fin 6) = τ0.symm ⟨i.1 + 2, by omega⟩ := by
              ext; dsimp
              change ¬ (τ0.symm ⟨i.1 + 2, by omega⟩).1 < 2 at h
              omega
            rw [hsub, Equiv.apply_symm_apply]; dsimp; omega }
      refine ⟨α, β, ?_⟩
      ext x
      by_cases hx : x.1 < 2
      · simp only [embed24, Equiv.coe_fn_mk, hx, ↓reduceDIte, α]
        rfl
      · simp only [embed24, Equiv.coe_fn_mk, hx, ↓reduceDIte, β]
        have h1 : (⟨x.1 - 2 + 2, by omega⟩ : Fin 6) = x := by ext; dsimp; omega
        have h2 := mt (hpres x).mp hx
        change (τ0 ⟨x.1 - 2 + 2, by omega⟩).1 - 2 + 2 = (τ0 x).1
        rw [h1]; omega

end LiebOrder6
