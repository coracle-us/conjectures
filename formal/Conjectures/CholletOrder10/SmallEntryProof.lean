import Conjectures.CholletOrder10.AnalyticBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.GroupTheory.OrderOfElement

/-!
# Single-Border Induction (`n ≤ 6`), Unified `r = 1` Edge Case (`n = 7..10`),
# and Small Off-Diagonal Entry Regimes (`n = 8, 9, 10`)

This module proves over Mathlib `Matrix.PosSemidef`, `Matrix.permanent`, and `Matrix.hadamard`:
1. **Single-border sector identity** (`extendUnitCol_sector_sum`) and **Single-border induction**
   (`chollet_corr_le_6`) proving `per(A ⊙ Aᵀ).re ≤ per(A).re²` for all correlation matrices
   of order `n ≤ 6`.
2. **Unified `r = 1` edge case** (`chollet_corr_r1_step`) proving `per(A ⊙ Aᵀ).re ≤ per(A).re²`
   whenever `A` is a `(q + 2) × (q + 2)` correlation matrix (`q ≤ 8`, assuming `Chollet(q)`)
   with `A ⟨q, _⟩ ⟨q + 1, _⟩ = 1`.
3. **Small-entry matching-averaged Lieb bounds** (`chollet_small_n8` on `[0, 7/20]`,
   `chollet_small_n9` on `[0, 8/25]`).
4. **Order `n = 10` triangle-packing Lieb + cycle-deletion Frobenius–Okumura bound**
   (`chollet_small_n10` on `[0, 9/25]`).
-/

namespace CholletOrder10.SmallEntryProof

open Matrix Finset BigOperators CholletOrder10 CholletOrder10.AnalyticBase
open scoped Matrix ComplexOrder MatrixOrder

/-! ### Part 1: Single-Border Gram Sector Lemma (`n = 1..6` and `r = 1` for `n = 7..10`) -/

/-- Count of coordinates where `f : Fin n → m ⊕ Unit` takes the distinguished value `Sum.inr ()`. -/
def countInr {m : Type*} [DecidableEq m] {n : ℕ} (f : Fin n → m ⊕ Unit) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f i = Sum.inr ()).card

/-- Appending the unit basis column `e₁ = (0, …, 0, 1)ᵀ` to `U : Matrix (m ⊕ Unit) (Fin n) ℂ`. -/
def extendUnitCol {m : Type*} {n : ℕ} (U : Matrix (m ⊕ Unit) (Fin n) ℂ) :
    Matrix (m ⊕ Unit) (Fin (n + 1)) ℂ :=
  Matrix.of fun k j =>
    if h : j.1 < n then U k ⟨j.1, h⟩
    else match k with
      | Sum.inl _ => 0
      | Sum.inr () => 1

lemma gramSymSum_comp_perm {m r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℂ) (f : r → m) (π : Equiv.Perm r) :
    gramSymSum U (fun i => f (π i)) = gramSymSum U f := by
  rw [gramSymSum, gramSymSum]
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun _ => rfl)

/-- Permuting `Fin (n + 1)` by fixing `Fin.last n` and applying `σ` on `Fin n`. -/
private def extendLastPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun j := if h : j.1 < n then (σ ⟨j.1, h⟩).castSucc else Fin.last n
  invFun j := if h : j.1 < n then (σ.symm ⟨j.1, h⟩).castSucc else Fin.last n
  left_inv j := by
    by_cases h : j.1 < n
    · simp [h]
    · have hj : j = Fin.last n := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      simp [hj]
  right_inv j := by
    by_cases h : j.1 < n
    · simp [h]
    · have hj : j = Fin.last n := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      simp [hj]

private lemma extendLastPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLastPerm σ i.castSucc = (σ i).castSucc := by
  simp [extendLastPerm, i.2]

private lemma extendLastPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendLastPerm σ (Fin.last n) = Fin.last n := by
  simp [extendLastPerm]

/-- Restriction of a permutation of `Fin (n + 1)` fixing `Fin.last n` to `Fin n`. -/
private def restrictLastPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) :=
  have hlt : ∀ i : Fin n, (τ i.castSucc).1 < n := fun i => by
    have hne : τ i.castSucc ≠ Fin.last n := fun hc =>
      Fin.castSucc_ne_last i (τ.injective (hc.trans hfix.symm))
    have := (τ i.castSucc).2
    have hval : (τ i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
    omega
  have hlt_symm : ∀ i : Fin n, (τ.symm i.castSucc).1 < n := fun i => by
    have hne : τ.symm i.castSucc ≠ Fin.last n := fun hc => by
      have := congr_arg τ hc
      rw [Equiv.apply_symm_apply, hfix] at this
      exact Fin.castSucc_ne_last i this
    have := (τ.symm i.castSucc).2
    have hval : (τ.symm i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
    omega
  { toFun := fun i => ⟨(τ i.castSucc).1, hlt i⟩
    invFun := fun i => ⟨(τ.symm i.castSucc).1, hlt_symm i⟩
    left_inv := fun i => by ext; simp
    right_inv := fun i => by ext; simp }

private lemma restrictLastPerm_castSucc {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) (i : Fin n) :
    (restrictLastPerm τ hfix i).castSucc = τ i.castSucc :=
  Fin.ext rfl

/-- Decomposition `Perm (Fin (n + 1)) ≃ Fin (n + 1) × Perm (Fin n)` via `y = τ (Fin.last n)`. -/
private def permLastEquiv (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun τ :=
    let y := τ (Fin.last n)
    let τ' := τ.trans (Equiv.swap y (Fin.last n))
    (y, restrictLastPerm τ' (by simp [τ', y]))
  invFun p := (extendLastPerm p.2).trans (Equiv.swap (Fin.last n) p.1)
  left_inv τ := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x = Fin.last n
    · subst hx
      simp [extendLastPerm_last]
    · have hxlt : x.1 < n := by
        have := x.2; have hne : x.1 ≠ n := fun hv => hx (Fin.ext hv); omega
      let i : Fin n := ⟨x.1, hxlt⟩
      have hxi : i.castSucc = x := Fin.ext rfl
      rw [← hxi]
      dsimp only
      rw [Equiv.trans_apply, extendLastPerm_castSucc, restrictLastPerm_castSucc,
        Equiv.trans_apply, Equiv.swap_comm (Fin.last n) (τ (Fin.last n)), Equiv.swap_apply_self]
  right_inv := by
    rintro ⟨y, σ⟩
    have hy : ((extendLastPerm σ).trans (Equiv.swap (Fin.last n) y)) (Fin.last n) = y := by
      simp [extendLastPerm_last]
    refine Prod.ext hy ?_
    refine Equiv.ext fun i => Fin.castSucc_injective n ?_
    dsimp only
    rw [restrictLastPerm_castSucc, Equiv.trans_apply, hy, Equiv.trans_apply,
      extendLastPerm_castSucc, Equiv.swap_comm y (Fin.last n), Equiv.swap_apply_self]

/-- Exact amplitude identity when appending a unit basis column `e₁`:
for any `y` with `f y = Sum.inr ()`,
`gramSymSum (extendUnitCol U) f = countInr f * gramSymSum U (fun i => f (swap (last n) y i.castSucc))`. -/
lemma gramSymSum_extendUnitCol {m : Type*} [DecidableEq m] {n : ℕ}
    (U : Matrix (m ⊕ Unit) (Fin n) ℂ) (f : Fin (n + 1) → m ⊕ Unit) :
    (countInr f = 0 → gramSymSum (extendUnitCol U) f = 0) ∧
    ∀ y : Fin (n + 1), f y = Sum.inr () →
      gramSymSum (extendUnitCol U) f =
        (countInr f : ℂ) * gramSymSum U (fun i => f (Equiv.swap (Fin.last n) y i.castSucc)) := by
  have hsplit :
      gramSymSum (extendUnitCol U) f =
        ∑ z : Fin (n + 1),
          (match f z with | Sum.inl _ => (0 : ℂ) | Sum.inr () => 1) *
          gramSymSum U (fun i => f (Equiv.swap (Fin.last n) z i.castSucc)) := by
    rw [gramSymSum, Fintype.sum_equiv (permLastEquiv n) _ (fun p =>
      ∏ j : Fin (n + 1), extendUnitCol U (f (((permLastEquiv n).symm p) j)) j) (fun τ => by
        simp [(permLastEquiv n).symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gramSymSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp only [permLastEquiv, Equiv.coe_fn_symm_mk, Equiv.trans_apply, extendLastPerm_last,
        Equiv.swap_apply_left, extendUnitCol, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [permLastEquiv, Equiv.coe_fn_symm_mk, Equiv.trans_apply, extendLastPerm_castSucc,
        extendUnitCol, Matrix.of_apply, Fin.val_castSucc, dif_pos i.2]
  have hfilter :
      gramSymSum (extendUnitCol U) f =
        ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) => f z = Sum.inr ()),
          gramSymSum U (fun i => f (Equiv.swap (Fin.last n) z i.castSucc)) := by
    rw [hsplit, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases hfz : f z with
    | inl a => simp
    | inr u => cases u; simp
  constructor
  · intro h0
    rw [hfilter, Finset.card_eq_zero.mp h0, Finset.sum_empty]
  · intro y hy
    rw [hfilter]
    have hconst : ∀ z ∈ Finset.univ.filter (fun z : Fin (n + 1) => f z = Sum.inr ()),
        gramSymSum U (fun i => f (Equiv.swap (Fin.last n) z i.castSucc)) =
        gramSymSum U (fun i => f (Equiv.swap (Fin.last n) y i.castSucc)) := by
      intro z hz
      have hfz : f z = Sum.inr () := (Finset.mem_filter.mp hz).2
      let φ : Equiv.Perm (Fin (n + 1)) :=
        ((Equiv.swap (Fin.last n) y).trans (Equiv.swap y z)).trans (Equiv.swap (Fin.last n) z)
      have hfix : φ (Fin.last n) = Fin.last n := by
        simp [φ]
      let π : Equiv.Perm (Fin n) := restrictLastPerm φ hfix
      have hcomp : (fun i : Fin n => f (Equiv.swap (Fin.last n) z (π i).castSucc)) =
          (fun i : Fin n => f (Equiv.swap (Fin.last n) y i.castSucc)) := by
        funext i
        have hcast : (π i).castSucc = φ i.castSucc := by
          ext; rfl
        rw [hcast]
        have hstep : Equiv.swap (Fin.last n) z (φ i.castSucc) =
            Equiv.swap y z (Equiv.swap (Fin.last n) y i.castSucc) := by
          simp [φ]
        rw [hstep]
        have hfs : ∀ x : Fin (n + 1), f (Equiv.swap y z x) = f x := fun x => by
          by_cases hxy : x = y
          · subst hxy; simp [hy, hfz]
          · by_cases hxz : x = z
            · subst hxz; simp [hy, hfz]
            · simp [Equiv.swap_apply_of_ne_of_ne hxy hxz]
        exact hfs _
      rw [← gramSymSum_comp_perm U _ π, hcomp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rfl

/-- Master sector-sum identity when appending a unit column `e₁`:
sector `K + 1` of `extendUnitCol U` equals `(K + 1)` times sector `K` of `U`!
Applying once proves single-border (`n = 1..6`); applying twice proves `r = 1` (`n = 7..10`)! -/
theorem extendUnitCol_sector_sum {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (U : Matrix (m ⊕ Unit) (Fin n) ℂ) (K : ℕ) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → m ⊕ Unit => countInr f = K + 1),
      Complex.normSq (gramSymSum (extendUnitCol U) f)) /
        (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) =
    ((K + 1 : ℕ) : ℝ) *
      ((∑ g ∈ Finset.univ.filter (fun g : Fin n → m ⊕ Unit => countInr g = K),
        Complex.normSq (gramSymSum U g)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  let S₁ := Finset.univ.filter (fun f : Fin (n + 1) → m ⊕ Unit => countInr f = K + 1)
  let S₀ := Finset.univ.filter (fun g : Fin n → m ⊕ Unit => countInr g = K)
  let P₁ := S₁.sigma (fun f => Finset.univ.filter (fun y : Fin (n + 1) => f y = Sum.inr ()))
  -- Count over `P₁` in two ways!
  have hlhs :
      ∑ p ∈ P₁, Complex.normSq (gramSymSum (extendUnitCol U) p.1) =
        ((K + 1 : ℕ) : ℝ) * ∑ f ∈ S₁, Complex.normSq (gramSymSum (extendUnitCol U) f) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hcnt : countInr f = K + 1 := (Finset.mem_filter.mp hf).2
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    exact congr_arg (· * _) (congr_arg Nat.cast hcnt)
  let insertAt (y : Fin (n + 1)) (g : Fin n → m ⊕ Unit) : Fin (n + 1) → m ⊕ Unit :=
    fun x =>
      let w := Equiv.swap (Fin.last n) y x
      if h : w.1 < n then g ⟨w.1, h⟩ else Sum.inr ()
  have hinsert_at_y : ∀ y g, insertAt y g y = Sum.inr () := fun y g => by
    simp [insertAt]
  have hinsert_drop : ∀ y g i, insertAt y g (Equiv.swap (Fin.last n) y i.castSucc) = g i :=
    fun y g i => by simp [insertAt, i.2]
  have hinsert_cnt : ∀ y g, countInr (insertAt y g) = countInr g + 1 := fun y g => by
    simp only [countInr]
    have hbij : (Finset.univ.filter fun x : Fin (n + 1) => insertAt y g x = Sum.inr ()).card =
        (Finset.univ.filter fun w : Fin (n + 1) =>
          (if h : w.1 < n then g ⟨w.1, h⟩ else Sum.inr ()) = Sum.inr ()).card := by
      refine Finset.card_bij (fun x _ => Equiv.swap (Fin.last n) y x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertAt] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h; exact (Equiv.swap (Fin.last n) y).injective h
      · intro w hw
        refine ⟨Equiv.swap (Fin.last n) y w, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertAt] at hw ⊢
        simpa using hw
    rw [hbij]
    have hsplit_fin :
        (Finset.univ.filter fun w : Fin (n + 1) =>
          (if h : w.1 < n then g ⟨w.1, h⟩ else Sum.inr ()) = Sum.inr ()) =
        insert (Fin.last n)
          ((Finset.univ.filter fun i : Fin n => g i = Sum.inr ()).map Fin.castSuccEmb) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      by_cases hw : w.1 < n
      · have hne : w ≠ Fin.last n := fun hc => by rw [hc] at hw; simp at hw
        simp only [dif_pos hw, hne, false_or]
        constructor
        · intro h; exact ⟨⟨w.1, hw⟩, h, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      · have hlast : w = Fin.last n := Fin.ext (by have := w.2; simp only [Fin.val_last]; omega)
        simp [hlast]
    rw [hsplit_fin, Finset.card_insert_of_notMem, Finset.card_map]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply,
      not_exists, not_and]
    intro i _ h; exact Fin.castSucc_ne_last i h
  have hrhs :
      ∑ p ∈ P₁, Complex.normSq (gramSymSum (extendUnitCol U) p.1) =
        ((n + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) ^ 2 *
          ∑ g ∈ S₀, Complex.normSq (gramSymSum U g)) := by
    have hbij :
        ∑ p ∈ P₁, Complex.normSq (gramSymSum (extendUnitCol U) p.1) =
        ∑ q ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ S₀,
          (((K + 1 : ℕ) : ℝ) ^ 2 * Complex.normSq (gramSymSum U q.2)) := by
      refine Finset.sum_bij
        (fun p _ => (p.2, fun i : Fin n => p.1 (Equiv.swap (Fin.last n) p.2 i.castSucc)))
        ?_ ?_ ?_ ?_
      · rintro ⟨f, y⟩ hp
        simp only [P₁, S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, S₀, Finset.mem_filter]
        have hrec : insertAt y (fun i : Fin n => f (Equiv.swap (Fin.last n) y i.castSucc)) = f := by
          funext x
          by_cases hxy : x = y
          · subst hxy; simp [insertAt, hp.2]
          · have hw : (Equiv.swap (Fin.last n) y x).1 < n := by
              have hne : Equiv.swap (Fin.last n) y x ≠ Fin.last n := fun hc => by
                have := (Equiv.swap (Fin.last n) y).injective
                  (hc.trans (Equiv.swap_apply_right (Fin.last n) y).symm)
                exact hxy this
              have := (Equiv.swap (Fin.last n) y x).2
              have hval : (Equiv.swap (Fin.last n) y x).1 ≠ n := fun hv => hne (Fin.ext hv)
              omega
            simp only [insertAt, dif_pos hw]
            have : (⟨(Equiv.swap (Fin.last n) y x).1, hw⟩ : Fin n).castSucc =
                Equiv.swap (Fin.last n) y x := by ext; rfl
            rw [this, Equiv.swap_apply_self]
        have hcnt := hinsert_cnt y (fun i : Fin n => f (Equiv.swap (Fin.last n) y i.castSucc))
        rw [hrec, hp.1] at hcnt
        omega
      · rintro ⟨f₁, y₁⟩ hp₁ ⟨f₂, y₂⟩ hp₂ heq
        simp only [P₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hy : y₁ = y₂ := congr_arg Prod.fst heq
        subst hy
        have hg : (fun i : Fin n => f₁ (Equiv.swap (Fin.last n) y₁ i.castSucc)) =
            (fun i : Fin n => f₂ (Equiv.swap (Fin.last n) y₁ i.castSucc)) := congr_arg Prod.snd heq
        refine Sigma.ext ?_ (heq_of_eq rfl)
        funext x
        by_cases hxy : x = y₁
        · subst hxy; dsimp only; rw [hp₁.2, hp₂.2]
        · have hw : (Equiv.swap (Fin.last n) y₁ x).1 < n := by
            have hne : Equiv.swap (Fin.last n) y₁ x ≠ Fin.last n := fun hc =>
              hxy ((Equiv.swap (Fin.last n) y₁).injective
                (hc.trans (Equiv.swap_apply_right (Fin.last n) y₁).symm))
            have := (Equiv.swap (Fin.last n) y₁ x).2
            have hval : (Equiv.swap (Fin.last n) y₁ x).1 ≠ n := fun hv => hne (Fin.ext hv)
            omega
          have hgi := congr_fun hg ⟨(Equiv.swap (Fin.last n) y₁ x).1, hw⟩
          have hcast : (⟨(Equiv.swap (Fin.last n) y₁ x).1, hw⟩ : Fin n).castSucc =
              Equiv.swap (Fin.last n) y₁ x := by ext; rfl
          simpa [hcast] using hgi
      · rintro ⟨y, g⟩ hq
        simp only [Finset.mem_product, Finset.mem_univ, true_and, S₀, Finset.mem_filter] at hq
        refine ⟨⟨insertAt y g, y⟩, ?_, ?_⟩
        · simp only [P₁, S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            hinsert_cnt, hq, hinsert_at_y, and_self]
        · refine Prod.ext rfl (funext fun i => hinsert_drop y g i)
      · rintro ⟨f, y⟩ hp
        simp only [P₁, S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [(gramSymSum_extendUnitCol U f).2 y hp.2, hp.1, map_mul, Complex.normSq_natCast]
        ring
    rw [hbij, Finset.sum_product]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcard : (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have hc := Fintype.card_congr (permLastEquiv n)
    rw [Fintype.card_prod, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hKpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hperm_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_eq :
      ∑ f ∈ S₁, Complex.normSq (gramSymSum (extendUnitCol U) f) =
        ((n + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) *
          ∑ g ∈ S₀, Complex.normSq (gramSymSum U g) := by
    have heq := hlhs.symm.trans hrhs
    have : ((K + 1 : ℕ) : ℝ) * (∑ f ∈ S₁, Complex.normSq (gramSymSum (extendUnitCol U) f)) =
        ((K + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) *
          ∑ g ∈ S₀, Complex.normSq (gramSymSum U g)) := by linarith
    exact mul_left_cancel₀ hKpos this
  dsimp only [S₁, S₀] at hsum_eq
  rw [hcard, hsum_eq]
  field_simp [hnpos, hperm_ne]

/-- Sector polynomial formula for `S + t • (v vᴴ)` and its single/double unit borders! -/
lemma single_and_r1_sector_expansion {q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℂ} (hS : S.PosSemidef) (v : Fin q → ℂ) :
    ∃ p : ℕ → ℝ,
      (∀ k, 0 ≤ p k) ∧
      (∀ t : ℝ, 0 ≤ t →
        ((S + (t : ℂ) • vecMulVec v (star v)).permanent).re =
          ∑ k ∈ Finset.range (q + 1), p k * t ^ k) ∧
      (let A1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.of fun i j =>
        if hi : i.1 < q then
          if hj : j.1 < q then S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)
          else v ⟨i.1, hi⟩
        else
          if hj : j.1 < q then star (v ⟨j.1, hj⟩) else 1
       (A1.permanent).re = ∑ k ∈ Finset.range (q + 1), ((k + 1 : ℕ) : ℝ) * p k) ∧
      (let A2 : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ := Matrix.of fun i j =>
        if hi : i.1 < q then
          if hj : j.1 < q then S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)
          else v ⟨i.1, hi⟩
        else
          if hj : j.1 < q then star (v ⟨j.1, hj⟩) else 1
       (A2.permanent).re = ∑ k ∈ Finset.range (q + 1), (((k + 2) * (k + 1) : ℕ) : ℝ) * p k) := by
  obtain ⟨W, rfl⟩ := exists_conjTranspose_mul_self hS
  let U : Matrix (Fin q ⊕ Unit) (Fin q) ℂ := Matrix.of fun k i =>
    match k with
    | Sum.inl a => W a i
    | Sum.inr () => star (v i)
  let p : ℕ → ℝ := fun k =>
    (∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin q ⊕ Unit => countInr f = k),
      Complex.normSq (gramSymSum U f)) / (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
  refine ⟨p, fun k => div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · -- Part (a): `per(S + t v vᴴ).re = ∑ k ≤ q, p k * t ^ k`
    intro t ht
    let Ut : Matrix (Fin q ⊕ Unit) (Fin q) ℂ := Matrix.of fun k i =>
      match k with
      | Sum.inl a => W a i
      | Sum.inr () => (Real.sqrt t : ℂ) * star (v i)
    have hUt : Utᴴ * Ut = Wᴴ * W + (t : ℂ) • vecMulVec v (star v) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Ut, Matrix.of_apply, vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, star_mul, star_star]
      have hsr : star (Real.sqrt t : ℂ) = (Real.sqrt t : ℂ) := Complex.conj_ofReal _
      have hsq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt ht
      rw [hsr]
      linear_combination (v i * star (v j)) * hsq
    rw [← hUt, permanent_conjTranspose_mul_self_re_eq]
    have hamp : ∀ f : Fin q → Fin q ⊕ Unit,
        Complex.normSq (gramSymSum Ut f) = Complex.normSq (gramSymSum U f) * t ^ countInr f := by
      intro f
      have hsum : gramSymSum Ut f = (Real.sqrt t : ℂ) ^ countInr f * gramSymSum U f := by
        rw [gramSymSum, gramSymSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hcardτ : (Finset.univ.filter fun i : Fin q => f (τ i) = Sum.inr ()).card = countInr f := by
          rw [countInr]
          refine Finset.card_bij (fun i _ => τ i)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi)
            (fun _ _ _ _ h => τ.injective h)
            (fun j hj => ⟨τ.symm j, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hj ⊢
              exact hj, by simp⟩)
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin q => f (τ i) = Sum.inr ()),
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin q => f (τ i) = Sum.inr ())]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin q => f (τ i) = Sum.inr ()), Ut (f (τ i)) i =
            (Real.sqrt t : ℂ) ^ countInr f *
              ∏ i ∈ Finset.univ.filter (fun i : Fin q => f (τ i) = Sum.inr ()), U (f (τ i)) i := by
          rw [← hcardτ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hfi : f (τ i) = Sum.inr () := (Finset.mem_filter.mp hi).2
          simp [Ut, U, hfi]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin q => ¬f (τ i) = Sum.inr ()), Ut (f (τ i)) i =
            ∏ i ∈ Finset.univ.filter (fun i : Fin q => ¬f (τ i) = Sum.inr ()), U (f (τ i)) i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hfi : f (τ i) ≠ Sum.inr () := (Finset.mem_filter.mp hi).2
          cases hf : f (τ i) with
          | inl a => simp [Ut, U]
          | inr u => cases u; exact (hfi hf).elim
        rw [h1, h2, mul_assoc]
      rw [hsum, map_mul, map_pow, Complex.normSq_ofReal, ← sq, Real.sq_sqrt ht, mul_comm]
    have hpart :
        ∑ f : Fin q → Fin q ⊕ Unit, Complex.normSq (gramSymSum Ut f) =
        ∑ k ∈ Finset.range (q + 1),
          (∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin q ⊕ Unit => countInr f = k),
            Complex.normSq (gramSymSum U f)) * t ^ k := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (q + 1))
        (g := countInr) (f := fun f : Fin q → Fin q ⊕ Unit => Complex.normSq (gramSymSum Ut f))
        (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have := Finset.card_le_univ (Finset.univ.filter fun i : Fin q => f i = Sum.inr ())
          simpa [countInr] using this)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [hamp f, (Finset.mem_filter.mp hf).2]
    rw [hpart, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [p, div_mul_eq_mul_div]
  · -- Part (b): single border `A1 = (extendUnitCol U)ᴴ * (extendUnitCol U)`
    dsimp only
    let U₁ := extendUnitCol U
    have hA1 : U₁ᴴ * U₁ = Matrix.of fun i j : Fin (q + 1) =>
        if hi : i.1 < q then
          if hj : j.1 < q then (Wᴴ * W) ⟨i.1, hi⟩ ⟨j.1, hj⟩ + v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)
          else v ⟨i.1, hi⟩
        else
          if hj : j.1 < q then star (v ⟨j.1, hj⟩) else 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, U₁, extendUnitCol, U, Matrix.of_apply]
      by_cases hi : i.1 < q <;> by_cases hj : j.1 < q <;> simp [hi, hj]
    rw [← hA1, permanent_conjTranspose_mul_self_re_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (q + 2))
      (g := countInr) (f := fun f : Fin (q + 1) → Fin q ⊕ Unit => Complex.normSq (gramSymSum U₁ f))
      (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ (Finset.univ.filter fun i : Fin (q + 1) => f i = Sum.inr ())
        simpa [countInr] using this)))
    have h0 : ∑ f ∈ Finset.univ.filter (fun f : Fin (q + 1) → Fin q ⊕ Unit => countInr f = 0),
        Complex.normSq (gramSymSum U₁ f) = 0 :=
      Finset.sum_eq_zero fun f hf => by
        rw [(gramSymSum_extendUnitCol U f).1 (Finset.mem_filter.mp hf).2, map_zero]
    rw [← hfib, Finset.sum_range_succ', add_div, h0, zero_div, add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => extendUnitCol_sector_sum U k
  · -- Part (c): `r = 1` double border `A2 = (extendUnitCol (extendUnitCol U))ᴴ * ...`
    dsimp only
    let U₁ := extendUnitCol U
    let U₂ := extendUnitCol U₁
    have hA2 : U₂ᴴ * U₂ = Matrix.of fun i j : Fin (q + 2) =>
        if hi : i.1 < q then
          if hj : j.1 < q then (Wᴴ * W) ⟨i.1, hi⟩ ⟨j.1, hj⟩ + v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)
          else v ⟨i.1, hi⟩
        else
          if hj : j.1 < q then star (v ⟨j.1, hj⟩) else 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, U₂, U₁, extendUnitCol, U, Matrix.of_apply]
      by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
      · have hi' : i.1 < q + 1 := by omega
        have hj' : j.1 < q + 1 := by omega
        simp [hi, hj, hi', hj']
      · have hi' : i.1 < q + 1 := by omega
        by_cases hj' : j.1 < q + 1 <;> simp [hi, hj, hi', hj']
      · have hj' : j.1 < q + 1 := by omega
        by_cases hi' : i.1 < q + 1 <;> simp [hi, hj, hi', hj']
      · by_cases hi' : i.1 < q + 1 <;> by_cases hj' : j.1 < q + 1 <;> simp [hi, hj, hi', hj']
    rw [← hA2, permanent_conjTranspose_mul_self_re_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (q + 3))
      (g := countInr) (f := fun f : Fin (q + 2) → Fin q ⊕ Unit => Complex.normSq (gramSymSum U₂ f))
      (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ (Finset.univ.filter fun i : Fin (q + 2) => f i = Sum.inr ())
        simpa [countInr] using this)))
    rw [← hfib, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∑ f ∈ Finset.univ.filter (fun f : Fin (q + 2) → Fin q ⊕ Unit => countInr f = 0),
        Complex.normSq (gramSymSum U₂ f) = 0 :=
      Finset.sum_eq_zero fun f hf => by
        rw [(gramSymSum_extendUnitCol U₁ f).1 (Finset.mem_filter.mp hf).2, map_zero]
    have h1 : (∑ f ∈ Finset.univ.filter (fun f : Fin (q + 2) → Fin q ⊕ Unit => countInr f = 1),
        Complex.normSq (gramSymSum U₂ f)) / (Fintype.card (Equiv.Perm (Fin (q + 2))) : ℝ) = 0 := by
      rw [extendUnitCol_sector_sum U₁ 0]
      have hz : ∑ g ∈ Finset.univ.filter (fun g : Fin (q + 1) → Fin q ⊕ Unit => countInr g = 0),
          Complex.normSq (gramSymSum U₁ g) = 0 :=
        Finset.sum_eq_zero fun g hg => by
          rw [(gramSymSum_extendUnitCol U g).1 (Finset.mem_filter.mp hg).2, map_zero]
      rw [hz, zero_div, mul_zero]
    rw [add_div, add_div, h0, zero_div, add_zero, h1, add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [extendUnitCol_sector_sum U₁ (k + 1), extendUnitCol_sector_sum U k]
    push_cast
    ring

/-- Single-border inductive step `q → q + 1` for `q ≤ 5` (Proposition 2.1, Li–Zhao–Luo). -/
theorem chollet_corr_step_single {q : ℕ} (hq : q ≤ 5)
    (ih : ∀ B : Matrix (Fin q) (Fin q) ℂ, B.PosSemidef →
      ((B ⊙ Bᵀ).permanent).re ≤ ((B.permanent).re) ^ 2)
    (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (hA : IsCorrMatrix A) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  let B : Matrix (Fin q) (Fin q) ℂ := A.submatrix Fin.castSucc Fin.castSucc
  let v : Fin q → ℂ := fun i => A i.castSucc (Fin.last q)
  let R : Matrix (Fin q) (Fin q) ℂ := vecMulVec v (star v)
  let S : Matrix (Fin q) (Fin q) ℂ := B - R
  -- Schur complement `S = B - v vᴴ ≥ 0` via `PosDef.fromBlocks₂₂`
  have hS : S.PosSemidef := by
    let e : Fin q ⊕ Unit ≃ Fin (q + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last q)
        invFun := fun i => if h : i.1 < q then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
        left_inv := by
          rintro (i | ⟨⟩)
          · simp [i.2]
          · simp
        right_inv := fun i => by
          by_cases h : i.1 < q
          · simp [h]
          · have hi : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega); simp [hi] }
    let V : Matrix (Fin q) Unit ℂ := Matrix.of fun i _ => v i
    have hblocks : A.submatrix e e = Matrix.fromBlocks B V Vᴴ (1 : Matrix Unit Unit ℂ) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rfl
      · rfl
      · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, V, Matrix.of_apply, v]
        exact (hA.1.isHermitian.apply (Fin.last q) j.castSucc).symm
      · simp [e, hA.2]
    have hpsd : (Matrix.fromBlocks B V Vᴴ (1 : Matrix Unit Unit ℂ)).PosSemidef :=
      hblocks ▸ hA.1.submatrix e
    let : Invertible (1 : Matrix Unit Unit ℂ) := invertibleOne
    have hschur := (PosDef.fromBlocks₂₂ B V (PosDef.one (n := Unit) (R := ℂ))).mp hpsd
    have hVR : V * Vᴴ = R := by
      ext i j
      simp [V, R, vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simpa [S, hVR] using hschur
  have hR : R.PosSemidef := posSemidef_vecMulVec_self_star v
  let w : Fin q → ℂ := fun i => ((Complex.normSq (v i) : ℝ) : ℂ)
  let Rw : Matrix (Fin q) (Fin q) ℂ := vecMulVec w (star w)
  let T : Matrix (Fin q) (Fin q) ℂ := (S ⊙ Sᵀ) + (S ⊙ Rᵀ) + (Sᵀ ⊙ R)
  have hT : T.PosSemidef :=
    ((hS.hadamard hS.transpose).add (hS.hadamard hR.transpose)).add (hS.transpose.hadamard hR)
  obtain ⟨p, hp0, hpt, hpA1, _⟩ := single_and_r1_sector_expansion hS v
  obtain ⟨pt, hpt0, hptt, hptA1, _⟩ := single_and_r1_sector_expansion hT w
  -- Identify `A` with `A1(S, v)` and `A ⊙ Aᵀ` with `A1(T, w)`
  have hA_eq : A = Matrix.of fun i j : Fin (q + 1) =>
      if hi : i.1 < q then
        if hj : j.1 < q then S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)
        else v ⟨i.1, hi⟩
      else
        if hj : j.1 < q then star (v ⟨j.1, hj⟩) else 1 := by
    ext i j
    by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
    · simp only [Matrix.of_apply, dif_pos hi, dif_pos hj, S, B, R, Matrix.sub_apply,
        Matrix.submatrix_apply, vecMulVec_apply, Pi.star_apply]
      have hi' : (⟨i.1, hi⟩ : Fin q).castSucc = i := Fin.ext rfl
      have hj' : (⟨j.1, hj⟩ : Fin q).castSucc = j := Fin.ext rfl
      rw [hi', hj']; ring
    · have hj' : j = Fin.last q := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      simp [v, hi, hj']
    · have hi' : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      have hj' : (⟨j.1, hj⟩ : Fin q).castSucc = j := Fin.ext rfl
      simp only [Matrix.of_apply, dif_neg hi, dif_pos hj, v, hj']
      rw [hi']
      exact (hA.1.isHermitian.apply (Fin.last q) j).symm
    · have hi' : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      have hj' : j = Fin.last q := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      simp [hi', hj', hA.2]
  have hAA_eq : A ⊙ Aᵀ = Matrix.of fun i j : Fin (q + 1) =>
      if hi : i.1 < q then
        if hj : j.1 < q then T ⟨i.1, hi⟩ ⟨j.1, hj⟩ + w ⟨i.1, hi⟩ * star (w ⟨j.1, hj⟩)
        else w ⟨i.1, hi⟩
      else
        if hj : j.1 < q then star (w ⟨j.1, hj⟩) else 1 := by
    ext i j
    rw [hA.1.isHermitian.hadamard_transpose_apply]
    by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
    · have hi' : (⟨i.1, hi⟩ : Fin q).castSucc = i := Fin.ext rfl
      have hj' : (⟨j.1, hj⟩ : Fin q).castSucc = j := Fin.ext rfl
      have hBsr : A i j = S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + R ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        simp [S, B, R, hi', hj']
      have hBsr' : A j i = Sᵀ ⟨i.1, hi⟩ ⟨j.1, hj⟩ + Rᵀ ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        simp [S, B, R, hi', hj']
      have hmul : ((Complex.normSq (A i j) : ℝ) : ℂ) = A i j * A j i := by
        rw [← hA.1.isHermitian.hadamard_transpose_apply]; rfl
      rw [hmul, hBsr, hBsr']
      have hsw : star (w ⟨j.1, hj⟩) = w ⟨j.1, hj⟩ := Complex.conj_ofReal _
      simp only [Matrix.of_apply, dif_pos hi, dif_pos hj, hsw, T, w, R, Matrix.add_apply,
        Matrix.hadamard_apply, Matrix.transpose_apply, vecMulVec_apply, Pi.star_apply]
      have hRR : (v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)) * (v ⟨j.1, hj⟩ * star (v ⟨i.1, hi⟩)) =
          ((Complex.normSq (v ⟨i.1, hi⟩) : ℝ) : ℂ) * ((Complex.normSq (v ⟨j.1, hj⟩) : ℝ) : ℂ) := by
        rw [← mul_star_eq_normSq (v ⟨i.1, hi⟩), ← mul_star_eq_normSq (v ⟨j.1, hj⟩)]
        ring
      linear_combination hRR
    · have hj' : j = Fin.last q := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      simp [w, v, hi, hj']
    · have hi' : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      have hji : A (Fin.last q) j = star (A j (Fin.last q)) := (hA.1.isHermitian.apply (Fin.last q) j).symm
      simp [w, v, hj, hi', hji]
    · have hi' : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      have hj' : j = Fin.last q := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      simp [hi', hj', hA.2]
  -- Evaluate at `t = √2`
  let t : ℝ := Real.sqrt 2
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg 2
  have ht_ge1 : 1 ≤ t := by
    have : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    simp only [Real.sqrt_one] at this
    exact this
  have ht_sq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let Bt : Matrix (Fin q) (Fin q) ℂ := S + (t : ℂ) • R
  have hBt : Bt.PosSemidef := hS.add (hR.smul (Complex.zero_le_real.mpr ht_nn))
  have hdom : (Bt ⊙ Btᵀ - (T + (2 : ℂ) • Rw)).PosSemidef := by
    have heq : Bt ⊙ Btᵀ - (T + (2 : ℂ) • Rw) = (((t - 1 : ℝ) : ℂ)) • ((S ⊙ Rᵀ) + (Sᵀ ⊙ R)) := by
      ext i j
      have hsw : star (w j) = w j := Complex.conj_ofReal _
      simp only [Bt, T, Rw, R, Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
        hsw, w]
      have htsq : (t : ℂ) * (t : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hRR : (v i * star (v j)) * (v j * star (v i)) =
          ((Complex.normSq (v i) : ℝ) : ℂ) * ((Complex.normSq (v j) : ℝ) : ℂ) := by
        rw [← mul_star_eq_normSq (v i), ← mul_star_eq_normSq (v j)]; ring
      push_cast
      linear_combination (v i * star (v j)) * (v j * star (v i)) * htsq + 2 * hRR
    rw [heq]
    exact ((hS.hadamard hR.transpose).add (hS.transpose.hadamard hR)).smul
      (Complex.zero_le_real.mpr (by linarith))
  have h1 : ((A ⊙ Aᵀ).permanent).re ≤ ((T + ((2 : ℝ) : ℂ) • Rw).permanent).re := by
    rw [hAA_eq, hptA1, hptt 2 (by norm_num)]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk5 : k ≤ 5 := by have := Finset.mem_range.mp hk; omega
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (SmallEntry10.single_border_n1_to_6 k hk5).1
    nlinarith [hpt0 k]
  have h2 : ((T + ((2 : ℝ) : ℂ) • Rw).permanent).re ≤ ((Bt ⊙ Btᵀ).permanent).re := by
    have hsum : Bt ⊙ Btᵀ = (T + (2 : ℂ) • Rw) + (Bt ⊙ Btᵀ - (T + (2 : ℂ) • Rw)) := by abel
    have hT2 : (T + (2 : ℂ) • Rw).PosSemidef :=
      hT.add ((posSemidef_vecMulVec_self_star w).smul (by norm_num : (0 : ℂ) ≤ 2))
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
    conv_rhs => rw [hsum]
    exact hT2.permanent_add_ge hdom
  have h3 : ((Bt ⊙ Btᵀ).permanent).re ≤ ((Bt.permanent).re) ^ 2 := ih Bt hBt
  have h4 : (Bt.permanent).re ≤ (A.permanent).re := by
    rw [hA_eq, hpA1, hpt t ht_nn]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk5 : k ≤ 5 := by have := Finset.mem_range.mp hk; omega
    have hle : t ^ k ≤ ((k + 1 : ℕ) : ℝ) := by
      have hsq_le : (t ^ k) ^ 2 ≤ (((k + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ht_sq]
        exact_mod_cast (SmallEntry10.single_border_n1_to_6 k hk5).2
      nlinarith [pow_nonneg ht_nn k, (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
    nlinarith [hp0 k]
  have hBt0 : 0 ≤ (Bt.permanent).re := hBt.permanent_re_nonneg
  have hA0 : 0 ≤ (A.permanent).re := hA.1.permanent_re_nonneg
  calc
    ((A ⊙ Aᵀ).permanent).re ≤ ((Bt ⊙ Btᵀ).permanent).re := le_trans h1 h2
    _ ≤ ((Bt.permanent).re) ^ 2 := h3
    _ ≤ ((A.permanent).re) ^ 2 := by nlinarith

/-- Self-conjugate Chollet inequality for all `n ≤ 6` (base `n = 0, 1` + single-border induction). -/
theorem chollet_corr_le_6 : ∀ (n : ℕ), n ≤ 6 →
    ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro _ A _
    simp [Matrix.permanent_isEmpty]
  | succ n ih =>
    intro hn A hA
    refine chollet_self_conj_of_corr (fun C hC => ?_) A hA
    exact chollet_corr_step_single (by omega) (ih (by omega)) C hC

/-- **Unified `r = 1` Edge Case (`n = 7, 8, 9, 10`):**
if `q ≤ 8`, `Chollet(q)` holds, and `A` is a `(q + 2) × (q + 2)` correlation matrix with
`A ⟨q, _⟩ ⟨q + 1, _⟩ = 1`, then `per(A ⊙ Aᵀ).re ≤ per(A).re²`. -/
theorem chollet_corr_r1_step {q : ℕ} (hq : q ≤ 8)
    (ih : ∀ B : Matrix (Fin q) (Fin q) ℂ, B.PosSemidef →
      ((B ⊙ Bᵀ).permanent).re ≤ ((B.permanent).re) ^ 2)
    (A : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ) (hA : IsCorrMatrix A)
    (hr1 : A ⟨q, by omega⟩ ⟨q + 1, by omega⟩ = 1) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  let iq : Fin (q + 2) := ⟨q, by omega⟩
  let iq1 : Fin (q + 2) := ⟨q + 1, by omega⟩
  have hiq_ne : iq ≠ iq1 := by simp [iq, iq1, Fin.ext_iff]
  have hr1_iq : A iq iq1 = 1 := hr1
  have hr1' : A iq1 iq = 1 := by
    have := (hA.1.isHermitian.apply iq1 iq).symm
    simpa [hr1_iq] using this
  -- Rows/cols `q` and `q+1` are identical since `(e_q - e_{q+1})ᴴ A (e_q - e_{q+1}) = 0`!
  have hcol_eq : ∀ i : Fin (q + 2), A i iq = A i iq1 := by
    let x : Fin (q + 2) → ℂ := Pi.single iq 1 - Pi.single iq1 1
    have hAx_eval : ∀ k : Fin (q + 2), (A *ᵥ x) k = A k iq - A k iq1 := fun k => by
      simp only [mulVec, dotProduct, x, Pi.sub_apply, Pi.single_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hquad : star x ⬝ᵥ (A *ᵥ x) = 0 := by
      simp only [dotProduct, hAx_eval, x, Pi.star_apply, Pi.sub_apply, star_sub, Pi.single_apply,
        apply_ite star, star_zero, star_one, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hA.2 iq, hA.2 iq1, hr1_iq, hr1']
      ring
    have hAx : A *ᵥ x = 0 := (hA.1.dotProduct_mulVec_zero_iff x).mp hquad
    intro i
    have hi := congr_fun hAx i
    rw [hAx_eval i, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  let B : Matrix (Fin q) (Fin q) ℂ := A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  let v : Fin q → ℂ := fun i => A (Fin.castLE (by omega) i) iq
  let R : Matrix (Fin q) (Fin q) ℂ := vecMulVec v (star v)
  let S : Matrix (Fin q) (Fin q) ℂ := B - R
  have hS : S.PosSemidef := by
    let A1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := A.submatrix Fin.castSucc Fin.castSucc
    have hA1 : IsCorrMatrix A1 := ⟨hA.1.submatrix Fin.castSucc, fun i => hA.2 i.castSucc⟩
    let e : Fin q ⊕ Unit ≃ Fin (q + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last q)
        invFun := fun i => if h : i.1 < q then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
        left_inv := by
          rintro (i | ⟨⟩)
          · simp [i.2]
          · simp
        right_inv := fun i => by
          by_cases h : i.1 < q
          · simp [h]
          · have hi : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega); simp [hi] }
    let V : Matrix (Fin q) Unit ℂ := Matrix.of fun i _ => v i
    have hblocks : A1.submatrix e e = Matrix.fromBlocks B V Vᴴ (1 : Matrix Unit Unit ℂ) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rfl
      · rfl
      · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, V, Matrix.of_apply, A1, v]
        have hq_eq : (Fin.last q).castSucc = iq := Fin.ext rfl
        have hj_eq : j.castSucc.castSucc = Fin.castLE (by omega) j := Fin.ext rfl
        rw [hq_eq, hj_eq]
        exact (hA.1.isHermitian.apply iq (Fin.castLE (by omega) j)).symm
      · simp [e, hA1.2]
    have hpsd : (Matrix.fromBlocks B V Vᴴ (1 : Matrix Unit Unit ℂ)).PosSemidef :=
      hblocks ▸ hA1.1.submatrix e
    let : Invertible (1 : Matrix Unit Unit ℂ) := invertibleOne
    have hschur := (PosDef.fromBlocks₂₂ B V (PosDef.one (n := Unit) (R := ℂ))).mp hpsd
    have hVR : V * Vᴴ = R := by
      ext i j; simp [V, R, vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simpa [S, hVR] using hschur
  have hR : R.PosSemidef := posSemidef_vecMulVec_self_star v
  let w : Fin q → ℂ := fun i => ((Complex.normSq (v i) : ℝ) : ℂ)
  let Rw : Matrix (Fin q) (Fin q) ℂ := vecMulVec w (star w)
  let T : Matrix (Fin q) (Fin q) ℂ := (S ⊙ Sᵀ) + (S ⊙ Rᵀ) + (Sᵀ ⊙ R)
  have hT : T.PosSemidef :=
    ((hS.hadamard hS.transpose).add (hS.hadamard hR.transpose)).add (hS.transpose.hadamard hR)
  obtain ⟨p, hp0, hpt, _, hpA2⟩ := single_and_r1_sector_expansion hS v
  obtain ⟨pt, hpt0, hptt, _, hptA2⟩ := single_and_r1_sector_expansion hT w
  have hA_eq : A = Matrix.of fun i j : Fin (q + 2) =>
      if hi : i.1 < q then
        if hj : j.1 < q then S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)
        else v ⟨i.1, hi⟩
      else
        if hj : j.1 < q then star (v ⟨j.1, hj⟩) else 1 := by
    ext i j
    by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
    · simp only [Matrix.of_apply, dif_pos hi, dif_pos hj, S, B, R, Matrix.sub_apply,
        Matrix.submatrix_apply, vecMulVec_apply, Pi.star_apply]
      have hi' : Fin.castLE (by omega : q ≤ q + 2) ⟨i.1, hi⟩ = i := Fin.ext rfl
      have hj' : Fin.castLE (by omega : q ≤ q + 2) ⟨j.1, hj⟩ = j := Fin.ext rfl
      rw [hi', hj']; ring
    · have hj_cases : j = iq ∨ j = iq1 := by
        rcases (show j.1 = q ∨ j.1 = q + 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hj_cases with rfl | rfl
      · simp [hi, hj, v]
      · simp [hi, hj, v, ← hcol_eq i]
    · have hj' : Fin.castLE (by omega : q ≤ q + 2) ⟨j.1, hj⟩ = j := Fin.ext rfl
      have hi_cases : i = iq ∨ i = iq1 := by
        rcases (show i.1 = q ∨ i.1 = q + 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi_cases with rfl | rfl
      · simp only [Matrix.of_apply, dif_neg hi, dif_pos hj, v, hj']
        exact (hA.1.isHermitian.apply iq j).symm
      · simp only [Matrix.of_apply, dif_neg hi, dif_pos hj, v, hj']
        have := (hA.1.isHermitian.apply iq1 j).symm
        rw [← hcol_eq j] at this
        exact this
    · have hi_cases : i = iq ∨ i = iq1 := by
        rcases (show i.1 = q ∨ i.1 = q + 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hj_cases : j = iq ∨ j = iq1 := by
        rcases (show j.1 = q ∨ j.1 = q + 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl <;>
        simp [hi, hj, hA.2, hr1_iq, hr1']
  have hAA_eq : A ⊙ Aᵀ = Matrix.of fun i j : Fin (q + 2) =>
      if hi : i.1 < q then
        if hj : j.1 < q then T ⟨i.1, hi⟩ ⟨j.1, hj⟩ + w ⟨i.1, hi⟩ * star (w ⟨j.1, hj⟩)
        else w ⟨i.1, hi⟩
      else
        if hj : j.1 < q then star (w ⟨j.1, hj⟩) else 1 := by
    ext i j
    rw [hA.1.isHermitian.hadamard_transpose_apply]
    by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
    · have hi' : Fin.castLE (by omega : q ≤ q + 2) ⟨i.1, hi⟩ = i := Fin.ext rfl
      have hj' : Fin.castLE (by omega : q ≤ q + 2) ⟨j.1, hj⟩ = j := Fin.ext rfl
      have hBsr : A i j = S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + R ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        simp [S, B, R, hi', hj']
      have hBsr' : A j i = Sᵀ ⟨i.1, hi⟩ ⟨j.1, hj⟩ + Rᵀ ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        simp [S, B, R, hi', hj']
      have hmul : ((Complex.normSq (A i j) : ℝ) : ℂ) = A i j * A j i := by
        rw [← hA.1.isHermitian.hadamard_transpose_apply]; rfl
      rw [hmul, hBsr, hBsr']
      have hsw : star (w ⟨j.1, hj⟩) = w ⟨j.1, hj⟩ := Complex.conj_ofReal _
      simp only [Matrix.of_apply, dif_pos hi, dif_pos hj, hsw, T, w, R, Matrix.add_apply,
        Matrix.hadamard_apply, Matrix.transpose_apply, vecMulVec_apply, Pi.star_apply]
      have hRR : (v ⟨i.1, hi⟩ * star (v ⟨j.1, hj⟩)) * (v ⟨j.1, hj⟩ * star (v ⟨i.1, hi⟩)) =
          ((Complex.normSq (v ⟨i.1, hi⟩) : ℝ) : ℂ) * ((Complex.normSq (v ⟨j.1, hj⟩) : ℝ) : ℂ) := by
        rw [← mul_star_eq_normSq (v ⟨i.1, hi⟩), ← mul_star_eq_normSq (v ⟨j.1, hj⟩)]; ring
      linear_combination hRR
    · have hentry : A i j = v ⟨i.1, hi⟩ := by
        have := congr_fun (congr_fun hA_eq i) j; simpa [hi, hj] using this
      simp [hi, hj, hentry, w]
    · have hentry : A i j = star (v ⟨j.1, hj⟩) := by
        have := congr_fun (congr_fun hA_eq i) j; simpa [hi, hj] using this
      simp [hi, hj, hentry, w]
    · have hentry : A i j = 1 := by
        have := congr_fun (congr_fun hA_eq i) j; simpa [hi, hj] using this
      simp [hi, hj, hentry]
  -- Evaluate at `t = 5/3`, `M = 54/25`
  let t : ℝ := 5 / 3
  let M : ℝ := 54 / 25
  have ht_nn : 0 ≤ t := by norm_num [t]
  have hM_nn : 0 ≤ M := by norm_num [M]
  let Bt : Matrix (Fin q) (Fin q) ℂ := S + (t : ℂ) • R
  have hBt : Bt.PosSemidef := hS.add (hR.smul (Complex.zero_le_real.mpr ht_nn))
  have hdom : (Bt ⊙ Btᵀ - (T + ((t ^ 2 : ℝ) : ℂ) • Rw)).PosSemidef := by
    have heq : Bt ⊙ Btᵀ - (T + ((t ^ 2 : ℝ) : ℂ) • Rw) =
        (((t - 1 : ℝ) : ℂ)) • ((S ⊙ Rᵀ) + (Sᵀ ⊙ R)) := by
      ext i j
      have hsw : star (w j) = w j := Complex.conj_ofReal _
      simp only [Bt, T, Rw, R, Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
        hsw, w]
      have hRR : (v i * star (v j)) * (v j * star (v i)) =
          ((Complex.normSq (v i) : ℝ) : ℂ) * ((Complex.normSq (v j) : ℝ) : ℂ) := by
        rw [← mul_star_eq_normSq (v i), ← mul_star_eq_normSq (v j)]; ring
      push_cast
      linear_combination (t : ℂ) ^ 2 * hRR
    rw [heq]
    exact ((hS.hadamard hR.transpose).add (hS.transpose.hadamard hR)).smul
      (Complex.zero_le_real.mpr (by norm_num [t]))
  have h1 : ((A ⊙ Aᵀ).permanent).re ≤ M * ((T + ((t ^ 2 : ℝ) : ℂ) • Rw).permanent).re := by
    rw [hAA_eq, hptA2, hptt (t ^ 2) (sq_nonneg t), Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
    have hle := (SmallEntry10.r1_edge_case_n7_to_10 k hk8).1
    have hpow : (t ^ 2) ^ k = (5 / 3 : ℝ) ^ (2 * k) := by rw [← pow_mul]
    rw [hpow]
    nlinarith [hpt0 k]
  have h2 : ((T + ((t ^ 2 : ℝ) : ℂ) • Rw).permanent).re ≤ ((Bt ⊙ Btᵀ).permanent).re := by
    have hsum : Bt ⊙ Btᵀ = (T + ((t ^ 2 : ℝ) : ℂ) • Rw) +
        (Bt ⊙ Btᵀ - (T + ((t ^ 2 : ℝ) : ℂ) • Rw)) := by abel
    have hT2 : (T + ((t ^ 2 : ℝ) : ℂ) • Rw).PosSemidef :=
      hT.add ((posSemidef_vecMulVec_self_star w).smul (Complex.zero_le_real.mpr (sq_nonneg t)))
    conv_rhs => rw [hsum]
    exact hT2.permanent_add_ge hdom
  have h3 : ((Bt ⊙ Btᵀ).permanent).re ≤ ((Bt.permanent).re) ^ 2 := ih Bt hBt
  have h4 : Real.sqrt M * (Bt.permanent).re ≤ (A.permanent).re := by
    rw [hA_eq, hpA2, hpt t ht_nn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
    have hcert := (SmallEntry10.r1_edge_case_n7_to_10 k hk8).2
    have hle : Real.sqrt M * t ^ k ≤ (((k + 2) * (k + 1) : ℕ) : ℝ) := by
      have hsq_le : (Real.sqrt M * t ^ k) ^ 2 ≤ ((((k + 2) * (k + 1) : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_nn, ← pow_mul, mul_comm k 2]
        exact hcert
      nlinarith [mul_nonneg (Real.sqrt_nonneg M) (pow_nonneg ht_nn k),
        (Nat.cast_nonneg ((k + 2) * (k + 1)) : (0 : ℝ) ≤ (((k + 2) * (k + 1) : ℕ) : ℝ))]
    nlinarith [hp0 k]
  have hsq4 : M * ((Bt.permanent).re) ^ 2 ≤ ((A.permanent).re) ^ 2 := by
    have hmul : (Real.sqrt M * (Bt.permanent).re) ^ 2 ≤ ((A.permanent).re) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg M) hBt.permanent_re_nonneg, hA.1.permanent_re_nonneg]
    rwa [mul_pow, Real.sq_sqrt hM_nn] at hmul
  calc
    ((A ⊙ Aᵀ).permanent).re
      ≤ M * ((T + ((t ^ 2 : ℝ) : ℂ) • Rw).permanent).re := h1
    _ ≤ M * ((Bt ⊙ Btᵀ).permanent).re := mul_le_mul_of_nonneg_left h2 hM_nn
    _ ≤ M * ((Bt.permanent).re) ^ 2 := mul_le_mul_of_nonneg_left h3 hM_nn
    _ ≤ ((A.permanent).re) ^ 2 := hsq4

/-! ### Part 2: `S_n`-Symmetry, Derangement Decomposition `T_m(X)`, and Edge-Counting Bound -/

/-- Support of a permutation `σ : Equiv.Perm (Fin n)` (set of non-fixed elements). -/
def permSupp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => σ i ≠ i

/-- Contribution `T_m(X)` of all permutations moving exactly `m` elements. -/
def permSupportSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (permSupp σ).card = m),
    ∏ i ∈ permSupp σ, X (σ i) i

lemma permSupp_card_ne_one {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permSupp σ).card ≠ 1 := by
  intro h1
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
  have hmi : i ∈ permSupp σ := by rw [hi]; simp
  have hne : σ i ≠ i := (Finset.mem_filter.mp hmi).2
  have hmsi : σ i ∈ permSupp σ := by
    simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hc; exact hne (σ.injective hc)
  rw [hi, Finset.mem_singleton] at hmsi
  exact hne hmsi

lemma permSupp_card_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permSupp σ).card = 0 ↔ σ = 1 := by
  simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, permSupp, Finset.mem_filter,
    Finset.mem_univ, true_and, not_not, Equiv.ext_iff, Equiv.Perm.one_apply]

/-- Expansion `per(A ⊙ Aᵀ).re = 1 + ∑ m ∈ Icc 2 n, T_m(X)` for a correlation matrix `A`
with `X i j = if i = j then 0 else Complex.normSq (A i j)`. -/
lemma permanent_hadamard_eq_one_add_sum_Tm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsCorrMatrix A) :
    let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if i = j then 0 else Complex.normSq (A i j)
    ((A ⊙ Aᵀ).permanent).re = 1 + ∑ m ∈ Finset.Icc 2 n, permSupportSum X m := by
  intro X
  rw [hA.1.isHermitian.permanent_hadamard_transpose_re]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, Complex.normSq (A (σ i) i) = ∏ i ∈ permSupp σ, X (σ i) i := fun σ => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => σ i ≠ i)]
    have hfix : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬σ i ≠ i),
        Complex.normSq (A (σ i) i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hsi : σ i = i := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hsi, hA.2 i]
    rw [hfix, mul_one]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : σ i ≠ i := (Finset.mem_filter.mp hi).2
    simp [X, hne]
  simp_rw [hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun σ : Equiv.Perm (Fin n) => (permSupp σ).card)
    (f := fun σ : Equiv.Perm (Fin n) => ∏ i ∈ permSupp σ, X (σ i) i)
    (fun σ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Finset.card_le_univ (permSupp σ); simpa using this)))
  rw [← hfib]
  have hrange : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0 : permSupportSum X 0 = 1 := by
    simp only [permSupportSum, permSupp_card_eq_zero_iff]
    rw [show Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ = 1) = {1} by ext; simp]
    simp [permSupp]
  have h1 : permSupportSum X 1 = 0 := by
    simp only [permSupportSum]
    exact Finset.sum_eq_zero fun σ hσ => (permSupp_card_ne_one σ (Finset.mem_filter.mp hσ).2).elim
  change permSupportSum X 0 + (permSupportSum X 1 + ∑ m ∈ Finset.Icc 2 n, permSupportSum X m) = _
  rw [h0, h1, zero_add]

/-- Exact transitivity of `Perm (Fin n)` on ordered distinct pairs `(a, b) ↦ (c, d)`. -/
private lemma exists_perm_pair {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ ρ : Equiv.Perm (Fin n), ρ a = c ∧ ρ b = d := by
  let τ₁ := Equiv.swap a c
  let k := τ₁.symm d
  have hka : k ≠ a := fun hk => hcd (show d = c by
    calc d = τ₁ k := (τ₁.apply_symm_apply d).symm
      _ = τ₁ a := by rw [hk]
      _ = c := Equiv.swap_apply_left a c).symm
  let τ₂ := Equiv.swap b k
  refine ⟨τ₂.trans τ₁, ?_, ?_⟩
  · simp [τ₂, τ₁, Equiv.swap_apply_of_ne_of_ne hab hka.symm]
  · simp [τ₂, k]

/-- Exact `S_n`-averaging identity over ordered distinct pairs. -/
lemma avg_perm_pair {n : ℕ} (_hn : 2 ≤ n) (f : Fin n → Fin n → ℝ) (a b : Fin n) (hab : a ≠ b) :
    ((n * (n - 1) : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin n), f (π a) (π b) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
  have hconst : ∀ c d : Fin n, c ≠ d →
      ∑ π : Equiv.Perm (Fin n), f (π c) (π d) = ∑ π : Equiv.Perm (Fin n), f (π a) (π b) := by
    intro c d hcd
    obtain ⟨ρ, hρa, hρb⟩ := exists_perm_pair hab hcd
    refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π => ?_
    simp [Equiv.Perm.mul_apply, hρa, hρb]
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hP_eq : P = Finset.map
      ⟨fun p : (Σ _ : Fin n, Fin n) => (p.1, p.2),
       fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
         simp only [Prod.mk.injEq] at h
         exact Sigma.ext h.1 (heq_of_eq h.2)⟩
      (Finset.univ.sigma fun i : Fin n => Finset.univ.erase i) := by
    ext ⟨i, j⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_erase]
    constructor
    · intro hne; exact ⟨⟨i, j⟩, ⟨hne.symm, trivial⟩, rfl⟩
    · rintro ⟨⟨a', b'⟩, ⟨hne, _⟩, h⟩
      cases h
      exact hne.symm
  have hPcard : P.card = n * (n - 1) := by
    rw [hP_eq, Finset.card_map, Finset.card_sigma]
    simp [Finset.card_erase_of_mem]
  calc
    ((n * (n - 1) : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin n), f (π a) (π b)
      = ∑ p ∈ P, ∑ π : Equiv.Perm (Fin n), f (π p.1) (π p.2) := by
          rw [Finset.sum_congr rfl (fun p hp => hconst p.1 p.2 (Finset.mem_filter.mp hp).2),
            Finset.sum_const, hPcard, nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm (Fin n), ∑ p ∈ P, f (π p.1) (π p.2) := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin n), ∑ p ∈ P, f p.1 p.2 := by
          refine Finset.sum_congr rfl fun π _ => ?_
          refine Finset.sum_bij (fun p _ => (π p.1, π p.2))
            (fun p hp => by simp [P, π.injective.ne (Finset.mem_filter.mp hp).2])
            (fun p₁ _ p₂ _ h => Prod.ext (π.injective (congr_arg Prod.fst h))
              (π.injective (congr_arg Prod.snd h)))
            (fun q hq => ⟨(π.symm q.1, π.symm q.2),
              by simp [P, π.symm.injective.ne (Finset.mem_filter.mp hq).2], by simp⟩)
            (fun _ _ => rfl)
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ p ∈ P, f p.1 p.2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
          congr 1
          rw [hP_eq, Finset.sum_map, Finset.sum_sigma]
          rfl

/-- Exact cardinality of derangements of `Fin m` equals `SmallEntry10.derangements m`. -/
lemma card_derangements : ∀ m : ℕ,
    Fintype.card {τ : Equiv.Perm (Fin m) // ∀ i : Fin m, τ i ≠ i} = SmallEntry10.derangements m
  | 0 => by
    have : Unique {τ : Equiv.Perm (Fin 0) // ∀ i : Fin 0, τ i ≠ i} :=
      ⟨⟨⟨1, fun i => Fin.elim0 i⟩⟩, fun ⟨τ, _⟩ => Subtype.ext (Equiv.ext fun i => Fin.elim0 i)⟩
    simp [SmallEntry10.derangements]
  | 1 => by
    have : IsEmpty {τ : Equiv.Perm (Fin 1) // ∀ i : Fin 1, τ i ≠ i} :=
      ⟨fun ⟨τ, hτ⟩ => hτ 0 (Subsingleton.elim _ _)⟩
    rw [Fintype.card_eq_zero]
    rfl
  | k + 2 => by
    -- Split derangements of `Fin (k + 2)` by `j = τ (Fin.last (k + 1)) : Fin (k + 1)`
    -- and whether `τ j = Fin.last (k + 1)` (gives `derangements k`) or `≠` (gives `derangements (k + 1)`).
    let D (m : ℕ) := {τ : Equiv.Perm (Fin m) // ∀ i : Fin m, τ i ≠ i}
    let e : D (k + 2) ≃ Fin (k + 1) × (D (k + 1) ⊕ D k) :=
      { toFun := fun ⟨τ, hτ⟩ =>
          let last := Fin.last (k + 1)
          have hlt : (τ last).1 < k + 1 := by
            have hne : τ last ≠ last := hτ last
            have := (τ last).2
            have hv : (τ last).1 ≠ k + 1 := fun h => hne (Fin.ext h)
            omega
          let j : Fin (k + 1) := ⟨(τ last).1, hlt⟩
          let τ' := τ.trans (Equiv.swap j.castSucc last)
          have hfix : τ' last = last := by
            have hjc : j.castSucc = τ last := Fin.ext rfl
            simp [τ', hjc]
          let σ : Equiv.Perm (Fin (k + 1)) := restrictLastPerm τ' hfix
          if h2 : τ j.castSucc = last then
            -- `σ` fixes `j`, and moves every other element of `Fin (k + 1)`!
            let σ_swap := (Equiv.swap (Fin.last k) j).trans (σ.trans (Equiv.swap (Fin.last k) j))
            have hfix_k : σ_swap (Fin.last k) = Fin.last k := by
              have hσj : σ j = j := by
                ext
                change (τ' j.castSucc).1 = j.1
                simp [τ', h2]
              simp [σ_swap, hσj]
            let ρ : Equiv.Perm (Fin k) := restrictLastPerm σ_swap hfix_k
            (j, Sum.inr ⟨ρ, fun i hc => by
              have h1 : σ_swap i.castSucc = i.castSucc := by
                have hcast := restrictLastPerm_castSucc σ_swap hfix_k i
                rw [← hcast, hc]
              have h2' : σ (Equiv.swap (Fin.last k) j i.castSucc) = Equiv.swap (Fin.last k) j i.castSucc := by
                have := congr_arg (Equiv.swap (Fin.last k) j) h1
                simpa [σ_swap] using this
              let x := Equiv.swap (Fin.last k) j i.castSucc
              have hxj : x ≠ j := fun hx =>
                Fin.castSucc_ne_last i ((Equiv.swap (Fin.last k) j).injective
                  (hx.trans (Equiv.swap_apply_left (Fin.last k) j).symm))
              have hτx_ne_last : τ x.castSucc ≠ last := fun hx =>
                hxj (Fin.castSucc_injective _ (τ.injective (hx.trans h2.symm)))
              have hτx_ne_j : τ x.castSucc ≠ j.castSucc := fun hx => by
                have hjc : j.castSucc = τ last := Fin.ext rfl
                exact Fin.castSucc_ne_last x (τ.injective (hx.trans hjc))
              have hτ'x : τ' x.castSucc = τ x.castSucc :=
                Equiv.swap_apply_of_ne_of_ne hτx_ne_j hτx_ne_last
              have hσx : (σ x).castSucc = τ' x.castSucc := by ext; rfl
              have : τ x.castSucc = x.castSucc := by
                rw [← hτ'x, ← hσx, h2']
              exact hτ x.castSucc this⟩)
          else
            (j, Sum.inl ⟨σ, fun i hc => by
              have hσi : (σ i).castSucc = τ' i.castSucc := by ext; rfl
              rw [hc] at hσi
              by_cases hij : i = j
              · subst hij
                have hτj_ne_j : τ j.castSucc ≠ j.castSucc := hτ j.castSucc
                have hτ'j : τ' j.castSucc = τ j.castSucc :=
                  Equiv.swap_apply_of_ne_of_ne hτj_ne_j h2
                rw [hτ'j] at hσi
                exact hτ j.castSucc hσi.symm
              · have hτi_ne_j : τ i.castSucc ≠ j.castSucc := fun h => by
                  have hjc : j.castSucc = τ last := Fin.ext rfl
                  exact Fin.castSucc_ne_last i (τ.injective (h.trans hjc))
                by_cases hτil : τ i.castSucc = last
                · have hτ'i : τ' i.castSucc = j.castSucc := by simp [τ', hτil]
                  rw [hτ'i] at hσi
                  exact hij (Fin.castSucc_injective _ hσi)
                · have hτ'i : τ' i.castSucc = τ i.castSucc :=
                    Equiv.swap_apply_of_ne_of_ne hτi_ne_j hτil
                  rw [hτ'i] at hσi
                  exact hτ i.castSucc hσi.symm⟩)
        invFun := fun p =>
          match p with
          | (j, Sum.inl ⟨σ, hσ⟩) =>
            let τ := (extendLastPerm σ).trans (Equiv.swap j.castSucc (Fin.last (k + 1)))
            ⟨τ, fun x hx => by
              by_cases hxl : x = Fin.last (k + 1)
              · subst hxl
                have : τ (Fin.last (k + 1)) = j.castSucc := by simp [τ, extendLastPerm]
                rw [this] at hx
                exact Fin.castSucc_ne_last j hx
              · have hxlt : x.1 < k + 1 := by
                  have := x.2; have hv : x.1 ≠ k + 1 := fun h => hxl (Fin.ext h); omega
                let i : Fin (k + 1) := ⟨x.1, hxlt⟩
                have hxi : i.castSucc = x := Fin.ext rfl
                rw [← hxi] at hx
                have hstep : τ i.castSucc = Equiv.swap j.castSucc (Fin.last (k + 1)) (σ i).castSucc := by
                  simp [τ, extendLastPerm_castSucc]
                rw [hstep] at hx
                by_cases hσj : σ i = j
                · rw [hσj, Equiv.swap_apply_left] at hx
                  exact Fin.castSucc_ne_last i hx.symm
                · have hne1 : (σ i).castSucc ≠ j.castSucc := fun h => hσj (Fin.castSucc_injective _ h)
                  have hne2 : (σ i).castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last _
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hx
                  exact hσ i (Fin.castSucc_injective _ hx)⟩
          | (j, Sum.inr ⟨ρ, hρ⟩) =>
            let σ : Equiv.Perm (Fin (k + 1)) :=
              (Equiv.swap (Fin.last k) j).trans ((extendLastPerm ρ).trans (Equiv.swap (Fin.last k) j))
            let τ := (extendLastPerm σ).trans (Equiv.swap j.castSucc (Fin.last (k + 1)))
            ⟨τ, fun x hx => by
              by_cases hxl : x = Fin.last (k + 1)
              · subst hxl
                have : τ (Fin.last (k + 1)) = j.castSucc := by simp [τ, extendLastPerm_last]
                rw [this] at hx; exact Fin.castSucc_ne_last j hx
              · have hxlt : x.1 < k + 1 := by
                  have := x.2; have hv : x.1 ≠ k + 1 := fun h => hxl (Fin.ext h); omega
                let i : Fin (k + 1) := ⟨x.1, hxlt⟩
                have hxi : i.castSucc = x := Fin.ext rfl
                rw [← hxi] at hx
                have hstep : τ i.castSucc = Equiv.swap j.castSucc (Fin.last (k + 1)) (σ i).castSucc := by
                  simp [τ, extendLastPerm_castSucc]
                rw [hstep] at hx
                by_cases hij : i = j
                · subst hij
                  have hσj : σ i = i := by simp [σ, extendLastPerm_last]
                  rw [hσj, Equiv.swap_apply_left] at hx
                  exact Fin.castSucc_ne_last i hx.symm
                · have hσj : σ i ≠ j := fun h => by
                    have hσjj : σ j = j := by simp [σ, extendLastPerm_last]
                    exact hij (σ.injective (h.trans hσjj.symm))
                  have hne1 : (σ i).castSucc ≠ j.castSucc := fun h => hσj (Fin.castSucc_injective _ h)
                  have hne2 : (σ i).castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last _
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hx
                  have hσi : σ i = i := Fin.castSucc_injective _ hx
                  let w := Equiv.swap (Fin.last k) j i
                  have hwl : w ≠ Fin.last k := fun hw =>
                    hij ((Equiv.swap (Fin.last k) j).injective
                      (hw.trans (Equiv.swap_apply_right (Fin.last k) j).symm))
                  have hwlt : w.1 < k := by
                    have := w.2; have hv : w.1 ≠ k := fun h => hwl (Fin.ext h); omega
                  have hρw : ρ ⟨w.1, hwlt⟩ = ⟨w.1, hwlt⟩ := by
                    have h1 : extendLastPerm ρ w = w := by
                      have := congr_arg (Equiv.swap (Fin.last k) j) hσi
                      simpa [σ, w] using this
                    have hw_eq : (⟨w.1, hwlt⟩ : Fin k).castSucc = w := Fin.ext rfl
                    rw [← hw_eq, extendLastPerm_castSucc] at h1
                    exact Fin.castSucc_injective _ h1
                  exact hρ ⟨w.1, hwlt⟩ hρw⟩
        left_inv := fun ⟨τ, hτ⟩ => by
          dsimp only
          split_ifs with h2
          · refine Subtype.ext (Equiv.ext fun x => ?_)
            by_cases hxl : x = Fin.last (k + 1)
            · subst hxl; simp [extendLastPerm_last]
            · have hxlt : x.1 < k + 1 := by
                have := x.2; have hv : x.1 ≠ k + 1 := fun h => hxl (Fin.ext h); omega
              let i : Fin (k + 1) := ⟨x.1, hxlt⟩
              have hxi : i.castSucc = x := Fin.ext rfl
              rw [← hxi]
              let j : Fin (k + 1) := ⟨(τ (Fin.last (k + 1))).1, by
                have := (τ (Fin.last (k + 1))).2
                have hne : (τ (Fin.last (k + 1))).1 ≠ k + 1 := fun h => hτ _ (Fin.ext h)
                omega⟩
              by_cases hij : i = j
              · have hstep : ∀ (ρ : Equiv.Perm (Fin k)),
                    Equiv.swap j.castSucc (Fin.last (k + 1))
                      (extendLastPerm ((Equiv.swap (Fin.last k) j).trans
                        ((extendLastPerm ρ).trans (Equiv.swap (Fin.last k) j))) j.castSucc) =
                    Fin.last (k + 1) := fun ρ => by
                  rw [extendLastPerm_castSucc, Equiv.trans_apply, Equiv.trans_apply,
                    Equiv.swap_apply_right, extendLastPerm_last, Equiv.swap_apply_left,
                    Equiv.swap_apply_left]
                rw [hij]
                exact (hstep _).trans h2.symm
              · have hwne : Equiv.swap (Fin.last k) j i ≠ Fin.last k := fun hw =>
                  hij ((Equiv.swap (Fin.last k) j).injective
                    (hw.trans (Equiv.swap_apply_right (Fin.last k) j).symm))
                have hwlt : (Equiv.swap (Fin.last k) j i).1 < k := by
                  have := (Equiv.swap (Fin.last k) j i).2
                  have hv : (Equiv.swap (Fin.last k) j i).1 ≠ k := fun h => hwne (Fin.ext h)
                  omega
                let w : Fin k := ⟨(Equiv.swap (Fin.last k) j i).1, hwlt⟩
                have hw_eq : w.castSucc = Equiv.swap (Fin.last k) j i := Fin.ext rfl
                change Equiv.swap j.castSucc (Fin.last (k + 1))
                  (extendLastPerm ((Equiv.swap (Fin.last k) j).trans
                    ((extendLastPerm (restrictLastPerm _ _)).trans (Equiv.swap (Fin.last k) j))) i.castSucc) =
                  τ i.castSucc
                rw [extendLastPerm_castSucc, Equiv.trans_apply, Equiv.trans_apply,
                  ← hw_eq, extendLastPerm_castSucc, restrictLastPerm_castSucc,
                  Equiv.trans_apply, Equiv.trans_apply, hw_eq, Equiv.swap_apply_self,
                  Equiv.swap_apply_self, restrictLastPerm_castSucc, Equiv.trans_apply,
                  Equiv.swap_apply_self]
          · refine Subtype.ext (Equiv.ext fun x => ?_)
            by_cases hxl : x = Fin.last (k + 1)
            · subst hxl; simp [extendLastPerm_last]
            · have hxlt : x.1 < k + 1 := by
                have := x.2; have hv : x.1 ≠ k + 1 := fun h => hxl (Fin.ext h); omega
              let i : Fin (k + 1) := ⟨x.1, hxlt⟩
              have hxi : i.castSucc = x := Fin.ext rfl
              rw [← hxi]
              dsimp only
              rw [Equiv.trans_apply, extendLastPerm_castSucc, restrictLastPerm_castSucc,
                Equiv.trans_apply, Equiv.swap_apply_self]
        right_inv := by
          rintro ⟨j, ⟨σ, hσ⟩ | ⟨ρ, hρ⟩⟩
          · dsimp only
            let τ := (extendLastPerm σ).trans (Equiv.swap j.castSucc (Fin.last (k + 1)))
            have hlast : τ (Fin.last (k + 1)) = j.castSucc := by simp [τ, extendLastPerm_last]
            have hj_eq : (⟨(τ (Fin.last (k + 1))).1, by rw [hlast]; exact j.2⟩ : Fin (k + 1)) = j := by
              ext; simp [hlast]
            have hnot : ¬τ (⟨(τ (Fin.last (k + 1))).1, by rw [hlast]; exact j.2⟩ : Fin (k + 1)).castSucc =
                Fin.last (k + 1) := by
              rw [hj_eq]
              simp only [τ, Equiv.trans_apply, extendLastPerm_castSucc]
              intro hc
              have := (Equiv.swap j.castSucc (Fin.last (k + 1))).injective
                (hc.trans (Equiv.swap_apply_left j.castSucc (Fin.last (k + 1))).symm)
              exact hσ j (Fin.castSucc_injective _ this)
            rw [dif_neg hnot]
            refine Prod.ext hj_eq (congr_arg Sum.inl (Subtype.ext (Equiv.ext fun i => Fin.castSucc_injective _ ?_)))
            dsimp only
            rw [restrictLastPerm_castSucc, Equiv.trans_apply]
            have hstep : ∀ (j' : Fin (k + 1)), j' = j →
                (Equiv.swap j'.castSucc (Fin.last (k + 1))) (τ i.castSucc) = (σ i).castSucc := by
              rintro _ rfl
              simp [τ, extendLastPerm_castSucc]
            exact hstep _ hj_eq
          · dsimp only
            let σ : Equiv.Perm (Fin (k + 1)) :=
              (Equiv.swap (Fin.last k) j).trans ((extendLastPerm ρ).trans (Equiv.swap (Fin.last k) j))
            let τ := (extendLastPerm σ).trans (Equiv.swap j.castSucc (Fin.last (k + 1)))
            have hlast : τ (Fin.last (k + 1)) = j.castSucc := by simp [τ, extendLastPerm_last]
            have hj_eq : (⟨(τ (Fin.last (k + 1))).1, by rw [hlast]; exact j.2⟩ : Fin (k + 1)) = j := by
              ext; simp [hlast]
            have hyes : τ (⟨(τ (Fin.last (k + 1))).1, by rw [hlast]; exact j.2⟩ : Fin (k + 1)).castSucc =
                Fin.last (k + 1) := by
              rw [hj_eq]
              have hσj : σ j = j := by simp [σ, extendLastPerm_last]
              simp [τ, extendLastPerm_castSucc, hσj]
            rw [dif_pos hyes]
            refine Prod.ext hj_eq (congr_arg Sum.inr (Subtype.ext (Equiv.ext fun i => Fin.castSucc_injective _ ?_)))
            dsimp only
            rw [restrictLastPerm_castSucc, Equiv.trans_apply, Equiv.trans_apply]
            have hstep : ∀ (j' : Fin (k + 1))
                (hfix' : (τ.trans (Equiv.swap j'.castSucc (Fin.last (k + 1)))) (Fin.last (k + 1)) = Fin.last (k + 1)),
                j' = j →
                (Equiv.swap (Fin.last k) j')
                  ((restrictLastPerm (τ.trans (Equiv.swap j'.castSucc (Fin.last (k + 1)))) hfix')
                    ((Equiv.swap (Fin.last k) j') i.castSucc)) = (ρ i).castSucc := by
              intro j' hfix' hj'
              subst hj'
              have hres : restrictLastPerm (τ.trans (Equiv.swap j'.castSucc (Fin.last (k + 1)))) hfix' = σ := by
                refine Equiv.ext fun t => Fin.castSucc_injective _ ?_
                rw [restrictLastPerm_castSucc, Equiv.trans_apply, Equiv.trans_apply,
                  Equiv.swap_apply_self, extendLastPerm_castSucc]
              rw [hres]
              simp [σ, extendLastPerm_castSucc]
            exact hstep _ _ hj_eq }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      card_derangements (k + 1), card_derangements k, SmallEntry10.derangements]

/-- Exact count of permutations of `Fin n` moving `m` elements: `choose n m * derangements m`. -/
lemma card_permSupp_eq (n m : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (permSupp σ).card = m)).card =
      Nat.choose n m * SmallEntry10.derangements m := by
  let D (m : ℕ) := {τ : Equiv.Perm (Fin m) // ∀ i : Fin m, τ i ≠ i}
  let toD (S : Finset (Fin n)) (hS : S.card = m) (σ : Equiv.Perm (Fin n))
      (hsupp : permSupp σ = S) : D m :=
    let eS : Fin m ≃ ↥S := (S.orderIsoOfFin hS).toEquiv
    let τ : Equiv.Perm (Fin m) :=
      { toFun := fun t => eS.symm ⟨σ (eS t).1, by
          have hm : (eS t).1 ∈ permSupp σ := hsupp ▸ (eS t).2
          have hne : σ (eS t).1 ≠ (eS t).1 := (Finset.mem_filter.mp hm).2
          have hmem : σ (eS t).1 ∈ permSupp σ := by
            simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun hc => hne (σ.injective hc)
          exact hsupp ▸ hmem⟩
        invFun := fun t => eS.symm ⟨σ.symm (eS t).1, by
          have hm : (eS t).1 ∈ permSupp σ := hsupp ▸ (eS t).2
          have hne : σ (eS t).1 ≠ (eS t).1 := (Finset.mem_filter.mp hm).2
          have hmem : σ.symm (eS t).1 ∈ permSupp σ := by
            simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hc
            have h := congr_arg σ hc
            rw [Equiv.apply_symm_apply] at h
            exact hne h
          exact hsupp ▸ hmem⟩
        left_inv := fun t => by simp
        right_inv := fun t => by simp }
    ⟨τ, fun t hc => by
      have := congr_arg (fun u => (eS u).1) hc
      simp only [τ, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at this
      have hm : (eS t).1 ∈ permSupp σ := hsupp ▸ (eS t).2
      exact (Finset.mem_filter.mp hm).2 this⟩
  have hinj : ∀ (σ₁ σ₂ : Equiv.Perm (Fin n)) (S₁ S₂ : Finset (Fin n))
      (h1 : S₁.card = m) (h2 : S₂.card = m) (hs1 : permSupp σ₁ = S₁) (hs2 : permSupp σ₂ = S₂),
      (S₁, toD S₁ h1 σ₁ hs1) = (S₂, toD S₂ h2 σ₂ hs2) → σ₁ = σ₂ := by
    intro σ₁ σ₂ S₁ S₂ h1 h2 hs1 hs2 heq
    have hS : S₁ = S₂ := congr_arg Prod.fst heq
    subst hS
    have hd : toD S₁ h1 σ₁ hs1 = toD S₁ h2 σ₂ hs2 := congr_arg Prod.snd heq
    let eS : Fin m ≃ ↥S₁ := (S₁.orderIsoOfFin h1).toEquiv
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ S₁
    · have hτ := congr_arg (fun p => p.1 (eS.symm ⟨x, hx⟩)) hd
      have hval := congr_arg (fun t => (eS t).1) hτ
      have hcancel : (S₁.orderEmbOfFin h1) ((S₁.orderIsoOfFin h1).symm ⟨x, hx⟩) = x :=
        congr_arg Subtype.val ((S₁.orderIsoOfFin h1).apply_symm_apply ⟨x, hx⟩)
      have h12 : h1 = h2 := rfl
      simpa [toD, eS, ← h12, hcancel] using hval
    · have hx1 : σ₁ x = x := by rw [← hs1] at hx; simpa [permSupp] using hx
      have hx2 : σ₂ x = x := by rw [← hs2] at hx; simpa [permSupp] using hx
      rw [hx1, hx2]
  have hsurj_eq : ∀ (S' S : Finset (Fin n)) (hS' : S' = S) (h1 : S'.card = m) (hmem : S.card = m)
      (τ : D m) (σ : Equiv.Perm (Fin n)) (hsupp' : permSupp σ = S')
      (hact : ∀ t : Fin m, σ ((S.orderIsoOfFin hmem).toEquiv t).1 = ((S.orderIsoOfFin hmem).toEquiv (τ.1 t)).1),
      (S', toD S' h1 σ hsupp') = (S, τ) := by
    intro S' S hS' h1 hmem τ σ hsupp' hact
    subst hS'
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun t => ?_))
    let eS : Fin m ≃ ↥S' := (S'.orderIsoOfFin hmem).toEquiv
    apply eS.injective
    apply Subtype.ext
    simpa [toD, eS] using hact t
  have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (permSupp σ).card = m)).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card * Fintype.card (D m) := by
    rw [← Finset.card_univ (α := D m), ← Finset.card_product]
    refine Finset.card_bij
      (fun σ hσ => (permSupp σ, toD (permSupp σ) (Finset.mem_filter.mp hσ).2 σ rfl))
      ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true]
      exact (Finset.mem_filter.mp hσ).2
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      exact hinj σ₁ σ₂ (permSupp σ₁) (permSupp σ₂) (Finset.mem_filter.mp hσ₁).2
        (Finset.mem_filter.mp hσ₂).2 rfl rfl heq
    · rintro ⟨S, ⟨τ, hτ⟩⟩ hmem
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true] at hmem
      let eS : Fin m ≃ ↥S := (S.orderIsoOfFin hmem).toEquiv
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun x => if hx : x ∈ S then (eS (τ (eS.symm ⟨x, hx⟩))).1 else x
          invFun := fun x => if hx : x ∈ S then (eS (τ.symm (eS.symm ⟨x, hx⟩))).1 else x
          left_inv := fun x => by
            by_cases hx : x ∈ S
            · simp [hx, (eS _).2]
            · simp [hx]
          right_inv := fun x => by
            by_cases hx : x ∈ S
            · simp [hx, (eS _).2]
            · simp [hx] }
      have hsupp : permSupp σ = S := by
        ext x
        simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and, σ, Equiv.coe_fn_mk]
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, iff_true]
          intro hc
          have hsub : eS (τ (eS.symm ⟨x, hx⟩)) = ⟨x, hx⟩ := Subtype.ext hc
          have := congr_arg eS.symm hsub
          simp only [Equiv.symm_apply_apply] at this
          exact hτ (eS.symm ⟨x, hx⟩) this
        · simp [hx]
      refine ⟨σ, by simp [hsupp, hmem], ?_⟩
      exact hsurj_eq (permSupp σ) S hsupp (by rw [hsupp, hmem]) hmem ⟨τ, hτ⟩ σ rfl (fun t => by
        change (if hx : (eS t).1 ∈ S then (eS (τ (eS.symm ⟨(eS t).1, hx⟩))).1 else (eS t).1) = (eS (τ t)).1
        rw [dif_pos (eS t).2, Subtype.coe_eta, Equiv.symm_apply_apply])
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, card_derangements]

/-- Edge-counting upper bound on `T_m(X)` (`2 ≤ m ≤ n`, `0 ≤ X i j ≤ E`, `X` symmetric):
`T_m(X) ≤ (choose n m * derangements m / (n * (n - 1))) * E^(m - 1) * (∑ i, ∑ j ≠ i, X i j)`. -/
theorem permSupportSum_edge_bound {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) (_hE : 0 ≤ E)
    (hX_nn : ∀ i j, 0 ≤ X i j) (hX_le : ∀ i j, i ≠ j → X i j ≤ E)
    (m : ℕ) (hm_lo : 2 ≤ m) (_hm_hi : m ≤ n) :
    permSupportSum X m ≤
      ((Nat.choose n m * SmallEntry10.derangements m : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ) *
        E ^ (m - 1) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i j) := by
  let Sm := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (permSupp σ).card = m)
  have h1 : (m : ℝ) * permSupportSum X m ≤
      E ^ (m - 1) * ∑ σ ∈ Sm, ∑ i ∈ permSupp σ, X (σ i) i := by
    rw [permSupportSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hcard : (permSupp σ).card = m := (Finset.mem_filter.mp hσ).2
    conv_lhs => rw [← hcard]
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_prod_erase _ _ hi, mul_comm (E ^ (m - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (hX_nn _ _)
    have herase_card : ((permSupp σ).erase i).card = m - 1 := by
      rw [Finset.card_erase_of_mem hi, hcard]
    rw [← herase_card, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun j _ => hX_nn _ _)
      (fun j hj => hX_le _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2)
  -- By `S_n`-conjugation symmetry, every ordered distinct pair `(a, b)` appears equally often!
  have hcnt_pair : ∀ a b : Fin n, a ≠ b →
      ((n * (n - 1) : ℕ) : ℝ) * ((Sm.filter fun σ => σ b = a).card : ℝ) =
        (m : ℝ) * (Sm.card : ℝ) := by
    intro a b hab
    have hconst : ∀ c d : Fin n, c ≠ d →
        (Sm.filter fun σ => σ d = c).card = (Sm.filter fun σ => σ b = a).card := by
      intro c d hcd
      obtain ⟨ρ, hρb, hρa⟩ := exists_perm_pair hab.symm hcd.symm
      refine Finset.card_bij (fun σ _ => ρ⁻¹ * σ * ρ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Sm, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨?_, ?_⟩
        · have hsupp_conj : (permSupp (ρ⁻¹ * σ * ρ)).card = (permSupp σ).card := by
            refine Finset.card_bij (fun i _ => ρ i) ?_ (fun _ _ _ _ h => ρ.injective h) ?_
            · intro i hi
              simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              intro hc; apply hi
              have := congr_arg (⇑ρ⁻¹) hc; simpa [Equiv.Perm.mul_apply] using this
            · intro j hj
              refine ⟨ρ⁻¹ j, ?_, by simp⟩
              simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              intro hc; apply hj
              have := congr_arg ρ hc; simpa [Equiv.Perm.mul_apply] using this
          rw [hsupp_conj, hσ.1]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρb, hσ.2, ← hρa,
            Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      · intro σ₁ _ σ₂ _ h
        have h1' := congr_arg (fun τ => ρ * τ * ρ⁻¹) h
        simpa [mul_assoc] using h1'
      · intro τ hτ
        simp only [Finset.mem_filter, Sm, Finset.mem_univ, true_and] at hτ
        refine ⟨ρ * τ * ρ⁻¹, ?_, by group⟩
        simp only [Finset.mem_filter, Sm, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have hsupp_conj : (permSupp (ρ * τ * ρ⁻¹)).card = (permSupp τ).card := by
            refine Finset.card_bij (fun i _ => ρ⁻¹ i) ?_ (fun _ _ _ _ h => ρ⁻¹.injective h) ?_
            · intro i hi
              simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              intro hc; apply hi
              have := congr_arg ρ hc; simpa [Equiv.Perm.mul_apply] using this
            · intro j hj
              refine ⟨ρ j, ?_, by simp⟩
              simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              intro hc; apply hj
              have := congr_arg (⇑ρ⁻¹) hc; simpa [Equiv.Perm.mul_apply] using this
          rw [hsupp_conj, hτ.1]
        · have hρd : ρ⁻¹ d = b := by rw [← hρb]; simp
          simp [Equiv.Perm.mul_apply, hρd, hτ.2, hρa]
    let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hPcard : P.card = n * (n - 1) := by
      have hP_eq : P = Finset.map
          ⟨fun p : (Σ _ : Fin n, Fin n) => (p.1, p.2),
           fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
             simp only [Prod.mk.injEq] at h
             exact Sigma.ext h.1 (heq_of_eq h.2)⟩
          (Finset.univ.sigma fun i : Fin n => Finset.univ.erase i) := by
        ext ⟨i, j⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma, Finset.mem_erase]
        constructor
        · intro hne; exact ⟨⟨i, j⟩, ⟨hne.symm, trivial⟩, rfl⟩
        · rintro ⟨⟨a', b'⟩, ⟨hne, _⟩, h⟩
          cases h
          exact hne.symm
      rw [hP_eq, Finset.card_map, Finset.card_sigma]
      simp [Finset.card_erase_of_mem]
    have hdouble :
        ∑ p ∈ P, (Sm.filter fun σ => σ p.2 = p.1).card = ∑ σ ∈ Sm, (permSupp σ).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h1' : ∑ p ∈ P, (if σ p.2 = p.1 then 1 else 0) =
          (P.filter fun p => σ p.2 = p.1).card := by rw [Finset.card_filter]
      rw [h1', ← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hp
        simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (by rw [← hp₁.2, ← hp₂.2, h]) h
      · intro i hi
        have hne : σ i ≠ i := (Finset.mem_filter.mp hi).2
        exact ⟨(σ i, i), by simp [P, hne], rfl⟩
    have hlhs_nat : ∑ p ∈ P, (Sm.filter fun σ => σ p.2 = p.1).card =
        n * (n - 1) * (Sm.filter fun σ => σ b = a).card := by
      rw [Finset.sum_congr rfl (fun p hp => hconst p.1 p.2 (Finset.mem_filter.mp hp).2),
        Finset.sum_const, hPcard, smul_eq_mul]
    have hrhs_nat : ∑ σ ∈ Sm, (permSupp σ).card = m * Sm.card := by
      rw [Finset.sum_congr rfl (fun σ hσ => (Finset.mem_filter.mp hσ).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hnat : n * (n - 1) * (Sm.filter fun σ => σ b = a).card = m * Sm.card := by
      rw [← hlhs_nat, hdouble, hrhs_nat]
    exact_mod_cast hnat
  have hsum_eq :
      ((n * (n - 1) : ℕ) : ℝ) * ∑ σ ∈ Sm, ∑ i ∈ permSupp σ, X (σ i) i =
        (m : ℝ) * (Sm.card : ℝ) * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, X a b := by
    rw [show ∑ σ ∈ Sm, ∑ i ∈ permSupp σ, X (σ i) i =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          ((Sm.filter fun σ => σ b = a).card : ℝ) * X a b by
      have h1' : ∑ σ ∈ Sm, ∑ i ∈ permSupp σ, X (σ i) i =
          ∑ σ ∈ Sm, ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
            if σ b = a then X a b else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hswap_ab :
            ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if σ b = a then X a b else 0) =
            ∑ b : Fin n, ∑ a ∈ Finset.univ.erase b, (if σ b = a then X a b else 0) := by
          have hL : ∀ a : Fin n,
              ∑ b ∈ Finset.univ.erase a, (if σ b = a then X a b else 0) =
              ∑ b : Fin n, if b ≠ a then (if σ b = a then X a b else 0) else 0 := fun a => by
            rw [← Finset.sum_filter (p := fun b => b ≠ a)]; congr 1; ext b; simp
          have hR : ∀ b : Fin n,
              ∑ a ∈ Finset.univ.erase b, (if σ b = a then X a b else 0) =
              ∑ a : Fin n, if a ≠ b then (if σ b = a then X a b else 0) else 0 := fun b => by
            rw [← Finset.sum_filter (p := fun a => a ≠ b)]; congr 1; ext a; simp
          simp_rw [hL, hR]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          by_cases hab : a = b <;> simp [hab, Ne.symm]
        rw [hswap_ab]
        have hinner : ∀ b : Fin n,
            (∑ a ∈ Finset.univ.erase b, if σ b = a then X a b else 0) =
              if b ∈ permSupp σ then X (σ b) b else 0 := fun b => by
          by_cases hb : σ b = b
          · simp [permSupp, hb]
          · have hmem : σ b ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
            rw [Finset.sum_ite_eq, if_pos hmem]
            simp [permSupp, hb]
        simp_rw [hinner]
        rw [← Finset.sum_filter]; congr 1; ext b; simp
      rw [h1', Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [← mul_assoc, hcnt_pair a b hab]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hnn1_pos : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := by
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hSm_card : Sm.card = Nat.choose n m * SmallEntry10.derangements m := card_permSupp_eq n m
  have hbound :
      ((n * (n - 1) : ℕ) : ℝ) * ((m : ℝ) * permSupportSum X m) ≤
        E ^ (m - 1) * ((m : ℝ) * (Sm.card : ℝ) *
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, X a b) := by
    rw [← hsum_eq]
    calc
      ((n * (n - 1) : ℕ) : ℝ) * ((m : ℝ) * permSupportSum X m)
        ≤ ((n * (n - 1) : ℕ) : ℝ) * (E ^ (m - 1) * ∑ σ ∈ Sm, ∑ i ∈ permSupp σ, X (σ i) i) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hnn1_pos)
      _ = E ^ (m - 1) * (((n * (n - 1) : ℕ) : ℝ) * ∑ σ ∈ Sm, ∑ i ∈ permSupp σ, X (σ i) i) := by ring
  rw [hSm_card] at hbound
  have hdiv : permSupportSum X m ≤
      ((Nat.choose n m * SmallEntry10.derangements m : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ) *
        E ^ (m - 1) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i j := by
    have hne : ((n * (n - 1) : ℕ) : ℝ) * (m : ℝ) ≠ 0 := ne_of_gt (mul_pos hnn1_pos hm_pos)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hnn1_pos]
    nlinarith [hm_pos]
  exact hdiv

/-! ### Part 3: Matching-Averaged Lieb Bound (`n = 8, 9`) -/

/-- Exact `2 × 2` principal permanent for a correlation matrix: `per(A[{a, b}]) = 1 + |A a b|²`. -/
private lemma permanent_two_block {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsCorrMatrix A)
    {a b : Fin n} (hab : a ≠ b) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ x = a ∨ x = b) :
    ((A.submatrix (Subtype.val : {x : Fin n // p x} → Fin n) (Subtype.val : {x : Fin n // p x} → Fin n)).permanent).re =
      1 + Complex.normSq (A a b) := by
  let e : Fin 2 ≃ {x : Fin n // p x} :=
    { toFun := fun t => if t = 0 then ⟨a, (hp a).mpr (Or.inl rfl)⟩ else ⟨b, (hp b).mpr (Or.inr rfl)⟩
      invFun := fun ⟨x, hx⟩ => if x = a then 0 else 1
      left_inv := fun t => by fin_cases t <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases (hp x).mp hx with rfl | rfl
        · simp
        · simp [hab.symm] }
  have heq : (A.submatrix (Subtype.val : {x : Fin n // p x} → Fin n) (Subtype.val : {x : Fin n // p x} → Fin n)).permanent =
      (A.submatrix (fun t : Fin 2 => (e t).1) (fun t : Fin 2 => (e t).1)).permanent := by
    rw [Matrix.permanent, Matrix.permanent]
    refine (Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_).symm
    refine Fintype.prod_equiv e _ _ fun t => ?_
    simp
  rw [heq, Matrix.permanent]
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hS2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.submatrix_apply, e, Equiv.coe_fn_mk, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
    hA.2 a, hA.2 b, one_mul]
  have hba : A b a = star (A a b) := (hA.1.isHermitian.apply b a).symm
  rw [hba, mul_comm (star (A a b)), mul_star_eq_normSq]
  simp

/-- Matching-averaged Lieb bound for `n = 8` (`ε = 7/20`) and `n = 9` (`ε = 8/25`). -/
private theorem chollet_small_matching {n : ℕ} (hn89 : n = 8 ∨ n = 9) (eps : ℝ)
    (_heps_nn : 0 ≤ eps)
    (hCaa : SmallEntry10.C_aa n eps < 2 / (if n = 8 then (7 : ℝ) else 9))
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsCorrMatrix A)
    (hmax : ∀ i j : Fin n, i ≠ j → ‖A i j‖ ≤ eps) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i = j then 0 else Complex.normSq (A i j)
  let s : ℝ := (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i j) / 2
  have hs_nn : 0 ≤ s :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      by_cases hij : i = j <;> simp [X, hij, Complex.normSq_nonneg]) (by norm_num)
  have hX_nn : ∀ i j, 0 ≤ X i j := fun i j => by
    by_cases hij : i = j <;> simp [X, hij, Complex.normSq_nonneg]
  have hX_le : ∀ i j, i ≠ j → X i j ≤ eps ^ 2 := fun i j hij => by
    simp only [X, Matrix.of_apply, if_neg hij, normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax i j hij) 2
  -- Upper bound: `per(A ⊙ Aᵀ).re ≤ 1 + C_aa n eps * s`
  have hub : ((A ⊙ Aᵀ).permanent).re ≤ 1 + SmallEntry10.C_aa n eps * s := by
    rw [permanent_hadamard_eq_one_add_sum_Tm (by omega) hA]
    have hnn1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rcases hn89 with rfl | rfl <;> norm_num
    rw [SmallEntry10.C_aa, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
    have hm_lo : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_hi : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hTm := permSupportSum_edge_bound (by omega) X (eps ^ 2) (sq_nonneg eps) hX_nn hX_le m hm_lo hm_hi
    refine le_trans hTm ?_
    have h2s : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i j = 2 * s := by simp only [s]; ring
    rw [h2s, hnn1]
    have hne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by rcases hn89 with rfl | rfl <;> norm_num
    field_simp [hne]
    exact le_refl _
  -- Lower bound via `S_n`-averaged 4-pair Lieb partition: `per(A).re ≥ 1 + s / D_n`
  let Dn : ℝ := if n = 8 then 7 else 9
  have hlb : 1 + s / Dn ≤ (A.permanent).re := by
    have hperm_lb : ∀ π : Equiv.Perm (Fin n),
        1 + (X (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) + X (π ⟨2, by omega⟩) (π ⟨3, by omega⟩) +
             X (π ⟨4, by omega⟩) (π ⟨5, by omega⟩) + X (π ⟨6, by omega⟩) (π ⟨7, by omega⟩))
          ≤ (A.permanent).re := by
      intro π
      let Aπ := A.submatrix π π
      have hAπ : IsCorrMatrix Aπ := (hA.submatrix_perm π).1
      have hperπ : (Aπ.permanent).re = (A.permanent).re := by
        rw [(hA.submatrix_perm π).2.1]
      rw [← hperπ]
      have hx0 : 0 ≤ X (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) := hX_nn _ _
      have hx1 : 0 ≤ X (π ⟨2, by omega⟩) (π ⟨3, by omega⟩) := hX_nn _ _
      have hx2 : 0 ≤ X (π ⟨4, by omega⟩) (π ⟨5, by omega⟩) := hX_nn _ _
      have hx3 : 0 ≤ X (π ⟨6, by omega⟩) (π ⟨7, by omega⟩) := hX_nn _ _
      rcases hn89 with rfl | rfl
      · -- `n = 8`: 4 pairs `[2, 2, 2, 2]`
        let part8 : Fin 8 → Fin 4 := fun i => ⟨i.1 / 2, by omega⟩
        have hlieb := lieb_partition Aπ hAπ.1 part8
        have hpair : ∀ r : Fin 4,
            ((Aπ.submatrix (Subtype.val : {a : Fin 8 // part8 a = r} → Fin 8)
              (Subtype.val : {a : Fin 8 // part8 a = r} → Fin 8)).permanent).re =
            1 + X (π ⟨2 * r.1, by omega⟩) (π ⟨2 * r.1 + 1, by omega⟩) := by
          intro r
          have hne : (⟨2 * r.1, by omega⟩ : Fin 8) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
            simp [Fin.ext_iff]
          have h2 := permanent_two_block hAπ hne (fun a => part8 a = r) (fun a => by
            simp only [part8, Fin.ext_iff]; omega)
          rw [h2]
          have hπne : π ⟨2 * r.1, by omega⟩ ≠ π ⟨2 * r.1 + 1, by omega⟩ := π.injective.ne hne
          simp [Aπ, X, hπne]
        rw [Fin.prod_univ_four, hpair 0, hpair 1, hpair 2, hpair 3] at hlieb
        change (1 + X (π ⟨0, by omega⟩) (π ⟨1, by omega⟩)) *
            (1 + X (π ⟨2, by omega⟩) (π ⟨3, by omega⟩)) *
            (1 + X (π ⟨4, by omega⟩) (π ⟨5, by omega⟩)) *
            (1 + X (π ⟨6, by omega⟩) (π ⟨7, by omega⟩)) ≤ Aπ.permanent.re at hlieb
        nlinarith [mul_nonneg hx0 hx1, mul_nonneg hx2 hx3,
          mul_nonneg (add_nonneg hx0 hx1) (add_nonneg hx2 hx3)]
      · -- `n = 9`: 4 pairs + singleton `[2, 2, 2, 2, 1]`
        let part9 : Fin 9 → Fin 5 := fun i => ⟨i.1 / 2, by omega⟩
        have hlieb := lieb_partition Aπ hAπ.1 part9
        have hpair : ∀ (r : Fin 5) (hr : r.1 < 4),
            ((Aπ.submatrix (Subtype.val : {a : Fin 9 // part9 a = r} → Fin 9)
              (Subtype.val : {a : Fin 9 // part9 a = r} → Fin 9)).permanent).re =
            1 + X (π ⟨2 * r.1, by omega⟩) (π ⟨2 * r.1 + 1, by omega⟩) := by
          intro r hr
          have hne : (⟨2 * r.1, by omega⟩ : Fin 9) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
            simp [Fin.ext_iff]
          have h2 := permanent_two_block hAπ hne (fun a => part9 a = r) (fun a => by
            simp only [part9, Fin.ext_iff]; omega)
          rw [h2]
          have hπne : π ⟨2 * r.1, by omega⟩ ≠ π ⟨2 * r.1 + 1, by omega⟩ := π.injective.ne hne
          simp [Aπ, X, hπne]
        have h4 : ((Aπ.submatrix (Subtype.val : {a : Fin 9 // part9 a = 4} → Fin 9)
            (Subtype.val : {a : Fin 9 // part9 a = 4} → Fin 9)).permanent).re = 1 := by
          have : Unique {a : Fin 9 // part9 a = 4} :=
            ⟨⟨⟨8, by simp [part9]⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (Fin.ext (by
              change a.1 = 8
              have := a.2
              simp only [part9, Fin.ext_iff] at ha
              omega))⟩
          rw [Matrix.permanent, Fintype.sum_unique, Fintype.prod_unique]
          simp [hAπ.2]
        rw [Fin.prod_univ_five, hpair 0 (by decide), hpair 1 (by decide), hpair 2 (by decide),
          hpair 3 (by decide), h4, mul_one] at hlieb
        change (1 + X (π ⟨0, by omega⟩) (π ⟨1, by omega⟩)) *
            (1 + X (π ⟨2, by omega⟩) (π ⟨3, by omega⟩)) *
            (1 + X (π ⟨4, by omega⟩) (π ⟨5, by omega⟩)) *
            (1 + X (π ⟨6, by omega⟩) (π ⟨7, by omega⟩)) ≤ Aπ.permanent.re at hlieb
        nlinarith [mul_nonneg hx0 hx1, mul_nonneg hx2 hx3,
          mul_nonneg (add_nonneg hx0 hx1) (add_nonneg hx2 hx3)]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun π _ => hperm_lb π)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    have ha0 := avg_perm_pair (by omega) X ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have ha1 := avg_perm_pair (by omega) X ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.ext_iff])
    have ha2 := avg_perm_pair (by omega) X ⟨4, by omega⟩ ⟨5, by omega⟩ (by simp [Fin.ext_iff])
    have ha3 := avg_perm_pair (by omega) X ⟨6, by omega⟩ ⟨7, by omega⟩ (by simp [Fin.ext_iff])
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have h2s : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i j = 2 * s := by simp only [s]; ring
    rw [h2s] at ha0 ha1 ha2 ha3
    have hmul : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (1 + s / Dn) ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (A.permanent).re := by
      rcases hn89 with rfl | rfl
      · simp only [Dn, ↓reduceIte]
        norm_num at ha0 ha1 ha2 ha3 hsum
        ring_nf at ha0 ha1 ha2 ha3 hsum ⊢
        linarith
      · simp only [Dn, show ¬(9 = 8) by omega, ↓reduceIte]
        norm_num at ha0 ha1 ha2 ha3 hsum
        ring_nf at ha0 ha1 ha2 ha3 hsum ⊢
        linarith
    exact le_of_mul_le_mul_left hmul hcard_pos
  have hsq : 1 + (2 / Dn) * s ≤ ((A.permanent).re) ^ 2 := by
    have hDn_pos : 0 < Dn := by rcases hn89 with rfl | rfl <;> simp [Dn]
    have h1 : (1 + s / Dn) ^ 2 ≤ ((A.permanent).re) ^ 2 := by
      nlinarith [div_nonneg hs_nn (le_of_lt hDn_pos)]
    have h2 : 1 + (2 / Dn) * s ≤ (1 + s / Dn) ^ 2 := by
      have : (1 + s / Dn) ^ 2 - (1 + (2 / Dn) * s) = (s / Dn) ^ 2 := by ring
      nlinarith [sq_nonneg (s / Dn)]
    exact le_trans h2 h1
  nlinarith [hs_nn, hCaa]

theorem chollet_small_n8 (A : Matrix (Fin 8) (Fin 8) ℂ) (hA : IsCorrMatrix A)
    (hmax : ∀ i j : Fin 8, i ≠ j → ‖A i j‖ ≤ 7 / 20) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 :=
  chollet_small_matching (Or.inl rfl) (7 / 20) (by norm_num)
    (by simpa using SmallEntry10.lieb_matching_n8) A hA hmax

theorem chollet_small_n9 (A : Matrix (Fin 9) (Fin 9) ℂ) (hA : IsCorrMatrix A)
    (hmax : ∀ i j : Fin 9, i ≠ j → ‖A i j‖ ≤ 8 / 25) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 :=
  chollet_small_matching (Or.inr rfl) (8 / 25) (by norm_num)
    (by simpa using SmallEntry10.lieb_matching_n9) A hA hmax

/-! ### Part 4: Order `n = 10` Small-Entry Proof (`3 × 3` Triangle Packing + Cycle Deletion) -/

/-- Exact `3 × 3` correlation permanent lower bound `per(C) ≥ 1 + (1 - 2ε/3) S_T`. -/
private lemma permanent_three_block_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsCorrMatrix A)
    {eps : ℝ} (_heps_nn : 0 ≤ eps) (hmax : ∀ i j : Fin n, i ≠ j → ‖A i j‖ ≤ eps)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : Fin n → Prop) [DecidablePred p] (hp : ∀ x, p x ↔ x = a ∨ x = b ∨ x = c) :
    1 + (1 - (2 / 3 : ℝ) * eps) *
      (Complex.normSq (A a b) + Complex.normSq (A a c) + Complex.normSq (A b c)) ≤
    ((A.submatrix (Subtype.val : {x : Fin n // p x} → Fin n) (Subtype.val : {x : Fin n // p x} → Fin n)).permanent).re := by
  let e : Fin 3 ≃ {x : Fin n // p x} :=
    { toFun := fun t =>
        match t with
        | ⟨0, _⟩ => ⟨a, (hp a).mpr (Or.inl rfl)⟩
        | ⟨1, _⟩ => ⟨b, (hp b).mpr (Or.inr (Or.inl rfl))⟩
        | ⟨2, _⟩ => ⟨c, (hp c).mpr (Or.inr (Or.inr rfl))⟩
      invFun := fun ⟨x, hx⟩ => if x = a then 0 else if x = b then 1 else 2
      left_inv := fun t => by fin_cases t <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases (hp x).mp hx with rfl | rfl | rfl
        · simp
        · simp [hab.symm]
        · simp [hac.symm, hbc.symm] }
  have heq : (A.submatrix (Subtype.val : {x : Fin n // p x} → Fin n) (Subtype.val : {x : Fin n // p x} → Fin n)).permanent =
      (A.submatrix (fun t : Fin 3 => (e t).1) (fun t : Fin 3 => (e t).1)).permanent := by
    rw [Matrix.permanent, Matrix.permanent]
    refine (Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_).symm
    refine Fintype.prod_equiv e _ _ fun t => ?_
    simp
  rw [heq]
  let M := A.submatrix (fun t : Fin 3 => (e t).1) (fun t : Fin 3 => (e t).1)
  have hMper : (M.permanent).re =
      1 + Complex.normSq (A a b) + Complex.normSq (A a c) + Complex.normSq (A b c) +
        2 * (A a b * A b c * star (A a c)).re := by
    -- Explicit 6-term expansion of `S_3`
    have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
         Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
    rw [Matrix.permanent, hS3,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.prod_univ_three, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, M, Matrix.submatrix_apply, e, Equiv.coe_fn_mk,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, hA.2 a, hA.2 b, hA.2 c, one_mul, mul_one]
    have hba : A b a = star (A a b) := (hA.1.isHermitian.apply b a).symm
    have hca : A c a = star (A a c) := (hA.1.isHermitian.apply c a).symm
    have hcb : A c b = star (A b c) := (hA.1.isHermitian.apply c b).symm
    simp only [hba, hca, hcb]
    have h1 : A a b * star (A a b) = ((Complex.normSq (A a b) : ℝ) : ℂ) := mul_star_eq_normSq _
    have h2 : A a c * star (A a c) = ((Complex.normSq (A a c) : ℝ) : ℂ) := mul_star_eq_normSq _
    have h3 : A b c * star (A b c) = ((Complex.normSq (A b c) : ℝ) : ℂ) := mul_star_eq_normSq _
    have hcyc : (star (A a b) * star (A b c) * A a c).re = (A a b * A b c * star (A a c)).re := by
      have : star (A a b) * star (A b c) * A a c = star (A a b * A b c * star (A a c)) := by
        simp [star_mul, mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    have hr1 : (star (A a b) * A a b).re = Complex.normSq (A a b) := by rw [star_mul_eq_normSq]; simp
    have hr2 : (star (A a c) * A a c).re = Complex.normSq (A a c) := by rw [star_mul_eq_normSq]; simp
    have hr3 : (star (A b c) * A b c).re = Complex.normSq (A b c) := by rw [star_mul_eq_normSq]; simp
    simp only [Complex.add_re, Complex.one_re]
    have he1 : (A a b * star (A a b)).re = Complex.normSq (A a b) := by rw [h1]; simp
    have he2 : (A a c * star (A a c)).re = Complex.normSq (A a c) := by rw [h2]; simp
    have he3 : (A b c * star (A b c)).re = Complex.normSq (A b c) := by rw [h3]; simp
    have hm2 : (star (A a c) * A a b * A b c).re = (A a b * A b c * star (A a c)).re := by
      congr 1; ring
    linarith
  rw [hMper]
  let x := ‖A a b‖; let y := ‖A a c‖; let z := ‖A b c‖
  have hx : 0 ≤ x := norm_nonneg _; have hy : 0 ≤ y := norm_nonneg _; have hz : 0 ≤ z := norm_nonneg _
  have hxe : x ≤ eps := hmax a b hab; have hye : y ≤ eps := hmax a c hac; have hze : z ≤ eps := hmax b c hbc
  have hre_ge : -(x * y * z) ≤ (A a b * A b c * star (A a c)).re := by
    have hnorm : |(A a b * A b c * star (A a c)).re| ≤ ‖A a b * A b c * star (A a c)‖ :=
      Complex.abs_re_le_norm _
    have hprod : ‖A a b * A b c * star (A a c)‖ = x * y * z := by
      simp [x, y, z]; ring
    rw [hprod] at hnorm
    linarith [(abs_le.mp hnorm).1]
  have hamgm : 3 * (x * y * z) ≤ eps * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h1 : 2 * (y * z) ≤ y ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (y - z)]
    have h2 : 2 * (z * x) ≤ z ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (z - x)]
    have h3 : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hy,
      mul_le_mul_of_nonneg_left h3 hz,
      mul_le_mul_of_nonneg_right hxe (add_nonneg (sq_nonneg y) (sq_nonneg z)),
      mul_le_mul_of_nonneg_right hye (add_nonneg (sq_nonneg z) (sq_nonneg x)),
      mul_le_mul_of_nonneg_right hze (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  rw [normSq_eq_norm_sq (A a b), normSq_eq_norm_sq (A a c), normSq_eq_norm_sq (A b c)]
  change 1 + (1 - 2 / 3 * eps) * (x ^ 2 + y ^ 2 + z ^ 2) ≤ _
  linarith

/-- Elementary logarithmic lower bound: for `y ∈ [0, M10]`, `L6_10 * y ≤ log (1 + y)`. -/
private lemma L6_10_mul_le_log (y : ℝ) (hy0 : 0 ≤ y) (hyM : y ≤ SmallEntry10.M10) :
    SmallEntry10.L6_10 * y ≤ Real.log (1 + y) := by
  have hM0 : 0 < SmallEntry10.M10 := SmallEntry10.M10_mem_Ioo.1
  -- Step 1: `M10 * L6_10 ≤ log (1 + M10)` via derivative `x^6 / (1 + x) ≥ 0` on `[0, M10]`
  have hlogM : SmallEntry10.M10 * SmallEntry10.L6_10 ≤ Real.log (1 + SmallEntry10.M10) := by
    let g : ℝ → ℝ := fun x =>
      Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6)
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) SmallEntry10.M10,
        HasDerivAt g (x ^ 6 / (1 + x)) x := fun x hx => by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log h1x
      have hd2 : HasDerivAt (fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6)
          (1 - x + x ^ 2 - x ^ 3 + x ^ 4 - x ^ 5) x := by
        have hp1 := hasDerivAt_id' x
        have hp2 := (hasDerivAt_pow 2 x).div_const 2
        have hp3 := (hasDerivAt_pow 3 x).div_const 3
        have hp4 := (hasDerivAt_pow 4 x).div_const 4
        have hp5 := (hasDerivAt_pow 5 x).div_const 5
        have hp6 := (hasDerivAt_pow 6 x).div_const 6
        refine (((((hp1.sub hp2).add hp3).sub hp4).add hp5).sub hp6).congr_deriv ?_
        norm_num
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp [h1x]
      ring
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) SmallEntry10.M10) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      rw [(hg_deriv x (interior_subset hx)).deriv]
      exact div_nonneg (by positivity) (by linarith [(interior_subset hx).1])
    have h0le := hmono ⟨le_rfl, le_of_lt hM0⟩ ⟨le_of_lt hM0, le_rfl⟩ (le_of_lt hM0)
    simp only [g, add_zero, Real.log_one] at h0le
    have hpoly : SmallEntry10.M10 * SmallEntry10.L6_10 =
        SmallEntry10.M10 - SmallEntry10.M10 ^ 2 / 2 + SmallEntry10.M10 ^ 3 / 3 -
        SmallEntry10.M10 ^ 4 / 4 + SmallEntry10.M10 ^ 5 / 5 - SmallEntry10.M10 ^ 6 / 6 := by
      simp only [SmallEntry10.L6_10]; ring
    linarith
  -- Step 2: concavity of `log` on `(0, ∞)` gives `(log (1 + M10) / M10) * y ≤ log (1 + y)`
  let t : ℝ := y / SmallEntry10.M10
  have ht0 : 0 ≤ t := div_nonneg hy0 (le_of_lt hM0)
  have ht1 : t ≤ 1 := (div_le_one hM0).mpr hyM
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hcomb := hconc.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + SmallEntry10.M10))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hcomb
  have harg : (1 - t) * 1 + t * (1 + SmallEntry10.M10) = 1 + y := by
    simp only [t]; field_simp [ne_of_gt hM0]; ring
  rw [harg] at hcomb
  have hmul : SmallEntry10.L6_10 * y ≤ t * Real.log (1 + SmallEntry10.M10) := by
    simp only [t, div_mul_eq_mul_div]
    rw [le_div_iff₀ hM0]
    nlinarith [hy0, hlogM]
  exact le_trans hmul hcomb

/-- Next cyclic index `(t + 1) % L` in `Fin L` (`L > 0`). -/
private def nextMod {L : ℕ} (hL : 0 < L) (t : Fin L) : Fin L :=
  ⟨(t.1 + 1) % L, Nat.mod_lt _ hL⟩

/-- Matrix power entry `(X ^ (k + 1)) a b` equals sum over length-`k` intermediate paths. -/
private lemma matrix_pow_apply_sum_paths {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) : ∀ (k : ℕ) (a b : n),
    (X ^ (k + 1)) a b =
      ∑ p : Fin k → n,
        (∏ t : Fin k, X (if _h : t.1 = 0 then a else p ⟨t.1 - 1, by omega⟩) (p t)) *
        X (if h : k = 0 then a else p ⟨k - 1, by omega⟩) b
  | 0, a, b => by
    have : Unique (Fin 0 → n) := ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    simp
  | k + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_sum_paths X k a]
    let e : n × (Fin k → n) ≃ (Fin (k + 1) → n) :=
      { toFun := fun q t => if h : t.1 < k then q.2 ⟨t.1, h⟩ else q.1
        invFun := fun p => (p (Fin.last k), fun t => p t.castSucc)
        left_inv := fun ⟨c, f⟩ => Prod.ext (by simp) (funext fun t => by simp [t.2])
        right_inv := fun p => funext fun t => by
          by_cases h : t.1 < k
          · simp [h, Fin.castSucc]
          · have ht : t = Fin.last k := Fin.ext (by have := t.2; simp only [Fin.val_last]; omega); simp [ht] }
    simp_rw [Finset.sum_mul]
    rw [(Fintype.sum_prod_type (fun q : n × (Fin k → n) =>
      (∏ t : Fin k, X (if h : t.1 = 0 then a else q.2 ⟨t.1 - 1, by omega⟩) (q.2 t)) *
        X (if h : k = 0 then a else q.2 ⟨k - 1, by omega⟩) q.1 * X q.1 b)).symm]
    refine Fintype.sum_equiv e _ _ fun ⟨c, f⟩ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [e, Equiv.coe_fn_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, lt_irrefl]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht0 : t.1 = 0
      · have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) t.2
        have ht_eq : t = ⟨0, hk0⟩ := Fin.ext ht0
        simp [hk0, ht_eq]
      · have hlt1 : t.1 - 1 < k := by omega
        simp [ht0, t.2, hlt1]
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · have hlt : k - 1 < k := by omega
        simp [hk0, hlt]

/-- Exact trace of `X ^ L` (`L ≥ 1`) as a sum over all closed walks `w : Fin L → n`. -/
lemma trace_pow_eq_sum_closed_walks {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) {L : ℕ} (hL : 0 < L) :
    (X ^ L).trace = ∑ w : Fin L → n, ∏ t : Fin L, X (w t) (w (nextMod hL t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  rw [Matrix.trace]
  simp only [Matrix.diag, matrix_pow_apply_sum_paths X k]
  let e : n × (Fin k → n) ≃ (Fin (k + 1) → n) :=
    { toFun := fun q t => if h : t.1 = 0 then q.1 else q.2 ⟨t.1 - 1, by omega⟩
      invFun := fun w => (w ⟨0, hL⟩, fun t => w t.succ)
      left_inv := fun ⟨a, p⟩ => Prod.ext (by simp) (funext fun t => by simp)
      right_inv := fun w => funext fun t => by
        by_cases h0 : t.1 = 0
        · have ht : t = ⟨0, hL⟩ := Fin.ext h0; simp [ht]
        · have ht : (⟨t.1 - 1, by omega⟩ : Fin k).succ = t := Fin.ext (by simp; omega)
          simp [h0, ht] }
  rw [(Fintype.sum_prod_type (fun q : n × (Fin k → n) =>
    (∏ t : Fin k, X (if h : t.1 = 0 then q.1 else q.2 ⟨t.1 - 1, by omega⟩) (q.2 t)) *
      X (if h : k = 0 then q.1 else q.2 ⟨k - 1, by omega⟩) q.1)).symm]
  refine Fintype.sum_equiv e _ _ fun ⟨a, p⟩ => ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have hnext : nextMod hL t.castSucc = t.succ := by
      ext; simp [nextMod, Nat.mod_eq_of_lt (Nat.succ_lt_succ t.2)]
    rw [hnext]
    by_cases ht0 : t.1 = 0
    · have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) t.2
      have htc : t.castSucc = 0 := Fin.ext ht0
      have ht_eq : (⟨0, hk0⟩ : Fin k) = t := Fin.ext ht0.symm
      simp [e, ht0, htc, ht_eq]
    · have htc : t.castSucc ≠ 0 := fun hc => ht0 (congr_arg Fin.val hc)
      simp [e, ht0, htc]
  · have hnext : nextMod hL (Fin.last k) = ⟨0, hL⟩ := by
      ext; simp [nextMod]
    rw [hnext]
    by_cases hk0 : k = 0
    · subst hk0; simp [e]
    · simp [e, hk0]

/-- **Cycle-deletion strong induction (`T_m(X) ≤ P_10 m * N^m` for `0 ≤ m ≤ 10`):**
purely combinatorial injection `(σ, v) ↦ (L, w, σ')` without generating functions! -/
theorem permSupportSum_le_P10_mul_N_pow (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hX_symm : X.IsSymm) (hX_nn : ∀ i j, 0 ≤ X i j) (hX_diag : ∀ i, X i i = 0) :
    let N : ℝ := Real.sqrt (∑ i : Fin 10, ∑ j : Fin 10, X i j ^ 2)
    ∀ m : ℕ, m ≤ 10 → permSupportSum X m ≤ SmallEntry10.P_10 m * N ^ m := by
  intro N
  have htr0 : X.trace = 0 := by simp [Matrix.trace, Matrix.diag, hX_diag]
  have hspec := trace_pow_le_rho_n10 X hX_symm htr0
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm10
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
    · -- `m = 0`
      simp only [permSupportSum, permSupp_card_eq_zero_iff, SmallEntry10.P_10, pow_zero, mul_one]
      rw [show Finset.univ.filter (fun σ : Equiv.Perm (Fin 10) => σ = 1) = {1} by ext; simp]
      simp [permSupp]
    · -- `m = 1`
      simp only [permSupportSum, SmallEntry10.P_10, zero_mul]
      rw [Finset.sum_eq_zero fun σ hσ => (permSupp_card_ne_one σ (Finset.mem_filter.mp hσ).2).elim]
    · -- `2 ≤ m ≤ 10`: cycle-deletion injection on `(σ, v)` with `|supp σ| = m`, `v ∈ supp σ`
      let Sm := Finset.univ.filter (fun σ : Equiv.Perm (Fin 10) => (permSupp σ).card = m)
      have hcycle_exists : ∀ (σ : Equiv.Perm (Fin 10)) (v : Fin 10), ∃ k : ℕ, 0 < k ∧ (σ ^ k) v = v :=
        fun σ v => ⟨orderOf σ, orderOf_pos σ, by simp [pow_orderOf_eq_one]⟩
      let cycLen (σ : Equiv.Perm (Fin 10)) (v : Fin 10) : ℕ :=
        Nat.find (hcycle_exists σ v)
      have hcycLen_pos : ∀ σ v, 0 < cycLen σ v := fun σ v => (Nat.find_spec (hcycle_exists σ v)).1
      have hcycLen_fix : ∀ σ v, (σ ^ cycLen σ v) v = v := fun σ v => (Nat.find_spec (hcycle_exists σ v)).2
      have hcycLen_min : ∀ σ v k, 0 < k → k < cycLen σ v → (σ ^ k) v ≠ v :=
        fun σ v k hk hlt => fun hc => Nat.find_min (hcycle_exists σ v) hlt ⟨hk, hc⟩
      have hcycLen_inj : ∀ σ v, Function.Injective (fun t : Fin (cycLen σ v) => (σ ^ t.1) v) := by
        intro σ v t₁ t₂ h
        have hlt_absurd : ∀ a b : Fin (cycLen σ v), a.1 < b.1 → (σ ^ a.1) v = (σ ^ b.1) v → False := by
          intro a b hlt hab
          have hdiff_pos : 0 < b.1 - a.1 := by omega
          have hdiff_lt : b.1 - a.1 < cycLen σ v := by omega
          have hfix : (σ ^ (b.1 - a.1)) v = v := by
            apply (σ ^ a.1).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact hab.symm
          exact hcycLen_min σ v (b.1 - a.1) hdiff_pos hdiff_lt hfix
        rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
        · exact (hlt_absurd t₁ t₂ hlt h).elim
        · exact Fin.ext heq
        · exact (hlt_absurd t₂ t₁ hgt h.symm).elim
      -- Bound `m * T_m(X) ≤ ∑ L ∈ Icc 2 m, (X ^ L).trace * T_{m - L}(X)`
      have hstep : (m : ℝ) * permSupportSum X m ≤
          ∑ L ∈ Finset.Icc 2 m, (X ^ L).trace * permSupportSum X (m - L) := by
        -- Expand LHS over pairs `(σ, v)` with `σ ∈ Sm` and `v ∈ permSupp σ`
        let Dom := Sm.sigma (fun σ => permSupp σ)
        have hlhs : (m : ℝ) * permSupportSum X m =
            ∑ p ∈ Dom, ∏ i ∈ permSupp p.1, X (p.1 i) i := by
          rw [permSupportSum, Finset.mul_sum, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          dsimp only
          rw [Finset.sum_const, (Finset.mem_filter.mp hσ).2, nsmul_eq_mul]
        rw [hlhs]
        -- Expand RHS over triples `(L, w, σ')`
        let Cod := (Finset.Icc 2 m).sigma fun L =>
          (Finset.univ : Finset (Fin L → Fin 10)) ×ˢ
            (Finset.univ.filter (fun σ' : Equiv.Perm (Fin 10) => (permSupp σ').card = m - L))
        have hrhs : ∑ L ∈ Finset.Icc 2 m, (X ^ L).trace * permSupportSum X (m - L) =
            ∑ q ∈ Cod,
              (if hL : 0 < q.1 then ∏ t : Fin q.1, X (q.2.1 t) (q.2.1 (nextMod hL t)) else 0) *
              ∏ i ∈ permSupp q.2.2, X (q.2.2 i) i := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun L hL => ?_
          have hLpos : 0 < L := by have := (Finset.mem_Icc.mp hL).1; omega
          rw [trace_pow_eq_sum_closed_walks X hLpos, permSupportSum, Finset.sum_product,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ' _ => by simp [hLpos]
        rw [hrhs]
        -- Define the cycle-deletion map `Φ : Dom → Cod`
        let cycSet (σ : Equiv.Perm (Fin 10)) (v : Fin 10) : Finset (Fin 10) :=
          Finset.univ.image fun t : Fin (cycLen σ v) => (σ ^ t.1) v
        have hcycSet_card : ∀ σ v, (cycSet σ v).card = cycLen σ v := fun σ v => by
          rw [Finset.card_image_of_injective _ (hcycLen_inj σ v), Finset.card_univ, Fintype.card_fin]
        have hcycSet_inv : ∀ σ v x, x ∈ cycSet σ v → σ x ∈ cycSet σ v := fun σ v x hx => by
          simp only [cycSet, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨t, rfl⟩ := hx
          refine ⟨nextMod (hcycLen_pos σ v) t, ?_⟩
          by_cases hlt : t.1 + 1 < cycLen σ v
          · simp only [nextMod, Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
          · have heq : t.1 + 1 = cycLen σ v := by omega
            simp only [nextMod, heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
            have := hcycLen_fix σ v
            rw [← heq, pow_succ', Equiv.Perm.mul_apply] at this
            exact this.symm
        have hcycSet_inv_symm : ∀ σ v x, x ∈ cycSet σ v → σ.symm x ∈ cycSet σ v := fun σ v x hx => by
          simp only [cycSet, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨t, rfl⟩ := hx
          by_cases ht0 : t.1 = 0
          · refine ⟨⟨cycLen σ v - 1, by have := hcycLen_pos σ v; omega⟩, ?_⟩
            have h1 : σ ((σ ^ (cycLen σ v - 1)) v) = v := by
              have := hcycLen_fix σ v
              have heq : (cycLen σ v - 1) + 1 = cycLen σ v := by have := hcycLen_pos σ v; omega
              rw [← heq, pow_succ', Equiv.Perm.mul_apply] at this
              exact this
            have := congr_arg σ.symm h1
            simpa [ht0] using this
          · refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
            have h1 : σ ((σ ^ (t.1 - 1)) v) = (σ ^ t.1) v := by
              have heq : (t.1 - 1) + 1 = t.1 := by omega
              rw [← Equiv.Perm.mul_apply, ← pow_succ', heq]
            have := congr_arg σ.symm h1
            simpa using this
        let dropCyc (σ : Equiv.Perm (Fin 10)) (v : Fin 10) : Equiv.Perm (Fin 10) :=
          { toFun := fun x => if x ∈ cycSet σ v then x else σ x
            invFun := fun x => if x ∈ cycSet σ v then x else σ.symm x
            left_inv := fun x => by
              by_cases hx : x ∈ cycSet σ v
              · simp [hx]
              · have hσx : σ x ∉ cycSet σ v := fun hc => hx (by simpa using hcycSet_inv_symm σ v _ hc)
                simp [hx, hσx]
            right_inv := fun x => by
              by_cases hx : x ∈ cycSet σ v
              · simp [hx]
              · have hσx : σ.symm x ∉ cycSet σ v := fun hc => hx (by simpa using hcycSet_inv σ v _ hc)
                simp [hx, hσx] }
        let Φ (p : Σ _ : Equiv.Perm (Fin 10), Fin 10) :
            Σ L : ℕ, (Fin L → Fin 10) × Equiv.Perm (Fin 10) :=
          ⟨cycLen p.1 p.2, (fun t => (p.1 ^ t.1) p.2, dropCyc p.1 p.2)⟩
        have hΦ_mem : ∀ p ∈ Dom, Φ p ∈ Cod := by
          rintro ⟨σ, v⟩ hp
          simp only [Dom, Sm, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hv : σ v ≠ v := (Finset.mem_filter.mp hp.2).2
          have hL2 : 2 ≤ cycLen σ v := by
            have hpos := hcycLen_pos σ v
            by_contra hlt
            have h1 : cycLen σ v = 1 := by omega
            have := hcycLen_fix σ v; rw [h1, pow_one] at this; exact hv this
          have hsub : cycSet σ v ⊆ permSupp σ := by
            intro x hx
            simp only [cycSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
            obtain ⟨t, rfl⟩ := hx
            simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hc
            have h1 : σ v = v := by
              apply (σ ^ t.1).injective
              rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hc]
            exact hv h1
          have hLm : cycLen σ v ≤ m := by
            rw [← hcycSet_card σ v, ← hp.1]
            exact Finset.card_le_card hsub
          have hsupp_drop : permSupp (dropCyc σ v) = permSupp σ \ cycSet σ v := by
            ext x
            simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              dropCyc, Equiv.coe_fn_mk]
            by_cases hx : x ∈ cycSet σ v <;> simp [hx]
          simp only [Cod, Φ, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_univ,
            true_and, Finset.mem_filter]
          refine ⟨⟨hL2, hLm⟩, ?_⟩
          rw [hsupp_drop, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hp.1, hcycSet_card]
        have hΦ_inj : ∀ p₁ ∈ Dom, ∀ p₂ ∈ Dom, Φ p₁ = Φ p₂ → p₁ = p₂ := by
          rintro ⟨σ₁, v₁⟩ hp₁ ⟨σ₂, v₂⟩ hp₂ heq
          have hL : cycLen σ₁ v₁ = cycLen σ₂ v₂ := congr_arg Sigma.fst heq
          have hv : v₁ = v₂ := by
            have h0 : (⟨0, hcycLen_pos σ₁ v₁⟩ : Fin (cycLen σ₁ v₁)).1 = 0 := rfl
            -- Evaluate the walk component at index 0
            have hpair : HEq ((fun t : Fin (cycLen σ₁ v₁) => (σ₁ ^ t.1) v₁), dropCyc σ₁ v₁)
                             ((fun t : Fin (cycLen σ₂ v₂) => (σ₂ ^ t.1) v₂), dropCyc σ₂ v₂) :=
              (Sigma.ext_iff.mp heq).2
            generalize hL1 : cycLen σ₁ v₁ = L1 at hL hpair
            generalize hL2 : cycLen σ₂ v₂ = L2 at hL hpair
            subst hL
            have hw : (fun t : Fin L1 => (σ₁ ^ t.1) v₁) = (fun t : Fin L1 => (σ₂ ^ t.1) v₂) :=
              congr_arg Prod.fst (eq_of_heq hpair)
            have hpos : 0 < L1 := hL1 ▸ hcycLen_pos σ₁ v₁
            have := congr_fun hw ⟨0, hpos⟩
            simpa using this
          subst hv
          have hσ : σ₁ = σ₂ := by
            have hpair : HEq ((fun t : Fin (cycLen σ₁ v₁) => (σ₁ ^ t.1) v₁), dropCyc σ₁ v₁)
                             ((fun t : Fin (cycLen σ₂ v₁) => (σ₂ ^ t.1) v₁), dropCyc σ₂ v₁) :=
              (Sigma.ext_iff.mp heq).2
            have hpos1 : 0 < cycLen σ₁ v₁ := hcycLen_pos σ₁ v₁
            have hpos2 : 0 < cycLen σ₂ v₁ := hcycLen_pos σ₂ v₁
            have hdrop : dropCyc σ₁ v₁ = dropCyc σ₂ v₁ := by
              generalize hL1 : cycLen σ₁ v₁ = L1 at hL hpair
              generalize hL2 : cycLen σ₂ v₁ = L2 at hL hpair
              subst hL
              exact congr_arg Prod.snd (eq_of_heq hpair)
            have hwalk : ∀ t : Fin (cycLen σ₁ v₁),
                (σ₁ ^ t.1) v₁ = (σ₂ ^ t.1) v₁ := by
              intro t
              generalize hL1 : cycLen σ₁ v₁ = L1 at hL hpair t
              generalize hL2 : cycLen σ₂ v₁ = L2 at hL hpair
              subst hL
              exact congr_fun (congr_arg Prod.fst (eq_of_heq hpair)) t
            have hset : cycSet σ₁ v₁ = cycSet σ₂ v₁ := by
              ext x; simp only [cycSet, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, hL ▸ t.2⟩, (hwalk t).symm⟩
              · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, hL.symm ▸ t.2⟩, hwalk ⟨t.1, hL.symm ▸ t.2⟩⟩
            refine Equiv.ext fun x => ?_
            by_cases hx : x ∈ cycSet σ₁ v₁
            · simp only [cycSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
              obtain ⟨t, rfl⟩ := hx
              have hnext1 : σ₁ ((σ₁ ^ t.1) v₁) = (σ₁ ^ (nextMod hpos1 t).1) v₁ := by
                by_cases hlt : t.1 + 1 < cycLen σ₁ v₁
                · simp [nextMod, Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
                · have he : t.1 + 1 = cycLen σ₁ v₁ := by omega
                  simp only [nextMod, he, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
                  have := hcycLen_fix σ₁ v₁; rw [← he, pow_succ', Equiv.Perm.mul_apply] at this; exact this
              have hnext2 : σ₂ ((σ₂ ^ t.1) v₁) = (σ₂ ^ (nextMod hpos1 t).1) v₁ := by
                by_cases hlt : t.1 + 1 < cycLen σ₁ v₁
                · simp [nextMod, Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
                · have he : t.1 + 1 = cycLen σ₂ v₁ := by omega
                  have he1 : t.1 + 1 = cycLen σ₁ v₁ := by omega
                  simp only [nextMod, he1, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
                  have := hcycLen_fix σ₂ v₁; rw [← he, pow_succ', Equiv.Perm.mul_apply] at this; exact this
              rw [hnext1, hwalk t, hnext2, hwalk (nextMod hpos1 t)]
            · have hx2 : x ∉ cycSet σ₂ v₁ := hset ▸ hx
              have hd := congr_fun (congr_arg Equiv.toFun hdrop) x
              simpa [dropCyc, hx, hx2] using hd
          exact Sigma.ext hσ (heq_of_eq rfl)
        have hΦ_val : ∀ p ∈ Dom,
            (∏ i ∈ permSupp p.1, X (p.1 i) i) =
              (if hL : 0 < (Φ p).1 then
                ∏ t : Fin (Φ p).1, X ((Φ p).2.1 t) ((Φ p).2.1 (nextMod hL t)) else 0) *
              ∏ i ∈ permSupp (Φ p).2.2, X ((Φ p).2.2 i) i := by
          rintro ⟨σ, v⟩ hp
          simp only [Dom, Sm, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hv : σ v ≠ v := (Finset.mem_filter.mp hp.2).2
          have hpos := hcycLen_pos σ v
          have hsub : cycSet σ v ⊆ permSupp σ := by
            intro x hx
            simp only [cycSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
            obtain ⟨t, rfl⟩ := hx
            simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hc
            have h1 : σ v = v := by
              apply (σ ^ t.1).injective
              rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hc]
            exact hv h1
          have hsupp_drop : permSupp (dropCyc σ v) = permSupp σ \ cycSet σ v := by
            ext x; simp only [permSupp, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff, dropCyc, Equiv.coe_fn_mk]
            by_cases hx : x ∈ cycSet σ v <;> simp [hx]
          simp only [Φ, dif_pos hpos]
          rw [← Finset.prod_sdiff hsub, mul_comm]
          congr 1
          · rw [Finset.prod_image (fun a _ b _ h => hcycLen_inj σ v h)]
            refine Finset.prod_congr rfl fun t _ => ?_
            have hnext : σ ((σ ^ t.1) v) = (σ ^ (nextMod hpos t).1) v := by
              by_cases hlt : t.1 + 1 < cycLen σ v
              · simp [nextMod, Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
              · have he : t.1 + 1 = cycLen σ v := by omega
                simp only [nextMod, he, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
                have := hcycLen_fix σ v; rw [← he, pow_succ', Equiv.Perm.mul_apply] at this; exact this
            rw [hnext]
            have hsym := congr_fun (congr_fun hX_symm.eq ((σ ^ (nextMod hpos t).1) v)) ((σ ^ t.1) v)
            simpa using hsym.symm
          · rw [hsupp_drop]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hni : i ∉ cycSet σ v := (Finset.mem_sdiff.mp hi).2
            simp [dropCyc, hni]
        -- Sum over injective image `Φ '' Dom ⊆ Cod` (all terms in `Cod` are `≥ 0`)!
        calc
          ∑ p ∈ Dom, ∏ i ∈ permSupp p.1, X (p.1 i) i
            = ∑ q ∈ Dom.image Φ,
                (if hL : 0 < q.1 then ∏ t : Fin q.1, X (q.2.1 t) (q.2.1 (nextMod hL t)) else 0) *
                ∏ i ∈ permSupp q.2.2, X (q.2.2 i) i := by
              rw [Finset.sum_image hΦ_inj]
              exact Finset.sum_congr rfl hΦ_val
          _ ≤ ∑ q ∈ Cod,
                (if hL : 0 < q.1 then ∏ t : Fin q.1, X (q.2.1 t) (q.2.1 (nextMod hL t)) else 0) *
                ∏ i ∈ permSupp q.2.2, X (q.2.2 i) i := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr hΦ_mem) (fun q _ _ => ?_)
              refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ => hX_nn _ _)
              split_ifs
              · exact Finset.prod_nonneg fun _ _ => hX_nn _ _
              · exact le_rfl
      -- Apply spectral bound `tr(X^L) ≤ rho_10 L * N^L` and IH `T_{m - L} ≤ P_10 (m - L) * N^{m - L}`
      have hcomb : (m : ℝ) * permSupportSum X m ≤ (m : ℝ) * (SmallEntry10.P_10 m * N ^ m) := by
        have hm_eq : m = (m - 2) + 2 := by omega
        have hPrec : (m : ℝ) * SmallEntry10.P_10 m =
            ∑ L ∈ Finset.Icc 2 m, SmallEntry10.rho_10 L * SmallEntry10.P_10 (m - L) := by
          conv_lhs => rw [hm_eq, SmallEntry10.P_10_rec]
          have hne : ((m - 2 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel₀ _ hne]
          simp [← hm_eq]
        calc
          (m : ℝ) * permSupportSum X m
            ≤ ∑ L ∈ Finset.Icc 2 m, (X ^ L).trace * permSupportSum X (m - L) := hstep
          _ ≤ ∑ L ∈ Finset.Icc 2 m,
                (SmallEntry10.rho_10 L * N ^ L) * (SmallEntry10.P_10 (m - L) * N ^ (m - L)) := by
              refine Finset.sum_le_sum fun L hL => ?_
              have hL2 : 2 ≤ L := (Finset.mem_Icc.mp hL).1
              have hLm : L ≤ m := (Finset.mem_Icc.mp hL).2
              have htr_nn : 0 ≤ (X ^ L).trace := by
                rw [trace_pow_eq_sum_closed_walks X (by omega)]
                exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hX_nn _ _
              have hTm_nn : 0 ≤ permSupportSum X (m - L) :=
                Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hX_nn _ _
              have hrho_nn : 0 ≤ SmallEntry10.rho_10 L * N ^ L := le_trans htr_nn (hspec L hL2 (by omega))
              exact mul_le_mul (hspec L hL2 (by omega)) (ih (m - L) (by omega) (by omega))
                hTm_nn hrho_nn
          _ = (∑ L ∈ Finset.Icc 2 m, SmallEntry10.rho_10 L * SmallEntry10.P_10 (m - L)) * N ^ m := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun L hL => ?_
              have hLm : L ≤ m := (Finset.mem_Icc.mp hL).2
              calc
                SmallEntry10.rho_10 L * N ^ L * (SmallEntry10.P_10 (m - L) * N ^ (m - L))
                  = SmallEntry10.rho_10 L * SmallEntry10.P_10 (m - L) * (N ^ L * N ^ (m - L)) := by ring
                _ = SmallEntry10.rho_10 L * SmallEntry10.P_10 (m - L) * N ^ m := by
                    rw [← pow_add, Nat.add_sub_of_le hLm]
          _ = (m : ℝ) * (SmallEntry10.P_10 m * N ^ m) := by rw [← hPrec]; ring
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      exact le_of_mul_le_mul_left hcomb hm_pos

/-- **Theorem 3.2 (Order `n = 10` Small-Entry Regime `r ≤ 9/25`):**
every `10 × 10` complex Hermitian PSD correlation matrix with `max_{i ≠ j} |A_{ij}| ≤ 9/25`
satisfies `per(A ⊙ Aᵀ).re ≤ per(A).re²`. -/
theorem chollet_small_n10 (A : Matrix (Fin 10) (Fin 10) ℂ) (hA : IsCorrMatrix A)
    (hmax : ∀ i j : Fin 10, i ≠ j → ‖A i j‖ ≤ SmallEntry10.eps10) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  let X : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j =>
    if i = j then 0 else Complex.normSq (A i j)
  have hX_symm : X.IsSymm := by
    ext i j
    by_cases hij : i = j
    · simp [X, hij]
    · have hji : A j i = star (A i j) := (hA.1.isHermitian.apply j i).symm
      simp [X, hij, Ne.symm hij, hji]
  have hX_nn : ∀ i j, 0 ≤ X i j := fun i j => by
    by_cases hij : i = j <;> simp [X, hij, Complex.normSq_nonneg]
  have hX_diag : ∀ i, X i i = 0 := fun i => by simp [X]
  have hX_le : ∀ i j, i ≠ j → X i j ≤ SmallEntry10.E10 := fun i j hij => by
    simp only [X, Matrix.of_apply, if_neg hij, normSq_eq_norm_sq, SmallEntry10.E10]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax i j hij) 2
  let s : ℝ := (∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, X i j) / 2
  have hs_nn : 0 ≤ s := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hX_nn _ _) (by norm_num)
  have h2s : ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, X i j = 2 * s := by simp only [s]; ring
  have hs_le : 2 * s ≤ 90 * SmallEntry10.E10 := by
    rw [← h2s]
    calc
      ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, X i j
        ≤ ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, SmallEntry10.E10 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            hX_le i j (Finset.mem_erase.mp hj).1.symm
      _ = 90 * SmallEntry10.E10 := by simp [Finset.card_erase_of_mem]; ring
  let N : ℝ := Real.sqrt (∑ i : Fin 10, ∑ j : Fin 10, X i j ^ 2)
  let u : ℝ := Real.sqrt (2 * SmallEntry10.E10 * s)
  have hE_pos : 0 < SmallEntry10.E10 := by norm_num [SmallEntry10.E10, SmallEntry10.eps10]
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 2 * SmallEntry10.E10 * s :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hE_pos)) hs_nn)
  have hN_le_u : N ≤ u := by
    refine Real.sqrt_le_sqrt ?_
    have hsum_le : ∑ i : Fin 10, ∑ j : Fin 10, X i j ^ 2 ≤
        SmallEntry10.E10 * ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, X i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hX_diag i, sq, mul_zero,
        zero_add]
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      nlinarith [hX_nn i j, hX_le i j hne]
    rw [h2s] at hsum_le
    linarith
  have hu_le_max : u ≤ SmallEntry10.uMax10 := by
    have hsq_lt := SmallEntry10.uMax10_sq_gt
    have huMax_nn : 0 ≤ SmallEntry10.uMax10 := by norm_num [SmallEntry10.uMax10, SmallEntry10.E10, SmallEntry10.eps10]
    have hsq_le : u ^ 2 ≤ SmallEntry10.uMax10 ^ 2 := by
      rw [hu_sq]
      nlinarith [hs_le, hE_pos, hsq_lt]
    nlinarith
  -- Step 1: Upper bound `per(A ⊙ Aᵀ).re ≤ 1 + ∑ m ∈ Icc 2 10, min (b1_10 m * u^2) (P_10 m * u^m)`
  have hub : ((A ⊙ Aᵀ).permanent).re ≤
      1 + ∑ m ∈ Finset.Icc 2 10, min (SmallEntry10.b1_10 m * u ^ 2) (SmallEntry10.P_10 m * u ^ m) := by
    rw [permanent_hadamard_eq_one_add_sum_Tm (by omega) hA]
    refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
    have hm_lo : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_hi : m ≤ 10 := (Finset.mem_Icc.mp hm).2
    refine le_min ?_ ?_
    · have hTm := permSupportSum_edge_bound (by omega) X SmallEntry10.E10 (le_of_lt hE_pos)
        hX_nn hX_le m hm_lo hm_hi
      refine le_trans hTm ?_
      rw [h2s, SmallEntry10.b1_10, hu_sq]
      have hpow : SmallEntry10.E10 ^ (m - 1) = SmallEntry10.E10 ^ (m - 2) * SmallEntry10.E10 := by
        rw [← pow_succ]; congr 1; omega
      have h90 : ((10 * (10 - 1) : ℕ) : ℝ) = 90 := by norm_num
      rw [hpow, h90]
      exact le_of_eq (by ring)
    · have hTm := permSupportSum_le_P10_mul_N_pow X hX_symm hX_nn hX_diag m hm_hi
      have hPnn_all : ∀ k : ℕ, 0 ≤ SmallEntry10.P_10 k := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          match k with
          | 0 => simp [SmallEntry10.P_10]
          | 1 => simp [SmallEntry10.P_10]
          | j + 2 =>
            rw [SmallEntry10.P_10_rec]
            refine div_nonneg (Finset.sum_nonneg fun L hL => ?_) (by positivity)
            have hL2 : 2 ≤ L := (Finset.mem_Icc.mp hL).1
            have hrho_nn : 0 ≤ SmallEntry10.rho_10 L := by
              match L with
              | 0 | 1 | 2 | 3 => norm_num [SmallEntry10.rho_10]
              | t + 4 =>
                simp only [SmallEntry10.rho_10]
                split_ifs <;> positivity
            exact mul_nonneg hrho_nn (ihk (j + 2 - L) (by omega))
      exact le_trans hTm (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hN_le_u m) (hPnn_all m))
  -- Step 2: Lower bounds `R1_10 u ≤ per(A).re²` and `R2_10 u ≤ per(A).re²` via `S_{10}`-averaged `[3, 3, 3, 1]` triangle packing!
  let part₀ : Fin 10 → Fin 4 := fun i => ⟨i.1 / 3, by omega⟩
  let S_tri (π : Equiv.Perm (Fin 10)) (r : Fin 3) : ℝ :=
    X (π ⟨3 * r.1, by omega⟩) (π ⟨3 * r.1 + 1, by omega⟩) +
    X (π ⟨3 * r.1, by omega⟩) (π ⟨3 * r.1 + 2, by omega⟩) +
    X (π ⟨3 * r.1 + 1, by omega⟩) (π ⟨3 * r.1 + 2, by omega⟩)
  let S_pack (π : Equiv.Perm (Fin 10)) : ℝ := S_tri π 0 + S_tri π 1 + S_tri π 2
  have hc3_pos : 0 < SmallEntry10.c3_10 := by norm_num [SmallEntry10.c3_10, SmallEntry10.eps10]
  have htri_pack : ∀ π : Equiv.Perm (Fin 10),
      ∏ r : Fin 3, (1 + SmallEntry10.c3_10 * S_tri π r) ≤ (A.permanent).re := by
    intro π
    let Aπ := A.submatrix π π
    have hAπ : IsCorrMatrix Aπ := (hA.submatrix_perm π).1
    have hAπ_max : ∀ i j : Fin 10, i ≠ j → ‖Aπ i j‖ ≤ SmallEntry10.eps10 := fun i j hij =>
      hmax (π i) (π j) (π.injective.ne hij)
    have hperπ : (Aπ.permanent).re = (A.permanent).re := by rw [(hA.submatrix_perm π).2.1]
    rw [← hperπ]
    have hlieb := lieb_partition Aπ hAπ.1 part₀
    have hblk3 : ∀ r : Fin 3,
        1 + SmallEntry10.c3_10 * S_tri π r ≤
          ((Aπ.submatrix (Subtype.val : {a : Fin 10 // part₀ a = r.castSucc} → Fin 10)
            (Subtype.val : {a : Fin 10 // part₀ a = r.castSucc} → Fin 10)).permanent).re := by
      intro r
      have h3 := permanent_three_block_ge hAπ (by norm_num [SmallEntry10.eps10]) hAπ_max
        (a := ⟨3 * r.1, by omega⟩) (b := ⟨3 * r.1 + 1, by omega⟩) (c := ⟨3 * r.1 + 2, by omega⟩)
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (fun x => part₀ x = r.castSucc) (fun x => by simp [part₀, Fin.ext_iff]; omega)
      refine le_trans ?_ h3
      simp [SmallEntry10.c3_10, S_tri, Aπ, X]
    have hblk1 : ((Aπ.submatrix (Subtype.val : {a : Fin 10 // part₀ a = Fin.last 3} → Fin 10)
        (Subtype.val : {a : Fin 10 // part₀ a = Fin.last 3} → Fin 10)).permanent).re = 1 := by
      have : Unique {a : Fin 10 // part₀ a = Fin.last 3} :=
        ⟨⟨⟨9, by simp [part₀]⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (Fin.ext (by
          change a.1 = 9
          have := a.2
          simp only [part₀, Fin.ext_iff, Fin.val_last] at ha
          omega))⟩
      rw [Matrix.permanent, Fintype.sum_unique, Fintype.prod_unique]
      simp [hAπ.2]
    have hprod_le : ∏ r : Fin 3, (1 + SmallEntry10.c3_10 * S_tri π r) ≤
        ∏ r : Fin 4, ((Aπ.submatrix (Subtype.val : {a : Fin 10 // part₀ a = r} → Fin 10)
          (Subtype.val : {a : Fin 10 // part₀ a = r} → Fin 10)).permanent).re := by
      conv_rhs => rw [Fin.prod_univ_castSucc, hblk1, mul_one]
      exact Finset.prod_le_prod (fun r _ => by
        have hSnn : 0 ≤ S_tri π r := add_nonneg (add_nonneg (hX_nn _ _) (hX_nn _ _)) (hX_nn _ _)
        nlinarith) (fun r _ => hblk3 r)
    exact le_trans hprod_le hlieb
  have havg_pack :
      ∑ π : Equiv.Perm (Fin 10), S_pack π =
        (Fintype.card (Equiv.Perm (Fin 10)) : ℝ) * (s / 5) := by
    have hpair_avg : ∀ a b : Fin 10, a ≠ b →
        ∑ π : Equiv.Perm (Fin 10), X (π a) (π b) =
          (Fintype.card (Equiv.Perm (Fin 10)) : ℝ) * (s / 45) := fun a b hab => by
      have h := avg_perm_pair (by omega) X a b hab
      rw [h2s] at h
      norm_num at h
      linarith
    change ∑ π : Equiv.Perm (Fin 10),
      ((X (π 0) (π 1) + X (π 0) (π 2) + X (π 1) (π 2)) +
       (X (π 3) (π 4) + X (π 3) (π 5) + X (π 4) (π 5)) +
       (X (π 6) (π 7) + X (π 6) (π 8) + X (π 7) (π 8))) = _
    simp only [Finset.sum_add_distrib]
    rw [hpair_avg 0 1 (by decide), hpair_avg 0 2 (by decide), hpair_avg 1 2 (by decide),
      hpair_avg 3 4 (by decide), hpair_avg 3 5 (by decide), hpair_avg 4 5 (by decide),
      hpair_avg 6 7 (by decide), hpair_avg 6 8 (by decide), hpair_avg 7 8 (by decide)]
    ring
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin 10)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Bound R1
  have hR1 : SmallEntry10.R1_10 u ≤ ((A.permanent).re) ^ 2 := by
    have hlin : ∀ π : Equiv.Perm (Fin 10), 1 + SmallEntry10.c3_10 * S_pack π ≤ (A.permanent).re := by
      intro π
      have h := htri_pack π
      rw [Fin.prod_univ_three] at h
      have h0 : 0 ≤ SmallEntry10.c3_10 * S_tri π 0 :=
        mul_nonneg (le_of_lt hc3_pos) (add_nonneg (add_nonneg (hX_nn _ _) (hX_nn _ _)) (hX_nn _ _))
      have h1 : 0 ≤ SmallEntry10.c3_10 * S_tri π 1 :=
        mul_nonneg (le_of_lt hc3_pos) (add_nonneg (add_nonneg (hX_nn _ _) (hX_nn _ _)) (hX_nn _ _))
      have h2 : 0 ≤ SmallEntry10.c3_10 * S_tri π 2 :=
        mul_nonneg (le_of_lt hc3_pos) (add_nonneg (add_nonneg (hX_nn _ _) (hX_nn _ _)) (hX_nn _ _))
      have hexp : 1 + SmallEntry10.c3_10 * S_pack π ≤
          (1 + SmallEntry10.c3_10 * S_tri π 0) * (1 + SmallEntry10.c3_10 * S_tri π 1) *
            (1 + SmallEntry10.c3_10 * S_tri π 2) := by
        simp only [S_pack]; nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2,
          mul_nonneg (mul_nonneg h0 h1) h2]
      exact le_trans hexp h
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 10))))
      (fun π _ => hlin π)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, havg_pack] at hsum
    have hper_ge : 1 + SmallEntry10.a1_10 * u ^ 2 ≤ (A.permanent).re := by
      have ha1u : SmallEntry10.a1_10 * u ^ 2 = SmallEntry10.c3_10 * (s / 5) := by
        rw [SmallEntry10.a1_10, hu_sq]; field_simp [ne_of_gt hE_pos]; ring
      rw [ha1u]
      have hmul : (Fintype.card (Equiv.Perm (Fin 10)) : ℝ) * (1 + SmallEntry10.c3_10 * (s / 5)) ≤
          (Fintype.card (Equiv.Perm (Fin 10)) : ℝ) * (A.permanent).re := by linarith
      exact le_of_mul_le_mul_left hmul hcard_pos
    rw [SmallEntry10.R1_10]
    have ha1_nn : 0 ≤ SmallEntry10.a1_10 * u ^ 2 :=
      mul_nonneg (by norm_num [SmallEntry10.a1_10, SmallEntry10.c3_10, SmallEntry10.E10, SmallEntry10.eps10])
        (sq_nonneg u)
    nlinarith [hA.1.permanent_re_nonneg]
  -- Bound R2 via `log (1 + y) ≥ L6_10 * y`, Jensen on convex `exp`, and 6th Taylor truncation!
  have hR2 : SmallEntry10.R2_10 u ≤ ((A.permanent).re) ^ 2 := by
    have hexp_pt : ∀ π : Equiv.Perm (Fin 10),
        Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_pack π) ≤ (A.permanent).re := by
      intro π
      have hterm : ∀ r : Fin 3,
          Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_tri π r) ≤
            1 + SmallEntry10.c3_10 * S_tri π r := by
        intro r
        have hSnn : 0 ≤ S_tri π r := add_nonneg (add_nonneg (hX_nn _ _) (hX_nn _ _)) (hX_nn _ _)
        have hSle : S_tri π r ≤ 3 * SmallEntry10.E10 := by
          have h1 := hX_le (π ⟨3 * r.1, by omega⟩) (π ⟨3 * r.1 + 1, by omega⟩)
            (π.injective.ne (by simp [Fin.ext_iff]))
          have h2 := hX_le (π ⟨3 * r.1, by omega⟩) (π ⟨3 * r.1 + 2, by omega⟩)
            (π.injective.ne (by simp [Fin.ext_iff]))
          have h3 := hX_le (π ⟨3 * r.1 + 1, by omega⟩) (π ⟨3 * r.1 + 2, by omega⟩)
            (π.injective.ne (by simp [Fin.ext_iff]))
          simp only [S_tri]; linarith
        have hy0 : 0 ≤ SmallEntry10.c3_10 * S_tri π r := mul_nonneg (le_of_lt hc3_pos) hSnn
        have hyM : SmallEntry10.c3_10 * S_tri π r ≤ SmallEntry10.M10 := by
          rw [SmallEntry10.M10]; nlinarith
        have hlog := L6_10_mul_le_log (SmallEntry10.c3_10 * S_tri π r) hy0 hyM
        calc
          Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_tri π r)
            = Real.exp (SmallEntry10.L6_10 * (SmallEntry10.c3_10 * S_tri π r)) := by ring_nf
          _ ≤ Real.exp (Real.log (1 + SmallEntry10.c3_10 * S_tri π r)) := Real.exp_le_exp.mpr hlog
          _ = 1 + SmallEntry10.c3_10 * S_tri π r := Real.exp_log (by linarith)
      calc
        Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_pack π)
          = ∏ r : Fin 3, Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_tri π r) := by
              rw [← Real.exp_sum, Fin.sum_univ_three]
              congr 1; simp only [S_pack]; ring
        _ ≤ ∏ r : Fin 3, (1 + SmallEntry10.c3_10 * S_tri π r) :=
              Finset.prod_le_prod (fun _ _ => le_of_lt (Real.exp_pos _)) (fun r _ => hterm r)
        _ ≤ (A.permanent).re := htri_pack π
    -- Jensen's inequality on `Real.convexOn_exp`
    let w : Equiv.Perm (Fin 10) → ℝ := fun _ => (Fintype.card (Equiv.Perm (Fin 10)) : ℝ)⁻¹
    have hw_nn : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 10))), 0 ≤ w π :=
      fun _ _ => inv_nonneg.mpr (le_of_lt hcard_pos)
    have hw_sum : ∑ π : Equiv.Perm (Fin 10), w π = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul]
    have hjensen := convexOn_exp.map_sum_le hw_nn hw_sum
      (fun π _ => Set.mem_univ (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_pack π))
    simp only [smul_eq_mul] at hjensen
    have harg_eq :
        ∑ π : Equiv.Perm (Fin 10), w π * (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_pack π) =
          SmallEntry10.a2_10 * u ^ 2 / 2 := by
      simp only [w, ← Finset.mul_sum, havg_pack, SmallEntry10.a2_10, hu_sq]
      field_simp [ne_of_gt hcard_pos, ne_of_gt hE_pos]
    have hrhs_le :
        ∑ π : Equiv.Perm (Fin 10), w π * Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_pack π) ≤
          (A.permanent).re := by
      calc
        ∑ π : Equiv.Perm (Fin 10), w π * Real.exp (SmallEntry10.c3_10 * SmallEntry10.L6_10 * S_pack π)
          ≤ ∑ π : Equiv.Perm (Fin 10), w π * (A.permanent).re :=
            Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hexp_pt π) (hw_nn π (Finset.mem_univ _))
        _ = (A.permanent).re := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have hexp_half : Real.exp (SmallEntry10.a2_10 * u ^ 2 / 2) ≤ (A.permanent).re := by
      rw [← harg_eq]; exact le_trans hjensen hrhs_le
    have hexp_sq : Real.exp (SmallEntry10.a2_10 * u ^ 2) ≤ ((A.permanent).re) ^ 2 := by
      have hsq' : (Real.exp (SmallEntry10.a2_10 * u ^ 2 / 2)) ^ 2 ≤ ((A.permanent).re) ^ 2 := by
        nlinarith [Real.exp_pos (SmallEntry10.a2_10 * u ^ 2 / 2), hA.1.permanent_re_nonneg]
      rw [sq, ← Real.exp_add, add_halves] at hsq'
      exact hsq'
    have ha2u_nn : 0 ≤ SmallEntry10.a2_10 * u ^ 2 := by
      rw [SmallEntry10.a2_10]
      exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hc3_pos) (le_of_lt SmallEntry10.L6_10_pos))
        (by linarith)) (sq_nonneg u)
    exact le_trans (Real.sum_le_exp_of_nonneg ha2u_nn 7) hexp_sq
  -- Step 3: Apply our kernel-verified real Bernstein master theorem!
  have hmaster := SmallEntry10.small_entry_n10_master u ⟨hu_nn, hu_le_max⟩
  exact le_trans hub (le_trans hmaster (max_le hR1 hR2))

end CholletOrder10.SmallEntryProof
