import Conjectures.LiebOrder5.Defs
import Conjectures.LiebOrder5.BlockLieb

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): General Lieb Block Inequality & CORE #1 (`#45 ch2`)

This file proves:
1. **General Lieb `(n₁, n₂)` Block Permanent Inequality (`lieb_block_split`)** for arbitrary
   `n₁, n₂ : ℕ` and Hermitian PSD `A : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ` via
   crossing-slice Gram positivity (`0 ≤ (L_s(A)).re`), yielding `lieb_block_3_3`, `lieb_block_2_4`,
   and `lieb_block_2_2_2` on `Fin 6`.
2. **Unit-diagonal normalization (`unit_diag_reduction`)** for arbitrary `H ≤ S_6`, `χ : H → ℂ`.
3. **CORE #1 (`#45 ch2`: `C_3 ≀ C_2`, character `(ω, +1)` and `(ω̄, +1)`):**
   - Lemma 6.1: Exact 2-term rational SOS `(1 + a₀)(1 + a₁)(1 + a₂) ≥ 1 + (333/50) √(a₀ a₁ a₂)`.
   - Lemma 6.2: Sharp 3×3 bound `d_ω^{C_3}(B) ≤ 4/3` and
     `per(B) ≥ 1 + (11/5) u + (1/5) u²` for `u = d_ω^{C_3}(B) - 1 ∈ [0, 1/3]` via zero-elevation
     exact homogeneous Bernstein identities over `ℚ`.
   - Lemma 6.3: Exact 2D Bernstein closure on `[0, 1/3]²`.
   - `Q_ω(A) ⪰ 0` Gram-matrix Cauchy-Schwarz bound `|d_ω^{C_3}(C)|² ≤ d_ω^{C_3}(A₁) d_ω^{C_3}(A₂)`.
   - Theorem `core1_c3wrc2_omega_dominance` (and `_minus`, `_json` variants matching `C45`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ## 1. General Lieb `(n₁, n₂)` Block Permanent Inequality via Crossing Slices -/

section LiebBlockSplit

/-- Number of indices in `Fin n₁` mapped into `Sum.inr` by `σ : Perm (Fin n₁ ⊕ Fin n₂)`. -/
def crossingCount {n₁ n₂ : ℕ} (σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isRight)).card

/-- Crossing slice `L_s(A)` of the permanent of a block matrix on `Fin n₁ ⊕ Fin n₂`. -/
def crossingSlice {n₁ n₂ : ℕ} (A : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ) (s : ℕ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂) => crossingCount σ = s),
    permProd A σ

private lemma crossingCount_le_left {n₁ n₂ : ℕ} (σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂)) :
    crossingCount σ ≤ n₁ := by
  unfold crossingCount
  exact le_trans (Finset.card_le_univ _) (by simp)

private lemma crossingCount_eq_right {n₁ n₂ : ℕ} (σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂)) :
    (Finset.univ.filter (fun j : Fin n₂ => (σ (Sum.inr j)).isLeft)).card = crossingCount σ := by
  have h1 :
      (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isLeft)).card +
      (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isRight)).card = n₁ := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isLeft))
        (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isRight)) := by
      rw [Finset.disjoint_filter]
      intro i _ hl hr
      cases h : σ (Sum.inl i) <;> simp [h] at hl hr
    have hunion :
        (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isLeft)) ∪
        (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isRight)) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases σ (Sum.inl i) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h2 :
      (Finset.univ.filter (fun x : Fin n₁ ⊕ Fin n₂ => (σ x).isLeft)).card = n₁ := by
    have hbij :
        (Finset.univ.filter (fun x : Fin n₁ ⊕ Fin n₂ => (σ x).isLeft)).card =
        (Finset.univ.filter (fun y : Fin n₁ ⊕ Fin n₂ => y.isLeft)).card := by
      refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        exact σ.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨σ⁻¹ y, by simp [hy], by simp⟩
    rw [hbij]
    have hcard_inl : (Finset.univ.filter (fun y : Fin n₁ ⊕ Fin n₂ => y.isLeft)).card =
        (Finset.univ : Finset (Fin n₁)).card := by
      refine (Finset.card_bij (fun i _ => Sum.inl i) ?_ ?_ ?_).symm
      · intro i _; simp
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        cases y with
        | inl i => exact ⟨i, Finset.mem_univ i, rfl⟩
        | inr j => simp at hy
    rw [hcard_inl, Finset.card_univ, Fintype.card_fin]
  have h3 :
      (Finset.univ.filter (fun x : Fin n₁ ⊕ Fin n₂ => (σ x).isLeft)).card =
      (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isLeft)).card +
      (Finset.univ.filter (fun j : Fin n₂ => (σ (Sum.inr j)).isLeft)).card := by
    have hsplit :
        (Finset.univ.filter (fun x : Fin n₁ ⊕ Fin n₂ => (σ x).isLeft)) =
        (Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isLeft)).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter (fun j : Fin n₂ => (σ (Sum.inr j)).isLeft)).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x with
      | inl i => simp
      | inr j => simp
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isLeft)).map
          ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter (fun j : Fin n₂ => (σ (Sum.inr j)).isLeft)).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact Sum.inr_ne_inl h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  unfold crossingCount
  omega

private lemma crossingCount_le_right {n₁ n₂ : ℕ} (σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂)) :
    crossingCount σ ≤ n₂ := by
  rw [← crossingCount_eq_right]
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Involution swapping `Sum.inl r ↔ Sum.inr r` for `r < s` and fixing all other elements. -/
private def swapPrefix (n₁ n₂ s : ℕ) (hs1 : s ≤ n₁) (hs2 : s ≤ n₂) :
    Equiv.Perm (Fin n₁ ⊕ Fin n₂) where
  toFun
    | Sum.inl i => if h : i.1 < s then Sum.inr ⟨i.1, by omega⟩ else Sum.inl i
    | Sum.inr j => if h : j.1 < s then Sum.inl ⟨j.1, by omega⟩ else Sum.inr j
  invFun
    | Sum.inl i => if h : i.1 < s then Sum.inr ⟨i.1, by omega⟩ else Sum.inl i
    | Sum.inr j => if h : j.1 < s then Sum.inl ⟨j.1, by omega⟩ else Sum.inr j
  left_inv x := by
    cases x with
    | inl i => dsimp only; split_ifs with h <;> simp [h]
    | inr j => dsimp only; split_ifs with h <;> simp [h]
  right_inv x := by
    cases x with
    | inl i => dsimp only; split_ifs with h <;> simp [h]
    | inr j => dsimp only; split_ifs with h <;> simp [h]

private lemma swapPrefix_mul_self (n₁ n₂ s : ℕ) (hs1 : s ≤ n₁) (hs2 : s ≤ n₂) :
    swapPrefix n₁ n₂ s hs1 hs2 * swapPrefix n₁ n₂ s hs1 hs2 = 1 := by
  ext x
  cases x with
  | inl i =>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, swapPrefix, Equiv.coe_fn_mk]
    split_ifs with h <;> simp [h]
  | inr j =>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, swapPrefix, Equiv.coe_fn_mk]
    split_ifs with h <;> simp [h]

/-- Canonical split `Fin s ⊕ Fin (m - s) ≃ Fin m`. -/
private def finSplitEquiv (m s : ℕ) (hs : s ≤ m) : Fin s ⊕ Fin (m - s) ≃ Fin m where
  toFun
    | Sum.inl r => ⟨r.1, by omega⟩
    | Sum.inr r => ⟨r.1 + s, by omega⟩
  invFun i :=
    if h : i.1 < s then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - s, by omega⟩
  left_inv x := by
    cases x with
    | inl r => simp [r.2]
    | inr r =>
      have h : ¬ (r.1 + s < s) := by omega
      simp only [dif_neg h]
      congr 1; ext; dsimp; omega
  right_inv i := by
    dsimp only
    split_ifs with h
    · rfl
    · ext; dsimp; omega

/-- Number of permutations of `Fin m` mapping `{0, ..., s-1}` into a fixed `s`-subset `S` is
`s! * (m - s)!`. -/
private lemma card_perm_maps_prefix {m s : ℕ} (hs : s ≤ m) (S : Finset (Fin m)) (hS : S.card = s) :
    (Finset.univ.filter (fun α : Equiv.Perm (Fin m) =>
      ∀ r : Fin s, α ⟨r.1, by omega⟩ ∈ S)).card = s.factorial * (m - s).factorial := by
  have hSc : Sᶜ.card = m - s := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have eS : Fin s ≃ {x : Fin m // x ∈ S} := Fintype.equivOfCardEq (by simp [hS])
  have eSc : Fin (m - s) ≃ {x : Fin m // x ∈ Sᶜ} := Fintype.equivOfCardEq (by simp [hS])
  -- Construct one base permutation `π₀` sending `< s` onto `S` and `≥ s` onto `Sᶜ`
  let eSum : Fin s ⊕ Fin (m - s) ≃ Fin m :=
    { toFun := fun x => match x with
        | Sum.inl r => (eS r).1
        | Sum.inr r => (eSc r).1
      invFun := fun y =>
        if hy : y ∈ S then Sum.inl (eS.symm ⟨y, hy⟩)
        else Sum.inr (eSc.symm ⟨y, Finset.mem_compl.mpr hy⟩)
      left_inv := fun x => by
        cases x with
        | inl r =>
          have hmem : (eS r).1 ∈ S := (eS r).2
          simp [hmem]
        | inr r =>
          have hmem : (eSc r).1 ∉ S := Finset.mem_compl.mp (eSc r).2
          simp [hmem]
      right_inv := fun y => by
        by_cases hy : y ∈ S <;> simp [hy] }
  let π₀ : Equiv.Perm (Fin m) := (finSplitEquiv m s hs).symm.trans eSum
  have hπ₀_lt : ∀ r : Fin s, π₀ ⟨r.1, by omega⟩ ∈ S := fun r => by
    have h1 : (finSplitEquiv m s hs).symm ⟨r.1, by omega⟩ = Sum.inl r := by
      simp [finSplitEquiv, r.2]
    change eSum ((finSplitEquiv m s hs).symm ⟨r.1, by omega⟩) ∈ S
    rw [h1]
    exact (eS r).2
  have hπ₀_ge : ∀ r : Fin (m - s), π₀ ⟨r.1 + s, by omega⟩ ∉ S := fun r => by
    have h1 : (finSplitEquiv m s hs).symm ⟨r.1 + s, by omega⟩ = Sum.inr r := by
      have h : ¬ (r.1 + s < s) := by omega
      simp only [finSplitEquiv, Equiv.coe_fn_symm_mk, dif_neg h]
      congr 1; ext; dsimp; omega
    change eSum ((finSplitEquiv m s hs).symm ⟨r.1 + s, by omega⟩) ∉ S
    rw [h1]
    exact Finset.mem_compl.mp (eSc r).2
  have hπ₀_iff : ∀ i : Fin m, π₀ i ∈ S ↔ i.1 < s := fun i => by
    constructor
    · intro hi
      by_contra hlt
      have h' : i = ⟨(i.1 - s) + s, by omega⟩ := by ext; dsimp; omega
      rw [h'] at hi
      exact hπ₀_ge ⟨i.1 - s, by omega⟩ hi
    · intro hlt
      exact hπ₀_lt ⟨i.1, hlt⟩
  let phi : Equiv.Perm (Fin s) × Equiv.Perm (Fin (m - s)) → Equiv.Perm (Fin m) := fun p =>
    π₀ * ((finSplitEquiv m s hs).symm.trans ((Equiv.sumCongr p.1 p.2).trans (finSplitEquiv m s hs)))
  have hbij :
      (Finset.univ.filter (fun α : Equiv.Perm (Fin m) =>
        ∀ r : Fin s, α ⟨r.1, by omega⟩ ∈ S)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin s) × Equiv.Perm (Fin (m - s)))).card := by
    refine (Finset.card_bij (fun p _ => phi p) ?_ ?_ ?_).symm
    · intro p _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun r => ?_⟩
      have hstep : ((finSplitEquiv m s hs).symm.trans
          ((Equiv.sumCongr p.1 p.2).trans (finSplitEquiv m s hs))) ⟨r.1, by omega⟩ =
          ⟨(p.1 r).1, by omega⟩ := by
        simp [finSplitEquiv, r.2]
      change π₀ (((finSplitEquiv m s hs).symm.trans
        ((Equiv.sumCongr p.1 p.2).trans (finSplitEquiv m s hs))) ⟨r.1, by omega⟩) ∈ S
      rw [hstep]
      exact hπ₀_lt (p.1 r)
    · intro p₁ _ p₂ _ h
      have h' := mul_left_cancel h
      apply Prod.ext
      · ext r
        have hr := congr_arg (fun σ : Equiv.Perm (Fin m) => (σ ⟨r.1, by omega⟩).1) h'
        simpa [finSplitEquiv, r.2] using hr
      · ext r
        have hnot : ¬ (r.1 + s < s) := by omega
        have hr := congr_arg (fun σ : Equiv.Perm (Fin m) => (σ ⟨r.1 + s, by omega⟩).1) h'
        simp only [Equiv.trans_apply, finSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
          dif_neg hnot, Equiv.sumCongr_apply, Sum.map_inr] at hr
        have hsub : (⟨r.1 + s - s, by omega⟩ : Fin (m - s)) = r := by ext; dsimp; omega
        rw [hsub] at hr
        omega
    · intro α hα
      have hαS : ∀ r : Fin s, α ⟨r.1, by omega⟩ ∈ S := (Finset.mem_filter.mp hα).2
      let γ : Equiv.Perm (Fin m) := π₀⁻¹ * α
      have hγ_lt : ∀ i : Fin m, i.1 < s → (γ i).1 < s := fun i hi => by
        rw [← hπ₀_iff]
        have : π₀ (γ i) = α i := by simp [γ]
        rw [this]
        exact hαS ⟨i.1, hi⟩
      have hγ_inv_lt : ∀ i : Fin m, i.1 < s → (γ⁻¹ i).1 < s := by
        -- Since `γ` maps `{i | i.1 < s}` injectively into itself, it is surjective on `{i | i.1 < s}`
        have hcard_img :
            ((Finset.univ.filter (fun i : Fin m => i.1 < s)).image γ).card =
            (Finset.univ.filter (fun i : Fin m => i.1 < s)).card :=
          Finset.card_image_of_injective _ γ.injective
        have hsub_img :
            (Finset.univ.filter (fun i : Fin m => i.1 < s)).image γ ⊆
            Finset.univ.filter (fun i : Fin m => i.1 < s) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ_lt x (Finset.mem_filter.mp hx).2⟩
        have heq_img := Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
        intro i hi
        have him : i ∈ (Finset.univ.filter (fun j : Fin m => j.1 < s)).image γ := by
          rw [heq_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rcases Finset.mem_image.mp him with ⟨x, hx, hxi⟩
        have hgx : γ⁻¹ i = x := by rw [← hxi]; simp
        rw [hgx]
        exact (Finset.mem_filter.mp hx).2
      have hγ_ge : ∀ i : Fin m, ¬ (i.1 < s) → ¬ ((γ i).1 < s) := fun i hi hlt => by
        have := hγ_inv_lt (γ i) hlt
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
        exact hi this
      have hγ_inv_ge : ∀ i : Fin m, ¬ (i.1 < s) → ¬ ((γ⁻¹ i).1 < s) := fun i hi hlt => by
        have := hγ_lt (γ⁻¹ i) hlt
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        exact hi this
      let p1 : Equiv.Perm (Fin s) :=
        { toFun := fun r => ⟨(γ ⟨r.1, by omega⟩).1, hγ_lt _ r.2⟩
          invFun := fun r => ⟨(γ⁻¹ ⟨r.1, by omega⟩).1, hγ_inv_lt _ r.2⟩
          left_inv := fun r => by
            ext; dsimp only
            exact congr_arg Fin.val (γ.symm_apply_apply ⟨r.1, by omega⟩)
          right_inv := fun r => by
            ext; dsimp only
            exact congr_arg Fin.val (γ.apply_symm_apply ⟨r.1, by omega⟩) }
      let p2 : Equiv.Perm (Fin (m - s)) :=
        { toFun := fun r =>
            have hge := hγ_ge ⟨r.1 + s, by omega⟩ (by dsimp; omega)
            ⟨(γ ⟨r.1 + s, by omega⟩).1 - s, by omega⟩
          invFun := fun r =>
            have hge := hγ_inv_ge ⟨r.1 + s, by omega⟩ (by dsimp; omega)
            ⟨(γ⁻¹ ⟨r.1 + s, by omega⟩).1 - s, by omega⟩
          left_inv := fun r => by
            have hge := hγ_ge ⟨r.1 + s, by omega⟩ (by dsimp; omega)
            ext; dsimp only
            have heq : (⟨(γ ⟨r.1 + s, by omega⟩).1 - s + s, by omega⟩ : Fin m) =
                γ ⟨r.1 + s, by omega⟩ := by ext; dsimp; omega
            rw [heq]
            change (γ.symm (γ ⟨r.1 + s, by omega⟩)).1 - s = r.1
            rw [Equiv.symm_apply_apply]; dsimp; omega
          right_inv := fun r => by
            have hge := hγ_inv_ge ⟨r.1 + s, by omega⟩ (by dsimp; omega)
            have hinv_eq : (γ.symm ⟨r.1 + s, by omega⟩).1 = (γ⁻¹ ⟨r.1 + s, by omega⟩).1 := rfl
            ext; dsimp only
            have heq : (⟨(γ⁻¹ ⟨r.1 + s, by omega⟩).1 - s + s, by omega⟩ : Fin m) =
                γ⁻¹ ⟨r.1 + s, by omega⟩ := by ext; dsimp; omega
            rw [heq]
            change (γ (γ.symm ⟨r.1 + s, by omega⟩)).1 - s = r.1
            rw [Equiv.apply_symm_apply]; dsimp; omega }
      refine ⟨(p1, p2), Finset.mem_univ _, ?_⟩
      have hγ_eq :
          ((finSplitEquiv m s hs).symm.trans
            ((Equiv.sumCongr p1 p2).trans (finSplitEquiv m s hs))) = γ := by
        ext i
        by_cases hi : i.1 < s
        · simp [finSplitEquiv, hi, p1]
        · have hge := hγ_ge i hi
          simp only [Equiv.trans_apply, finSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            dif_neg hi, Equiv.sumCongr_apply, Sum.map_inr, p2]
          have hsub : (⟨i.1 - s + s, by omega⟩ : Fin m) = i := by ext; dsimp; omega
          rw [hsub]; omega
      show π₀ * ((finSplitEquiv m s hs).symm.trans
        ((Equiv.sumCongr p1 p2).trans (finSplitEquiv m s hs))) = α
      rw [hγ_eq]
      simp [γ]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]

/-- Positivity of every crossing slice `L_s(A)` for any Hermitian PSD block matrix `A`. -/
theorem crossingSlice_re_nonneg {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ} (hA : A.PosSemidef)
    (s : ℕ) (hs1 : s ≤ n₁) (hs2 : s ≤ n₂) :
    0 ≤ (crossingSlice A s).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hA
  let sw := swapPrefix n₁ n₂ s hs1 hs2
  let F : (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) ×
      (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) → Equiv.Perm (Fin n₁ ⊕ Fin n₂) :=
    fun p => Equiv.sumCongr p.2.1 p.1.2 * sw * (Equiv.sumCongr p.1.1 p.2.2)⁻¹
  let v : (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) →
      ((Fin (n₁ - s) → Fin n₁ ⊕ Fin n₂) × (Fin (n₂ - s) → Fin n₁ ⊕ Fin n₂)) → ℂ := fun α t =>
    (∏ r : Fin s, A (Sum.inr (α.2 ⟨r.1, by omega⟩)) (Sum.inl (α.1 ⟨r.1, by omega⟩))) *
    (∏ r : Fin (n₁ - s), U (t.1 r) (Sum.inl (α.1 ⟨r.1 + s, by omega⟩))) *
    (∏ r : Fin (n₂ - s), star (U (t.2 r) (Sum.inr (α.2 ⟨r.1 + s, by omega⟩))))
  have hgram : ∀ α β : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂),
      ∑ t : (Fin (n₁ - s) → Fin n₁ ⊕ Fin n₂) × (Fin (n₂ - s) → Fin n₁ ⊕ Fin n₂),
        star (v α t) * v β t = permProd A (F (α, β)) := by
    intro α β
    have hsum :
        ∑ t : (Fin (n₁ - s) → Fin n₁ ⊕ Fin n₂) × (Fin (n₂ - s) → Fin n₁ ⊕ Fin n₂),
          star (v α t) * v β t =
        (∏ r : Fin s, A (Sum.inl (α.1 ⟨r.1, by omega⟩)) (Sum.inr (α.2 ⟨r.1, by omega⟩))) *
        (∏ r : Fin s, A (Sum.inr (β.2 ⟨r.1, by omega⟩)) (Sum.inl (β.1 ⟨r.1, by omega⟩))) *
        (∏ r : Fin (n₁ - s), A (Sum.inl (α.1 ⟨r.1 + s, by omega⟩)) (Sum.inl (β.1 ⟨r.1 + s, by omega⟩))) *
        (∏ r : Fin (n₂ - s), A (Sum.inr (β.2 ⟨r.1 + s, by omega⟩)) (Sum.inr (α.2 ⟨r.1 + s, by omega⟩))) := by
      have hfactor :
          ∑ t : (Fin (n₁ - s) → Fin n₁ ⊕ Fin n₂) × (Fin (n₂ - s) → Fin n₁ ⊕ Fin n₂),
            star (v α t) * v β t =
          (∏ r : Fin s, star (A (Sum.inr (α.2 ⟨r.1, by omega⟩)) (Sum.inl (α.1 ⟨r.1, by omega⟩)))) *
          (∏ r : Fin s, A (Sum.inr (β.2 ⟨r.1, by omega⟩)) (Sum.inl (β.1 ⟨r.1, by omega⟩))) *
          ((∑ t₁ : Fin (n₁ - s) → Fin n₁ ⊕ Fin n₂,
              ∏ r : Fin (n₁ - s),
                (star (U (t₁ r) (Sum.inl (α.1 ⟨r.1 + s, by omega⟩))) *
                 U (t₁ r) (Sum.inl (β.1 ⟨r.1 + s, by omega⟩)))) *
           (∑ t₂ : Fin (n₂ - s) → Fin n₁ ⊕ Fin n₂,
              ∏ r : Fin (n₂ - s),
                (U (t₂ r) (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) *
                 star (U (t₂ r) (Sum.inr (β.2 ⟨r.1 + s, by omega⟩)))))) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        simp only [v, star_mul', star_prod, star_star, Finset.prod_mul_distrib]
        ring
      have hps1 :
          (∑ t₁ : Fin (n₁ - s) → Fin n₁ ⊕ Fin n₂,
              ∏ r : Fin (n₁ - s),
                (star (U (t₁ r) (Sum.inl (α.1 ⟨r.1 + s, by omega⟩))) *
                 U (t₁ r) (Sum.inl (β.1 ⟨r.1 + s, by omega⟩)))) =
          ∏ r : Fin (n₁ - s), ∑ u : Fin n₁ ⊕ Fin n₂,
            star (U u (Sum.inl (α.1 ⟨r.1 + s, by omega⟩))) *
            U u (Sum.inl (β.1 ⟨r.1 + s, by omega⟩)) :=
        (Fintype.prod_sum (fun (r : Fin (n₁ - s)) (u : Fin n₁ ⊕ Fin n₂) =>
          star (U u (Sum.inl (α.1 ⟨r.1 + s, by omega⟩))) *
          U u (Sum.inl (β.1 ⟨r.1 + s, by omega⟩)))).symm
      have hps2 :
          (∑ t₂ : Fin (n₂ - s) → Fin n₁ ⊕ Fin n₂,
              ∏ r : Fin (n₂ - s),
                (U (t₂ r) (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) *
                 star (U (t₂ r) (Sum.inr (β.2 ⟨r.1 + s, by omega⟩))))) =
          ∏ r : Fin (n₂ - s), ∑ u : Fin n₁ ⊕ Fin n₂,
            U u (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) *
            star (U u (Sum.inr (β.2 ⟨r.1 + s, by omega⟩))) :=
        (Fintype.prod_sum (fun (r : Fin (n₂ - s)) (u : Fin n₁ ⊕ Fin n₂) =>
          U u (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) *
          star (U u (Sum.inr (β.2 ⟨r.1 + s, by omega⟩))))).symm
      rw [hfactor, hps1, hps2]
      have h1 :
          (∏ r : Fin s, star (A (Sum.inr (α.2 ⟨r.1, by omega⟩)) (Sum.inl (α.1 ⟨r.1, by omega⟩)))) =
          ∏ r : Fin s, A (Sum.inl (α.1 ⟨r.1, by omega⟩)) (Sum.inr (α.2 ⟨r.1, by omega⟩)) :=
        Finset.prod_congr rfl fun r _ => star_gram_entry_eq hU _ _
      have h2 :
          (∏ r : Fin (n₁ - s), ∑ u : Fin n₁ ⊕ Fin n₂,
              star (U u (Sum.inl (α.1 ⟨r.1 + s, by omega⟩))) *
              U u (Sum.inl (β.1 ⟨r.1 + s, by omega⟩))) =
          ∏ r : Fin (n₁ - s),
            A (Sum.inl (α.1 ⟨r.1 + s, by omega⟩)) (Sum.inl (β.1 ⟨r.1 + s, by omega⟩)) :=
        Finset.prod_congr rfl fun r _ => (gram_entry_eq hU _ _).symm
      have h3 :
          (∏ r : Fin (n₂ - s), ∑ u : Fin n₁ ⊕ Fin n₂,
              U u (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) *
              star (U u (Sum.inr (β.2 ⟨r.1 + s, by omega⟩)))) =
          ∏ r : Fin (n₂ - s),
            A (Sum.inr (β.2 ⟨r.1 + s, by omega⟩)) (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) :=
        Finset.prod_congr rfl fun r _ => (gram_entry_swap_eq hU _ _).symm
      rw [h1, h2, h3]
      ring
    rw [hsum]
    unfold permProd
    have hprod :
        ∏ x : Fin n₁ ⊕ Fin n₂, A x (F (α, β) x) =
        ∏ y : Fin n₁ ⊕ Fin n₂, A (Equiv.sumCongr α.1 β.2 y) (Equiv.sumCongr β.1 α.2 (sw y)) := by
      refine (Fintype.prod_equiv (Equiv.sumCongr α.1 β.2) _ _ fun y => ?_).symm
      simp only [F, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hprod, Fintype.prod_sum_type,
      ← Fintype.prod_equiv (finSplitEquiv n₁ s hs1) _ _ (fun _ => rfl),
      ← Fintype.prod_equiv (finSplitEquiv n₂ s hs2) _ _ (fun _ => rfl),
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hL1 : ∀ r : Fin s,
        A (Equiv.sumCongr α.1 β.2 (Sum.inl (finSplitEquiv n₁ s hs1 (Sum.inl r))))
          (Equiv.sumCongr β.1 α.2 (sw (Sum.inl (finSplitEquiv n₁ s hs1 (Sum.inl r))))) =
        A (Sum.inl (α.1 ⟨r.1, by omega⟩)) (Sum.inr (α.2 ⟨r.1, by omega⟩)) := fun r => by
      simp [finSplitEquiv, sw, swapPrefix, r.2]
    have hL2 : ∀ r : Fin (n₁ - s),
        A (Equiv.sumCongr α.1 β.2 (Sum.inl (finSplitEquiv n₁ s hs1 (Sum.inr r))))
          (Equiv.sumCongr β.1 α.2 (sw (Sum.inl (finSplitEquiv n₁ s hs1 (Sum.inr r))))) =
        A (Sum.inl (α.1 ⟨r.1 + s, by omega⟩)) (Sum.inl (β.1 ⟨r.1 + s, by omega⟩)) := fun r => by
      have h : ¬ (r.1 + s < s) := by omega
      simp [finSplitEquiv, sw, swapPrefix, h]
    have hR1 : ∀ r : Fin s,
        A (Equiv.sumCongr α.1 β.2 (Sum.inr (finSplitEquiv n₂ s hs2 (Sum.inl r))))
          (Equiv.sumCongr β.1 α.2 (sw (Sum.inr (finSplitEquiv n₂ s hs2 (Sum.inl r))))) =
        A (Sum.inr (β.2 ⟨r.1, by omega⟩)) (Sum.inl (β.1 ⟨r.1, by omega⟩)) := fun r => by
      simp [finSplitEquiv, sw, swapPrefix, r.2]
    have hR2 : ∀ r : Fin (n₂ - s),
        A (Equiv.sumCongr α.1 β.2 (Sum.inr (finSplitEquiv n₂ s hs2 (Sum.inr r))))
          (Equiv.sumCongr β.1 α.2 (sw (Sum.inr (finSplitEquiv n₂ s hs2 (Sum.inr r))))) =
        A (Sum.inr (β.2 ⟨r.1 + s, by omega⟩)) (Sum.inr (α.2 ⟨r.1 + s, by omega⟩)) := fun r => by
      have h : ¬ (r.1 + s < s) := by omega
      simp [finSplitEquiv, sw, swapPrefix, h]
    simp_rw [hL1, hL2, hR1, hR2]
    ring
  have hnonneg :
      0 ≤ (∑ α : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂),
           ∑ β : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂),
             permProd A (F (α, β))).re := by
    let e := Fintype.equivFin (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))
    have h := gram_sos_term_nonneg
      (fun a t => v (e.symm a) t) (fun _ => 1)
      (fun a b => permProd A (F (e.symm a, e.symm b)))
      (fun a b => hgram _ _)
    have heq :
        ∑ a : Fin (Fintype.card _), ∑ b : Fin (Fintype.card _),
          star (1 : ℂ) * (1 : ℂ) * permProd A (F (e.symm a, e.symm b)) =
        ∑ α, ∑ β, permProd A (F (α, β)) := by
      simp only [star_one, one_mul]
      refine Fintype.sum_equiv e.symm _ _ fun a => Fintype.sum_equiv e.symm _ _ fun b => rfl
    rwa [heq] at h
  -- Fiberwise counting: every `σ` with `crossingCount σ = s` has fiber size `(s! (n₁-s)!) * (s! (n₂-s)!)`
  let mult : ℕ := (s.factorial * (n₁ - s).factorial) * (s.factorial * (n₂ - s).factorial)
  have hcount :
      ∑ α : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂),
      ∑ β : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂), permProd A (F (α, β)) =
      (mult : ℂ) * crossingSlice A s := by
    have hfib :
        ∑ p : (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) ×
              (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)), permProd A (F p) =
        ∑ σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂),
          ((Finset.univ.filter (fun p => F p = σ)).card : ℂ) * permProd A σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      calc
        ∑ p ∈ Finset.univ.filter (fun p => F p = σ), permProd A (F p)
            = ∑ _p ∈ Finset.univ.filter (fun p => F p = σ), permProd A σ :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ((Finset.univ.filter (fun p => F p = σ)).card : ℂ) * permProd A σ := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Fintype.sum_prod_type', hfib]
    unfold crossingSlice
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hF_cross : ∀ p, crossingCount (F p) = s := fun p => by
      unfold crossingCount
      have hset :
          Finset.univ.filter (fun i : Fin n₁ => (F p (Sum.inl i)).isRight) =
          Finset.univ.image (fun r : Fin s => p.1.1 ⟨r.1, by omega⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        have hval : F p (Sum.inl i) =
            Equiv.sumCongr p.2.1 p.1.2 (sw (Sum.inl (p.1.1⁻¹ i))) := by
          simp [F, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rw [hval]
        by_cases hlt : (p.1.1.symm i).1 < s
        · constructor
          · intro _
            refine ⟨⟨(p.1.1.symm i).1, hlt⟩, ?_⟩
            have : (⟨(p.1.1.symm i).1, by omega⟩ : Fin n₁) = p.1.1.symm i := by ext; rfl
            rw [this, Equiv.apply_symm_apply]
          · intro _
            simp [sw, swapPrefix, Equiv.Perm.inv_def, hlt]
        · constructor
          · intro hr
            simp [sw, swapPrefix, Equiv.Perm.inv_def, hlt] at hr
          · rintro ⟨r, hr⟩
            have hinv : p.1.1.symm i = ⟨r.1, by omega⟩ := by rw [← hr]; simp
            rw [hinv] at hlt
            exact absurd r.2 hlt
      rw [hset, Finset.card_image_of_injective _ (fun r₁ r₂ h => by
        have := p.1.1.injective h
        exact Fin.ext (by simpa using congr_arg Fin.val this)), Finset.card_univ, Fintype.card_fin]
    split_ifs with hσ
    · congr 1
      norm_cast
      let S := Finset.univ.filter (fun i : Fin n₁ => (σ (Sum.inl i)).isRight)
      let T' := Finset.univ.filter (fun j : Fin n₂ => (σ (Sum.inr j)).isLeft)
      have hS_card : S.card = s := hσ
      have hT'_card : T'.card = s := by rw [crossingCount_eq_right]; exact hσ
      let Aset := Finset.univ.filter (fun α₁ : Equiv.Perm (Fin n₁) =>
        ∀ r : Fin s, α₁ ⟨r.1, by omega⟩ ∈ S)
      let Bset := Finset.univ.filter (fun β₂ : Equiv.Perm (Fin n₂) =>
        ∀ r : Fin s, β₂ ⟨r.1, by omega⟩ ∈ T')
      have hfib_bij : (Finset.univ.filter (fun p => F p = σ)).card = (Aset ×ˢ Bset).card := by
        refine Finset.card_bij (fun p _ => (p.1.1, p.2.2)) ?_ ?_ ?_
        · intro p hp
          have hFp : F p = σ := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩⟩
          · dsimp only [S]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hval : F p (Sum.inl (p.1.1 ⟨r.1, by omega⟩)) =
                Sum.inr (p.1.2 ⟨r.1, by omega⟩) := by
              simp [F, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, sw, swapPrefix, r.2]
            rw [hFp] at hval
            rw [hval]; rfl
          · dsimp only [T']
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hval : F p (Sum.inr (p.2.2 ⟨r.1, by omega⟩)) =
                Sum.inl (p.2.1 ⟨r.1, by omega⟩) := by
              simp [F, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, sw, swapPrefix, r.2]
            rw [hFp] at hval
            rw [hval]; rfl
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : F p₁ = σ := (Finset.mem_filter.mp hp₁).2
          have h2 : F p₂ = σ := (Finset.mem_filter.mp hp₂).2
          have hα1 : p₁.1.1 = p₂.1.1 := (Prod.mk.inj heq).1
          have hβ2 : p₁.2.2 = p₂.2.2 := (Prod.mk.inj heq).2
          have hsum_eq : Equiv.sumCongr p₁.2.1 p₁.1.2 = Equiv.sumCongr p₂.2.1 p₂.1.2 := by
            have h12 : F p₁ = F p₂ := h1.trans h2.symm
            dsimp only [F] at h12
            rw [hα1, hβ2] at h12
            exact mul_right_cancel (mul_right_cancel h12)
          have hβ1 : p₁.2.1 = p₂.2.1 := by
            ext i
            have := congr_arg (fun e : Equiv.Perm (Fin n₁ ⊕ Fin n₂) => e (Sum.inl i)) hsum_eq
            exact congr_arg Fin.val (@Sum.inl.inj (Fin n₁) (Fin n₂) _ _ (by simpa using this))
          have hα2 : p₁.1.2 = p₂.1.2 := by
            ext j
            have := congr_arg (fun e : Equiv.Perm (Fin n₁ ⊕ Fin n₂) => e (Sum.inr j)) hsum_eq
            exact congr_arg Fin.val (@Sum.inr.inj (Fin n₁) (Fin n₂) _ _ (by simpa using this))
          exact Prod.ext (Prod.ext hα1 hα2) (Prod.ext hβ1 hβ2)
        · intro q hq
          rcases q with ⟨α₁, β₂⟩
          rw [Finset.mem_product] at hq
          have hα₁ : ∀ r : Fin s, α₁ ⟨r.1, by omega⟩ ∈ S := (Finset.mem_filter.mp hq.1).2
          have hβ₂ : ∀ r : Fin s, β₂ ⟨r.1, by omega⟩ ∈ T' := (Finset.mem_filter.mp hq.2).2
          -- Since `α₁` maps `{r < s}` injectively into `S` of card `s`, it maps `≥ s` outside `S`
          have hα₁_iff : ∀ i : Fin n₁, α₁ i ∈ S ↔ i.1 < s := by
            have himg_sub : (Finset.univ.image (fun r : Fin s => α₁ ⟨r.1, by omega⟩)) ⊆ S := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
              exact hα₁ r
            have hinj1 : Function.Injective (fun r : Fin s => α₁ ⟨r.1, by omega⟩) :=
              fun r₁ r₂ h => Fin.ext (by simpa using congr_arg Fin.val (α₁.injective h))
            have himg_card :
                (Finset.univ.image (fun r : Fin s => α₁ ⟨r.1, by omega⟩)).card = s := by
              rw [Finset.card_image_of_injective _ hinj1, Finset.card_univ, Fintype.card_fin]
            have himg_eq : Finset.univ.image (fun r : Fin s => α₁ ⟨r.1, by omega⟩) = S :=
              Finset.eq_of_subset_of_card_le himg_sub (by omega)
            intro i
            rw [← himg_eq, Finset.mem_image]
            constructor
            · rintro ⟨r, _, hr⟩
              have hi := α₁.injective hr
              rw [← hi]; exact r.2
            · intro hi
              exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
          have hβ₂_iff : ∀ j : Fin n₂, β₂ j ∈ T' ↔ j.1 < s := by
            have himg_sub : (Finset.univ.image (fun r : Fin s => β₂ ⟨r.1, by omega⟩)) ⊆ T' := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
              exact hβ₂ r
            have hinj2 : Function.Injective (fun r : Fin s => β₂ ⟨r.1, by omega⟩) :=
              fun r₁ r₂ h => Fin.ext (by simpa using congr_arg Fin.val (β₂.injective h))
            have himg_card :
                (Finset.univ.image (fun r : Fin s => β₂ ⟨r.1, by omega⟩)).card = s := by
              rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]
            have himg_eq : Finset.univ.image (fun r : Fin s => β₂ ⟨r.1, by omega⟩) = T' :=
              Finset.eq_of_subset_of_card_le himg_sub (by omega)
            intro j
            rw [← himg_eq, Finset.mem_image]
            constructor
            · rintro ⟨r, _, hr⟩
              have hj := β₂.injective hr
              rw [← hj]; exact r.2
            · intro hj
              exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
          let τ : Equiv.Perm (Fin n₁ ⊕ Fin n₂) := σ * Equiv.sumCongr α₁ β₂ * sw
          have hτ_inl : ∀ i : Fin n₁, (τ (Sum.inl i)).isLeft := fun i => by
            dsimp only [τ, Equiv.Perm.mul_apply, sw, swapPrefix, Equiv.coe_fn_mk]
            split_ifs with hi
            · have hmem : β₂ ⟨i.1, by omega⟩ ∈ T' := hβ₂ ⟨i.1, hi⟩
              exact (Finset.mem_filter.mp hmem).2
            · have hnot : α₁ i ∉ S := fun h => hi ((hα₁_iff i).mp h)
              have hnr : ¬ (σ (Sum.inl (α₁ i))).isRight := fun hr =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
              cases h : σ (Sum.inl (α₁ i)) <;> simp [h] at hnr ⊢
          have hτ_inr : ∀ j : Fin n₂, (τ (Sum.inr j)).isRight := fun j => by
            dsimp only [τ, Equiv.Perm.mul_apply, sw, swapPrefix, Equiv.coe_fn_mk]
            split_ifs with hj
            · have hmem : α₁ ⟨j.1, by omega⟩ ∈ S := hα₁ ⟨j.1, hj⟩
              exact (Finset.mem_filter.mp hmem).2
            · have hnot : β₂ j ∉ T' := fun h => hj ((hβ₂_iff j).mp h)
              have hnl : ¬ (σ (Sum.inr (β₂ j))).isLeft := fun hl =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
              cases h : σ (Sum.inr (β₂ j)) <;> simp [h] at hnl ⊢
          have hτ_inv_inl : ∀ i : Fin n₁, (τ⁻¹ (Sum.inl i)).isLeft := fun i => by
            cases h : τ⁻¹ (Sum.inl i) with
            | inl k => rfl
            | inr j =>
              have h1 := hτ_inr j
              have h2 : τ (Sum.inr j) = Sum.inl i := by rw [← h]; simp
              rw [h2] at h1; simp at h1
          have hτ_inv_inr : ∀ j : Fin n₂, (τ⁻¹ (Sum.inr j)).isRight := fun j => by
            cases h : τ⁻¹ (Sum.inr j) with
            | inr k => rfl
            | inl i =>
              have h1 := hτ_inl i
              have h2 : τ (Sum.inl i) = Sum.inr j := by rw [← h]; simp
              rw [h2] at h1; simp at h1
          let β₁ : Equiv.Perm (Fin n₁) :=
            { toFun := fun i => (τ (Sum.inl i)).getLeft (hτ_inl i)
              invFun := fun i => (τ⁻¹ (Sum.inl i)).getLeft (hτ_inv_inl i)
              left_inv := fun i => by
                dsimp only
                apply @Sum.inl.inj (Fin n₁) (Fin n₂)
                rw [Sum.inl_getLeft, Sum.inl_getLeft, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
              right_inv := fun i => by
                dsimp only
                apply @Sum.inl.inj (Fin n₁) (Fin n₂)
                rw [Sum.inl_getLeft, Sum.inl_getLeft, Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
          let α₂ : Equiv.Perm (Fin n₂) :=
            { toFun := fun j => (τ (Sum.inr j)).getRight (hτ_inr j)
              invFun := fun j => (τ⁻¹ (Sum.inr j)).getRight (hτ_inv_inr j)
              left_inv := fun j => by
                dsimp only
                apply @Sum.inr.inj (Fin n₁) (Fin n₂)
                rw [Sum.inr_getRight, Sum.inr_getRight, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
              right_inv := fun j => by
                dsimp only
                apply @Sum.inr.inj (Fin n₁) (Fin n₂)
                rw [Sum.inr_getRight, Sum.inr_getRight, Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
          have hτ_eq : Equiv.sumCongr β₁ α₂ = τ := by
            ext x
            cases x with
            | inl i => exact Sum.inl_getLeft (τ (Sum.inl i)) (hτ_inl i)
            | inr j => exact Sum.inr_getRight (τ (Sum.inr j)) (hτ_inr j)
          refine ⟨((α₁, α₂), (β₁, β₂)), ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          show Equiv.sumCongr β₁ α₂ * sw * (Equiv.sumCongr α₁ β₂)⁻¹ = σ
          rw [hτ_eq]
          dsimp only [τ]
          rw [mul_assoc (σ * Equiv.sumCongr α₁ β₂) sw sw, swapPrefix_mul_self, mul_one,
            mul_inv_cancel_right]
      rw [hfib_bij, Finset.card_product,
        card_perm_maps_prefix hs1 S hS_card, card_perm_maps_prefix hs2 T' hT'_card]
    · have hemp : Finset.univ.filter (fun p => F p = σ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hFp
        exact hσ (by rw [← hFp]; exact hF_cross p)
      rw [hemp]; simp
  rw [hcount] at hnonneg
  have hmult_pos : (0 : ℝ) < (mult : ℝ) := by
    have : 0 < mult := by
      dsimp only [mult]
      positivity
    exact Nat.cast_pos.mpr this
  have hre : ((mult : ℂ) * crossingSlice A s).re = (mult : ℝ) * (crossingSlice A s).re := by
    have : (mult : ℂ) = ((mult : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.re_ofReal_mul]
  rw [hre] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg hmult_pos

private lemma crossingSlice_zero_eq {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ) :
    crossingSlice A 0 =
      (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent := by
  unfold crossingSlice
  rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine (Finset.sum_bij (fun p _ => Equiv.sumCongr p.1 p.2) ?_ ?_ ?_ ?_).symm
  · intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold crossingCount
    have : Finset.univ.filter (fun i : Fin n₁ => (Equiv.sumCongr p.1 p.2 (Sum.inl i)).isRight) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; simp
    rw [this]; rfl
  · intro p₁ _ p₂ _ h
    apply Prod.ext
    · ext i
      have := congr_arg (fun e : Equiv.Perm (Fin n₁ ⊕ Fin n₂) => e (Sum.inl i)) h
      exact congr_arg Fin.val (@Sum.inl.inj (Fin n₁) (Fin n₂) _ _ (by simpa using this))
    · ext j
      have := congr_arg (fun e : Equiv.Perm (Fin n₁ ⊕ Fin n₂) => e (Sum.inr j)) h
      exact congr_arg Fin.val (@Sum.inr.inj (Fin n₁) (Fin n₂) _ _ (by simpa using this))
  · intro σ hσ
    have h0 : crossingCount σ = 0 := (Finset.mem_filter.mp hσ).2
    have hσ_inl : ∀ i : Fin n₁, (σ (Sum.inl i)).isLeft := fun i => by
      have hemp : Finset.univ.filter (fun k : Fin n₁ => (σ (Sum.inl k)).isRight) = ∅ :=
        Finset.card_eq_zero.mp h0
      have hnr : ¬ (σ (Sum.inl i)).isRight :=
        (Finset.filter_eq_empty_iff.mp hemp) (Finset.mem_univ i)
      cases h : σ (Sum.inl i) <;> simp [h] at hnr ⊢
    have hσ_inr : ∀ j : Fin n₂, (σ (Sum.inr j)).isRight := fun j => by
      have h0r : (Finset.univ.filter (fun k : Fin n₂ => (σ (Sum.inr k)).isLeft)).card = 0 := by
        rw [crossingCount_eq_right]; exact h0
      have hemp := Finset.card_eq_zero.mp h0r
      have hnl : ¬ (σ (Sum.inr j)).isLeft :=
        (Finset.filter_eq_empty_iff.mp hemp) (Finset.mem_univ j)
      cases h : σ (Sum.inr j) <;> simp [h] at hnl ⊢
    have hσ_inv_inl : ∀ i : Fin n₁, (σ⁻¹ (Sum.inl i)).isLeft := fun i => by
      cases h : σ⁻¹ (Sum.inl i) with
      | inl k => rfl
      | inr j =>
        have h1 := hσ_inr j
        have h2 : σ (Sum.inr j) = Sum.inl i := by rw [← h]; simp
        rw [h2] at h1; simp at h1
    have hσ_inv_inr : ∀ j : Fin n₂, (σ⁻¹ (Sum.inr j)).isRight := fun j => by
      cases h : σ⁻¹ (Sum.inr j) with
      | inr k => rfl
      | inl i =>
        have h1 := hσ_inl i
        have h2 : σ (Sum.inl i) = Sum.inr j := by rw [← h]; simp
        rw [h2] at h1; simp at h1
    let p1 : Equiv.Perm (Fin n₁) :=
      { toFun := fun i => (σ (Sum.inl i)).getLeft (hσ_inl i)
        invFun := fun i => (σ⁻¹ (Sum.inl i)).getLeft (hσ_inv_inl i)
        left_inv := fun i => by
          dsimp only
          apply @Sum.inl.inj (Fin n₁) (Fin n₂)
          rw [Sum.inl_getLeft, Sum.inl_getLeft, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        right_inv := fun i => by
          dsimp only
          apply @Sum.inl.inj (Fin n₁) (Fin n₂)
          rw [Sum.inl_getLeft, Sum.inl_getLeft, Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
    let p2 : Equiv.Perm (Fin n₂) :=
      { toFun := fun j => (σ (Sum.inr j)).getRight (hσ_inr j)
        invFun := fun j => (σ⁻¹ (Sum.inr j)).getRight (hσ_inv_inr j)
        left_inv := fun j => by
          dsimp only
          apply @Sum.inr.inj (Fin n₁) (Fin n₂)
          rw [Sum.inr_getRight, Sum.inr_getRight, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        right_inv := fun j => by
          dsimp only
          apply @Sum.inr.inj (Fin n₁) (Fin n₂)
          rw [Sum.inr_getRight, Sum.inr_getRight, Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
    refine ⟨(p1, p2), Finset.mem_univ _, ?_⟩
    ext x
    cases x with
    | inl i => exact Sum.inl_getLeft (σ (Sum.inl i)) (hσ_inl i)
    | inr j => exact Sum.inr_getRight (σ (Sum.inr j)) (hσ_inr j)
  · intro p _
    unfold permProd
    rw [Fintype.prod_sum_type]
    rfl

/-- **General Lieb Block Permanent Inequality (Lieb 1966):**
For all `n₁, n₂ : ℕ` and Hermitian PSD `A` on `Fin n₁ ⊕ Fin n₂`,
`per(A₁₁) * per(A₂₂) ≤ per(A)` (on real parts). -/
theorem lieb_block_split {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix Sum.inl Sum.inl).permanent *
      (A.submatrix Sum.inr Sum.inr).permanent).re ≤ A.permanent.re := by
  let m := min n₁ n₂
  have hdecomp : A.permanent = ∑ s ∈ Finset.range (m + 1), crossingSlice A s := by
    rw [permanent_eq_sum_permProd]
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := crossingCount) (t := Finset.range (m + 1)) ?_ _
    intro σ _
    rw [Finset.mem_range]
    have h1 := crossingCount_le_left σ
    have h2 := crossingCount_le_right σ
    omega
  rw [hdecomp, Complex.re_sum, ← crossingSlice_zero_eq]
  refine Finset.single_le_sum (f := fun s => (crossingSlice A s).re) (fun s hs => ?_)
    (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  have hs' : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  exact crossingSlice_re_nonneg hA s (le_trans hs' (min_le_left _ _))
    (le_trans hs' (min_le_right _ _))

/-- Helper: reindexing a matrix by an equivalence preserves its permanent. -/
lemma permanent_submatrix_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (A : Matrix β β ℂ) (e : α ≃ β) :
    (A.submatrix e e).permanent = A.permanent := by
  rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  unfold permProd
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- **Lieb `(3, 3)` Block Permanent Inequality on `Fin 6`:**
`per(A_{0,1,2}) * per(A_{3,4,5}) ≤ per(A)` for every `6 × 6` Hermitian PSD matrix `A`. -/
theorem lieb_block_3_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
      (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent).re ≤ A.permanent.re := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSplitEquiv 6 3 (by decide)
  have hB := lieb_block_split (A := A.submatrix e e) (hA.submatrix e)
  have h1 : (A.submatrix e e).submatrix Sum.inl Sum.inl = A.submatrix ![0, 1, 2] ![0, 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : (A.submatrix e e).submatrix Sum.inr Sum.inr = A.submatrix ![3, 4, 5] ![3, 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h1, h2, permanent_submatrix_equiv A e] at hB
  exact hB

/-- **Lieb `(2, 4)` Block Permanent Inequality on `Fin 6`:**
`per(A_{0,1}) * per(A_{2,3,4,5}) ≤ per(A)` for every `6 × 6` Hermitian PSD matrix `A`. -/
theorem lieb_block_2_4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent).re ≤ A.permanent.re := by
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSplitEquiv 6 2 (by decide)
  have hB := lieb_block_split (A := A.submatrix e e) (hA.submatrix e)
  have h1 : (A.submatrix e e).submatrix Sum.inl Sum.inl = A.submatrix ![0, 1] ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : (A.submatrix e e).submatrix Sum.inr Sum.inr = A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h1, h2, permanent_submatrix_equiv A e] at hB
  exact hB

/-- **Lieb `(2, 2, 2)` Block Permanent Inequality on `Fin 6` for any permutation `π`:**
`per(A_{π0,π1}) * per(A_{π2,π3}) * per(A_{π4,π5}) ≤ per(A)`. -/
theorem lieb_block_2_2_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef)
    (π : Equiv.Perm (Fin 6)) :
    ((A.submatrix ![π 0, π 1] ![π 0, π 1]).permanent *
      (A.submatrix ![π 2, π 3] ![π 2, π 3]).permanent *
      (A.submatrix ![π 4, π 5] ![π 4, π 5]).permanent).re ≤ A.permanent.re := by
  let B : Matrix (Fin 6) (Fin 6) ℂ := A.submatrix π π
  have hB : B.PosSemidef := hA.submatrix π
  have h24 := lieb_block_2_4 hB
  let B01 := B.submatrix ![0, 1] ![0, 1]
  let B2345 := B.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]
  have hB01 : B01.PosSemidef := hB.submatrix ![0, 1]
  have hB2345 : B2345.PosSemidef := hB.submatrix ![2, 3, 4, 5]
  have h22 := lieb_block_2_2 hB2345
  have hB23 : B2345.submatrix ![0, 1] ![0, 1] = A.submatrix ![π 2, π 3] ![π 2, π 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB45 : B2345.submatrix ![2, 3] ![2, 3] = A.submatrix ![π 4, π 5] ![π 4, π 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB01_eq : B01 = A.submatrix ![π 0, π 1] ![π 0, π 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hB23, hB45] at h22
  have him01 := permanent_im_eq_zero hB01.isHermitian
  have him23 := permanent_im_eq_zero (hA.submatrix ![π 2, π 3]).isHermitian
  have him45 := permanent_im_eq_zero (hA.submatrix ![π 4, π 5]).isHermitian
  have him2345 := permanent_im_eq_zero hB2345.isHermitian
  have hnn01 := order2_permanent_re_nonneg hB01
  have hre_lhs :
      (B01.permanent * (A.submatrix ![π 2, π 3] ![π 2, π 3]).permanent *
        (A.submatrix ![π 4, π 5] ![π 4, π 5]).permanent).re =
      B01.permanent.re * ((A.submatrix ![π 2, π 3] ![π 2, π 3]).permanent *
        (A.submatrix ![π 4, π 5] ![π 4, π 5]).permanent).re := by
    rw [mul_assoc]
    have him_prod : ((A.submatrix ![π 2, π 3] ![π 2, π 3]).permanent *
        (A.submatrix ![π 4, π 5] ![π 4, π 5]).permanent).im = 0 := by
      rw [Complex.mul_im, him23, him45]; ring
    rw [Complex.mul_re, him01, him_prod]; ring
  have hre_mid : (B01.permanent * B2345.permanent).re = B01.permanent.re * B2345.permanent.re := by
    rw [Complex.mul_re, him01, him2345]; ring
  rw [← hB01_eq, hre_lhs]
  have hle : B01.permanent.re * ((A.submatrix ![π 2, π 3] ![π 2, π 3]).permanent *
        (A.submatrix ![π 4, π 5] ![π 4, π 5]).permanent).re ≤
      B01.permanent.re * B2345.permanent.re :=
    mul_le_mul_of_nonneg_left h22 hnn01
  have h24' : (B01.permanent * B2345.permanent).re ≤ B.permanent.re := h24
  have hpermB : B.permanent = A.permanent := permanent_submatrix_perm A π
  rw [← hpermB]
  linarith only [h24', hre_mid, hle]

end LiebBlockSplit

/-! ## 2. Unit-Diagonal Normalization Reduction -/

/-- If a Hermitian PSD matrix `A` has a zero diagonal entry `A i i`, then row `i` vanishes, so
every permutation product `permProd A σ` vanishes. -/
lemma permProd_eq_zero_of_diag_zero {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {i : n} (hi : (A i i).re = 0) (σ : Equiv.Perm n) :
    permProd A σ = 0 := by
  have hrow : A i (σ i) = 0 := by
    have h2 := psd_2x2_det_re_nonneg hA i (σ i)
    rw [hi, zero_mul] at h2
    exact Complex.normSq_eq_zero.mp (le_antisymm h2 (Complex.normSq_nonneg _))
  unfold permProd
  exact Finset.prod_eq_zero (Finset.mem_univ i) hrow

/-- **Unit-Diagonal Normalization Reduction:** To prove `(d_chi_H H χ A).re ≤ A.permanent.re`
for all `A : Matrix n n ℂ` with `A.PosSemidef`, it suffices to prove it for all PSD matrices `B`
with unit diagonals `∀ i, B i i = 1`. -/
theorem unit_diag_reduction {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ)
    (hunit : ∀ {B : Matrix n n ℂ}, B.PosSemidef → (∀ i : n, B i i = 1) →
      (d_chi_H H χ B).re ≤ B.permanent.re)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  by_cases hzero : ∃ i : n, (A i i).re = 0
  · rcases hzero with ⟨i, hi⟩
    have hperm : A.permanent = 0 := by
      rw [permanent_eq_sum_permProd]
      exact Finset.sum_eq_zero fun σ _ => permProd_eq_zero_of_diag_zero hA hi σ
    have hd : d_chi_H H χ A = 0 := by
      unfold d_chi_H
      have : ∑ σ : H, χ σ * permProd A σ.1 = 0 :=
        Finset.sum_eq_zero fun σ _ => by rw [permProd_eq_zero_of_diag_zero hA hi σ.1, mul_zero]
      rw [this, mul_zero]
    rw [hd, hperm]
  · push Not at hzero
    have hpos : ∀ i : n, 0 < (A i i).re := fun i =>
      lt_of_le_of_ne (psd_diag_re_nonneg hA i) (Ne.symm (hzero i))
    let d : n → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    have hd_pos : ∀ i : n, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
    let D : Matrix n n ℂ := Matrix.diagonal (fun i => (d i : ℂ))
    let B : Matrix n n ℂ := Dᴴ * A * D
    have hB_psd : B.PosSemidef := hA.conjTranspose_mul_mul_same D
    have hD_conj : Dᴴ = D := by
      ext i j
      by_cases h : i = j
      · subst h; simp [D]
      · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
    have hB_entry : ∀ i j : n, B i j = (d i : ℂ) * A i j * (d j : ℂ) := fun i j => by
      simp [B, hD_conj, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hB_unit : ∀ i : n, B i i = 1 := fun i => by
      rw [hB_entry]
      have him : (A i i).im = 0 := psd_diag_im_eq_zero hA i
      have hA_eq : A i i = ((A i i).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hA_eq]
      norm_cast
      have hsq : Real.sqrt (A i i).re * Real.sqrt (A i i).re = (A i i).re :=
        Real.mul_self_sqrt (le_of_lt (hpos i))
      have hne : Real.sqrt (A i i).re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos i))
      dsimp only [d]
      field_simp [hne]
      linarith
    let scale : ℝ := ∏ i : n, (d i) ^ 2
    have hscale_pos : 0 < scale := Finset.prod_pos fun i _ => sq_pos_of_pos (hd_pos i)
    have hpp : ∀ σ : Equiv.Perm n, permProd B σ = (scale : ℂ) * permProd A σ := fun σ => by
      unfold permProd
      have hσp : ∏ i : n, (d (σ i) : ℂ) = ∏ i : n, (d i : ℂ) :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      calc
        ∏ i : n, B i (σ i)
            = ∏ i : n, ((d i : ℂ) * (d (σ i) : ℂ) * A i (σ i)) :=
              Finset.prod_congr rfl fun i _ => by rw [hB_entry]; ring
        _ = (∏ i : n, (d i : ℂ)) * (∏ i : n, (d (σ i) : ℂ)) * ∏ i : n, A i (σ i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (∏ i : n, (d i : ℂ)) * (∏ i : n, (d i : ℂ)) * ∏ i : n, A i (σ i) := by
              rw [hσp]
        _ = (scale : ℂ) * ∏ i : n, A i (σ i) := by
              congr 1
              rw [← Finset.prod_mul_distrib]
              simp only [scale, Complex.ofReal_prod, sq, Complex.ofReal_mul]
    have hB_perm : B.permanent = (scale : ℂ) * A.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => hpp σ
    have hB_d : d_chi_H H χ B = (scale : ℂ) * d_chi_H H χ A := by
      unfold d_chi_H
      have : ∑ σ : H, χ σ * permProd B σ.1 = (scale : ℂ) * ∑ σ : H, χ σ * permProd A σ.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by rw [hpp σ.1]; ring
      rw [this]; ring
    have hdom := hunit hB_psd hB_unit
    rw [hB_d, hB_perm, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hdom
    exact le_of_mul_le_mul_left hdom hscale_pos

/-! ## 3. CORE #1 (`#45 ch2`): Lemmas 6.1, 6.2, 6.3, `Q_ω ⪰ 0`, and Theorem 6.4 -/

/-- Primitive cube root `ω_s = -1/2 + s * i * √3 / 2` for `s ∈ {1, -1}`. -/
noncomputable def omega (s : ℝ) : ℂ := ⟨-1 / 2, s * Real.sqrt 3 / 2⟩

lemma omega_sq {s : ℝ} (hs : s ^ 2 = 1) : omega s ^ 2 = star (omega s) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega, sq, Complex.mul_re]
    nlinarith [hs, hsq3]
  · simp [omega, sq, Complex.mul_im]
    ring

lemma omega_mul_star {s : ℝ} (hs : s ^ 2 = 1) : omega s * star (omega s) = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega, Complex.mul_re]
    nlinarith [hs, hsq3]
  · simp [omega, Complex.mul_im]
    ring

lemma omega_cube {s : ℝ} (hs : s ^ 2 = 1) : omega s ^ 3 = 1 := by
  calc omega s ^ 3 = omega s * omega s ^ 2 := by ring
    _ = omega s * star (omega s) := by rw [omega_sq hs]
    _ = 1 := omega_mul_star hs

/-- The 3×3 cyclic character functional `d_ω^{C_3}(M) = u₀(M) + ω u₁(M) + ω² u₂(M)`. -/
noncomputable def d_omega_C3 (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  M 0 0 * M 1 1 * M 2 2 +
    omega s * (M 0 1 * M 1 2 * M 2 0) +
    omega s ^ 2 * (M 0 2 * M 2 1 * M 1 0)

/-! ### Lemma 6.1: Exact 2-Term Rational SOS for Matching Averages -/

/-- **Lemma 6.1:** For any nonnegative reals `a₀, a₁, a₂` and `x ≥ 0` with `x² = a₀ a₁ a₂`,
`(1 + a₀)(1 + a₁)(1 + a₂) ≥ 1 + (333 / 50) x`. -/
lemma core1_lemma61 {a₀ a₁ a₂ x : ℝ} (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂)
    (hx : 0 ≤ x) (hx2 : x ^ 2 = a₀ * a₁ * a₂) :
    1 + (333 / 50 : ℝ) * x ≤ (1 + a₀) * (1 + a₁) * (1 + a₂) := by
  -- Extract `u ≥ 0` with `u³ = x` via IVT on `[0, max 1 x]`
  have hM : 0 ≤ max (1 : ℝ) x := le_trans (by norm_num) (le_max_left 1 x)
  have hM3 : x ≤ (max (1 : ℝ) x) ^ 3 := by
    have h1M : 1 ≤ max (1 : ℝ) x := le_max_left 1 x
    have hxM : x ≤ max (1 : ℝ) x := le_max_right 1 x
    nlinarith [sq_nonneg (max (1 : ℝ) x - 1)]
  have hivt := intermediate_value_Icc hM (continuous_pow 3).continuousOn
    (⟨by simp [hx], hM3⟩ : x ∈ Set.Icc ((0 : ℝ) ^ 3) ((max (1 : ℝ) x) ^ 3))
  rcases hivt with ⟨u, ⟨hu0, _⟩, hu3⟩
  dsimp only at hu3
  -- AM-GM on `(a₀, a₁, a₂)` and `(a₀ a₁, a₁ a₂, a₂ a₀)`
  have ham3 : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 27 * p * q * r ≤ (p + q + r) ^ 3 := by
    intro p q r hp hq hr
    have hid :
        (p + q + r) ^ 3 - 27 * p * q * r =
          (p + q + r) * ((p - q) ^ 2 + (q - r) ^ 2 + (r - p) ^ 2) / 2 +
            3 * p * (q - r) ^ 2 + 3 * q * (r - p) ^ 2 + 3 * r * (p - q) ^ 2 := by ring
    have hnn : 0 ≤ (p + q + r) ^ 3 - 27 * p * q * r := by rw [hid]; positivity
    linarith
  have hsum1 : 3 * u ^ 2 ≤ a₀ + a₁ + a₂ := by
    have hcube : (3 * u ^ 2) ^ 3 ≤ (a₀ + a₁ + a₂) ^ 3 := by
      have h1' := ham3 a₀ a₁ a₂ h0 h1 h2
      have h2' : (3 * u ^ 2) ^ 3 = 27 * a₀ * a₁ * a₂ := by
        calc (3 * u ^ 2) ^ 3 = 27 * (u ^ 3) ^ 2 := by ring
          _ = 27 * x ^ 2 := by rw [hu3]
          _ = 27 * a₀ * a₁ * a₂ := by rw [hx2]; ring
      linarith
    by_contra hlt
    push Not at hlt
    have : (a₀ + a₁ + a₂) ^ 3 < (3 * u ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hsum2 : 3 * u ^ 4 ≤ a₀ * a₁ + a₁ * a₂ + a₂ * a₀ := by
    have hcube : (3 * u ^ 4) ^ 3 ≤ (a₀ * a₁ + a₁ * a₂ + a₂ * a₀) ^ 3 := by
      have h1' := ham3 (a₀ * a₁) (a₁ * a₂) (a₂ * a₀) (by positivity) (by positivity) (by positivity)
      have h2' : (3 * u ^ 4) ^ 3 = 27 * (a₀ * a₁) * (a₁ * a₂) * (a₂ * a₀) := by
        calc (3 * u ^ 4) ^ 3 = 27 * ((u ^ 3) ^ 2) ^ 2 := by ring
          _ = 27 * (x ^ 2) ^ 2 := by rw [hu3]
          _ = 27 * (a₀ * a₁ * a₂) ^ 2 := by rw [hx2]
          _ = 27 * (a₀ * a₁) * (a₁ * a₂) * (a₂ * a₀) := by ring
      linarith
    by_contra hlt
    push Not at hlt
    have : (a₀ * a₁ + a₁ * a₂ + a₂ * a₀) ^ 3 < (3 * u ^ 4) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hsos : (333 / 50 : ℝ) * u ^ 3 ≤ 3 * u ^ 2 + 3 * u ^ 4 + u ^ 6 := by
    have hid :
        (3 * u ^ 2 + 3 * u ^ 4 + u ^ 6) - (333 / 50 : ℝ) * u ^ 3 =
        (u ^ 2 / 50) * (50 * (u ^ 2 - 5 / 8) ^ 2 + (425 / 2) * (u - 333 / 425) ^ 2 +
          151 / 13600) := by ring
    have hnn : 0 ≤ (3 * u ^ 2 + 3 * u ^ 4 + u ^ 6) - (333 / 50 : ℝ) * u ^ 3 := by
      rw [hid]; positivity
    linarith
  have hexp : (1 + a₀) * (1 + a₁) * (1 + a₂) =
      1 + (a₀ + a₁ + a₂) + (a₀ * a₁ + a₁ * a₂ + a₂ * a₀) + a₀ * a₁ * a₂ := by ring
  have hu6 : u ^ 6 = a₀ * a₁ * a₂ := by
    calc u ^ 6 = (u ^ 3) ^ 2 := by ring
      _ = x ^ 2 := by rw [hu3]
      _ = a₀ * a₁ * a₂ := hx2
  rw [hexp, ← hu3]
  linarith

/-! ### Lemma 6.2: Sharp 3×3 Bound Relating `per(B)` and `d_ω^{C_3}(B)` -/

private noncomputable def core1T (u : ℝ) : ℝ := (11 / 5 : ℝ) * u + (1 / 5 : ℝ) * u ^ 2
private noncomputable def core1Yend (u : ℝ) : ℝ := (1 + core1T u) / 2
private noncomputable def core1gA (u : ℝ) : ℝ :=
  9 * ((core1Yend u - 1) ^ 2 + u * (core1Yend u - 1) + u ^ 2) - core1Yend u ^ 3

/-- Exact homogeneous Bernstein positivity of `g_A(u) > 0` on `[0, 1/3]`. -/
private lemma core1_gA_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) : 0 < core1gA u := by
  by_cases h1 : u ≤ 1 / 4
  · have ha : 0 ≤ (1 / 4 : ℝ) - u := by linarith
    have hb : 0 ≤ u := hu0
    have hid : core1gA u =
        8704 * ((1 / 4 : ℝ) - u) ^ 6 +
        (183168 / 5 : ℝ) * ((1 / 4 : ℝ) - u) ^ 5 * u +
        59520 * ((1 / 4 : ℝ) - u) ^ 4 * u ^ 2 +
        (5737752 / 125 : ℝ) * ((1 / 4 : ℝ) - u) ^ 3 * u ^ 3 +
        (408936 / 25 : ℝ) * ((1 / 4 : ℝ) - u) ^ 2 * u ^ 4 +
        (21447 / 10 : ℝ) * ((1 / 4 : ℝ) - u) * u ^ 5 +
        (791 / 8 : ℝ) * u ^ 6 := by
      unfold core1gA core1Yend core1T; ring
    have hsum_pos : (0 : ℝ) < ((1 / 4 : ℝ) - u) ^ 6 + u ^ 6 := by
      by_cases hu' : u = 0
      · subst hu'; norm_num
      · have : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu')
        positivity
    rw [hid]
    have h1' : (791 / 8 : ℝ) * (((1 / 4 : ℝ) - u) ^ 6 + u ^ 6) ≤
        8704 * ((1 / 4 : ℝ) - u) ^ 6 + (791 / 8 : ℝ) * u ^ 6 := by
      have : 0 ≤ ((1 / 4 : ℝ) - u) ^ 6 := by positivity
      linarith
    have hmid : 0 ≤
        (183168 / 5 : ℝ) * ((1 / 4 : ℝ) - u) ^ 5 * u +
        59520 * ((1 / 4 : ℝ) - u) ^ 4 * u ^ 2 +
        (5737752 / 125 : ℝ) * ((1 / 4 : ℝ) - u) ^ 3 * u ^ 3 +
        (408936 / 25 : ℝ) * ((1 / 4 : ℝ) - u) ^ 2 * u ^ 4 +
        (21447 / 10 : ℝ) * ((1 / 4 : ℝ) - u) * u ^ 5 := by positivity
    linarith [mul_pos (by norm_num : (0 : ℝ) < 791 / 8) hsum_pos]
  · push Not at h1
    by_cases h2 : u ≤ 7 / 24
    · have ha : 0 ≤ (7 / 24 : ℝ) - u := by linarith
      have hb : 0 ≤ u - 1 / 4 := by linarith
      have hbp : 0 < u - 1 / 4 := by linarith
      have hid : core1gA u =
          4613112 * ((7 / 24 : ℝ) - u) ^ 6 +
          (78072984 / 5 : ℝ) * ((7 / 24 : ℝ) - u) ^ 5 * (u - 1 / 4) +
          (452500506 / 25 : ℝ) * ((7 / 24 : ℝ) - u) ^ 4 * (u - 1 / 4) ^ 2 +
          (1066116708 / 125 : ℝ) * ((7 / 24 : ℝ) - u) ^ 3 * (u - 1 / 4) ^ 3 +
          (983944341 / 250 : ℝ) * ((7 / 24 : ℝ) - u) ^ 2 * (u - 1 / 4) ^ 4 +
          (1072630467 / 250 : ℝ) * ((7 / 24 : ℝ) - u) * (u - 1 / 4) ^ 5 +
          (1785142727 / 1000 : ℝ) * (u - 1 / 4) ^ 6 := by
        unfold core1gA core1Yend core1T; ring
      rw [hid]; positivity
    · push Not at h2
      have ha : 0 ≤ (1 / 3 : ℝ) - u := by linarith
      have hbp : 0 < u - 7 / 24 := by linarith
      have hid : core1gA u =
          (1785142727 / 1000 : ℝ) * ((1 / 3 : ℝ) - u) ^ 6 +
          (2141398857 / 125 : ℝ) * ((1 / 3 : ℝ) - u) ^ 5 * (u - 7 / 24) +
          (8517390288 / 125 : ℝ) * ((1 / 3 : ℝ) - u) ^ 4 * (u - 7 / 24) ^ 2 +
          (17119905856 / 125 : ℝ) * ((1 / 3 : ℝ) - u) ^ 3 * (u - 7 / 24) ^ 3 +
          (18322197504 / 125 : ℝ) * ((1 / 3 : ℝ) - u) ^ 2 * (u - 7 / 24) ^ 4 +
          (9986101248 / 125 : ℝ) * ((1 / 3 : ℝ) - u) * (u - 7 / 24) ^ 5 +
          (2184675328 / 125 : ℝ) * (u - 7 / 24) ^ 6 := by
        unfold core1gA core1Yend core1T; ring
      rw [hid]; positivity

private lemma core1_B1_disc_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    0 ≤ 36 * (9 - core1Yend u) * (core1T u ^ 2 + u * core1T u + u ^ 2) -
        81 * (2 * core1T u + u) ^ 2 := by
  have ha : 0 ≤ (1 / 4 : ℝ) - u := by linarith only [hu1]
  have hid :
      36 * (9 - core1Yend u) * (core1T u ^ 2 + u * core1T u + u ^ 2) -
        81 * (2 * core1T u + u) ^ 2 =
      u ^ 2 * (
        (628992 / 25 : ℝ) * ((1 / 4 : ℝ) - u) ^ 4 +
        (9877248 / 125 : ℝ) * ((1 / 4 : ℝ) - u) ^ 3 * u +
        (2123424 / 25 : ℝ) * ((1 / 4 : ℝ) - u) ^ 2 * u ^ 2 +
        (167184 / 5 : ℝ) * ((1 / 4 : ℝ) - u) * u ^ 3 +
        2358 * u ^ 4) := by
    unfold core1Yend core1T; ring
  rw [hid]; positivity

private lemma core1_B2_deriv_nonneg {u : ℝ} (hu0 : 1 / 4 ≤ u) (hu1 : u ≤ 1 / 3) :
    0 ≤ 3 * core1Yend u ^ 2 - 18 * core1Yend u + 9 * (2 * core1T u + u) := by
  have ha : 0 ≤ (1 / 3 : ℝ) - u := by linarith only [hu1]
  have hb : 0 ≤ u - 1 / 4 := by linarith only [hu0]
  have hid :
      3 * core1Yend u ^ 2 - 18 * core1Yend u + 9 * (2 * core1T u + u) =
      (11907 / 4 : ℝ) * ((1 / 3 : ℝ) - u) ^ 4 +
      (362718 / 5 : ℝ) * ((1 / 3 : ℝ) - u) ^ 3 * (u - 1 / 4) +
      (5016708 / 25 : ℝ) * ((1 / 3 : ℝ) - u) ^ 2 * (u - 1 / 4) ^ 2 +
      (4890528 / 25 : ℝ) * ((1 / 3 : ℝ) - u) * (u - 1 / 4) ^ 3 +
      (1612992 / 25 : ℝ) * (u - 1 / 4) ^ 4 := by
    unfold core1Yend core1T; ring
  rw [hid]; positivity

private lemma core1_quad_comp (a b c w : ℝ) :
    4 * a * (a * w ^ 2 - b * w + c) = (2 * a * w - b) ^ 2 + (4 * a * c - b ^ 2) := by ring

private lemma core1_lemma62_part2 {u x S : ℝ}
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1 / 3) (hS_nn : 0 ≤ S)
    (hcube_bound : 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) ≤ (1 + 2 * x) ^ 3)
    (hS3_ge : 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) ≤ S ^ 3) :
    core1T u ≤ S + 2 * x := by
  by_cases hx_big : core1T u ≤ 2 * x
  · linarith only [hx_big, hS_nn]
  · push Not at hx_big
    have hyend_le : core1Yend u ≤ 9 / 10 := by
      unfold core1Yend core1T
      nlinarith only [hu_nn, hu_le]
    by_cases hcaseA : 1 + 2 * x ≤ core1Yend u
    · -- Case A: impossible because `f_A(u, y) > 0` for `y = 1 + 2x ∈ [0, y_end(u)]`
      exfalso
      let yv := 1 + 2 * x
      have hyv_le : yv ≤ core1Yend u := hcaseA
      have hquad_eq : 4 * x ^ 2 + 2 * u * x + u ^ 2 = (yv - 1) ^ 2 + u * (yv - 1) + u ^ 2 := by
        dsimp only [yv]; ring
      have hfA_le0 : 9 * ((yv - 1) ^ 2 + u * (yv - 1) + u ^ 2) - yv ^ 3 ≤ 0 := by
        rw [← hquad_eq]; linarith only [hcube_bound]
      let ye := core1Yend u
      have hdiff :
          (9 * ((yv - 1) ^ 2 + u * (yv - 1) + u ^ 2) - yv ^ 3) - core1gA u =
          (ye - yv) * ((ye ^ 2 + ye * yv + yv ^ 2) + 9 * (2 - ye - yv - u)) := by
        unfold core1gA; dsimp only [ye]; ring
      have hfac_pos : 0 ≤ (ye ^ 2 + ye * yv + yv ^ 2) + 9 * (2 - ye - yv - u) := by
        have hid2 :
            (ye ^ 2 + ye * yv + yv ^ 2) + 9 * (2 - ye - yv - u) =
            (3 - ye) ^ 2 + (3 - ye) * (3 - yv) + (3 - yv) ^ 2 - 9 - 9 * u := by ring
        rw [hid2]
        have h3ye : (21 / 10 : ℝ) ≤ 3 - ye := by linarith only [hyend_le]
        have h3yv : (21 / 10 : ℝ) ≤ 3 - yv := by linarith only [hyv_le, hyend_le]
        nlinarith only [h3ye, h3yv, hu_le]
      have hdiff_nn : 0 ≤ (9 * ((yv - 1) ^ 2 + u * (yv - 1) + u ^ 2) - yv ^ 3) - core1gA u := by
        rw [hdiff]
        exact mul_nonneg (by linarith only [hyv_le]) hfac_pos
      have hgA_pos := core1_gA_pos hu_nn hu_le
      linarith only [hfA_le0, hdiff_nn, hgA_pos]
    · -- Case B: `w := core1T u - 2x ∈ [0, y_end(u)]`, show `w³ ≤ 9((T-w)² + u(T-w) + u²) ≤ S³`
      push Not at hcaseA
      let w := core1T u - 2 * x
      have hw_le : w ≤ core1Yend u := by
        dsimp only [w]; unfold core1Yend at hcaseA ⊢; linarith only [hcaseA]
      have hquad_w : 4 * x ^ 2 + 2 * u * x + u ^ 2 =
          (core1T u - w) ^ 2 + u * (core1T u - w) + u ^ 2 := by
        dsimp only [w]; ring
      suffices hfB : 0 ≤ 9 * ((core1T u - w) ^ 2 + u * (core1T u - w) + u ^ 2) - w ^ 3 by
        have hw3_le : w ^ 3 ≤ S ^ 3 := by rw [← hquad_w] at hfB; linarith only [hfB, hS3_ge]
        by_contra hlt
        push Not at hlt
        have hSw : S < w := by dsimp only [w]; linarith only [hlt]
        have : S ^ 3 < w ^ 3 := pow_lt_pow_left₀ hSw hS_nn (by norm_num)
        linarith only [this, hw3_le]
      by_cases hu_sub : u ≤ 1 / 4
      · -- Subcase B1: `u ∈ [0, 1/4]`, bound `w³ ≤ y_end(u) w²` and complete the square!
        let ye := core1Yend u
        have h9_pos : 0 < 9 - ye := by dsimp only [ye]; linarith only [hyend_le]
        have hB1_step :
            9 * ((core1T u - w) ^ 2 + u * (core1T u - w) + u ^ 2) - w ^ 3 ≥
            (9 - ye) * w ^ 2 - 9 * (2 * core1T u + u) * w +
              9 * (core1T u ^ 2 + u * core1T u + u ^ 2) := by
          have hw3 : w ^ 3 ≤ ye * w ^ 2 := by
            have := mul_le_mul_of_nonneg_right hw_le (sq_nonneg w)
            linarith only [this, show w ^ 3 = w * w ^ 2 by ring]
          linarith only [hw3, show 9 * ((core1T u - w) ^ 2 + u * (core1T u - w) + u ^ 2) =
            9 * w ^ 2 - 9 * (2 * core1T u + u) * w +
              9 * (core1T u ^ 2 + u * core1T u + u ^ 2) by ring]
        have hdisc_pos :
            0 ≤ 4 * (9 - ye) * (9 * (core1T u ^ 2 + u * core1T u + u ^ 2)) -
                (9 * (2 * core1T u + u)) ^ 2 := by
          have h := core1_B1_disc_nonneg hu_nn hu_sub
          have heq : 4 * (9 - ye) * (9 * (core1T u ^ 2 + u * core1T u + u ^ 2)) -
              (9 * (2 * core1T u + u)) ^ 2 =
              36 * (9 - ye) * (core1T u ^ 2 + u * core1T u + u ^ 2) -
              81 * (2 * core1T u + u) ^ 2 := by ring
          rw [heq]; exact h
        have hq_nn : 0 ≤ (9 - ye) * w ^ 2 - 9 * (2 * core1T u + u) * w +
            9 * (core1T u ^ 2 + u * core1T u + u ^ 2) := by
          have h4nn : 0 ≤ 4 * (9 - ye) * ((9 - ye) * w ^ 2 - 9 * (2 * core1T u + u) * w +
              9 * (core1T u ^ 2 + u * core1T u + u ^ 2)) := by
            rw [core1_quad_comp]; positivity
          exact nonneg_of_mul_nonneg_right h4nn (by linarith only [h9_pos])
        linarith only [hB1_step, hq_nn]
      · -- Subcase B2: `u ∈ [1/4, 1/3]`, show `f_B(u, w) ≥ f_B(u, y_end(u)) = g_A(u) > 0`
        push Not at hu_sub
        let ye := core1Yend u
        have hfB_end :
            9 * ((core1T u - ye) ^ 2 + u * (core1T u - ye) + u ^ 2) - ye ^ 3 = core1gA u := by
          dsimp only [ye]; unfold core1gA core1Yend core1T; ring
        have hdiff_B :
            (9 * ((core1T u - w) ^ 2 + u * (core1T u - w) + u ^ 2) - w ^ 3) -
            (9 * ((core1T u - ye) ^ 2 + u * (core1T u - ye) + u ^ 2) - ye ^ 3) =
            (ye - w) * ((3 * ye ^ 2 - 18 * ye + 9 * (2 * core1T u + u)) +
              (ye - w) * (9 - 2 * ye - w)) := by ring
        have hneg_dB : 0 ≤ 3 * ye ^ 2 - 18 * ye + 9 * (2 * core1T u + u) :=
          core1_B2_deriv_nonneg (le_of_lt hu_sub) hu_le
        have hconv : 0 ≤ (ye - w) * (9 - 2 * ye - w) := by
          have : 0 ≤ ye - w := by linarith only [hw_le]
          have : 0 ≤ 9 - 2 * ye - w := by dsimp only [ye]; linarith only [hyend_le, hw_le]
          positivity
        have hdiff_nn : 0 ≤ (9 * ((core1T u - w) ^ 2 + u * (core1T u - w) + u ^ 2) - w ^ 3) -
            core1gA u := by
          rw [← hfB_end, hdiff_B]
          exact mul_nonneg (by linarith only [hw_le]) (by linarith only [hneg_dB, hconv])
        have hgA_pos := core1_gA_pos hu_nn hu_le
        linarith only [hdiff_nn, hgA_pos]

/-- **Lemma 6.2:** For every unit-diagonal `3 × 3` Hermitian PSD matrix `B` and `s² = 1`, setting
`u := (d_omega_C3 s B).re - 1`:
(1) `u ≤ 1 / 3`, and
(2) whenever `0 ≤ u`, `1 + (11/5) u + (1/5) u² ≤ B.permanent.re`. -/
lemma core1_lemma62 {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B.PosSemidef)
    (hunit : ∀ i : Fin 3, B i i = 1) {s : ℝ} (hs : s ^ 2 = 1) :
    let u := (d_omega_C3 s B).re - 1
    u ≤ 1 / 3 ∧ (0 ≤ u → 1 + core1T u ≤ B.permanent.re) := by
  intro u
  have h10 : B 1 0 = star (B 0 1) := (hB.isHermitian.apply 1 0).symm
  have h21 : B 2 1 = star (B 1 2) := (hB.isHermitian.apply 2 1).symm
  have h02 : B 0 2 = star (B 2 0) := (hB.isHermitian.apply 0 2).symm
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let c : ℂ := B 0 1 * B 1 2 * B 2 0
  let x : ℝ := c.re
  let y : ℝ := c.im
  let S : ℝ := Complex.normSq (B 0 1) + Complex.normSq (B 1 2) + Complex.normSq (B 2 0)
  have hS_nn : 0 ≤ S := by
    have := Complex.normSq_nonneg (B 0 1)
    have := Complex.normSq_nonneg (B 1 2)
    have := Complex.normSq_nonneg (B 2 0)
    positivity
  have hc_bar : B 0 2 * B 2 1 * B 1 0 = star c := by
    simp only [c, star_mul', h10, h21, h02]; ring
  have hperm_eq : B.permanent.re = 1 + S + 2 * x := by
    rw [permanent_fin_three, hc_bar, hunit 0, hunit 1, hunit 2]
    have h01 : (B 0 1 * B 1 0 * 1).re = Complex.normSq (B 0 1) := by
      rw [h10]; simp [Complex.mul_re, Complex.normSq_apply]
    have h12 : (1 * B 1 2 * B 2 1).re = Complex.normSq (B 1 2) := by
      rw [h21]; simp [Complex.mul_re, Complex.normSq_apply]
    have h20 : (B 0 2 * B 2 0 * 1).re = Complex.normSq (B 2 0) := by
      rw [h02]; simp [Complex.mul_re, Complex.normSq_apply]
    have hcsum : (c + star c).re = 2 * x := by simp [x]; ring
    simp only [Complex.add_re]
    have h111 : ((1 : ℂ) * 1 * 1).re = 1 := by simp
    have hc1 : (B 0 1 * B 1 2 * B 2 0).re = x := rfl
    have hc2 : (star c).re = x := by simp [x]
    rw [h111, h01, h12, h20, hc1, hc2]
    dsimp only [S]; ring
  have hdet_nn : 0 ≤ 1 - S + 2 * x := by
    have hdet : 0 ≤ B.det.re := (Complex.le_def.mp hB.det_nonneg).1
    rw [Matrix.det_fin_three, hunit 0, hunit 1, hunit 2] at hdet
    have h01 : (B 0 1 * B 1 0 * 1).re = Complex.normSq (B 0 1) := by
      rw [h10]; simp [Complex.mul_re, Complex.normSq_apply]
    have h12 : (1 * B 1 2 * B 2 1).re = Complex.normSq (B 1 2) := by
      rw [h21]; simp [Complex.mul_re, Complex.normSq_apply]
    have h20 : (B 0 2 * 1 * B 2 0).re = Complex.normSq (B 2 0) := by
      rw [h02]; simp [Complex.mul_re, Complex.normSq_apply]
    have hc1 : (B 0 1 * B 1 2 * B 2 0).re = x := rfl
    have hc2 : (B 0 2 * B 1 0 * B 2 1).re = x := by
      have : B 0 2 * B 1 0 * B 2 1 = star c := by rw [← hc_bar]; ring
      rw [this]; simp [x]
    have h111 : ((1 : ℂ) * 1 * 1).re = 1 := by simp
    simp only [Complex.add_re, Complex.sub_re] at hdet
    rw [h111, h01, h12, h20, hc1, hc2] at hdet
    dsimp only [S]; linarith
  have hu_eq : u = -x - s * Real.sqrt 3 * y := by
    dsimp only [u, d_omega_C3]
    rw [hunit 0, hunit 1, hunit 2, hc_bar, omega_sq hs]
    have h111 : ((1 : ℂ) * 1 * 1).re = 1 := by simp
    have hw : (omega s * c + star (omega s) * star c).re = -x - s * Real.sqrt 3 * y := by
      simp [omega, x, y, Complex.mul_re]; ring
    simp only [Complex.add_re] at hw ⊢
    rw [h111]
    have hc' : B 0 1 * B 1 2 * B 2 0 = c := rfl
    rw [hc']
    linarith
  have h3y2 : 3 * y ^ 2 = (x + u) ^ 2 := by
    have h1 : x + u = -(s * Real.sqrt 3 * y) := by linarith [hu_eq]
    rw [h1]
    calc 3 * y ^ 2 = 1 * 3 * y ^ 2 := by ring
      _ = s ^ 2 * Real.sqrt 3 ^ 2 * y ^ 2 := by rw [hs, hsq3]
      _ = (-(s * Real.sqrt 3 * y)) ^ 2 := by ring
  have h27c : 27 * (x ^ 2 + y ^ 2) = 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) := by
    linarith [h3y2]
  have hnorm_c : x ^ 2 + y ^ 2 =
      Complex.normSq (B 0 1) * Complex.normSq (B 1 2) * Complex.normSq (B 2 0) := by
    have h1 : Complex.normSq c = x ^ 2 + y ^ 2 := by simp [x, y, Complex.normSq_apply, sq]
    rw [← h1]; simp [c, map_mul]
  have h2x2_01 : Complex.normSq (B 0 1) ≤ 1 := by
    have := psd_2x2_det_re_nonneg hB 0 1
    rw [hunit 0, hunit 1] at this; simpa using this
  have h2x2_12 : Complex.normSq (B 1 2) ≤ 1 := by
    have := psd_2x2_det_re_nonneg hB 1 2
    rw [hunit 1, hunit 2] at this; simpa using this
  have h2x2_20 : Complex.normSq (B 2 0) ≤ 1 := by
    have := psd_2x2_det_re_nonneg hB 2 0
    rw [hunit 2, hunit 0] at this; simpa using this
  have hx_le1 : x ≤ 1 := by
    have h12 : Complex.normSq (B 0 1) * Complex.normSq (B 1 2) ≤ 1 :=
      mul_le_one₀ h2x2_01 (Complex.normSq_nonneg _) h2x2_12
    have h123 : x ^ 2 + y ^ 2 ≤ 1 := by
      rw [hnorm_c]; exact mul_le_one₀ h12 (Complex.normSq_nonneg _) h2x2_20
    nlinarith [sq_nonneg y]
  have hS3_ge : 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) ≤ S ^ 3 := by
    have hid :
        S ^ 3 - 27 * (Complex.normSq (B 0 1) * Complex.normSq (B 1 2) * Complex.normSq (B 2 0)) =
        S * ((Complex.normSq (B 0 1) - Complex.normSq (B 1 2)) ^ 2 +
             (Complex.normSq (B 1 2) - Complex.normSq (B 2 0)) ^ 2 +
             (Complex.normSq (B 2 0) - Complex.normSq (B 0 1)) ^ 2) / 2 +
        3 * Complex.normSq (B 0 1) * (Complex.normSq (B 1 2) - Complex.normSq (B 2 0)) ^ 2 +
        3 * Complex.normSq (B 1 2) * (Complex.normSq (B 2 0) - Complex.normSq (B 0 1)) ^ 2 +
        3 * Complex.normSq (B 2 0) * (Complex.normSq (B 0 1) - Complex.normSq (B 1 2)) ^ 2 := by
      dsimp only [S]; ring
    have hnn : 0 ≤ S ^ 3 - 27 * (x ^ 2 + y ^ 2) := by
      rw [hnorm_c, hid]
      have := Complex.normSq_nonneg (B 0 1)
      have := Complex.normSq_nonneg (B 1 2)
      have := Complex.normSq_nonneg (B 2 0)
      positivity
    linarith [h27c]
  have hS_le : S ≤ 1 + 2 * x := by linarith
  have h1p2x_nn : 0 ≤ 1 + 2 * x := by linarith
  have hcube_bound : 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) ≤ (1 + 2 * x) ^ 3 :=
    le_trans hS3_ge (pow_le_pow_left₀ hS_nn hS_le 3)
  -- Part 1: `u ≤ 1 / 3`
  have hu_le : u ≤ 1 / 3 := by
    by_contra hgt
    push Not at hgt
    by_cases hx_ge : -(1 / 3 : ℝ) ≤ x
    · have h1 : (1 / 3 + x) ^ 2 < (u + x) ^ 2 := by
        have hpos1 : 0 ≤ 1 / 3 + x := by linarith
        nlinarith
      have h2 : 9 * (4 * x ^ 2 + (2 / 3 : ℝ) * x + 1 / 9) < 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) := by
        nlinarith
      have h3 : (1 + 2 * x) ^ 3 - 9 * (4 * x ^ 2 + (2 / 3 : ℝ) * x + 1 / 9) =
          8 * x ^ 2 * (x - 3) := by ring
      have h4 : 8 * x ^ 2 * (x - 3) ≤ 0 := by nlinarith [sq_nonneg x]
      linarith
    · push Not at hx_ge
      have h1 : (1 + 2 * x) ^ 3 < (1 / 3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) h1p2x_nn (by norm_num)
      have h2 : 9 * (4 * x ^ 2 + 2 * u * x + u ^ 2) = 9 * (u + x) ^ 2 + 27 * x ^ 2 := by ring
      have h3 : 3 < 27 * x ^ 2 := by nlinarith
      nlinarith [sq_nonneg (u + x)]
  refine ⟨hu_le, fun hu_nn => ?_⟩
  -- Part 2: `S + 2x ≥ core1T u` on `u ∈ [0, 1/3]`
  rw [hperm_eq]
  have hgoal := core1_lemma62_part2 hu_nn hu_le hS_nn hcube_bound hS3_ge
  linarith only [hgoal]

/-! ### Lemma 6.3: Exact 2D Polynomial & Bernstein Closure on `[0, 1/3]²` -/

/-- **Lemma 6.3:** For `u₁, u₂ ∈ [0, 1/3]` and any `S ≥ 0`, setting `D = (1 + u₁)(1 + u₂)` and
`P_j = 1 + (11/5) u_j + (1/5) u_j²`, we have
`D + min D (S²) - (333/275) S ≤ (5/11) P₁ P₂ + 6/11`. -/
lemma core1_lemma63 {u₁ u₂ S : ℝ} (h10 : 0 ≤ u₁) (h11 : u₁ ≤ 1 / 3)
    (h20 : 0 ≤ u₂) (h21 : u₂ ≤ 1 / 3) (hS : 0 ≤ S) :
    let D := (1 + u₁) * (1 + u₂)
    let R := (5 / 11 : ℝ) * (1 + core1T u₁) * (1 + core1T u₂) + 6 / 11
    D + min D (S ^ 2) - (333 / 275 : ℝ) * S ≤ R := by
  intro D R
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; nlinarith
  have hD_le : D ≤ 16 / 9 := by dsimp only [D]; nlinarith
  -- Part (i): `D ≤ R` (all power-basis coefficients of `R - D` are nonnegative!)
  have hpart1 : D ≤ R := by
    have hid : R - D =
        (1 / 11 : ℝ) * (u₁ ^ 2 + u₂ ^ 2) +
        (6 / 5 : ℝ) * u₁ * u₂ +
        (1 / 5 : ℝ) * (u₁ ^ 2 * u₂ + u₁ * u₂ ^ 2) +
        (1 / 55 : ℝ) * u₁ ^ 2 * u₂ ^ 2 := by
      dsimp only [D, R]; unfold core1T; ring
    have hnn : 0 ≤ R - D := by rw [hid]; positivity
    linarith
  -- Reduce to `max(D, 2D - (333/275) √D) ≤ R`
  let sD := Real.sqrt D
  have hsD_nn : 0 ≤ sD := Real.sqrt_nonneg D
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt (by linarith)
  have hpsi_le : D + min D (S ^ 2) - (333 / 275 : ℝ) * S ≤ max D (2 * D - (333 / 275 : ℝ) * sD) := by
    by_cases hSs : S ≤ sD
    · have hmin : min D (S ^ 2) = S ^ 2 := min_eq_right (by rw [← hsD_sq]; nlinarith)
      rw [hmin]
      by_cases hS0 : S ≤ 333 / 275
      · have hle : S ^ 2 - (333 / 275 : ℝ) * S ≤ 0 := by nlinarith
        exact le_trans (by linarith) (le_max_left _ _)
      · have hle : S ^ 2 - (333 / 275 : ℝ) * S ≤ sD ^ 2 - (333 / 275 : ℝ) * sD := by
          have hid : (sD ^ 2 - (333 / 275 : ℝ) * sD) - (S ^ 2 - (333 / 275 : ℝ) * S) =
              (sD - S) * (sD + S - 333 / 275) := by ring
          have : 0 ≤ (sD - S) * (sD + S - 333 / 275) := mul_nonneg (by linarith) (by linarith)
          linarith
        rw [hsD_sq] at hle
        exact le_trans (by linarith) (le_max_right _ _)
    · push Not at hSs
      have hmin : min D (S ^ 2) = D := min_eq_left (by rw [← hsD_sq]; nlinarith)
      rw [hmin]
      exact le_trans (by linarith) (le_max_right _ _)
  refine le_trans hpsi_le (max_le hpart1 ?_)
  -- Part (ii): `2D - (333/275) √D ≤ R`
  by_cases hDsmall : sD ≤ 333 / 275
  · have : 2 * D - (333 / 275 : ℝ) * sD ≤ D := by
      have : sD ^ 2 ≤ (333 / 275 : ℝ) * sD := by nlinarith
      linarith [hsD_sq]
    linarith
  · push Not at hDsmall
    have hsD_ge : (6 / 5 : ℝ) ≤ sD := by linarith
    have hsD_le : sD ≤ 4 / 3 := by
      nlinarith [hsD_sq, hD_le]
    have hchord : (15 / 38 : ℝ) * D + 12 / 19 ≤ sD := by
      have hid : sD - ((15 / 38 : ℝ) * sD ^ 2 + 12 / 19) =
          (15 / 38 : ℝ) * (4 / 3 - sD) * (sD - 6 / 5) := by ring
      have hnn : 0 ≤ sD - ((15 / 38 : ℝ) * sD ^ 2 + 12 / 19) := by
        rw [hid]
        have : 0 ≤ (4 / 3 : ℝ) - sD := by linarith
        have : 0 ≤ sD - 6 / 5 := by linarith
        positivity
      rw [hsD_sq] at hnn
      linarith
    have h2d_bern : 2 * D - (333 / 275 : ℝ) * ((15 / 38 : ℝ) * D + 12 / 19) ≤ R := by
      have ha1 : 0 ≤ (1 / 3 : ℝ) - u₁ := by linarith
      have ha2 : 0 ≤ (1 / 3 : ℝ) - u₂ := by linarith
      have hid :
          R - (2 * D - (333 / 275 : ℝ) * ((15 / 38 : ℝ) * D + 12 / 19)) =
          (205497 / 10450 : ℝ) * ((1 / 3 : ℝ) - u₁) ^ 2 * ((1 / 3 : ℝ) - u₂) ^ 2 +
          (263709 / 10450 : ℝ) * ((1 / 3 : ℝ) - u₁) ^ 2 * ((1 / 3 : ℝ) - u₂) * u₂ +
          (33381 / 5225 : ℝ) * ((1 / 3 : ℝ) - u₁) ^ 2 * u₂ ^ 2 +
          (263709 / 10450 : ℝ) * ((1 / 3 : ℝ) - u₁) * u₁ * ((1 / 3 : ℝ) - u₂) ^ 2 +
          (296613 / 10450 : ℝ) * ((1 / 3 : ℝ) - u₁) * u₁ * ((1 / 3 : ℝ) - u₂) * u₂ +
          (28137 / 5225 : ℝ) * ((1 / 3 : ℝ) - u₁) * u₁ * u₂ ^ 2 +
          (33381 / 5225 : ℝ) * u₁ ^ 2 * ((1 / 3 : ℝ) - u₂) ^ 2 +
          (28137 / 5225 : ℝ) * u₁ ^ 2 * ((1 / 3 : ℝ) - u₂) * u₂ +
          (119 / 275 : ℝ) * u₁ ^ 2 * u₂ ^ 2 := by
        dsimp only [D, R]; unfold core1T; ring
      have hnn : 0 ≤ R - (2 * D - (333 / 275 : ℝ) * ((15 / 38 : ℝ) * D + 12 / 19)) := by
        rw [hid]; positivity
      linarith
    linarith

/-! ### Key Gram Matrix Positivity `Q_ω(A) ⪰ 0` -/

/-- Lagrange identity / Cauchy-Schwarz on a finite index type `ι → ℂ`. -/
private lemma complex_cauchy_schwarz {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    Complex.normSq (∑ x : ι, star (f x) * g x) ≤
      (∑ x : ι, Complex.normSq (f x)) * (∑ x : ι, Complex.normSq (g x)) := by
  have hlag :
      2 * ((∑ x : ι, Complex.normSq (f x)) * (∑ y : ι, Complex.normSq (g y)) -
           Complex.normSq (∑ x : ι, star (f x) * g x)) =
      ∑ x : ι, ∑ y : ι, Complex.normSq (f x * g y - f y * g x) := by
    have hterm : ∀ x y : ι,
        Complex.normSq (f x * g y - f y * g x) =
        Complex.normSq (f x) * Complex.normSq (g y) +
        Complex.normSq (f y) * Complex.normSq (g x) -
        2 * ((star (f x) * g x) * star (star (f y) * g y)).re := fun x y => by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 :
        ∑ x : ι, ∑ y : ι, Complex.normSq (f x) * Complex.normSq (g y) =
        (∑ x : ι, Complex.normSq (f x)) * (∑ y : ι, Complex.normSq (g y)) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    have h2 :
        ∑ x : ι, ∑ y : ι, Complex.normSq (f y) * Complex.normSq (g x) =
        (∑ x : ι, Complex.normSq (f x)) * (∑ y : ι, Complex.normSq (g y)) := by
      rw [Finset.sum_comm]
      exact (Finset.sum_mul_sum _ _ _ _).symm
    have h3 :
        ∑ x : ι, ∑ y : ι, 2 * ((star (f x) * g x) * star (star (f y) * g y)).re =
        2 * Complex.normSq (∑ x : ι, star (f x) * g x) := by
      simp_rw [← Finset.mul_sum, ← Complex.re_sum]
      congr 1
      have hprod :
          ∑ x : ι, ∑ y : ι, (star (f x) * g x) * star (star (f y) * g y) =
          (∑ x : ι, star (f x) * g x) * star (∑ y : ι, star (f y) * g y) := by
        rw [star_sum, Finset.sum_mul_sum]
      rw [hprod]
      let z : ℂ := ∑ x : ι, star (f x) * g x
      change (z * star z).re = Complex.normSq z
      simp [Complex.mul_re, Complex.normSq_apply]
    rw [h1, h2, h3]
    ring
  have hnn : 0 ≤ ∑ x : ι, ∑ y : ι, Complex.normSq (f x * g y - f y * g x) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
  linarith

/-- **`Q_ω(A) ⪰ 0` Positivity & Determinant Bound:**
For any `6 × 6` Hermitian PSD matrix `A` with `3 × 3` blocks `A₁ = A_{0..2, 0..2}`,
`A₂ = A_{3..5, 3..5}`, `C = A_{0..2, 3..5}`, and `s² = 1`:
`0 ≤ (d_ω(A₁)).re`, `0 ≤ (d_ω(A₂)).re`, `(d_ω(A₁)).im = 0`, `(d_ω(A₂)).im = 0`, and
`|d_ω(C)|² ≤ (d_ω(A₁)).re * (d_ω(A₂)).re`. -/
lemma core1_Q_omega_psd {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef)
    {s : ℝ} (hs : s ^ 2 = 1) :
    let A₁ := A.submatrix ![0, 1, 2] ![0, 1, 2]
    let A₂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
    let C  := A.submatrix ![0, 1, 2] ![3, 4, 5]
    0 ≤ (d_omega_C3 s A₁).re ∧ 0 ≤ (d_omega_C3 s A₂).re ∧
    (d_omega_C3 s A₁).im = 0 ∧ (d_omega_C3 s A₂).im = 0 ∧
    Complex.normSq (d_omega_C3 s C) ≤ (d_omega_C3 s A₁).re * (d_omega_C3 s A₂).re := by
  intro A₁ A₂ C
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hA
  let w := omega s
  have hw2 : w ^ 2 = star w := omega_sq hs
  have hw3 : w ^ 3 = 1 := omega_cube hs
  have hww : star w * w = 1 := by rw [mul_comm]; exact omega_mul_star hs
  have hw2_star : star (w ^ 2) = w := by rw [hw2, star_star]
  -- Helper: tensor sum `∑ t0 t1 t2, star (U t0 i0 * U t1 i1 * U t2 i2) * (U t0 j0 * U t1 j1 * U t2 j2) = A i0 j0 * A i1 j1 * A i2 j2`
  have htrip : ∀ i0 i1 i2 j0 j1 j2 : Fin 6,
      ∑ t : Fin 6 × Fin 6 × Fin 6,
        star (U t.1 i0 * U t.2.1 i1 * U t.2.2 i2) * (U t.1 j0 * U t.2.1 j1 * U t.2.2 j2) =
      A i0 j0 * A i1 j1 * A i2 j2 := fun i0 i1 i2 j0 j1 j2 => by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hrew : ∀ t0 t1 t2 : Fin 6,
        star (U t0 i0 * U t1 i1 * U t2 i2) * (U t0 j0 * U t1 j1 * U t2 j2) =
        (star (U t0 i0) * U t0 j0) * ((star (U t1 i1) * U t1 j1) * (star (U t2 i2) * U t2 j2)) := by
      intro t0 t1 t2; simp only [star_mul']; ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, ← gram_entry_eq hU]
    ring
  -- General inner product of two `ξ`-vectors on index triples `(p0, p1, p2)` and `(q0, q1, q2)`
  have hxi_ip : ∀ (p0 p1 p2 q0 q1 q2 : Fin 6),
      let ξp : Fin 6 × Fin 6 × Fin 6 → ℂ := fun t =>
        U t.1 p0 * U t.2.1 p1 * U t.2.2 p2 +
        w * (U t.1 p1 * U t.2.1 p2 * U t.2.2 p0) +
        w ^ 2 * (U t.1 p2 * U t.2.1 p0 * U t.2.2 p1)
      let ξq : Fin 6 × Fin 6 × Fin 6 → ℂ := fun t =>
        U t.1 q0 * U t.2.1 q1 * U t.2.2 q2 +
        w * (U t.1 q1 * U t.2.1 q2 * U t.2.2 q0) +
        w ^ 2 * (U t.1 q2 * U t.2.1 q0 * U t.2.2 q1)
      ∑ t : Fin 6 × Fin 6 × Fin 6, star (ξp t) * ξq t =
      3 * (A p0 q0 * A p1 q1 * A p2 q2 +
           w * (A p0 q1 * A p1 q2 * A p2 q0) +
           w ^ 2 * (A p0 q2 * A p2 q1 * A p1 q0)) := by
    intro p0 p1 p2 q0 q1 q2 ξp ξq
    have hexp : ∀ t : Fin 6 × Fin 6 × Fin 6,
        star (ξp t) * ξq t =
        (star (U t.1 p0 * U t.2.1 p1 * U t.2.2 p2) * (U t.1 q0 * U t.2.1 q1 * U t.2.2 q2) +
         (star w * w) * (star (U t.1 p1 * U t.2.1 p2 * U t.2.2 p0) * (U t.1 q1 * U t.2.1 q2 * U t.2.2 q0)) +
         (star (w ^ 2) * w ^ 2) * (star (U t.1 p2 * U t.2.1 p0 * U t.2.2 p1) * (U t.1 q2 * U t.2.1 q0 * U t.2.2 q1))) +
        (w * (star (U t.1 p0 * U t.2.1 p1 * U t.2.2 p2) * (U t.1 q1 * U t.2.1 q2 * U t.2.2 q0)) +
         (star w * w ^ 2) * (star (U t.1 p1 * U t.2.1 p2 * U t.2.2 p0) * (U t.1 q2 * U t.2.1 q0 * U t.2.2 q1)) +
         star (w ^ 2) * (star (U t.1 p2 * U t.2.1 p0 * U t.2.2 p1) * (U t.1 q0 * U t.2.1 q1 * U t.2.2 q2))) +
        (w ^ 2 * (star (U t.1 p0 * U t.2.1 p1 * U t.2.2 p2) * (U t.1 q2 * U t.2.1 q0 * U t.2.2 q1)) +
         star w * (star (U t.1 p1 * U t.2.1 p2 * U t.2.2 p0) * (U t.1 q0 * U t.2.1 q1 * U t.2.2 q2)) +
         (star (w ^ 2) * w) * (star (U t.1 p2 * U t.2.1 p0 * U t.2.2 p1) * (U t.1 q1 * U t.2.1 q2 * U t.2.2 q0))) := by
      intro t
      simp only [ξp, ξq, star_add, star_mul']
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, htrip]
    have hsw2 : star (w ^ 2) * w ^ 2 = 1 := by rw [hw2_star, ← pow_succ', hw3]
    have hsw_w2 : star w * w ^ 2 = w := by calc star w * w ^ 2 = (star w * w) * w := by ring
      _ = w := by rw [hww, one_mul]
    rw [hww, hsw2, hsw_w2, hw2_star, ← hw2]
    ring
  let ξ₁ : Fin 6 × Fin 6 × Fin 6 → ℂ := fun t =>
    U t.1 0 * U t.2.1 1 * U t.2.2 2 +
    w * (U t.1 1 * U t.2.1 2 * U t.2.2 0) +
    w ^ 2 * (U t.1 2 * U t.2.1 0 * U t.2.2 1)
  let ξ₂ : Fin 6 × Fin 6 × Fin 6 → ℂ := fun t =>
    U t.1 3 * U t.2.1 4 * U t.2.2 5 +
    w * (U t.1 4 * U t.2.1 5 * U t.2.2 3) +
    w ^ 2 * (U t.1 5 * U t.2.1 3 * U t.2.2 4)
  have h11 : ∑ t, star (ξ₁ t) * ξ₁ t = 3 * d_omega_C3 s A₁ := hxi_ip 0 1 2 0 1 2
  have h22 : ∑ t, star (ξ₂ t) * ξ₂ t = 3 * d_omega_C3 s A₂ := hxi_ip 3 4 5 3 4 5
  have h12 : ∑ t, star (ξ₁ t) * ξ₂ t = 3 * d_omega_C3 s C := hxi_ip 0 1 2 3 4 5
  have hnorm_sum : ∀ f : Fin 6 × Fin 6 × Fin 6 → ℂ,
      ∑ t, star (f t) * f t = ((∑ t, Complex.normSq (f t) : ℝ) : ℂ) := fun f => by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    apply Complex.ext
    · simp [Complex.mul_re, Complex.normSq_apply]
    · simp [Complex.mul_im]; ring
  have h11_real : 3 * d_omega_C3 s A₁ = ((∑ t, Complex.normSq (ξ₁ t) : ℝ) : ℂ) := by
    rw [← h11, hnorm_sum]
  have h22_real : 3 * d_omega_C3 s A₂ = ((∑ t, Complex.normSq (ξ₂ t) : ℝ) : ℂ) := by
    rw [← h22, hnorm_sum]
  have h11_re : 3 * (d_omega_C3 s A₁).re = ∑ t, Complex.normSq (ξ₁ t) := by
    have := congr_arg Complex.re h11_real
    simpa using this
  have h22_re : 3 * (d_omega_C3 s A₂).re = ∑ t, Complex.normSq (ξ₂ t) := by
    have := congr_arg Complex.re h22_real
    simpa using this
  have h11_im : (d_omega_C3 s A₁).im = 0 := by
    have := congr_arg Complex.im h11_real
    simp at this; linarith
  have h22_im : (d_omega_C3 s A₂).im = 0 := by
    have := congr_arg Complex.im h22_real
    simp at this; linarith
  have h11_nn : 0 ≤ (d_omega_C3 s A₁).re := by
    have : 0 ≤ ∑ t, Complex.normSq (ξ₁ t) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  have h22_nn : 0 ≤ (d_omega_C3 s A₂).re := by
    have : 0 ≤ ∑ t, Complex.normSq (ξ₂ t) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  have hcs := complex_cauchy_schwarz ξ₁ ξ₂
  rw [h12, ← h11_re, ← h22_re] at hcs
  have h9 : Complex.normSq (3 * d_omega_C3 s C) = 9 * Complex.normSq (d_omega_C3 s C) := by
    rw [map_mul]; norm_num [Complex.normSq_ofNat]
  rw [h9] at hcs
  exact ⟨h11_nn, h22_nn, h11_im, h22_im, by linarith⟩

/-! ### Theorem 6.4 (Explicit Block Form of CORE #1) -/

/-- **Theorem 6.4 (Explicit Form of CORE #1: `C_3 ≀ C_2`, `(ω, +1)` and `(ω̄, +1)`):**
For every `6 × 6` Hermitian PSD matrix `A` and `s² = 1`,
`(d_ω(A₁) d_ω(A₂) + |d_ω(C)|²).re ≤ per(A).re`. -/
theorem core1_c3wrc2_omega_explicit {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef)
    {s : ℝ} (hs : s ^ 2 = 1) :
    let A₁ := A.submatrix ![0, 1, 2] ![0, 1, 2]
    let A₂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
    let C  := A.submatrix ![0, 1, 2] ![3, 4, 5]
    (d_omega_C3 s A₁ * d_omega_C3 s A₂ + d_omega_C3 s C * star (d_omega_C3 s C)).re ≤
      A.permanent.re := by
  -- Reduce to unit diagonals by direct scaling (same argument as `unit_diag_reduction`)
  have hunit_case : ∀ {B : Matrix (Fin 6) (Fin 6) ℂ}, B.PosSemidef → (∀ i : Fin 6, B i i = 1) →
      (d_omega_C3 s (B.submatrix ![0, 1, 2] ![0, 1, 2]) *
       d_omega_C3 s (B.submatrix ![3, 4, 5] ![3, 4, 5]) +
       d_omega_C3 s (B.submatrix ![0, 1, 2] ![3, 4, 5]) *
       star (d_omega_C3 s (B.submatrix ![0, 1, 2] ![3, 4, 5]))).re ≤ B.permanent.re := by
    intro B hB hunit
    let B₁ := B.submatrix ![0, 1, 2] ![0, 1, 2]
    let B₂ := B.submatrix ![3, 4, 5] ![3, 4, 5]
    let C  := B.submatrix ![0, 1, 2] ![3, 4, 5]
    have hB₁ : B₁.PosSemidef := hB.submatrix ![0, 1, 2]
    have hB₂ : B₂.PosSemidef := hB.submatrix ![3, 4, 5]
    have hQ := core1_Q_omega_psd hB hs
    let D₁ : ℝ := (d_omega_C3 s B₁).re
    let D₂ : ℝ := (d_omega_C3 s B₂).re
    let D  : ℝ := D₁ * D₂
    have hD₁_nn : 0 ≤ D₁ := hQ.1
    have hD₂_nn : 0 ≤ D₂ := hQ.2.1
    have hD_nn : 0 ≤ D := mul_nonneg hD₁_nn hD₂_nn
    have hD₁_im : (d_omega_C3 s B₁).im = 0 := hQ.2.2.1
    have hD₂_im : (d_omega_C3 s B₂).im = 0 := hQ.2.2.2.1
    have hQ_det : Complex.normSq (d_omega_C3 s C) ≤ D := hQ.2.2.2.2
    -- Triangle inequality bound `|d_ω(C)| ≤ S = x₀ + x₁ + x₂`
    let u₀ : ℂ := C 0 0 * C 1 1 * C 2 2
    let u₁ : ℂ := C 0 1 * C 1 2 * C 2 0
    let u₂ : ℂ := C 0 2 * C 2 1 * C 1 0
    let x₀ : ℝ := Real.sqrt (Complex.normSq u₀)
    let x₁ : ℝ := Real.sqrt (Complex.normSq u₁)
    let x₂ : ℝ := Real.sqrt (Complex.normSq u₂)
    let S  : ℝ := x₀ + x₁ + x₂
    have hx₀ : 0 ≤ x₀ := Real.sqrt_nonneg _
    have hx₁ : 0 ≤ x₁ := Real.sqrt_nonneg _
    have hx₂ : 0 ≤ x₂ := Real.sqrt_nonneg _
    have hS_nn : 0 ≤ S := by positivity
    have hnorm_w : ‖omega s‖ = 1 := by
      rw [Complex.norm_def]
      have h1 : Complex.normSq (omega s) = 1 := by
        have := congr_arg Complex.re (omega_mul_star hs)
        simpa [Complex.mul_re, Complex.normSq_apply] using this
      rw [h1, Real.sqrt_one]
    have htri : Complex.normSq (d_omega_C3 s C) ≤ S ^ 2 := by
      have hnorm_le : ‖d_omega_C3 s C‖ ≤ S := by
        unfold d_omega_C3
        calc ‖u₀ + omega s * u₁ + omega s ^ 2 * u₂‖
            ≤ ‖u₀ + omega s * u₁‖ + ‖omega s ^ 2 * u₂‖ := norm_add_le _ _
          _ ≤ ‖u₀‖ + ‖omega s * u₁‖ + ‖omega s ^ 2 * u₂‖ := by linarith [norm_add_le u₀ (omega s * u₁)]
          _ = ‖u₀‖ + ‖u₁‖ + ‖u₂‖ := by simp [norm_pow, hnorm_w]
          _ = S := by simp only [S, x₀, x₁, x₂, Complex.norm_def]
      have hsq : ‖d_omega_C3 s C‖ ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rwa [Complex.sq_norm] at hsq
    have hlhs_eq :
        (d_omega_C3 s B₁ * d_omega_C3 s B₂ + d_omega_C3 s C * star (d_omega_C3 s C)).re =
        D + Complex.normSq (d_omega_C3 s C) := by
      have h1 : (d_omega_C3 s B₁ * d_omega_C3 s B₂).re = D := by
        simp [D, D₁, D₂, Complex.mul_re, hD₁_im, hD₂_im]
      have h2 : (d_omega_C3 s C * star (d_omega_C3 s C)).re = Complex.normSq (d_omega_C3 s C) := by
        simp [Complex.mul_re, Complex.normSq_apply]
      rw [Complex.add_re, h1, h2]
    have hlhs_le : D + Complex.normSq (d_omega_C3 s C) ≤ D + min D (S ^ 2) := by
      linarith [le_min hQ_det htri]
    -- Lower bound (6.2): `per(B) ≥ (5/11) per(B₁) per(B₂) + (6/11) (1 + (111/50) S)`
    have h33 : B₁.permanent.re * B₂.permanent.re ≤ B.permanent.re := by
      have h := lieb_block_3_3 hB
      have him1 := permanent_im_eq_zero hB₁.isHermitian
      have him2 := permanent_im_eq_zero hB₂.isHermitian
      have hre : (B₁.permanent * B₂.permanent).re = B₁.permanent.re * B₂.permanent.re := by
        simp [Complex.mul_re, him1, him2]
      rwa [← hre]
    -- Three `(2, 2, 2)` matchings for `r = 0, 1, 2`
    have hmatch_bound : ∀ (p0 p1 p2 : Fin 3) (π : Equiv.Perm (Fin 6)),
        π 0 = 0 → π 1 = ⟨p0.1 + 3, by omega⟩ →
        π 2 = 1 → π 3 = ⟨p1.1 + 3, by omega⟩ →
        π 4 = 2 → π 5 = ⟨p2.1 + 3, by omega⟩ →
        1 + (333 / 50 : ℝ) * Real.sqrt (Complex.normSq (C 0 p0 * C 1 p1 * C 2 p2)) ≤
          B.permanent.re := by
      intro p0 p1 p2 π hπ0 hπ1 hπ2 hπ3 hπ4 hπ5
      have h222 := lieb_block_2_2_2 hB π
      have h2x2_val : ∀ (a : Fin 3) (b : Fin 3),
          (B.submatrix ![⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩]
                       ![⟨a.1, by omega⟩, ⟨b.1 + 3, by omega⟩]).permanent =
          ((1 + Complex.normSq (C a b) : ℝ) : ℂ) := fun a b => by
        rw [permanent_eq_sum_permProd]
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        simp only [permProd, Fin.prod_univ_two, Matrix.submatrix_apply, Equiv.Perm.one_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hunit ⟨a.1, by omega⟩, hunit ⟨b.1 + 3, by omega⟩, one_mul]
        have hst : B ⟨b.1 + 3, by omega⟩ ⟨a.1, by omega⟩ = star (B ⟨a.1, by omega⟩ ⟨b.1 + 3, by omega⟩) :=
          (hB.isHermitian.apply _ _).symm
        have hCab : B ⟨a.1, by omega⟩ ⟨b.1 + 3, by omega⟩ = C a b := by
          fin_cases a <;> fin_cases b <;> rfl
        rw [hst, hCab]
        apply Complex.ext
        · simp [Complex.mul_re, Complex.normSq_apply]
        · simp [Complex.mul_im]; ring
      have heq0 : B.submatrix ![π 0, π 1] ![π 0, π 1] =
          B.submatrix ![⟨(0 : Fin 3).1, by omega⟩, ⟨p0.1 + 3, by omega⟩]
                      ![⟨(0 : Fin 3).1, by omega⟩, ⟨p0.1 + 3, by omega⟩] := by
        rw [hπ0, hπ1]; rfl
      have heq1 : B.submatrix ![π 2, π 3] ![π 2, π 3] =
          B.submatrix ![⟨(1 : Fin 3).1, by omega⟩, ⟨p1.1 + 3, by omega⟩]
                      ![⟨(1 : Fin 3).1, by omega⟩, ⟨p1.1 + 3, by omega⟩] := by
        rw [hπ2, hπ3]; rfl
      have heq2 : B.submatrix ![π 4, π 5] ![π 4, π 5] =
          B.submatrix ![⟨(2 : Fin 3).1, by omega⟩, ⟨p2.1 + 3, by omega⟩]
                      ![⟨(2 : Fin 3).1, by omega⟩, ⟨p2.1 + 3, by omega⟩] := by
        rw [hπ4, hπ5]; rfl
      rw [heq0, heq1, heq2, h2x2_val 0 p0, h2x2_val 1 p1, h2x2_val 2 p2] at h222
      have hre : (((1 + Complex.normSq (C 0 p0) : ℝ) : ℂ) *
                  ((1 + Complex.normSq (C 1 p1) : ℝ) : ℂ) *
                  ((1 + Complex.normSq (C 2 p2) : ℝ) : ℂ)).re =
          (1 + Complex.normSq (C 0 p0)) * (1 + Complex.normSq (C 1 p1)) *
            (1 + Complex.normSq (C 2 p2)) := by
        norm_cast
      rw [hre] at h222
      have h61 := core1_lemma61
        (Complex.normSq_nonneg (C 0 p0)) (Complex.normSq_nonneg (C 1 p1))
        (Complex.normSq_nonneg (C 2 p2))
        (Real.sqrt_nonneg (Complex.normSq (C 0 p0 * C 1 p1 * C 2 p2)))
        (by
          rw [Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_mul, Complex.normSq_mul])
      linarith only [h222, h61]
    have hm0 : 1 + (333 / 50 : ℝ) * x₀ ≤ B.permanent.re :=
      hmatch_bound 0 1 2 ⟨![0, 3, 1, 4, 2, 5], ![0, 2, 4, 1, 3, 5], by decide, by decide⟩
        rfl rfl rfl rfl rfl rfl
    have hm1 : 1 + (333 / 50 : ℝ) * x₁ ≤ B.permanent.re :=
      hmatch_bound 1 2 0 ⟨![0, 4, 1, 5, 2, 3], ![0, 2, 4, 5, 1, 3], by decide, by decide⟩
        rfl rfl rfl rfl rfl rfl
    have hm2 : 1 + (333 / 50 : ℝ) * x₂ ≤ B.permanent.re := by
      have h := hmatch_bound 2 0 1 ⟨![0, 5, 1, 3, 2, 4], ![0, 2, 4, 3, 5, 1], by decide, by decide⟩
        rfl rfl rfl rfl rfl rfl
      have hcu : C 0 2 * C 1 0 * C 2 1 = u₂ := by dsimp only [u₂]; ring
      rwa [hcu] at h
    have hm_avg : 1 + (111 / 50 : ℝ) * S ≤ B.permanent.re := by
      dsimp only [S]; linarith only [hm0, hm1, hm2]
    have h62_lb : (5 / 11 : ℝ) * (B₁.permanent.re * B₂.permanent.re) +
        (6 / 11 : ℝ) + (333 / 275 : ℝ) * S ≤ B.permanent.re := by linarith only [h33, hm_avg]
    -- `per(B₁) ≥ 1`, `per(B₂) ≥ 1`
    have hP1_ge1 : 1 ≤ B₁.permanent.re := by
      have h := order3_diag_le_permanent hB₁
      have h1 : B₁ 0 0 = 1 := hunit 0
      have h2 : B₁ 1 1 = 1 := hunit 1
      have h3 : B₁ 2 2 = 1 := hunit 2
      rw [h1, h2, h3] at h; simpa using h
    have hP2_ge1 : 1 ≤ B₂.permanent.re := by
      have h := order3_diag_le_permanent hB₂
      have h1 : B₂ 0 0 = 1 := hunit 3
      have h2 : B₂ 1 1 = 1 := hunit 4
      have h3 : B₂ 2 2 = 1 := hunit 5
      rw [h1, h2, h3] at h; simpa using h
    have hL1 := core1_lemma62 hB₁ (fun i => by fin_cases i <;> exact hunit _) hs
    have hL2 := core1_lemma62 hB₂ (fun i => by fin_cases i <;> exact hunit _) hs
    rw [hlhs_eq]
    -- Case split on `D₁ ≤ 1` vs `D₁ > 1` and `D₂ ≤ 1` vs `D₂ > 1`
    by_cases h1 : D₁ ≤ 1
    · by_cases h2 : D₂ ≤ 1
      · -- Case 1: `D₁ ≤ 1` and `D₂ ≤ 1`, so `D ≤ 1`
        have hD_le1 : D ≤ 1 := by dsimp only [D]; nlinarith only [hD₁_nn, hD₂_nn, h1, h2]
        have h1_min : D + min D (S ^ 2) ≤ 1 + (333 / 275 : ℝ) * S := by
          by_cases hS1 : S ≤ 1
          · have hmin : min D (S ^ 2) ≤ S ^ 2 := min_le_right _ _
            nlinarith only [hD_le1, hmin, hS_nn, hS1]
          · have hmin : min D (S ^ 2) ≤ D := min_le_left _ _
            linarith only [hD_le1, hmin, hS1]
        have hprod_ge1 : 1 ≤ B₁.permanent.re * B₂.permanent.re := by nlinarith only [hP1_ge1, hP2_ge1]
        linarith only [hlhs_le, h1_min, hprod_ge1, h62_lb]
      · -- Case 2a: `D₁ ≤ 1 < D₂`
        push Not at h2
        let u₂ := D₂ - 1
        have hu₂0 : 0 ≤ u₂ := by dsimp only [u₂]; linarith only [h2]
        have hu₂1 : u₂ ≤ 1 / 3 := hL2.1
        have hP2 : 1 + core1T u₂ ≤ B₂.permanent.re := hL2.2 hu₂0
        have h63 := core1_lemma63 (le_refl (0 : ℝ)) (by norm_num) hu₂0 hu₂1 hS_nn
        have hD_le_D2 : D ≤ D₂ := by dsimp only [D]; nlinarith only [hD₁_nn, hD₂_nn, h1]
        have hmin_mono : D + min D (S ^ 2) ≤ D₂ + min D₂ (S ^ 2) := by
          have : min D (S ^ 2) ≤ min D₂ (S ^ 2) := min_le_min hD_le_D2 (le_refl _)
          linarith only [hD_le_D2, this]
        have hD2_eq : (1 + (0 : ℝ)) * (1 + u₂) = D₂ := by dsimp only [u₂]; ring
        have hT0 : core1T 0 = 0 := by unfold core1T; ring
        rw [hD2_eq, hT0] at h63
        have hprod_ge : 1 * (1 + core1T u₂) ≤ B₁.permanent.re * B₂.permanent.re := by
          have hT_nn : 0 ≤ 1 + core1T u₂ := by unfold core1T; positivity
          nlinarith only [hP1_ge1, hP2, hT_nn]
        linarith only [hlhs_le, hmin_mono, h63, hprod_ge, h62_lb]
    · push Not at h1
      by_cases h2 : D₂ ≤ 1
      · -- Case 2b: `D₂ ≤ 1 < D₁`
        let u₁ := D₁ - 1
        have hu₁0 : 0 ≤ u₁ := by dsimp only [u₁]; linarith only [h1]
        have hu₁1 : u₁ ≤ 1 / 3 := hL1.1
        have hP1 : 1 + core1T u₁ ≤ B₁.permanent.re := hL1.2 hu₁0
        have h63 := core1_lemma63 hu₁0 hu₁1 (le_refl (0 : ℝ)) (by norm_num) hS_nn
        have hD_le_D1 : D ≤ D₁ := by dsimp only [D]; nlinarith only [hD₁_nn, hD₂_nn, h2]
        have hmin_mono : D + min D (S ^ 2) ≤ D₁ + min D₁ (S ^ 2) := by
          have : min D (S ^ 2) ≤ min D₁ (S ^ 2) := min_le_min hD_le_D1 (le_refl _)
          linarith only [hD_le_D1, this]
        have hD1_eq : (1 + u₁) * (1 + (0 : ℝ)) = D₁ := by dsimp only [u₁]; ring
        have hT0 : core1T 0 = 0 := by unfold core1T; ring
        rw [hD1_eq, hT0] at h63
        have hprod_ge : (1 + core1T u₁) * 1 ≤ B₁.permanent.re * B₂.permanent.re := by
          have hT_nn : 0 ≤ 1 + core1T u₁ := by unfold core1T; positivity
          nlinarith only [hP1, hP2_ge1, hT_nn]
        linarith only [hlhs_le, hmin_mono, h63, hprod_ge, h62_lb]
      · -- Case 3: `D₁ > 1` and `D₂ > 1`
        push Not at h2
        let u₁ := D₁ - 1
        let u₂ := D₂ - 1
        have hu₁0 : 0 ≤ u₁ := by dsimp only [u₁]; linarith only [h1]
        have hu₁1 : u₁ ≤ 1 / 3 := hL1.1
        have hu₂0 : 0 ≤ u₂ := by dsimp only [u₂]; linarith only [h2]
        have hu₂1 : u₂ ≤ 1 / 3 := hL2.1
        have hP1 : 1 + core1T u₁ ≤ B₁.permanent.re := hL1.2 hu₁0
        have hP2 : 1 + core1T u₂ ≤ B₂.permanent.re := hL2.2 hu₂0
        have h63 := core1_lemma63 hu₁0 hu₁1 hu₂0 hu₂1 hS_nn
        have hD_eq : (1 + u₁) * (1 + u₂) = D := by dsimp only [D, u₁, u₂]; ring
        rw [hD_eq] at h63
        have hT1_nn : 0 ≤ 1 + core1T u₁ := by unfold core1T; positivity
        have hT2_nn : 0 ≤ 1 + core1T u₂ := by unfold core1T; positivity
        have hprod_ge : (1 + core1T u₁) * (1 + core1T u₂) ≤
            B₁.permanent.re * B₂.permanent.re :=
          mul_le_mul hP1 hP2 hT2_nn (by linarith only [hP1, hT1_nn])
        linarith only [hlhs_le, h63, hprod_ge, h62_lb]
  -- Now apply diagonal scaling to arbitrary PSD `A`
  by_cases hzero : ∃ i : Fin 6, (A i i).re = 0
  · rcases hzero with ⟨i, hi⟩
    have hperm : A.permanent = 0 := by
      rw [permanent_eq_sum_permProd]
      exact Finset.sum_eq_zero fun σ _ => permProd_eq_zero_of_diag_zero hA hi σ
    have hrow : ∀ j : Fin 6, A i j = 0 := fun j => by
      have h2 := psd_2x2_det_re_nonneg hA i j
      rw [hi, zero_mul] at h2
      exact Complex.normSq_eq_zero.mp (le_antisymm h2 (Complex.normSq_nonneg _))
    have hcol : ∀ j : Fin 6, A j i = 0 := fun j => by
      rw [(hA.isHermitian.apply j i).symm, hrow j, star_zero]
    have hlhs0 :
        d_omega_C3 s (A.submatrix ![0, 1, 2] ![0, 1, 2]) *
        d_omega_C3 s (A.submatrix ![3, 4, 5] ![3, 4, 5]) +
        d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5]) *
        star (d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5])) = 0 := by
      unfold d_omega_C3
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (![0, 1, 2] : Fin 3 → Fin 6) 2 = 2 from rfl,
        show (![3, 4, 5] : Fin 3 → Fin 6) 2 = 5 from rfl]
      rcases i with ⟨i, hi_lt⟩
      interval_cases i
      · change ∀ j, A 0 j = 0 at hrow; simp [hrow]
      · change ∀ j, A 1 j = 0 at hrow; simp [hrow]
      · change ∀ j, A 2 j = 0 at hrow; simp [hrow]
      · change ∀ j, A 3 j = 0 at hrow; change ∀ j, A j 3 = 0 at hcol; simp [hrow, hcol]
      · change ∀ j, A 4 j = 0 at hrow; change ∀ j, A j 4 = 0 at hcol; simp [hrow, hcol]
      · change ∀ j, A 5 j = 0 at hrow; change ∀ j, A j 5 = 0 at hcol; simp [hrow, hcol]
    dsimp only
    rw [hlhs0, hperm]
  · push Not at hzero
    have hpos : ∀ i : Fin 6, 0 < (A i i).re := fun i =>
      lt_of_le_of_ne (psd_diag_re_nonneg hA i) (Ne.symm (hzero i))
    let d : Fin 6 → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    have hd_pos : ∀ i : Fin 6, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
    let Dmat : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
    let B : Matrix (Fin 6) (Fin 6) ℂ := Dmatᴴ * A * Dmat
    have hB_psd : B.PosSemidef := hA.conjTranspose_mul_mul_same Dmat
    have hD_conj : Dmatᴴ = Dmat := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Dmat]
      · simp [Dmat, Matrix.conjTranspose_apply, h, Ne.symm h]
    have hB_entry : ∀ i j : Fin 6, B i j = (d i : ℂ) * A i j * (d j : ℂ) := fun i j => by
      simp [B, hD_conj, Dmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hB_unit : ∀ i : Fin 6, B i i = 1 := fun i => by
      rw [hB_entry]
      have him : (A i i).im = 0 := psd_diag_im_eq_zero hA i
      have hA_eq : A i i = ((A i i).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hA_eq]; norm_cast
      have hsq : Real.sqrt (A i i).re * Real.sqrt (A i i).re = (A i i).re :=
        Real.mul_self_sqrt (le_of_lt (hpos i))
      have hne : Real.sqrt (A i i).re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos i))
      dsimp only [d]; field_simp [hne]; linarith
    let sc : ℝ := ∏ i : Fin 6, (d i) ^ 2
    have hsc_pos : 0 < sc := Finset.prod_pos fun i _ => sq_pos_of_pos (hd_pos i)
    have hB_perm : B.permanent = (sc : ℂ) * A.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold permProd
      have hσp : ∏ i : Fin 6, (d (σ i) : ℂ) = ∏ i : Fin 6, (d i : ℂ) :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      calc ∏ i : Fin 6, B i (σ i)
          = (∏ i : Fin 6, (d i : ℂ)) * (∏ i : Fin 6, (d (σ i) : ℂ)) * ∏ i : Fin 6, A i (σ i) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => by rw [hB_entry]; ring
        _ = (∏ i : Fin 6, (d i : ℂ)) * (∏ i : Fin 6, (d i : ℂ)) * ∏ i : Fin 6, A i (σ i) := by
              rw [hσp]
        _ = (sc : ℂ) * ∏ i : Fin 6, A i (σ i) := by
              congr 1; rw [← Finset.prod_mul_distrib]
              simp only [sc, Complex.ofReal_prod, sq, Complex.ofReal_mul]
    have hsc_prod : (sc : ℂ) = ((d 0 : ℂ) * d 1 * d 2 * d 3 * d 4 * d 5) ^ 2 := by
      simp only [sc, Fin.prod_univ_six, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hd1_sc : d_omega_C3 s (B.submatrix ![0, 1, 2] ![0, 1, 2]) =
        ((d 0 : ℂ) * d 1 * d 2) ^ 2 * d_omega_C3 s (A.submatrix ![0, 1, 2] ![0, 1, 2]) := by
      unfold d_omega_C3; simp only [Matrix.submatrix_apply, hB_entry,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        show (![0, 1, 2] : Fin 3 → Fin 6) 2 = 2 from rfl]; ring
    have hd2_sc : d_omega_C3 s (B.submatrix ![3, 4, 5] ![3, 4, 5]) =
        ((d 3 : ℂ) * d 4 * d 5) ^ 2 * d_omega_C3 s (A.submatrix ![3, 4, 5] ![3, 4, 5]) := by
      unfold d_omega_C3; simp only [Matrix.submatrix_apply, hB_entry,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        show (![3, 4, 5] : Fin 3 → Fin 6) 2 = 5 from rfl]; ring
    have hdC_sc : d_omega_C3 s (B.submatrix ![0, 1, 2] ![3, 4, 5]) =
        ((d 0 : ℂ) * d 1 * d 2 * d 3 * d 4 * d 5) *
          d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5]) := by
      unfold d_omega_C3; simp only [Matrix.submatrix_apply, hB_entry,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        show (![0, 1, 2] : Fin 3 → Fin 6) 2 = 2 from rfl,
        show (![3, 4, 5] : Fin 3 → Fin 6) 2 = 5 from rfl]; ring
    have hlhs_sc :
        d_omega_C3 s (B.submatrix ![0, 1, 2] ![0, 1, 2]) *
        d_omega_C3 s (B.submatrix ![3, 4, 5] ![3, 4, 5]) +
        d_omega_C3 s (B.submatrix ![0, 1, 2] ![3, 4, 5]) *
        star (d_omega_C3 s (B.submatrix ![0, 1, 2] ![3, 4, 5])) =
        (sc : ℂ) * (d_omega_C3 s (A.submatrix ![0, 1, 2] ![0, 1, 2]) *
          d_omega_C3 s (A.submatrix ![3, 4, 5] ![3, 4, 5]) +
          d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5]) *
          star (d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5]))) := by
      rw [hd1_sc, hd2_sc, hdC_sc, star_mul', hsc_prod]
      have hst_r : star ((d 0 : ℂ) * d 1 * d 2 * d 3 * d 4 * d 5) =
          (d 0 : ℂ) * d 1 * d 2 * d 3 * d 4 * d 5 := by simp
      rw [hst_r]; ring
    have hdom := hunit_case hB_psd hB_unit
    rw [hlhs_sc, hB_perm, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hdom
    exact le_of_mul_le_mul_left hdom hsc_pos

/-! ## 4. Canonical `C_3 ≀ C_2` Subgroups (`canonC45_native` and `canonC45_json`) & Dominance -/

/-- Cyclic shift `i ↦ i + r` on `Fin 3`. -/
private def c3Shift (r : Fin 3) : Equiv.Perm (Fin 3) where
  toFun i := i + r
  invFun i := i - r
  left_inv i := by simp
  right_inv i := by simp

/-- The 18 elements of `C_3 ≀ C_2` on blocks `{0, 1, 2}` and `{3, 4, 5}` indexed by
`Fin 2 × Fin 3 × Fin 3` (`b = 0` block-preserving, `b = 1` block-swapping). -/
def c45NativePerm (b : Fin 2) (r₁ r₂ : Fin 3) : Equiv.Perm (Fin 6) where
  toFun i :=
    if h : i.1 < 3 then
      ⟨(c3Shift r₁ ⟨i.1, h⟩).1 + (if b = 0 then 0 else 3), by split_ifs <;> omega⟩
    else
      ⟨(c3Shift r₂ ⟨i.1 - 3, by omega⟩).1 + (if b = 0 then 3 else 0), by split_ifs <;> omega⟩
  invFun i :=
    if b = 0 then
      if h : i.1 < 3 then ⟨((c3Shift r₁)⁻¹ ⟨i.1, h⟩).1, by omega⟩
      else ⟨((c3Shift r₂)⁻¹ ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩
    else
      if h : i.1 < 3 then ⟨((c3Shift r₂)⁻¹ ⟨i.1, h⟩).1 + 3, by omega⟩
      else ⟨((c3Shift r₁)⁻¹ ⟨i.1 - 3, by omega⟩).1, by omega⟩
  left_inv i := by
    revert b r₁ r₂ i; decide
  right_inv i := by
    revert b r₁ r₂ i; decide

private def c45NativeList : List (Equiv.Perm (Fin 6)) :=
  (List.finRange 2).flatMap fun b =>
    (List.finRange 3).flatMap fun r₁ =>
      (List.finRange 3).map fun r₂ => c45NativePerm b r₁ r₂

/-- Canonical native `C_3 ≀ C_2` subgroup of `S_6` (order 18) on blocks `{0, 1, 2}` and `{3, 4, 5}`. -/
def canonC45_native : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {σ | σ ∈ c45NativeList}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ (b₁ b₂ : Fin 2) (r₁ r₂ s₁ s₂ : Fin 3),
        c45NativePerm b₁ r₁ r₂ * c45NativePerm b₂ s₁ s₂ ∈ c45NativeList := by decide
    simp only [Set.mem_ofPred_eq, c45NativeList, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨b₁, r₁, r₂, rfl⟩
    rcases hb with ⟨b₂, s₁, s₂, rfl⟩
    exact hdec b₁ b₂ r₁ r₂ s₁ s₂
  inv_mem' {a} ha := by
    have hdec : ∀ (b₁ : Fin 2) (r₁ r₂ : Fin 3),
        (c45NativePerm b₁ r₁ r₂)⁻¹ ∈ c45NativeList := by decide
    simp only [Set.mem_ofPred_eq, c45NativeList, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at ha
    rcases ha with ⟨b₁, r₁, r₂, rfl⟩
    exact hdec b₁ r₁ r₂

private def c45NativeElem (p : Fin 2 × Fin 3 × Fin 3) : canonC45_native :=
  ⟨c45NativePerm p.1 p.2.1 p.2.2, by
    change c45NativePerm p.1 p.2.1 p.2.2 ∈ c45NativeList
    simp only [c45NativeList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨p.1, p.2.1, p.2.2, rfl⟩⟩

private def c45NativeIdx (σ : Equiv.Perm (Fin 6)) : Fin 2 × Fin 3 × Fin 3 :=
  let b : Fin 2 := if (σ 0).1 < 3 then 0 else 1
  let r₁ : Fin 3 := ⟨(σ 0).1 % 3, Nat.mod_lt _ (by decide)⟩
  let r₂ : Fin 3 := ⟨(σ 3).1 % 3, Nat.mod_lt _ (by decide)⟩
  (b, r₁, r₂)

private lemma c45NativeIdx_left : ∀ p : Fin 2 × Fin 3 × Fin 3,
    c45NativeIdx (c45NativePerm p.1 p.2.1 p.2.2) = p := by decide

private lemma c45NativeIdx_right (g : canonC45_native) :
    c45NativeElem (c45NativeIdx g.1) = g := by
  have hdec : ∀ (b : Fin 2) (r₁ r₂ : Fin 3),
      c45NativePerm (c45NativeIdx (c45NativePerm b r₁ r₂)).1
        (c45NativeIdx (c45NativePerm b r₁ r₂)).2.1
        (c45NativeIdx (c45NativePerm b r₁ r₂)).2.2 = c45NativePerm b r₁ r₂ := by decide
  have hg := g.2
  simp only [canonC45_native, Subgroup.mem_mk, c45NativeList,
    List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨b, r₁, r₂, h⟩
  apply Subtype.ext
  show c45NativePerm _ _ _ = g.1
  rw [← h]
  exact hdec b r₁ r₂

/-- Explicit bijection `Fin 2 × Fin 3 × Fin 3 ≃ canonC45_native`. -/
def c45NativeEquiv : Fin 2 × Fin 3 × Fin 3 ≃ canonC45_native where
  toFun := c45NativeElem
  invFun g := c45NativeIdx g.1
  left_inv p := c45NativeIdx_left p
  right_inv := c45NativeIdx_right

/-- The 1D character `χ_{ω_s, +1}` of `canonC45_native` (CORE #1: `#45 ch2`, `ε = +1` on swap). -/
noncomputable def chi_C45_omega (s : ℝ) (g : canonC45_native) : ℂ :=
  let p := c45NativeIdx g.1
  omega s ^ (p.2.1.1 + p.2.2.1)

/-- The 1D character `χ_{ω_s, -1}` of `canonC45_native` (`#45 ch3`, `ε = -1` on swap). -/
noncomputable def chi_C45_omega_minus (s : ℝ) (g : canonC45_native) : ℂ :=
  let p := c45NativeIdx g.1
  (if p.1 = 0 then (1 : ℂ) else -1) * omega s ^ (p.2.1.1 + p.2.2.1)

private lemma c45NativeEquiv_coe (b : Fin 2) (r₁ r₂ : Fin 3) :
    (c45NativeEquiv (b, r₁, r₂)).1 = c45NativePerm b r₁ r₂ := rfl

private lemma c45NativeIdx_perm (b : Fin 2) (r₁ r₂ : Fin 3) :
    c45NativeIdx (c45NativePerm b r₁ r₂) = (b, r₁, r₂) :=
  c45NativeIdx_left (b, r₁, r₂)

private lemma d_chi_C45_omega_eq (s : ℝ) (hs : s ^ 2 = 1) (ε : ℂ)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.IsHermitian) :
    d_chi_H canonC45_native (fun g =>
      (if (c45NativeIdx g.1).1 = 0 then (1 : ℂ) else ε) *
        omega s ^ ((c45NativeIdx g.1).2.1.1 + (c45NativeIdx g.1).2.2.1)) A =
    d_omega_C3 s (A.submatrix ![0, 1, 2] ![0, 1, 2]) *
      d_omega_C3 s (A.submatrix ![3, 4, 5] ![3, 4, 5]) +
    ε * (d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5]) *
      star (d_omega_C3 s (A.submatrix ![0, 1, 2] ![3, 4, 5]))) := by
  unfold d_chi_H
  dsimp only
  have h1 : (if (c45NativeIdx (1 : canonC45_native).1).1 = 0 then (1 : ℂ) else ε) *
      omega s ^ ((c45NativeIdx (1 : canonC45_native).1).2.1.1 +
        (c45NativeIdx (1 : canonC45_native).1).2.2.1) = 1 := by
    have hidx : c45NativeIdx (1 : Equiv.Perm (Fin 6)) = (0, 0, 0) := by decide
    change (if (c45NativeIdx (1 : Equiv.Perm (Fin 6))).1 = 0 then (1 : ℂ) else ε) *
      omega s ^ ((c45NativeIdx (1 : Equiv.Perm (Fin 6))).2.1.1 +
        (c45NativeIdx (1 : Equiv.Perm (Fin 6))).2.2.1) = 1
    rw [hidx]; simp
  rw [h1, inv_one, one_mul, ← Fintype.sum_equiv c45NativeEquiv _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hst : ∀ i j : Fin 6, A j i = star (A i j) := fun i j => (hA.apply j i).symm
  have hw2 : omega s ^ 2 = star (omega s) := omega_sq hs
  have hw2s : star (omega s) ^ 2 = omega s := by
    rw [← hw2]
    calc (omega s ^ 2) ^ 2 = omega s ^ 3 * omega s := by ring
      _ = omega s := by rw [omega_cube hs, one_mul]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, c45NativeEquiv_coe, c45NativeIdx_perm]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul,
    Fin.val_zero, Fin.val_one, Fin.val_two, permProd, Fin.prod_univ_six,
    d_omega_C3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (![0, 1, 2] : Fin 3 → Fin 6) 2 = 2 from rfl,
    show (![3, 4, 5] : Fin 3 → Fin 6) 2 = 5 from rfl]
  have h000 : A 0 (c45NativePerm 0 0 0 0) * A 1 (c45NativePerm 0 0 0 1) * A 2 (c45NativePerm 0 0 0 2) *
      A 3 (c45NativePerm 0 0 0 3) * A 4 (c45NativePerm 0 0 0 4) * A 5 (c45NativePerm 0 0 0 5) =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 * A 4 4 * A 5 5 := rfl
  have h001 : A 0 (c45NativePerm 0 0 1 0) * A 1 (c45NativePerm 0 0 1 1) * A 2 (c45NativePerm 0 0 1 2) *
      A 3 (c45NativePerm 0 0 1 3) * A 4 (c45NativePerm 0 0 1 4) * A 5 (c45NativePerm 0 0 1 5) =
      A 0 0 * A 1 1 * A 2 2 * A 3 4 * A 4 5 * A 5 3 := rfl
  have h002 : A 0 (c45NativePerm 0 0 2 0) * A 1 (c45NativePerm 0 0 2 1) * A 2 (c45NativePerm 0 0 2 2) *
      A 3 (c45NativePerm 0 0 2 3) * A 4 (c45NativePerm 0 0 2 4) * A 5 (c45NativePerm 0 0 2 5) =
      A 0 0 * A 1 1 * A 2 2 * A 3 5 * A 4 3 * A 5 4 := rfl
  have h010 : A 0 (c45NativePerm 0 1 0 0) * A 1 (c45NativePerm 0 1 0 1) * A 2 (c45NativePerm 0 1 0 2) *
      A 3 (c45NativePerm 0 1 0 3) * A 4 (c45NativePerm 0 1 0 4) * A 5 (c45NativePerm 0 1 0 5) =
      A 0 1 * A 1 2 * A 2 0 * A 3 3 * A 4 4 * A 5 5 := rfl
  have h011 : A 0 (c45NativePerm 0 1 1 0) * A 1 (c45NativePerm 0 1 1 1) * A 2 (c45NativePerm 0 1 1 2) *
      A 3 (c45NativePerm 0 1 1 3) * A 4 (c45NativePerm 0 1 1 4) * A 5 (c45NativePerm 0 1 1 5) =
      A 0 1 * A 1 2 * A 2 0 * A 3 4 * A 4 5 * A 5 3 := rfl
  have h012 : A 0 (c45NativePerm 0 1 2 0) * A 1 (c45NativePerm 0 1 2 1) * A 2 (c45NativePerm 0 1 2 2) *
      A 3 (c45NativePerm 0 1 2 3) * A 4 (c45NativePerm 0 1 2 4) * A 5 (c45NativePerm 0 1 2 5) =
      A 0 1 * A 1 2 * A 2 0 * A 3 5 * A 4 3 * A 5 4 := rfl
  have h020 : A 0 (c45NativePerm 0 2 0 0) * A 1 (c45NativePerm 0 2 0 1) * A 2 (c45NativePerm 0 2 0 2) *
      A 3 (c45NativePerm 0 2 0 3) * A 4 (c45NativePerm 0 2 0 4) * A 5 (c45NativePerm 0 2 0 5) =
      A 0 2 * A 1 0 * A 2 1 * A 3 3 * A 4 4 * A 5 5 := rfl
  have h021 : A 0 (c45NativePerm 0 2 1 0) * A 1 (c45NativePerm 0 2 1 1) * A 2 (c45NativePerm 0 2 1 2) *
      A 3 (c45NativePerm 0 2 1 3) * A 4 (c45NativePerm 0 2 1 4) * A 5 (c45NativePerm 0 2 1 5) =
      A 0 2 * A 1 0 * A 2 1 * A 3 4 * A 4 5 * A 5 3 := rfl
  have h022 : A 0 (c45NativePerm 0 2 2 0) * A 1 (c45NativePerm 0 2 2 1) * A 2 (c45NativePerm 0 2 2 2) *
      A 3 (c45NativePerm 0 2 2 3) * A 4 (c45NativePerm 0 2 2 4) * A 5 (c45NativePerm 0 2 2 5) =
      A 0 2 * A 1 0 * A 2 1 * A 3 5 * A 4 3 * A 5 4 := rfl
  have h100 : A 0 (c45NativePerm 1 0 0 0) * A 1 (c45NativePerm 1 0 0 1) * A 2 (c45NativePerm 1 0 0 2) *
      A 3 (c45NativePerm 1 0 0 3) * A 4 (c45NativePerm 1 0 0 4) * A 5 (c45NativePerm 1 0 0 5) =
      A 0 3 * A 1 4 * A 2 5 * A 3 0 * A 4 1 * A 5 2 := rfl
  have h101 : A 0 (c45NativePerm 1 0 1 0) * A 1 (c45NativePerm 1 0 1 1) * A 2 (c45NativePerm 1 0 1 2) *
      A 3 (c45NativePerm 1 0 1 3) * A 4 (c45NativePerm 1 0 1 4) * A 5 (c45NativePerm 1 0 1 5) =
      A 0 3 * A 1 4 * A 2 5 * A 3 1 * A 4 2 * A 5 0 := rfl
  have h102 : A 0 (c45NativePerm 1 0 2 0) * A 1 (c45NativePerm 1 0 2 1) * A 2 (c45NativePerm 1 0 2 2) *
      A 3 (c45NativePerm 1 0 2 3) * A 4 (c45NativePerm 1 0 2 4) * A 5 (c45NativePerm 1 0 2 5) =
      A 0 3 * A 1 4 * A 2 5 * A 3 2 * A 4 0 * A 5 1 := rfl
  have h110 : A 0 (c45NativePerm 1 1 0 0) * A 1 (c45NativePerm 1 1 0 1) * A 2 (c45NativePerm 1 1 0 2) *
      A 3 (c45NativePerm 1 1 0 3) * A 4 (c45NativePerm 1 1 0 4) * A 5 (c45NativePerm 1 1 0 5) =
      A 0 4 * A 1 5 * A 2 3 * A 3 0 * A 4 1 * A 5 2 := rfl
  have h111 : A 0 (c45NativePerm 1 1 1 0) * A 1 (c45NativePerm 1 1 1 1) * A 2 (c45NativePerm 1 1 1 2) *
      A 3 (c45NativePerm 1 1 1 3) * A 4 (c45NativePerm 1 1 1 4) * A 5 (c45NativePerm 1 1 1 5) =
      A 0 4 * A 1 5 * A 2 3 * A 3 1 * A 4 2 * A 5 0 := rfl
  have h112 : A 0 (c45NativePerm 1 1 2 0) * A 1 (c45NativePerm 1 1 2 1) * A 2 (c45NativePerm 1 1 2 2) *
      A 3 (c45NativePerm 1 1 2 3) * A 4 (c45NativePerm 1 1 2 4) * A 5 (c45NativePerm 1 1 2 5) =
      A 0 4 * A 1 5 * A 2 3 * A 3 2 * A 4 0 * A 5 1 := rfl
  have h120 : A 0 (c45NativePerm 1 2 0 0) * A 1 (c45NativePerm 1 2 0 1) * A 2 (c45NativePerm 1 2 0 2) *
      A 3 (c45NativePerm 1 2 0 3) * A 4 (c45NativePerm 1 2 0 4) * A 5 (c45NativePerm 1 2 0 5) =
      A 0 5 * A 1 3 * A 2 4 * A 3 0 * A 4 1 * A 5 2 := rfl
  have h121 : A 0 (c45NativePerm 1 2 1 0) * A 1 (c45NativePerm 1 2 1 1) * A 2 (c45NativePerm 1 2 1 2) *
      A 3 (c45NativePerm 1 2 1 3) * A 4 (c45NativePerm 1 2 1 4) * A 5 (c45NativePerm 1 2 1 5) =
      A 0 5 * A 1 3 * A 2 4 * A 3 1 * A 4 2 * A 5 0 := rfl
  have h122 : A 0 (c45NativePerm 1 2 2 0) * A 1 (c45NativePerm 1 2 2 1) * A 2 (c45NativePerm 1 2 2 2) *
      A 3 (c45NativePerm 1 2 2 3) * A 4 (c45NativePerm 1 2 2 4) * A 5 (c45NativePerm 1 2 2 5) =
      A 0 5 * A 1 3 * A 2 4 * A 3 2 * A 4 0 * A 5 1 := rfl
  rw [h000, h001, h002, h010, h011, h012, h020, h021, h022,
      h100, h101, h102, h110, h111, h112, h120, h121, h122]
  rw [hst 0 3, hst 1 3, hst 2 3, hst 0 4, hst 1 4, hst 2 4, hst 0 5, hst 1 5, hst 2 5]
  simp only [star_add, star_mul', star_pow]
  rw [hw2s, ← hw2]
  ring

/-- **CORE #1 (`#45 ch2`: `C_3 ≀ C_2`, `ω, +1` and `ω̄, +1`) Permanental Dominance (Native):** -/
theorem core1_c3wrc2_omega_dominance (s : ℝ) (hs : s ^ 2 = 1)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45_native (chi_C45_omega s) A).re ≤ A.permanent.re := by
  have heq := d_chi_C45_omega_eq s hs 1 hA.isHermitian
  have hchi : chi_C45_omega s = fun g =>
      (if (c45NativeIdx g.1).1 = 0 then (1 : ℂ) else 1) *
        omega s ^ ((c45NativeIdx g.1).2.1.1 + (c45NativeIdx g.1).2.2.1) := by
    funext g; simp [chi_C45_omega]
  rw [hchi, heq, one_mul]
  exact core1_c3wrc2_omega_explicit hA hs

/-- **OUTSIDE `#45 ch3` (`C_3 ≀ C_2`, `ω, -1` and `ω̄, -1`) Permanental Dominance (2-line proof):** -/
theorem core1_c3wrc2_omega_minus_dominance (s : ℝ) (hs : s ^ 2 = 1)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45_native (chi_C45_omega_minus s) A).re ≤ A.permanent.re := by
  have heq := d_chi_C45_omega_eq s hs (-1) hA.isHermitian
  have hchi : chi_C45_omega_minus s = fun g =>
      (if (c45NativeIdx g.1).1 = 0 then (1 : ℂ) else -1) *
        omega s ^ ((c45NativeIdx g.1).2.1.1 + (c45NativeIdx g.1).2.2.1) := rfl
  rw [hchi, heq]
  have hQ := core1_Q_omega_psd hA hs
  let A₁ := A.submatrix ![0, 1, 2] ![0, 1, 2]
  let A₂ := A.submatrix ![3, 4, 5] ![3, 4, 5]
  let C  := A.submatrix ![0, 1, 2] ![3, 4, 5]
  have hA₁ : A₁.PosSemidef := hA.submatrix ![0, 1, 2]
  have hA₂ : A₂.PosSemidef := hA.submatrix ![3, 4, 5]
  have hdom1 : (d_omega_C3 s A₁).re ≤ A₁.permanent.re := by
    have h := order3_c3_cubic_dominance hA₁ s hs
    have hw : star (omega s) = omega s ^ 2 := (omega_sq hs).symm
    change (A₁ 0 0 * A₁ 1 1 * A₁ 2 2 + omega s * (A₁ 0 1 * A₁ 1 2 * A₁ 2 0) +
      star (omega s) * (A₁ 0 2 * A₁ 2 1 * A₁ 1 0)).re ≤ A₁.permanent.re at h
    rwa [hw] at h
  have hdom2 : (d_omega_C3 s A₂).re ≤ A₂.permanent.re := by
    have h := order3_c3_cubic_dominance hA₂ s hs
    have hw : star (omega s) = omega s ^ 2 := (omega_sq hs).symm
    change (A₂ 0 0 * A₂ 1 1 * A₂ 2 2 + omega s * (A₂ 0 1 * A₂ 1 2 * A₂ 2 0) +
      star (omega s) * (A₂ 0 2 * A₂ 2 1 * A₂ 1 0)).re ≤ A₂.permanent.re at h
    rwa [hw] at h
  have h33 := lieb_block_3_3 hA
  have h1im : (d_omega_C3 s A₁).im = 0 := hQ.2.2.1
  have h2im : (d_omega_C3 s A₂).im = 0 := hQ.2.2.2.1
  have hre :
      (d_omega_C3 s A₁ * d_omega_C3 s A₂ +
        (-1 : ℂ) * (d_omega_C3 s C * star (d_omega_C3 s C))).re =
      (d_omega_C3 s A₁).re * (d_omega_C3 s A₂).re - Complex.normSq (d_omega_C3 s C) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
      Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      h1im, h2im]
    ring
  have h33_re : (A₁.permanent * A₂.permanent).re = A₁.permanent.re * A₂.permanent.re := by
    rw [Complex.mul_re, permanent_im_eq_zero hA₁.isHermitian, permanent_im_eq_zero hA₂.isHermitian]
    ring
  have hprod : (d_omega_C3 s A₁).re * (d_omega_C3 s A₂).re ≤ A₁.permanent.re * A₂.permanent.re :=
    mul_le_mul hdom1 hdom2 hQ.2.1 (le_trans hQ.1 hdom1)
  have hnorm_nn := Complex.normSq_nonneg (d_omega_C3 s C)
  have h33' : (A₁.permanent * A₂.permanent).re ≤ A.permanent.re := h33
  linarith only [hre, h33', h33_re, hprod, hnorm_nn]

/-- Conjugation permutation `g45 = ![0, 2, 3, 1, 4, 5]` mapping `{0,1,2},{3,4,5}` to
`{0,2,3},{1,4,5}` (matching `C45` in `certificates_order6_inside.json`). -/
def g45 : Equiv.Perm (Fin 6) :=
  ⟨![0, 2, 3, 1, 4, 5], ![0, 3, 1, 2, 4, 5], by decide, by decide⟩

/-- Canonical JSON-aligned `C_3 ≀ C_2` subgroup `C45 = g45 * canonC45_native * g45⁻¹`. -/
def canonC45_json : Subgroup (Equiv.Perm (Fin 6)) :=
  conjSubgroup g45 canonC45_native

/-- Transported CORE #1 (`#45 ch2`) dominance theorem on `canonC45_json`. -/
theorem core1_c3wrc2_omega_dominance_json (s : ℝ) (hs : s ^ 2 = 1)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45_json
      (fun τ => chi_C45_omega s ((conjSubgroupEquiv g45 canonC45_native).symm τ)) A).re ≤
    A.permanent.re := by
  unfold canonC45_json
  rw [d_chi_H_conj, ← permanent_submatrix_perm A g45]
  exact core1_c3wrc2_omega_dominance s hs (hA.submatrix g45)

/-- Transported OUTSIDE `#45 ch3` dominance theorem on `canonC45_json`. -/
theorem core1_c3wrc2_omega_minus_dominance_json (s : ℝ) (hs : s ^ 2 = 1)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45_json
      (fun τ => chi_C45_omega_minus s ((conjSubgroupEquiv g45 canonC45_native).symm τ)) A).re ≤
    A.permanent.re := by
  unfold canonC45_json
  rw [d_chi_H_conj, ← permanent_submatrix_perm A g45]
  exact core1_c3wrc2_omega_minus_dominance s hs (hA.submatrix g45)

end LiebOrder6
