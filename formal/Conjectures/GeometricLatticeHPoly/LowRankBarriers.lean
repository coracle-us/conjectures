import Conjectures.GeometricLatticeHPoly.Defs

/-!
# Theorem B: Universal Low-Rank Unimodality Barriers for Chain Polynomials

For every finite matroid `M` of rank `r ≥ 1`, we prove:
1. The Boolean embedding bound `|(F, G)| ≥ 2^{rk G - rk F} - 2 ≥ 2(rk G - rk F - 1)` for every
   pair of flats `F ⊂ G`.
2. The universal double-counting inequality
   `(k + 1) c_{k+1}(\bar{L}) ≥ 2 (r - 1 - k) c_k(\bar{L})` for all `0 ≤ k ≤ r - 2`.
3. Unconditional unimodality of `c_{\bar{L}}(t)` for every finite matroid of rank `1 ≤ r ≤ 6`,
   and of `c_L(t) = (1 + t)^2 c_{\bar{L}}(t)` for every finite matroid of rank `1 ≤ r ≤ 8`.
-/

open scoped BigOperators
open Polynomial

namespace GeometricLatticeHPoly

section BooleanEmbedding

variable {α : Type*}

lemma two_mul_sub_one_le_two_pow_sub_two {g : ℕ} (hg : 1 ≤ g) :
    2 * (g - 1) ≤ 2 ^ g - 2 := by
  induction g with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have hprev := ih (by omega)
      have h2 : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

/-- Boolean embedding in any flat interval `[F, G]` of a finite matroid `M`:
the number of flats strictly between `F` and `G` is at least `2^(rk G - rk F) - 2`. -/
theorem card_strictBetween_ge_two_pow_sub_two (M : Matroid α) [M.Finite]
    {F G : Set α} (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    2 ^ (rk M G - rk M F) - 2 ≤ Nat.card { X : Flat M // F ⊂ X.1 ∧ X.1 ⊂ G } := by
  classical
  by_cases hgap : rk M G - rk M F ≤ 1
  · have hzero : 2 ^ (rk M G - rk M F) - 2 = 0 := by
      interval_cases (rk M G - rk M F) <;> norm_num
    rw [hzero]
    exact Nat.zero_le _
  · push Not at hgap
    obtain ⟨I, J, hI, hJ, hIJ⟩ := M.exists_isBasis_subset_isBasis hFG hG.subset_ground
    have hIfin : I.Finite := M.ground_finite.subset hI.indep.subset_ground
    have hJfin : J.Finite := M.ground_finite.subset hJ.indep.subset_ground
    let B : Set α := J \ I
    have hBfin : B.Finite := hJfin.subset Set.sdiff_subset
    let Bf : Finset α := hBfin.toFinset
    have hBcard : Bf.card = rk M G - rk M F := by
      have hBnc : B.ncard = J.ncard - I.ncard := Set.ncard_sdiff hIJ hIfin
      have hBf : Bf.card = B.ncard := by
        rw [Set.ncard_eq_toFinset_card B hBfin]
      rw [hBf, hBnc, rk_eq_ncard_of_isBasis M hJ, rk_eq_ncard_of_isBasis M hI]
    -- Proper nonempty subsets of `Bf`
    let Dom := (Bf.powerset.erase ∅).erase Bf
    have hDom_card : Dom.card = 2 ^ Bf.card - 2 := by
      have hne : Bf ≠ ∅ := by
        intro hemp
        rw [hemp, Finset.card_empty] at hBcard
        omega
      have hmem1 : Bf ∈ Bf.powerset.erase ∅ :=
        Finset.mem_erase.2 ⟨hne, Finset.mem_powerset_self Bf⟩
      have hmem0 : (∅ : Finset α) ∈ Bf.powerset := Finset.empty_mem_powerset Bf
      rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem hmem0, Finset.card_powerset]
      omega
    have hclI : M.closure I = F := by rw [hI.closure_eq_closure, hF.closure]
    have hclJ : M.closure J = G := by rw [hJ.closure_eq_closure, hG.closure]
    -- Map `S ↦ M.closure (I ∪ S)` into `{ X : Flat M // F ⊂ X.1 ∧ X.1 ⊂ G }`
    have hmem_range : ∀ S ∈ Dom,
        F ⊂ M.closure (I ∪ (S : Set α)) ∧ M.closure (I ∪ (S : Set α)) ⊂ G := by
      intro S hS
      have hS_ne_Bf : S ≠ Bf := (Finset.mem_erase.1 hS).1
      have hS1 := (Finset.mem_erase.1 hS).2
      have hS_ne_emp : S ≠ ∅ := (Finset.mem_erase.1 hS1).1
      have hS_sub_Bf : S ⊆ Bf := Finset.mem_powerset.1 (Finset.mem_erase.1 hS1).2
      have hS_sub_B : (S : Set α) ⊆ B := by
        intro x hx; exact (hBfin.mem_toFinset).1 (hS_sub_Bf hx)
      have hIUS_sub_J : I ∪ (S : Set α) ⊆ J :=
        Set.union_subset hIJ (hS_sub_B.trans Set.sdiff_subset)
      have hIUS_ind : M.Indep (I ∪ (S : Set α)) := hJ.indep.subset hIUS_sub_J
      constructor
      · refine ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · rw [← hclI]; exact M.closure_subset_closure Set.subset_union_left
        · intro heq
          obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.2 hS_ne_emp
          have hxB : x ∈ B := hS_sub_B hxS
          have hx_in_cl : x ∈ M.closure (I ∪ (S : Set α)) :=
            M.subset_closure (I ∪ (S : Set α)) (hIUS_ind.subset_ground) (Or.inr hxS)
          rw [← heq, ← hclI] at hx_in_cl
          have hnot : x ∉ M.closure I := by
            rw [hI.indep.notMem_closure_iff (hJ.indep.subset_ground hxB.1)]
            exact ⟨hJ.indep.subset (Set.insert_subset hxB.1 hIJ), hxB.2⟩
          exact hnot hx_in_cl
      · refine ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · rw [← hclJ]; exact M.closure_subset_closure hIUS_sub_J
        · intro heq
          have hss : S ⊂ Bf := Finset.ssubset_iff_subset_ne.2 ⟨hS_sub_Bf, hS_ne_Bf⟩
          obtain ⟨y, hyBf, hyS⟩ := Finset.exists_of_ssubset hss
          have hyB : y ∈ B := (hBfin.mem_toFinset).1 hyBf
          have hy_not_IUS : y ∉ I ∪ (S : Set α) := by
            rintro (hyI | hyS')
            · exact hyB.2 hyI
            · exact hyS hyS'
          have hy_in_G : y ∈ G := hJ.subset hyB.1
          rw [← heq] at hy_in_G
          have hnot : y ∉ M.closure (I ∪ (S : Set α)) := by
            rw [hIUS_ind.notMem_closure_iff (hJ.indep.subset_ground hyB.1)]
            exact ⟨hJ.indep.subset (Set.insert_subset hyB.1 hIUS_sub_J), hy_not_IUS⟩
          exact hnot hy_in_G
    let φ : { S : Finset α // S ∈ Dom } → { X : Flat M // F ⊂ X.1 ∧ X.1 ⊂ G } :=
      fun ⟨S, hS⟩ => ⟨⟨M.closure (I ∪ (S : Set α)), M.isFlat_closure _⟩, hmem_range S hS⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
      have hcl_eq : M.closure (I ∪ (S₁ : Set α)) = M.closure (I ∪ (S₂ : Set α)) :=
        congrArg (fun p => p.1.1) heq
      have hsub : ∀ {A C : Finset α}, A ∈ Dom → C ∈ Dom →
          M.closure (I ∪ (A : Set α)) = M.closure (I ∪ (C : Set α)) → A ⊆ C := by
        intro A C hA hC hAC x hxA
        have hA_sub_B : (A : Set α) ⊆ B := fun z hz =>
          (hBfin.mem_toFinset).1 (Finset.mem_powerset.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hA).2).2 hz)
        have hC_sub_B : (C : Set α) ⊆ B := fun z hz =>
          (hBfin.mem_toFinset).1 (Finset.mem_powerset.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hC).2).2 hz)
        have hIUC_ind : M.Indep (I ∪ (C : Set α)) :=
          hJ.indep.subset (Set.union_subset hIJ (hC_sub_B.trans Set.sdiff_subset))
        have hIUA_ind : M.Indep (I ∪ (A : Set α)) :=
          hJ.indep.subset (Set.union_subset hIJ (hA_sub_B.trans Set.sdiff_subset))
        by_contra hxC
        have hxB : x ∈ B := hA_sub_B hxA
        have hx_not_IUC : x ∉ I ∪ (C : Set α) := by
          rintro (hxI | hxC')
          · exact hxB.2 hxI
          · exact hxC hxC'
        have hx_in : x ∈ M.closure (I ∪ (C : Set α)) := by
          rw [← hAC]
          exact M.subset_closure _ hIUA_ind.subset_ground (Or.inr hxA)
        have hx_not : x ∉ M.closure (I ∪ (C : Set α)) := by
          rw [hIUC_ind.notMem_closure_iff (hJ.indep.subset_ground hxB.1)]
          exact ⟨hJ.indep.subset (Set.insert_subset hxB.1 (Set.union_subset hIJ (hC_sub_B.trans Set.sdiff_subset))),
                 hx_not_IUC⟩
        exact hx_not hx_in
      exact Subtype.ext (Finset.Subset.antisymm (hsub hS₁ hS₂ hcl_eq) (hsub hS₂ hS₁ hcl_eq.symm))
    let _ : Fintype { X : Flat M // F ⊂ X.1 ∧ X.1 ⊂ G } := Fintype.ofFinite _
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, hDom_card, hBcard] at hle
    rwa [Nat.card_eq_fintype_card]

lemma card_strictBetween_ge_two_mul (M : Matroid α) [M.Finite]
    {F G : Set α} (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    2 * (rk M G - rk M F - 1) ≤ Nat.card { X : Flat M // F ⊂ X.1 ∧ X.1 ⊂ G } := by
  have hlt : rk M F < rk M G := rk_lt_of_isFlat_ssubset hF hG hFG
  exact (two_mul_sub_one_le_two_pow_sub_two (by omega)).trans
    (card_strictBetween_ge_two_pow_sub_two M hF hG hFG.subset)

end BooleanEmbedding

section DoubleCounting

variable {α : Type*}

/-- Pairs `(c, pos, y)` where `c` is a `k`-chain in `\bar{L}(M)` and `y ∈ \bar{L}(M)` fits strictly
at index `pos : Fin (k + 1)` inside `c`. -/
def ChainInsert (M : Matroid α) (k : ℕ) : Type _ :=
  { p : ProperChain M k × Fin (k + 1) × ProperFlat M //
      (∀ i : Fin k, i.castSucc < p.2.1 → p.1.1 i < p.2.2) ∧
      (∀ i : Fin k, p.2.1 ≤ i.castSucc → p.2.2 < p.1.1 i) }

/-- Bijection between `(k+1)`-chains with a marked element and `ChainInsert M k`. -/
def chainInsertEquiv (M : Matroid α) (k : ℕ) :
    ProperChain M (k + 1) × Fin (k + 1) ≃ ChainInsert M k where
  toFun := fun ⟨c, pos⟩ =>
    ⟨(⟨fun i => c.1 (pos.succAbove i), fun _ _ hij => c.2 (pos.succAbove_lt_succAbove_iff.2 hij)⟩,
      pos, c.1 pos),
     ⟨fun i hi => by
        dsimp only at hi ⊢
        rw [Fin.succAbove_of_castSucc_lt pos i hi]
        exact c.2 hi,
      fun i hi => by
        dsimp only at hi ⊢
        rw [Fin.succAbove_of_le_castSucc pos i hi]
        exact c.2 (Nat.lt_succ_of_le hi)⟩⟩
  invFun := fun ⟨⟨c, pos, y⟩, hlo, hhi⟩ =>
    (⟨pos.insertNth y c.1, by
        intro a b
        refine Fin.succAboveCases pos ?_ ?_ a
        · refine Fin.succAboveCases pos ?_ ?_ b
          · intro hab; exact absurd hab (lt_irrefl _)
          · intro j hab
            rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            have hle : pos ≤ j.castSucc := by
              by_contra hlt
              push Not at hlt
              rw [Fin.succAbove_of_castSucc_lt pos j hlt] at hab
              exact absurd (lt_trans hlt hab) (lt_irrefl _)
            exact hhi j hle
        · intro i
          refine Fin.succAboveCases pos ?_ ?_ b
          · intro hab
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
            have hlt : i.castSucc < pos := by
              by_contra hle
              push Not at hle
              rw [Fin.succAbove_of_le_castSucc pos i hle] at hab
              have : pos < i.succ := Nat.lt_succ_of_le hle
              exact absurd (lt_trans this hab) (lt_irrefl _)
            exact hlo i hlt
          · intro j hab
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            exact c.2 (pos.succAbove_lt_succAbove_iff.1 hab)⟩,
     pos)
  left_inv := fun ⟨c, pos⟩ => by
    dsimp only
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    funext x
    refine Fin.succAboveCases pos ?_ ?_ x
    · simp
    · intro i; simp
  right_inv := fun ⟨⟨c, pos, y⟩, _, _⟩ => by
    dsimp only
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext rfl (by simp))
    apply Subtype.ext; funext i; simp

/-- **Theorem B (Double-Counting Inequality):** For every finite matroid `M` of rank `r` and every
`k`, `(k + 1) c_{k+1}(\bar{L}) ≥ 2 (r - 1 - k) c_k(\bar{L})`. -/
theorem chain_double_counting (M : Matroid α) [M.Finite] (k : ℕ) :
    2 * (rank M - 1 - k) * properChainCount M k ≤ (k + 1) * properChainCount M (k + 1) := by
  classical
  by_cases hkr : rank M - 1 ≤ k
  · have h0 : rank M - 1 - k = 0 := by omega
    simp [h0]
  push Not at hkr
  let _ : Fintype (ProperChain M k) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M (k + 1)) := Fintype.ofFinite _
  let _ : Fintype (ProperFlat M) := Fintype.ofFinite _
  let _ : Fintype (ChainInsert M k) := Fintype.ofEquiv _ (chainInsertEquiv M k)
  -- Express RHS as `Fintype.card (ChainInsert M k)`
  have hrhs : (k + 1) * properChainCount M (k + 1) = Fintype.card (ChainInsert M k) := by
    unfold properChainCount
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (chainInsertEquiv M k),
        Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [hrhs]
  unfold properChainCount
  rw [Nat.card_eq_fintype_card]
  -- Count `ChainInsert M k` by fibers over `c : ProperChain M k` and `pos : Fin (k + 1)`
  let fiber (c : ProperChain M k) (pos : Fin (k + 1)) : Type _ :=
    { y : ProperFlat M //
        (∀ i : Fin k, i.castSucc < pos → c.1 i < y) ∧
        (∀ i : Fin k, pos ≤ i.castSucc → y < c.1 i) }
  let _ (c : ProperChain M k) (pos : Fin (k + 1)) : Fintype (fiber c pos) := Subtype.fintype _
  have hfib_eq : Fintype.card (ChainInsert M k) =
      ∑ c : ProperChain M k, ∑ pos : Fin (k + 1), Fintype.card (fiber c pos) := by
    let e : ChainInsert M k ≃ Σ c : ProperChain M k, Σ pos : Fin (k + 1), fiber c pos :=
      { toFun := fun ⟨⟨c, pos, y⟩, h1, h2⟩ => ⟨c, pos, ⟨y, h1, h2⟩⟩
        invFun := fun ⟨c, pos, ⟨y, h1, h2⟩⟩ => ⟨⟨c, pos, y⟩, h1, h2⟩
        left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, ⟨_, _, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [Fintype.card_sigma]
  rw [hfib_eq]
  -- Bound each chain `c`'s sum over `pos : Fin (k + 1)` from below by `2 * (rank M - 1 - k)`
  have hper_c : ∀ c : ProperChain M k,
      2 * (rank M - 1 - k) ≤ ∑ pos : Fin (k + 1), Fintype.card (fiber c pos) := by
    intro c
    -- Define the `k + 2` boundary flats `x 0 < x 1 < ... < x (k + 1)`
    let bnd (j : ℕ) : Flat M :=
      if h0 : j = 0 then Flat.bot M
      else if hk : j ≤ k then (c.1 ⟨j - 1, by omega⟩).toFlat
      else Flat.top M
    have hbnd_lt : ∀ pos : Fin (k + 1), (bnd pos.1).1 ⊂ (bnd (pos.1 + 1)).1 := by
      intro ⟨p, hp⟩
      dsimp only [bnd]
      have hp1_ne0 : p + 1 ≠ 0 := by omega
      rw [dif_neg hp1_ne0]
      by_cases hp0 : p = 0
      · rw [dif_pos hp0]
        by_cases hpk : p + 1 ≤ k
        · rw [dif_pos hpk]
          exact lt_of_le_of_ne (Flat.bot_le (c.1 ⟨p + 1 - 1, by omega⟩).toFlat)
            (fun heq => (c.1 ⟨p + 1 - 1, by omega⟩).2.2.1 heq.symm)
        · rw [dif_neg hpk]
          exact lt_of_le_of_ne (Flat.bot_le (Flat.top M)) (fun heq => by
            have hr0 : rk M (Flat.bot M).1 = 0 := by simp [Flat.bot]
            have hr1 : rk M (Flat.top M).1 = rank M := by simp [Flat.top]
            rw [heq] at hr0; omega)
      · rw [dif_neg hp0, dif_pos (by omega : p ≤ k)]
        by_cases hpk : p + 1 ≤ k
        · rw [dif_pos hpk]
          exact c.2 (show (⟨p - 1, by omega⟩ : Fin k) < ⟨p + 1 - 1, by omega⟩ by change p - 1 < p + 1 - 1; omega)
        · rw [dif_neg hpk]
          exact lt_of_le_of_ne (Flat.le_top (c.1 ⟨p - 1, by omega⟩).toFlat)
            (fun heq => (c.1 ⟨p - 1, by omega⟩).2.2.2 heq)
    -- Every flat strictly between `bnd pos` and `bnd (pos + 1)` injects into `fiber c pos`
    have hpos_ge : ∀ pos : Fin (k + 1),
        2 * (rk M (bnd (pos.1 + 1)).1 - rk M (bnd pos.1).1 - 1) ≤ Fintype.card (fiber c pos) := by
      intro pos
      let _ : Fintype { X : Flat M // (bnd pos.1).1 ⊂ X.1 ∧ X.1 ⊂ (bnd (pos.1 + 1)).1 } :=
        Fintype.ofFinite _
      have hbool := card_strictBetween_ge_two_mul M (bnd pos.1).2 (bnd (pos.1 + 1)).2 (hbnd_lt pos)
      rw [Nat.card_eq_fintype_card] at hbool
      refine hbool.trans ?_
      -- Build injection from `{ X // bnd pos ⊂ X ⊂ bnd (pos + 1) }` to `fiber c pos`
      let ψ : { X : Flat M // (bnd pos.1).1 ⊂ X.1 ∧ X.1 ⊂ (bnd (pos.1 + 1)).1 } → fiber c pos :=
        fun ⟨X, hXlo, hXhi⟩ =>
          have hbot_lt_X : Flat.bot M < X := lt_of_le_of_lt (Flat.bot_le (bnd pos.1)) hXlo
          have hX_lt_top : X < Flat.top M := lt_of_lt_of_le hXhi (Flat.le_top (bnd (pos.1 + 1)))
          let Y : ProperFlat M := ⟨X.1, X.2,
            fun h => hbot_lt_X.ne' (Flat.ext h),
            fun h => hX_lt_top.ne (Flat.ext h)⟩
          ⟨Y,
           ⟨fun i hi => by
              have hle : (c.1 i).1 ⊆ (bnd pos.1).1 := by
                have hi_lt : i.1 < pos.1 := hi
                have hp0 : pos.1 ≠ 0 := by omega
                have hpk : pos.1 ≤ k := by omega
                dsimp only [bnd]
                rw [dif_neg hp0, dif_pos hpk]
                exact c.2.monotone (show i ≤ ⟨pos.1 - 1, by omega⟩ by change i.1 ≤ pos.1 - 1; omega)
              change (c.1 i).1 ⊂ X.1
              exact lt_of_le_of_lt hle hXlo,
            fun i hi => by
              have hle : (bnd (pos.1 + 1)).1 ⊆ (c.1 i).1 := by
                have hpi : pos.1 ≤ i.1 := hi
                have hp1 : pos.1 + 1 ≠ 0 := by omega
                have hpk : pos.1 + 1 ≤ k := by omega
                dsimp only [bnd]
                rw [dif_neg hp1, dif_pos hpk]
                exact c.2.monotone (show (⟨pos.1, by omega⟩ : Fin k) ≤ i from hpi)
              change X.1 ⊂ (c.1 i).1
              exact lt_of_lt_of_le hXhi hle⟩⟩
      exact Fintype.card_le_of_injective ψ (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h =>
        Subtype.ext (Flat.ext (congrArg (fun q : fiber c pos => q.1.1) h)))
    -- Telescoping sum of gaps
    have htele : ∑ pos : Fin (k + 1), (rk M (bnd (pos.1 + 1)).1 - rk M (bnd pos.1).1 - 1) =
        rank M - 1 - k := by
      have hsum_add : ∀ n : ℕ, n ≤ k + 1 →
          (∑ j ∈ Finset.range n, (rk M (bnd (j + 1)).1 - rk M (bnd j).1 - 1)) + n =
            rk M (bnd n).1 := by
        intro n hn
        induction n with
        | zero => simp [bnd, Flat.bot]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hprev := ih (by omega)
          have hlt_m : rk M (bnd m).1 < rk M (bnd (m + 1)).1 :=
            rk_lt_of_isFlat_ssubset (bnd m).2 (bnd (m + 1)).2 (hbnd_lt ⟨m, by omega⟩)
          omega
      have hfull := hsum_add (k + 1) le_rfl
      have htop_rk : rk M (bnd (k + 1)).1 = rank M := by
        dsimp only [bnd]
        have h1 : k + 1 ≠ 0 := by omega
        have h2 : ¬ k + 1 ≤ k := by omega
        rw [dif_neg h1, dif_neg h2]
        simp [Flat.top]
      rw [htop_rk, ← Fin.sum_univ_eq_sum_range] at hfull
      omega
    calc 2 * (rank M - 1 - k)
        = ∑ pos : Fin (k + 1), 2 * (rk M (bnd (pos.1 + 1)).1 - rk M (bnd pos.1).1 - 1) := by
          rw [← Finset.mul_sum, htele]
      _ ≤ ∑ pos : Fin (k + 1), Fintype.card (fiber c pos) :=
          Finset.sum_le_sum fun pos _ => hpos_ge pos
  calc 2 * (rank M - 1 - k) * Fintype.card (ProperChain M k)
      = ∑ _c : ProperChain M k, 2 * (rank M - 1 - k) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ c : ProperChain M k, ∑ pos : Fin (k + 1), Fintype.card (fiber c pos) :=
        Finset.sum_le_sum fun c _ => hper_c c

end DoubleCounting

section LowRankUnimodality

variable {α : Type*}

/-- Every finite matroid `M` has at least one `k`-element proper chain for every `k < rank M`. -/
lemma properChainCount_pos (M : Matroid α) [M.Finite] {k : ℕ} (hk : k < rank M) :
    0 < properChainCount M k := by
  classical
  unfold properChainCount
  let _ : Fintype (ProperChain M k) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
  have hBcard : hBfin.toFinset.card = rank M := by
    rw [← Set.ncard_eq_toFinset_card B hBfin, rank_eq_ncard_of_isBase M hB]
  -- Enumerate `B` as `e : Fin (rank M) ≃ hBfin.toFinset`
  let e : Fin (rank M) ≃ { x // x ∈ hBfin.toFinset } :=
    (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
  -- For `i : Fin k`, take the closure of the first `i.1 + 1` elements of `B`
  let pref (i : Fin k) : Set α := { x | ∃ j : Fin (rank M), j.1 ≤ i.1 ∧ (e j).1 = x }
  have hpref_sub : ∀ i : Fin k, pref i ⊆ B := by
    intro i x ⟨j, _, hj⟩
    rw [← hj]
    exact (hBfin.mem_toFinset).1 (e j).2
  have hpref_ind : ∀ i : Fin k, M.Indep (pref i) := fun i => hB.indep.subset (hpref_sub i)
  have hpref_card : ∀ i : Fin k, (pref i).ncard = i.1 + 1 := by
    intro i
    let S : Finset α := (Finset.univ.filter (fun j : Fin (rank M) => j.1 ≤ i.1)).image (fun j => (e j).1)
    have hS_eq : (S : Set α) = pref i := by
      ext x; simp [S, pref]
    rw [← hS_eq, Set.ncard_coe_finset]
    rw [Finset.card_image_of_injective _ (fun a b hab => e.injective (Subtype.ext hab))]
    have hfilt : (Finset.univ.filter (fun j : Fin (rank M) => j.1 ≤ i.1)).card = i.1 + 1 := by
      have hbi : Finset.univ.filter (fun j : Fin (rank M) => j.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).attach.image (fun ⟨m, hm⟩ =>
            (⟨m, by have := Finset.mem_range.1 hm; omega⟩ : Fin (rank M))) := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Fin.mk.injEq, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨j, by omega, rfl⟩, fun ⟨m, hm, hmj⟩ => by omega⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
          Finset.card_attach, Finset.card_range]
    exact hfilt
  have hpref_rk : ∀ i : Fin k, rk M (M.closure (pref i)) = i.1 + 1 := fun i => by
    rw [rk_closure, rk_eq_ncard_of_indep M (hpref_ind i), hpref_card i]
  refine ⟨⟨fun i => ⟨M.closure (pref i), M.isFlat_closure _,
      fun h0 => by
        have := hpref_rk i; rw [h0, rk_closure, rk_empty] at this; omega,
      fun htop => by
        have := hpref_rk i; rw [htop, rk_ground] at this; omega⟩, ?_⟩⟩
  intro a b hab
  change M.closure (pref a) ⊂ M.closure (pref b)
  refine ssubset_iff_subset_ne.2 ⟨M.closure_subset_closure (fun x ⟨j, hj, hje⟩ =>
    ⟨j, le_trans hj hab.le, hje⟩), fun heq => ?_⟩
  have ha := hpref_rk a
  have hb := hpref_rk b
  rw [heq] at ha
  have : a.1 < b.1 := hab
  omega

lemma properChainPoly_natDegree (M : Matroid α) [M.Finite] (hr : 1 ≤ rank M) :
    (properChainPoly M).natDegree = rank M - 1 := by
  have hpos : (properChainPoly M).coeff (rank M - 1) ≠ 0 := by
    rw [properChainPoly_coeff M hr]
    exact Nat.cast_ne_zero.2 (properChainCount_pos M (by omega)).ne'
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [properChainPoly_coeff M hr, properChainCount_eq_zero_of_rank_le (by omega) hr]
    simp
  · exact Polynomial.le_natDegree_of_ne_zero hpos

lemma fullChainPoly_natDegree (M : Matroid α) [M.Finite] (hr : 1 ≤ rank M) :
    (fullChainPoly M).natDegree = rank M + 1 := by
  have hpos : (fullChainPoly M).coeff (rank M + 1) ≠ 0 := by
    rw [fullChainPoly_coeff M hr]
    have h1 : properChainCount M (rank M + 1) = 0 :=
      properChainCount_eq_zero_of_rank_le (by omega) hr
    have h2 : properChainCount M (rank M) = 0 :=
      properChainCount_eq_zero_of_rank_le le_rfl hr
    have h3 : 0 < properChainCount M (rank M - 1) :=
      properChainCount_pos M (by omega)
    have hge1 : 1 ≤ rank M + 1 := by omega
    have hge2 : 2 ≤ rank M + 1 := by omega
    have hsub1 : rank M + 1 - 1 = rank M := by omega
    have hsub2 : rank M + 1 - 2 = rank M - 1 := by omega
    rw [if_pos hge1, if_pos hge2, hsub1, hsub2, h1, h2]
    omega
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [fullChainPoly_coeff M hr]
    have h1 : properChainCount M k = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr
    have h2 : properChainCount M (k - 1) = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr
    have h3 : properChainCount M (k - 2) = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr
    rw [h1, h2, h3]; simp
  · exact Polynomial.le_natDegree_of_ne_zero hpos

/-- Multiplying a nonnegative unimodal sequence (supported on `0..d`) by `(1 + t)` preserves unimodality. -/
lemma isUnimodalSeq_mul_one_add_X {a : ℕ → ℤ} {d : ℕ}
    (ha_uni : IsUnimodalSeq a d) (ha_nn : ∀ k, 0 ≤ a k) (ha_zero : ∀ k, d < k → a k = 0) :
    IsUnimodalSeq (fun k => a k + if 1 ≤ k then a (k - 1) else 0) (d + 1) := by
  let b : ℕ → ℤ := fun k => a k + if 1 ≤ k then a (k - 1) else 0
  obtain ⟨m, hmd, hinc, hdec⟩ := ha_uni
  have hb_inc : ∀ i j, i ≤ j → j ≤ m → b i ≤ b j := by
    intro i j hij hjm
    change a i + (if 1 ≤ i then a (i - 1) else 0) ≤ a j + (if 1 ≤ j then a (j - 1) else 0)
    have h1 : a i ≤ a j := hinc i j hij hjm
    have h2 : (if 1 ≤ i then a (i - 1) else 0) ≤ (if 1 ≤ j then a (j - 1) else 0) := by
      split_ifs with hi hj
      · exact hinc (i - 1) (j - 1) (by omega) (by omega)
      · omega
      · exact ha_nn (j - 1)
      · exact le_rfl
    linarith
  have hb_dec : ∀ i j, m + 1 ≤ i → i ≤ j → j ≤ d + 1 → b j ≤ b i := by
    intro i j hmi hij hjd
    change a j + (if 1 ≤ j then a (j - 1) else 0) ≤ a i + (if 1 ≤ i then a (i - 1) else 0)
    have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    rw [if_pos hi1, if_pos hj1]
    have h2 : a (j - 1) ≤ a (i - 1) := hdec (i - 1) (j - 1) (by omega) (by omega) (by omega)
    have h1 : a j ≤ a i := by
      by_cases hjd' : j ≤ d
      · exact hdec i j (by omega) hij hjd'
      · rw [ha_zero j (by omega)]; exact ha_nn i
    linarith
  by_cases hbm : b m ≤ b (m + 1)
  · refine ⟨m + 1, by omega, ?_, hb_dec⟩
    intro i j hij hjm1
    by_cases hjm : j ≤ m
    · exact hb_inc i j hij hjm
    · have hjeq : j = m + 1 := by omega
      subst hjeq
      by_cases him : i ≤ m
      · exact (hb_inc i m him le_rfl).trans hbm
      · have hieq : i = m + 1 := by omega
        subst hieq; exact le_rfl
  · push Not at hbm
    refine ⟨m, by omega, hb_inc, ?_⟩
    intro i j hmi hij hjd
    by_cases him1 : m + 1 ≤ i
    · exact hb_dec i j him1 hij hjd
    · have hieq : i = m := by omega
      rw [hieq]
      by_cases hjm1 : m + 1 ≤ j
      · exact (hb_dec (m + 1) j le_rfl hjm1 hjd).trans hbm.le
      · have hjeq : j = m := by omega
        rw [hjeq]

/-- **Theorem B (Part 1):** For every finite matroid `M` of rank `1 ≤ r ≤ 6`,
the proper chain polynomial `c_{\bar{L}(M)}(t)` is unimodal. -/
theorem properChainPoly_isUnimodal_of_rank_le_six (M : Matroid α) [M.Finite]
    (hr1 : 1 ≤ rank M) (hr6 : rank M ≤ 6) : IsUnimodal (properChainPoly M) := by
  unfold IsUnimodal
  rw [properChainPoly_natDegree M hr1]
  have hcoeff : ∀ k, (properChainPoly M).coeff k = (properChainCount M k : ℤ) :=
    properChainPoly_coeff M hr1
  simp_rw [hcoeff]
  -- For `k ≤ r - 3` and `r ≤ 6`, `2(r - 1 - k) ≥ k + 1`, hence `c_k ≤ c_{k+1}`
  have hstep : ∀ k, k + 2 < rank M → properChainCount M k ≤ properChainCount M (k + 1) := by
    intro k hk
    have hdc := chain_double_counting M k
    have hcoeff_ge : k + 1 ≤ 2 * (rank M - 1 - k) := by omega
    have hmul : (k + 1) * properChainCount M k ≤ (k + 1) * properChainCount M (k + 1) :=
      (Nat.mul_le_mul_right _ hcoeff_ge).trans hdc
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  have hinc_all : ∀ i j, i ≤ j → j ≤ rank M - 2 →
      (properChainCount M i : ℤ) ≤ (properChainCount M j : ℤ) := by
    intro i j hij hj
    norm_cast
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ n ih =>
      by_cases hin : i ≤ n
      · exact (ih hin (by omega)).trans (hstep n (by omega))
      · have : i = n + 1 := by omega
        subst this; exact le_rfl
  by_cases hr_one : rank M = 1
  · refine ⟨0, by omega, ?_, ?_⟩
    · intro i j _ hj
      have hi : i = 0 := by omega
      have hj' : j = 0 := by omega
      rw [hi, hj']
    · intro i j _ _ hj
      have hi : i = 0 := by omega
      have hj' : j = 0 := by omega
      rw [hi, hj']
  · by_cases htop : properChainCount M (rank M - 2) ≤ properChainCount M (rank M - 1)
    · refine ⟨rank M - 1, le_rfl, ?_, ?_⟩
      · intro i j hij hj
        by_cases hj2 : j ≤ rank M - 2
        · exact hinc_all i j hij hj2
        · have hjeq : j = rank M - 1 := by omega
          subst hjeq
          by_cases hi2 : i ≤ rank M - 2
          · dsimp only; exact (hinc_all i (rank M - 2) hi2 le_rfl).trans (by exact_mod_cast htop)
          · have : i = rank M - 1 := by omega
            subst this; exact le_rfl
      · intro i j hi hij hj
        have : i = j := by omega
        subst this; exact le_rfl
    · push Not at htop
      refine ⟨rank M - 2, by omega, hinc_all, ?_⟩
      intro i j hi hij hj
      by_cases hjeq : j = rank M - 1
      · subst hjeq
        by_cases hieq : i = rank M - 1
        · subst hieq; exact le_rfl
        · have : i = rank M - 2 := by omega
          subst this; dsimp only; exact_mod_cast htop.le
      · have : i = j := by omega
        subst this; exact le_rfl

/-- Helper: build unimodality on `0..d` from explicit step inequalities `a_0 ≤ ... ≤ a_p` and
`a_{p+1} ≥ ... ≥ a_d` (peak is either `p` or `p + 1`), or `a_0 ≤ ... ≤ a_{d-3}` and `a_{d-1} ≥ a_d`
with no valley at `d - 2`. -/
private lemma isUnimodalSeq_of_no_valley {a : ℕ → ℤ} {d : ℕ}
    (h_no_valley : ∀ i j k, i < j → j < k → k ≤ d → ¬ (a j < a i ∧ a j < a k)) :
    IsUnimodalSeq a d := by
  -- Let `m` be the largest index `≤ d` maximizing `a` on `0..d`
  have hne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos d)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (d + 1)) a hne
  have hmd : m ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm_mem)
  refine ⟨m, hmd, ?_, ?_⟩
  · intro i j hij hjm
    by_contra hlt
    push Not at hlt
    have hij' : i < j := lt_of_le_of_ne hij (fun h => by subst h; exact lt_irrefl _ hlt)
    have hmj : j < m := by
      by_contra hge
      have hjeq : j = m := by omega
      subst hjeq
      have hle := hm_max i (Finset.mem_range.2 (by omega))
      omega
    have hle_m := hm_max i (Finset.mem_range.2 (by omega))
    exact h_no_valley i j m hij' hmj hmd ⟨hlt, by omega⟩
  · intro i j hmi hij hjd
    by_contra hlt
    push Not at hlt
    have hij' : i < j := lt_of_le_of_ne hij (fun h => by subst h; exact lt_irrefl _ hlt)
    have him : m < i := by
      by_contra hge
      have hieq : i = m := by omega
      subst hieq
      have hle := hm_max j (Finset.mem_range.2 (by omega))
      omega
    have hle_m := hm_max j (Finset.mem_range.2 (by omega))
    exact h_no_valley m i j him hij' hjd ⟨by omega, hlt⟩

/-- **Theorem B (Part 2):** For every finite matroid `M` of rank `1 ≤ r ≤ 8`,
the full chain polynomial `c_{L(M)}(t) = (1 + t)^2 c_{\bar{L}(M)}(t)` is unimodal. -/
theorem fullChainPoly_isUnimodal_of_rank_le_eight (M : Matroid α) [M.Finite]
    (hr1 : 1 ≤ rank M) (hr8 : rank M ≤ 8) : IsUnimodal (fullChainPoly M) := by
  unfold IsUnimodal
  rw [fullChainPoly_natDegree M hr1]
  by_cases hr6 : rank M ≤ 6
  · -- Apply `(1 + t)` unimodality preservation twice to `properChainPoly M`
    have huni := properChainPoly_isUnimodal_of_rank_le_six M hr1 hr6
    unfold IsUnimodal at huni
    rw [properChainPoly_natDegree M hr1] at huni
    let a : ℕ → ℤ := fun k => (properChainCount M k : ℤ)
    have ha_uni : IsUnimodalSeq a (rank M - 1) := by
      simpa only [a, properChainPoly_coeff M hr1] using huni
    have ha_nn : ∀ k, 0 ≤ a k := fun k => Nat.cast_nonneg _
    have ha_zero : ∀ k, rank M - 1 < k → a k = 0 := fun k hk => by
      dsimp only [a]
      rw [properChainCount_eq_zero_of_rank_le (by omega) hr1]
      rfl
    have hb_uni := isUnimodalSeq_mul_one_add_X ha_uni ha_nn ha_zero
    let b : ℕ → ℤ := fun k => a k + if 1 ≤ k then a (k - 1) else 0
    have hb_nn : ∀ k, 0 ≤ b k := fun k => by
      dsimp only [b]; split_ifs <;> linarith [ha_nn k, ha_nn (k - 1)]
    have hb_zero : ∀ k, rank M - 1 + 1 < k → b k = 0 := fun k hk => by
      dsimp only [b]
      rw [ha_zero k (by omega)]
      split_ifs with hk1
      · rw [ha_zero (k - 1) (by omega)]; simp
      · simp
    have hc_uni := isUnimodalSeq_mul_one_add_X hb_uni hb_nn hb_zero
    have hdeg : rank M - 1 + 1 + 1 = rank M + 1 := by omega
    rw [hdeg] at hc_uni
    have hfun : (fun k => b k + if 1 ≤ k then b (k - 1) else 0) =
        fun k => (fullChainPoly M).coeff k := by
      funext k
      rw [fullChainPoly_coeff M hr1 k]
      dsimp only [b, a]
      cases k with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp; ring
        | succ n => simp; ring
    rwa [← hfun]
  · -- Remaining cases: `rank M = 7` or `rank M = 8`
    have hr78 : rank M = 7 ∨ rank M = 8 := by omega
    rcases hr78 with hr7 | hr8'
    · -- Rank 7: double-counting yields `d_0 ≤ d_1 ≤ d_2 ≤ d_3 ≤ d_4 ≤ d_5`, `d_7 ≥ d_8`,
      -- and eliminates the only possible valley `d_5 > d_6 < d_7`
      have hc01 : properChainCount M 0 ≤ properChainCount M 1 := by
        have := chain_double_counting M 0; rw [hr7] at this; norm_num at this; omega
      have hc12 : properChainCount M 1 ≤ properChainCount M 2 := by
        have := chain_double_counting M 1; rw [hr7] at this; norm_num at this; omega
      have hc23 : 8 * properChainCount M 2 ≤ 3 * properChainCount M 3 := by
        have := chain_double_counting M 2; rw [hr7] at this; norm_num at this; omega
      have hc34 : 3 * properChainCount M 3 ≤ 2 * properChainCount M 4 := by
        have := chain_double_counting M 3; rw [hr7] at this; norm_num at this; omega
      have hc45 : 4 * properChainCount M 4 ≤ 5 * properChainCount M 5 := by
        have := chain_double_counting M 4; rw [hr7] at this; norm_num at this; omega
      have hc7 : properChainCount M 7 = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr1
      have hc8 : properChainCount M 8 = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr1
      have hd : ∀ k, (fullChainPoly M).coeff k =
          (properChainCount M k : ℤ)
          + (if 1 ≤ k then 2 * (properChainCount M (k - 1) : ℤ) else 0)
          + (if 2 ≤ k then (properChainCount M (k - 2) : ℤ) else 0) :=
        fullChainPoly_coeff M hr1
      rw [hr7]
      apply isUnimodalSeq_of_no_valley
      intro i j k hij hjk hk ⟨h1, h2⟩
      have hd01 : (fullChainPoly M).coeff 0 ≤ (fullChainPoly M).coeff 1 := by simp [hd]; omega
      have hd12 : (fullChainPoly M).coeff 1 ≤ (fullChainPoly M).coeff 2 := by simp [hd]; omega
      have hd23 : (fullChainPoly M).coeff 2 ≤ (fullChainPoly M).coeff 3 := by simp [hd]; omega
      have hd34 : (fullChainPoly M).coeff 3 ≤ (fullChainPoly M).coeff 4 := by simp [hd]; omega
      have hd45 : (fullChainPoly M).coeff 4 ≤ (fullChainPoly M).coeff 5 := by simp [hd]; omega
      have hd78 : (fullChainPoly M).coeff 8 ≤ (fullChainPoly M).coeff 7 := by simp [hd, hc7, hc8]; omega
      have hno6 : ¬ ((fullChainPoly M).coeff 6 < (fullChainPoly M).coeff 5 ∧
                     (fullChainPoly M).coeff 6 < (fullChainPoly M).coeff 7) := by
        simp [hd, hc7]; omega
      -- Any `i < j < k ≤ 8` with `d_j < d_i` and `d_j < d_k` is impossible
      have hj_ub : j ≤ 7 := by omega
      have hi_ub : i ≤ 6 := by omega
      have hj_eq : j = 6 := by
        interval_cases j <;> (try (interval_cases i; all_goals omega))
        all_goals (interval_cases k; omega)
      subst hj_eq
      have hi5 : (fullChainPoly M).coeff i ≤ (fullChainPoly M).coeff 5 := by interval_cases i <;> omega
      have hk7 : (fullChainPoly M).coeff k ≤ (fullChainPoly M).coeff 7 := by interval_cases k <;> omega
      exact hno6 ⟨lt_of_lt_of_le h1 hi5, lt_of_lt_of_le h2 hk7⟩
    · -- Rank 8: double-counting yields `d_0 ≤ ... ≤ d_6`, `d_8 ≥ d_9`,
      -- and eliminates the only possible valley `d_6 > d_7 < d_8`
      have hc01 : properChainCount M 0 ≤ properChainCount M 1 := by
        have := chain_double_counting M 0; rw [hr8'] at this; norm_num at this; omega
      have hc12 : properChainCount M 1 ≤ properChainCount M 2 := by
        have := chain_double_counting M 1; rw [hr8'] at this; norm_num at this; omega
      have hc23 : properChainCount M 2 ≤ properChainCount M 3 := by
        have := chain_double_counting M 2; rw [hr8'] at this; norm_num at this; omega
      have hc34 : 2 * properChainCount M 3 ≤ properChainCount M 4 := by
        have := chain_double_counting M 3; rw [hr8'] at this; norm_num at this; omega
      have hc45 : 6 * properChainCount M 4 ≤ 5 * properChainCount M 5 := by
        have := chain_double_counting M 4; rw [hr8'] at this; norm_num at this; omega
      have hc56 : 2 * properChainCount M 5 ≤ 3 * properChainCount M 6 := by
        have := chain_double_counting M 5; rw [hr8'] at this; norm_num at this; omega
      have hc8 : properChainCount M 8 = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr1
      have hc9 : properChainCount M 9 = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr1
      have hd : ∀ k, (fullChainPoly M).coeff k =
          (properChainCount M k : ℤ)
          + (if 1 ≤ k then 2 * (properChainCount M (k - 1) : ℤ) else 0)
          + (if 2 ≤ k then (properChainCount M (k - 2) : ℤ) else 0) :=
        fullChainPoly_coeff M hr1
      rw [hr8']
      apply isUnimodalSeq_of_no_valley
      intro i j k hij hjk hk ⟨h1, h2⟩
      have hd01 : (fullChainPoly M).coeff 0 ≤ (fullChainPoly M).coeff 1 := by simp [hd]; omega
      have hd12 : (fullChainPoly M).coeff 1 ≤ (fullChainPoly M).coeff 2 := by simp [hd]; omega
      have hd23 : (fullChainPoly M).coeff 2 ≤ (fullChainPoly M).coeff 3 := by simp [hd]; omega
      have hd34 : (fullChainPoly M).coeff 3 ≤ (fullChainPoly M).coeff 4 := by simp [hd]; omega
      have hd45 : (fullChainPoly M).coeff 4 ≤ (fullChainPoly M).coeff 5 := by simp [hd]; omega
      have hd56 : (fullChainPoly M).coeff 5 ≤ (fullChainPoly M).coeff 6 := by simp [hd]; omega
      have hd89 : (fullChainPoly M).coeff 9 ≤ (fullChainPoly M).coeff 8 := by simp [hd, hc8, hc9]; omega
      have hno7 : ¬ ((fullChainPoly M).coeff 7 < (fullChainPoly M).coeff 6 ∧
                     (fullChainPoly M).coeff 7 < (fullChainPoly M).coeff 8) := by
        simp [hd, hc8]; omega
      have hj_ub : j ≤ 8 := by omega
      have hi_ub : i ≤ 7 := by omega
      have hj_eq : j = 7 := by
        interval_cases j <;> (try (interval_cases i; all_goals omega))
        all_goals (interval_cases k; omega)
      subst hj_eq
      have hi6 : (fullChainPoly M).coeff i ≤ (fullChainPoly M).coeff 6 := by interval_cases i <;> omega
      have hk8 : (fullChainPoly M).coeff k ≤ (fullChainPoly M).coeff 8 := by interval_cases k <;> omega
      exact hno7 ⟨lt_of_lt_of_le h1 hi6, lt_of_lt_of_le h2 hk8⟩

end LowRankUnimodality

end GeometricLatticeHPoly
