import Conjectures.GeometricLatticeHPoly.Defs
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sequential Crapo Modular-Cut Absorption & Exact Multichain Formula (Lemma 2.1 & Eqs. (1)–(2))

This module constructs real Mathlib `Matroid` instances via sequential hyperplane absorption
(Crapo single-element modular-cut extensions) and proves:
1. `crapoExtend`: single-step Crapo modular-cut extension of a finite matroid `M` along a
   hyperplane cut `ℋ` satisfying `rk (H₁ ∩ H₂) ≤ r - 3`, preserving finiteness, rank, and
   simplicity, with exact flat classification.
2. `seqAbsorb`: sequential absorption of pairwise disjoint hyperplane cuts `ℋ p` (`p ∈ L`),
   proving Lemma 2.1 (exact Type I / II / III flat and rank classification).
3. `properChainCount_eq_alternating_multichainCount`: universal binomial inversion between
   `c_k(\bar{L})` and multichain counts `A(t)`.
4. `seqAbsorb_multichainCount_eq` & `seqAbsorb_multichainCount_hom`: unconditional Eq. (1)
   and hyperplane-homogeneous Eq. (2) for `multichainCount (seqAbsorb ...) t`.
-/

open scoped BigOperators Classical

namespace GeometricLatticeHPoly

section FlatCharacterization

variable {α : Type*}

/-- Finite matroid augmentation directly from `M.Indep` and `Set.ncard`. -/
lemma indep_aug_of_ncard_lt (M : Matroid α) [M.Finite] {I J : Set α}
    (hI : M.Indep I) (hJ : M.Indep J) (hcard : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ M.Indep (insert e I) := by
  by_contra h
  push Not at h
  have hsub : J ⊆ M.closure I := by
    intro e heJ
    by_contra he_not
    have hnot := (hI.notMem_closure_iff (hJ.subset_ground heJ)).1 he_not
    exact h e heJ hnot.2 hnot.1
  have hle : rk M J ≤ rk M I := by
    calc rk M J ≤ rk M (M.closure I) := rk_mono M hsub
      _ = rk M I := rk_closure M I
  rw [rk_eq_ncard_of_indep M hJ, rk_eq_ncard_of_indep M hI] at hle
  omega

/-- A subset `X ⊆ M.E` of a finite matroid is a flat iff adding any external element strictly
increases its rank. -/
lemma isFlat_iff_forall_insert_rk (M : Matroid α) [M.Finite] {X : Set α} :
    M.IsFlat X ↔ X ⊆ M.E ∧ ∀ e ∈ M.E \ X, rk M (insert e X) = rk M X + 1 := by
  constructor
  · intro hX
    refine ⟨hX.subset_ground, fun e he => ?_⟩
    exact rk_insert_eq_add_one M ⟨he.1, by rw [hX.closure]; exact he.2⟩
  · rintro ⟨hXE, hall⟩
    rw [Matroid.isFlat_iff_closure_eq]
    apply Set.Subset.antisymm _ (M.subset_closure X hXE)
    intro e he
    by_contra heX
    have heE : e ∈ M.E := M.closure_subset_ground X he
    have hinc := hall e ⟨heE, heX⟩
    have hle : rk M (insert e X) ≤ rk M X := by
      calc rk M (insert e X)
          ≤ rk M (M.closure X) := rk_mono M (Set.insert_subset he (M.subset_closure X hXE))
        _ = rk M X := rk_closure M X
    omega

end FlatCharacterization

/-! ### Single-Step Crapo Modular-Cut Extension -/

section CrapoExtension

variable {α : Type*}

/-- A valid hyperplane modular cut `ℋ` of a finite matroid `M`: every `H ∈ ℋ` is a hyperplane
(rank `r - 1` flat), and distinct hyperplanes in `ℋ` intersect in rank `≤ r - 3`. -/
structure HyperplaneCut (M : Matroid α) (ℋ : Set (Set α)) : Prop where
  mem_isFlat : ∀ H ∈ ℋ, M.IsFlat H
  mem_rk : ∀ H ∈ ℋ, rk M H = rank M - 1
  inter_rk : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, H₁ ≠ H₂ → rk M (H₁ ∩ H₂) ≤ rank M - 3

lemma HyperplaneCut.unique_mem {M : Matroid α} [M.Finite] {ℋ : Set (Set α)}
    (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M)
    {J H₁ H₂ : Set α} (hH₁ : H₁ ∈ ℋ) (hH₂ : H₂ ∈ ℋ)
    (hJ₁ : J ⊆ H₁) (hJ₂ : J ⊆ H₂) (hJrk : rank M - 2 ≤ rk M J) : H₁ = H₂ := by
  by_contra hne
  have hinter := hcut.inter_rk H₁ hH₁ H₂ hH₂ hne
  have hle : rk M J ≤ rk M (H₁ ∩ H₂) := rk_mono M (Set.subset_inter hJ₁ hJ₂)
  omega

/-- Independence predicate of the Crapo extension `M +_p (ℋ ∪ {M.E})`. -/
def crapoIndep (M : Matroid α) (ℋ : Set (Set α)) (p : α) (I : Set α) : Prop :=
  if p ∈ I then
    M.Indep (I \ {p}) ∧ (I \ {p}).ncard ≤ rank M - 1 ∧
    ¬ ((I \ {p}).ncard = rank M - 1 ∧ ∃ H ∈ ℋ, I \ {p} ⊆ H)
  else
    M.Indep I

/-- Construct the Crapo modular-cut extension `M +_p (ℋ ∪ {M.E})` as a genuine Mathlib `Matroid`. -/
noncomputable def crapoExtend (M : Matroid α) [M.Finite] (ℋ : Set (Set α)) (p : α)
    (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (_hp : p ∉ M.E) : Matroid α :=
  (IndepMatroid.ofFinite (E := insert p M.E) (hE := M.ground_finite.insert p)
    (Indep := crapoIndep M ℋ p)
    (indep_empty := by
      unfold crapoIndep
      rw [if_neg (Set.notMem_empty p)]
      exact M.empty_indep)
    (indep_subset := by
      intro I J hJ hIJ
      unfold crapoIndep at hJ ⊢
      by_cases hpI : p ∈ I
      · have hpJ : p ∈ J := hIJ hpI
        rw [if_pos hpJ] at hJ
        rw [if_pos hpI]
        have hsub : I \ {p} ⊆ J \ {p} := Set.sdiff_subset_sdiff_left hIJ
        have hJfin : (J \ {p}).Finite := M.ground_finite.subset hJ.1.subset_ground
        have hcard_le : (I \ {p}).ncard ≤ (J \ {p}).ncard := Set.ncard_le_ncard hsub hJfin
        refine ⟨hJ.1.subset hsub, hcard_le.trans hJ.2.1, ?_⟩
        rintro ⟨heq, H, hH, hIH⟩
        have hIJ_eq : I \ {p} = J \ {p} :=
          Set.eq_of_subset_of_ncard_le hsub (by omega) hJfin
        exact hJ.2.2 ⟨by rw [← hIJ_eq]; exact heq, H, hH, by rw [← hIJ_eq]; exact hIH⟩
      · rw [if_neg hpI]
        by_cases hpJ : p ∈ J
        · rw [if_pos hpJ] at hJ
          exact hJ.1.subset (fun x hx => ⟨hIJ hx, fun h => hpI (h ▸ hx)⟩)
        · rw [if_neg hpJ] at hJ
          exact hJ.subset hIJ)
    (indep_aug := by
      intro I J hI hJ hlt
      have hfin_I : I.Finite := by
        refine (M.ground_finite.insert p).subset ?_
        unfold crapoIndep at hI
        split_ifs at hI with hpI
        · intro x hx
          by_cases hxp : x = p
          · exact Or.inl hxp
          · exact Or.inr (hI.1.subset_ground ⟨hx, hxp⟩)
        · exact hI.subset_ground.trans (Set.subset_insert p M.E)
      have hfin_J : J.Finite := by
        refine (M.ground_finite.insert p).subset ?_
        unfold crapoIndep at hJ
        split_ifs at hJ with hpJ
        · intro x hx
          by_cases hxp : x = p
          · exact Or.inl hxp
          · exact Or.inr (hJ.1.subset_ground ⟨hx, hxp⟩)
        · exact hJ.subset_ground.trans (Set.subset_insert p M.E)
      -- Helper: if `I0` is independent of size `r - 2`, and `K` is independent with `I0.ncard < K.ncard`
      -- and `¬ ∃ H ∈ ℋ, K ⊆ H`, then `∃ e ∈ K \ I0, M.Indep (insert e I0) ∧ ¬ ∃ H ∈ ℋ, insert e I0 ⊆ H`
      have haug_r2 : ∀ (I0 K : Set α), M.Indep I0 → M.Indep K →
          I0.ncard = rank M - 2 → I0.ncard < K.ncard → (¬ ∃ H ∈ ℋ, K ⊆ H) →
          ∃ e ∈ K, e ∉ I0 ∧ M.Indep (insert e I0) ∧ ¬ ∃ H ∈ ℋ, insert e I0 ⊆ H := by
        intro I0 K hI0 hK hI0c hlt' hKno
        by_cases hexH : ∃ H ∈ ℋ, I0 ⊆ H
        · obtain ⟨H, hH, hI0H⟩ := hexH
          have hK_not_H : ¬ K ⊆ H := fun hsub => hKno ⟨H, hH, hsub⟩
          obtain ⟨e, heK, heH⟩ := Set.not_subset.1 hK_not_H
          have heI0 : e ∉ I0 := fun h => heH (hI0H h)
          have he_not_cl : e ∉ M.closure I0 := by
            intro hmem
            have hcl_sub : M.closure I0 ⊆ H := by
              rw [← (hcut.mem_isFlat H hH).closure]
              exact M.closure_subset_closure hI0H
            exact heH (hcl_sub hmem)
          have hins : M.Indep (insert e I0) :=
            ((hI0.notMem_closure_iff (hK.subset_ground heK)).1 he_not_cl).1
          refine ⟨e, heK, heI0, hins, ?_⟩
          rintro ⟨H', hH', hsub'⟩
          have hI0_rk : rk M I0 = rank M - 2 := by rw [rk_eq_ncard_of_indep M hI0, hI0c]
          have hHeq : H = H' :=
            hcut.unique_mem hr hH hH' hI0H ((Set.subset_insert e I0).trans hsub') (by omega)
          rw [← hHeq] at hsub'
          exact heH (hsub' (Set.mem_insert e I0))
        · obtain ⟨e, heK, heI0, hins⟩ := indep_aug_of_ncard_lt M hI0 hK hlt'
          refine ⟨e, heK, heI0, hins, ?_⟩
          rintro ⟨H', hH', hsub'⟩
          exact hexH ⟨H', hH', (Set.subset_insert e I0).trans hsub'⟩
      unfold crapoIndep at hI hJ
      by_cases hpI : p ∈ I <;> by_cases hpJ : p ∈ J
      · -- Case 2: `p ∈ I`, `p ∈ J`
        rw [if_pos hpI] at hI
        rw [if_pos hpJ] at hJ
        set I0 := I \ {p}
        set J0 := J \ {p}
        have hI0c : I0.ncard + 1 = I.ncard := by
          have hIpos : 0 < I.ncard := (Set.ncard_pos hfin_I).2 ⟨p, hpI⟩
          have h1 : I0.ncard = I.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpI
          omega
        have hJ0c : J0.ncard + 1 = J.ncard := by
          have hJpos : 0 < J.ncard := (Set.ncard_pos hfin_J).2 ⟨p, hpJ⟩
          have h1 : J0.ncard = J.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpJ
          omega
        have hlt0 : I0.ncard < J0.ncard := by omega
        have hI0fin : I0.Finite := hfin_I.subset Set.sdiff_subset
        by_cases hsmall : I0.ncard + 1 < rank M - 1
        · obtain ⟨e, heJ0, heI0, hins⟩ := indep_aug_of_ncard_lt M hI.1 hJ.1 hlt0
          have hep : e ≠ p := heJ0.2
          have heI : e ∉ I := fun h => heI0 ⟨h, hep⟩
          have hdiff : insert e I \ {p} = insert e I0 := by
            ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, I0]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
                   fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hep⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
          refine ⟨e, heJ0.1, heI, ?_⟩
          unfold crapoIndep
          rw [if_pos (Set.mem_insert_of_mem e hpI), hdiff]
          have hnc : (insert e I0).ncard = I0.ncard + 1 := Set.ncard_insert_of_notMem heI0 hI0fin
          exact ⟨hins, by omega, by rintro ⟨h1, _⟩; omega⟩
        · have hI0_eq : I0.ncard = rank M - 2 := by omega
          have hJ0_eq : J0.ncard = rank M - 1 := by omega
          have hJ0no : ¬ ∃ H ∈ ℋ, J0 ⊆ H := fun h => hJ.2.2 ⟨hJ0_eq, h⟩
          obtain ⟨e, heJ0, heI0, hins, hnoH⟩ := haug_r2 I0 J0 hI.1 hJ.1 hI0_eq hlt0 hJ0no
          have hep : e ≠ p := heJ0.2
          have heI : e ∉ I := fun h => heI0 ⟨h, hep⟩
          have hdiff : insert e I \ {p} = insert e I0 := by
            ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, I0]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
                   fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hep⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
          refine ⟨e, heJ0.1, heI, ?_⟩
          unfold crapoIndep
          rw [if_pos (Set.mem_insert_of_mem e hpI), hdiff]
          have hnc : (insert e I0).ncard = I0.ncard + 1 := Set.ncard_insert_of_notMem heI0 hI0fin
          exact ⟨hins, by omega, fun ⟨_, h⟩ => hnoH h⟩
      · -- Case 3: `p ∈ I`, `p ∉ J`
        rw [if_pos hpI] at hI
        rw [if_neg hpJ] at hJ
        set I0 := I \ {p}
        have hI0c : I0.ncard + 1 = I.ncard := by
          have hIpos : 0 < I.ncard := (Set.ncard_pos hfin_I).2 ⟨p, hpI⟩
          have h1 : I0.ncard = I.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpI
          omega
        have hJ_le : J.ncard ≤ rank M := by
          rw [← rk_eq_ncard_of_indep M hJ]; exact rk_le_rank M J
        have hlt0 : I0.ncard < J.ncard := by omega
        have hI0fin : I0.Finite := hfin_I.subset Set.sdiff_subset
        by_cases hsmall : I0.ncard + 1 < rank M - 1
        · obtain ⟨e, heJ, heI0, hins⟩ := indep_aug_of_ncard_lt M hI.1 hJ hlt0
          have hep : e ≠ p := fun h => hpJ (h ▸ heJ)
          have heI : e ∉ I := fun h => heI0 ⟨h, hep⟩
          have hdiff : insert e I \ {p} = insert e I0 := by
            ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, I0]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
                   fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hep⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
          refine ⟨e, heJ, heI, ?_⟩
          unfold crapoIndep
          rw [if_pos (Set.mem_insert_of_mem e hpI), hdiff]
          have hnc : (insert e I0).ncard = I0.ncard + 1 := Set.ncard_insert_of_notMem heI0 hI0fin
          exact ⟨hins, by omega, by rintro ⟨h1, _⟩; omega⟩
        · have hI0_eq : I0.ncard = rank M - 2 := by omega
          have hJ_eq : J.ncard = rank M := by omega
          have hJno : ¬ ∃ H ∈ ℋ, J ⊆ H := by
            rintro ⟨H, hH, hJH⟩
            have hle : rk M J ≤ rk M H := rk_mono M hJH
            rw [rk_eq_ncard_of_indep M hJ, hcut.mem_rk H hH] at hle
            omega
          obtain ⟨e, heJ, heI0, hins, hnoH⟩ := haug_r2 I0 J hI.1 hJ hI0_eq hlt0 hJno
          have hep : e ≠ p := fun h => hpJ (h ▸ heJ)
          have heI : e ∉ I := fun h => heI0 ⟨h, hep⟩
          have hdiff : insert e I \ {p} = insert e I0 := by
            ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, I0]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
                   fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hep⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
          refine ⟨e, heJ, heI, ?_⟩
          unfold crapoIndep
          rw [if_pos (Set.mem_insert_of_mem e hpI), hdiff]
          have hnc : (insert e I0).ncard = I0.ncard + 1 := Set.ncard_insert_of_notMem heI0 hI0fin
          exact ⟨hins, by omega, fun ⟨_, h⟩ => hnoH h⟩
      · -- Case 4: `p ∉ I`, `p ∈ J`
        rw [if_neg hpI] at hI
        rw [if_pos hpJ] at hJ
        set J0 := J \ {p}
        have hJ0c : J0.ncard + 1 = J.ncard := by
          have hJpos : 0 < J.ncard := (Set.ncard_pos hfin_J).2 ⟨p, hpJ⟩
          have h1 : J0.ncard = J.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpJ
          omega
        by_cases hlt0 : I.ncard < J0.ncard
        · obtain ⟨e, heJ0, heI, hins⟩ := indep_aug_of_ncard_lt M hI hJ.1 hlt0
          refine ⟨e, heJ0.1, heI, ?_⟩
          unfold crapoIndep
          rw [if_neg (by intro h; rcases h with h1 | h2; exact heJ0.2 h1.symm; exact hpI h2)]
          exact hins
        · have heq : I.ncard = J0.ncard := by omega
          by_cases hcan_p : ¬ (I.ncard = rank M - 1 ∧ ∃ H ∈ ℋ, I ⊆ H)
          · refine ⟨p, hpJ, hpI, ?_⟩
            unfold crapoIndep
            rw [if_pos (Set.mem_insert p I), Set.insert_sdiff_self_of_notMem hpI]
            exact ⟨hI, by omega, hcan_p⟩
          · push Not at hcan_p
            obtain ⟨hIrk, H, hH, hIH⟩ := hcan_p
            have hJ0_not_H : ¬ J0 ⊆ H := fun hsub => hJ.2.2 ⟨by omega, H, hH, hsub⟩
            obtain ⟨e, heJ0, heH⟩ := Set.not_subset.1 hJ0_not_H
            have hclI : M.closure I = H := by
              have hsub : M.closure I ⊆ H := by
                rw [← (hcut.mem_isFlat H hH).closure]; exact M.closure_subset_closure hIH
              exact isFlat_eq_of_subset_of_rk_ge (M.isFlat_closure I) (hcut.mem_isFlat H hH) hsub
                (by rw [rk_closure, rk_eq_ncard_of_indep M hI, hcut.mem_rk H hH, hIrk])
            have he_not_cl : e ∉ M.closure I := by rwa [hclI]
            have hnot := (hI.notMem_closure_iff (hJ.1.subset_ground heJ0)).1 he_not_cl
            refine ⟨e, heJ0.1, hnot.2, ?_⟩
            unfold crapoIndep
            rw [if_neg (by intro h; rcases h with h1 | h2; exact heJ0.2 h1.symm; exact hpI h2)]
            exact hnot.1
      · -- Case 1: `p ∉ I`, `p ∉ J`
        rw [if_neg hpI] at hI
        rw [if_neg hpJ] at hJ
        obtain ⟨e, heJ, heI, hins⟩ := indep_aug_of_ncard_lt M hI hJ hlt
        refine ⟨e, heJ, heI, ?_⟩
        unfold crapoIndep
        rw [if_neg (by intro h; rcases h with h1 | h2; exact hpJ (h1 ▸ heJ); exact hpI h2)]
        exact hins)
    (subset_ground := by
      intro I hI
      unfold crapoIndep at hI
      split_ifs at hI with hpI
      · intro x hx
        by_cases hxp : x = p
        · exact Or.inl hxp
        · exact Or.inr (hI.1.subset_ground ⟨hx, hxp⟩)
      · exact hI.subset_ground.trans (Set.subset_insert p M.E))).matroid

variable {M : Matroid α} [M.Finite] {ℋ : Set (Set α)} {p : α}

@[simp] lemma crapoExtend_E (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E) :
    (crapoExtend M ℋ p hcut hr hp).E = insert p M.E := rfl

instance crapoExtend_finite (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E) :
    (crapoExtend M ℋ p hcut hr hp).Finite :=
  ⟨M.ground_finite.insert p⟩

lemma crapoExtend_indep_iff (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    {I : Set α} :
    (crapoExtend M ℋ p hcut hr hp).Indep I ↔ crapoIndep M ℋ p I := Iff.rfl

lemma crapoExtend_indep_of_notMem (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    {I : Set α} (hpI : p ∉ I) :
    (crapoExtend M ℋ p hcut hr hp).Indep I ↔ M.Indep I := by
  rw [crapoExtend_indep_iff, crapoIndep, if_neg hpI]

lemma crapoExtend_indep_insert (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    {J : Set α} (hpJ : p ∉ J) :
    (crapoExtend M ℋ p hcut hr hp).Indep (insert p J) ↔
      M.Indep J ∧ J.ncard ≤ rank M - 1 ∧ ¬ (J.ncard = rank M - 1 ∧ ∃ H ∈ ℋ, J ⊆ H) := by
  rw [crapoExtend_indep_iff, crapoIndep, if_pos (Set.mem_insert p J),
      Set.insert_sdiff_self_of_notMem hpJ]

lemma crapoExtend_rk_of_subset_E (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    {X : Set α} (hXE : X ⊆ M.E) :
    rk (crapoExtend M ℋ p hcut hr hp) X = rk M X := by
  let M' := crapoExtend M ℋ p hcut hr hp
  change rk M' X = rk M X
  have hpX : p ∉ X := fun h => hp (hXE h)
  obtain ⟨I, hI⟩ := M.exists_isBasis X hXE
  have hI_ind' : M'.Indep I := (crapoExtend_indep_of_notMem hcut hr hp (fun h => hpX (hI.subset h))).2 hI.indep
  obtain ⟨I', hI'⟩ := M'.exists_isBasis X (hXE.trans (Set.subset_insert p M.E))
  have hI'_ind : M.Indep I' := (crapoExtend_indep_of_notMem hcut hr hp (fun h => hpX (hI'.subset h))).1 hI'.indep
  have h1 : rk M X ≤ rk M' X := by
    rw [rk_eq_ncard_of_isBasis M hI, ← rk_eq_ncard_of_indep M' hI_ind']
    exact rk_mono M' hI.subset
  have h2 : rk M' X ≤ rk M X := by
    rw [rk_eq_ncard_of_isBasis M' hI', ← rk_eq_ncard_of_indep M hI'_ind]
    exact rk_mono M hI'.subset
  omega

lemma crapoExtend_rank (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E) :
    rank (crapoExtend M ℋ p hcut hr hp) = rank M := by
  let M' := crapoExtend M ℋ p hcut hr hp
  change rank M' = rank M
  have hge : rank M ≤ rank M' := by
    rw [← rk_ground M, ← crapoExtend_rk_of_subset_E hcut hr hp Set.Subset.rfl]
    exact rk_le_rank M' M.E
  have hle : rank M' ≤ rank M := by
    obtain ⟨B, hB⟩ := M'.exists_isBase
    rw [rank_eq_ncard_of_isBase M' hB]
    have hBi := hB.indep
    rw [crapoExtend_indep_iff, crapoIndep] at hBi
    by_cases hpB : p ∈ B
    · rw [if_pos hpB] at hBi
      have hdiff := Set.ncard_sdiff_singleton_of_mem hpB
      omega
    · rw [if_neg hpB] at hBi
      rw [← rk_eq_ncard_of_indep M hBi]; exact rk_le_rank M B
  omega

lemma crapoExtend_isSimple (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    (hsimp : IsSimple M) : IsSimple (crapoExtend M ℋ p hcut hr hp) := by
  intro I hIE hcard
  by_cases hpI : p ∈ I
  · have hsubE : I \ {p} ⊆ M.E := fun x hx => by
      rcases hIE hx.1 with rfl | hxE
      · exact absurd rfl hx.2
      · exact hxE
    have hIfin : I.Finite := (M.ground_finite.insert p).subset hIE
    have hdiff_c : (I \ {p}).ncard ≤ 1 := by
      have h1 : I.ncard ≤ 2 := by
        rw [← ENat.natCast_le_natCast, hIfin.cast_ncard_eq]; exact hcard
      have h2 := Set.ncard_sdiff_singleton_of_mem hpI
      omega
    have hdiff_ec : (I \ {p}).encard ≤ 2 := by
      rw [← (hIfin.subset Set.sdiff_subset).cast_ncard_eq]
      exact_mod_cast (by omega : (I \ {p}).ncard ≤ 2)
    have hM_ind : M.Indep (I \ {p}) := hsimp hsubE hdiff_ec
    rw [crapoExtend_indep_iff, crapoIndep, if_pos hpI]
    exact ⟨hM_ind, by omega, by rintro ⟨heq, _⟩; omega⟩
  · have hsubE : I ⊆ M.E := fun x hx => by
      rcases hIE hx with rfl | hxE
      · exact absurd hx hpI
      · exact hxE
    exact (crapoExtend_indep_of_notMem hcut hr hp hpI).2 (hsimp hsubE hcard)

/-- Exact rank of `insert p F` (`F ⊆ M.E`) in `crapoExtend M ℋ p`. -/
lemma crapoExtend_rk_insert (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    {F : Set α} (hFE : F ⊆ M.E) :
    rk (crapoExtend M ℋ p hcut hr hp) (insert p F) =
      if rk M F ≤ rank M - 2 then rk M F + 1
      else if rk M F = rank M - 1 ∧ ∃ H ∈ ℋ, F ⊆ H then rank M - 1
      else rank M := by
  let M' := crapoExtend M ℋ p hcut hr hp
  change rk M' (insert p F) = _
  have hpF : p ∉ F := fun h => hp (hFE h)
  have hub : ∀ K, M'.Indep K → K ⊆ insert p F → K.ncard ≤ rk M F + 1 := by
    intro K hK hKF
    by_cases hpK : p ∈ K
    · have hK0 : M.Indep (K \ {p}) := by
        rw [crapoExtend_indep_iff, crapoIndep, if_pos hpK] at hK; exact hK.1
      have hK0F : K \ {p} ⊆ F := fun x hx => by
        rcases hKF hx.1 with rfl | hxF
        · exact absurd rfl hx.2
        · exact hxF
      have hle : (K \ {p}).ncard ≤ rk M F := by
        rw [← rk_eq_ncard_of_indep M hK0]; exact rk_mono M hK0F
      have hdiff := Set.ncard_sdiff_singleton_of_mem hpK
      omega
    · have hK0 : M.Indep K := (crapoExtend_indep_of_notMem hcut hr hp hpK).1 hK
      have hK0F : K ⊆ F := fun x hx => by
        rcases hKF hx with rfl | hxF
        · exact absurd hx hpK
        · exact hxF
      have hle : K.ncard ≤ rk M F := by rw [← rk_eq_ncard_of_indep M hK0]; exact rk_mono M hK0F
      omega
  obtain ⟨I, hI⟩ := M.exists_isBasis F hFE
  have hpI : p ∉ I := fun h => hpF (hI.subset h)
  have hIfin : I.Finite := M.ground_finite.subset hI.indep.subset_ground
  have hIc : I.ncard = rk M F := (rk_eq_ncard_of_isBasis M hI).symm
  split_ifs with h1 h2
  · have hins : M'.Indep (insert p I) := by
      rw [crapoExtend_indep_insert hcut hr hp hpI]
      exact ⟨hI.indep, by omega, by rintro ⟨heq, _⟩; omega⟩
    have hge : rk M F + 1 ≤ rk M' (insert p F) := by
      calc rk M F + 1 = (insert p I).ncard := by rw [Set.ncard_insert_of_notMem hpI hIfin, hIc]
        _ = rk M' (insert p I) := (rk_eq_ncard_of_indep M' hins).symm
        _ ≤ rk M' (insert p F) := rk_mono M' (Set.insert_subset_insert hI.subset)
    obtain ⟨B, hB⟩ := M'.exists_isBasis (insert p F) (Set.insert_subset_insert hFE)
    have hle : rk M' (insert p F) ≤ rk M F + 1 := by
      rw [rk_eq_ncard_of_isBasis M' hB]; exact hub B hB.indep hB.subset
    omega
  · obtain ⟨hrF, H, hH, hFH⟩ := h2
    have hge : rank M - 1 ≤ rk M' (insert p F) := by
      calc rank M - 1 = rk M F := hrF.symm
        _ = rk M' F := (crapoExtend_rk_of_subset_E hcut hr hp hFE).symm
        _ ≤ rk M' (insert p F) := rk_mono M' (Set.subset_insert p F)
    obtain ⟨B, hB⟩ := M'.exists_isBasis (insert p F) (Set.insert_subset_insert hFE)
    have hle : rk M' (insert p F) ≤ rank M - 1 := by
      rw [rk_eq_ncard_of_isBasis M' hB]
      have hBi := hB.indep
      by_cases hpB : p ∈ B
      · rw [crapoExtend_indep_iff, crapoIndep, if_pos hpB] at hBi
        have hB0F : B \ {p} ⊆ F := fun x hx => by
          rcases hB.subset hx.1 with rfl | hxF
          · exact absurd rfl hx.2
          · exact hxF
        have hlt_c : (B \ {p}).ncard < rank M - 1 := by
          by_contra hge'
          have heq : (B \ {p}).ncard = rank M - 1 := by omega
          exact hBi.2.2 ⟨heq, H, hH, hB0F.trans hFH⟩
        have hdiff := Set.ncard_sdiff_singleton_of_mem hpB
        omega
      · have hB0 : M.Indep B := (crapoExtend_indep_of_notMem hcut hr hp hpB).1 hBi
        have hB0F : B ⊆ F := fun x hx => by
          rcases hB.subset hx with rfl | hxF
          · exact absurd hx hpB
          · exact hxF
        have : B.ncard ≤ rk M F := by rw [← rk_eq_ncard_of_indep M hB0]; exact rk_mono M hB0F
        omega
    omega
  · have hle : rk M' (insert p F) ≤ rank M := by
      rw [← crapoExtend_rank hcut hr hp]; exact rk_le_rank M' _
    have hge : rank M ≤ rk M' (insert p F) := by
      have hF_le : rk M F ≤ rank M := rk_le_rank M F
      by_cases htop : rk M F = rank M
      · calc rank M = rk M F := htop.symm
          _ = rk M' F := (crapoExtend_rk_of_subset_E hcut hr hp hFE).symm
          _ ≤ rk M' (insert p F) := rk_mono M' (Set.subset_insert p F)
      · have hrF : rk M F = rank M - 1 := by omega
        have hnoH : ¬ ∃ H ∈ ℋ, F ⊆ H := fun h => h2 ⟨hrF, h⟩
        have hInoH : ¬ ∃ H ∈ ℋ, I ⊆ H := by
          rintro ⟨H, hH, hIH⟩
          have hclI : M.closure I = H := by
            have hsub : M.closure I ⊆ H := by
              rw [← (hcut.mem_isFlat H hH).closure]; exact M.closure_subset_closure hIH
            exact isFlat_eq_of_subset_of_rk_ge (M.isFlat_closure I) (hcut.mem_isFlat H hH) hsub
              (by rw [rk_closure, rk_eq_ncard_of_indep M hI.indep, hIc, hrF, hcut.mem_rk H hH])
          have hFH : F ⊆ H := by
            rw [← hclI, hI.closure_eq_closure]; exact M.subset_closure F hFE
          exact hnoH ⟨H, hH, hFH⟩
        have hins : M'.Indep (insert p I) := by
          rw [crapoExtend_indep_insert hcut hr hp hpI]
          exact ⟨hI.indep, by omega, fun ⟨_, h⟩ => hInoH h⟩
        calc rank M = (insert p I).ncard := by
              rw [Set.ncard_insert_of_notMem hpI hIfin, hIc, hrF]; omega
          _ = rk M' (insert p I) := (rk_eq_ncard_of_indep M' hins).symm
          _ ≤ rk M' (insert p F) := rk_mono M' (Set.insert_subset_insert hI.subset)
    omega

/-- **Crapo's Theorem (Flat Classification of `crapoExtend M ℋ p`):**
Exact characterization of proper flats `X ⊂ insert p M.E` of `crapoExtend M ℋ p`. -/
theorem crapoExtend_isFlat_iff (hcut : HyperplaneCut M ℋ) (hr : 3 ≤ rank M) (hp : p ∉ M.E)
    {X : Set α} (hXE : X ⊆ insert p M.E) (hXne : X ≠ insert p M.E) :
    (crapoExtend M ℋ p hcut hr hp).IsFlat X ↔
      if p ∈ X then
        let F := X \ {p}
        F ∈ ℋ ∨ (M.IsFlat F ∧ rk M F ≤ rank M - 2 ∧ ¬ (rk M F = rank M - 2 ∧ ∃ H ∈ ℋ, F ⊆ H))
      else
        M.IsFlat X ∧ X ≠ M.E ∧ X ∉ ℋ := by
  let M' := crapoExtend M ℋ p hcut hr hp
  change M'.IsFlat X ↔ _
  rw [isFlat_iff_forall_insert_rk M', crapoExtend_E, and_iff_right hXE]
  by_cases hpX : p ∈ X
  · rw [if_pos hpX]
    set F := X \ {p}
    have hFE : F ⊆ M.E := fun x hx => by
      rcases hXE hx.1 with rfl | hxE
      · exact absurd rfl hx.2
      · exact hxE
    have hXeq : X = insert p F := (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hpX)).symm
    have hFneE : F ≠ M.E := fun heq => hXne (by rw [hXeq, heq])
    constructor
    · intro hall
      have hXlt : rk M' X < rank M := by
        obtain ⟨e, heE', heX⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨hXE, hXne⟩)
        have hinc := hall e ⟨heE', heX⟩
        have hle : rk M' (insert e X) ≤ rank M := by
          rw [← crapoExtend_rank hcut hr hp]; exact rk_le_rank M' _
        omega
      rw [hXeq, crapoExtend_rk_insert hcut hr hp hFE] at hXlt
      by_cases hFsmall : rk M F ≤ rank M - 2
      · right
        have hXrk : rk M' X = rk M F + 1 := by
          rw [hXeq, crapoExtend_rk_insert hcut hr hp hFE, if_pos hFsmall]
        have hFflat : M.IsFlat F := by
          rw [isFlat_iff_forall_insert_rk M]
          refine ⟨hFE, fun e he => ?_⟩
          have heX : e ∉ X := fun h => he.2 ⟨h, fun h' => hp (h' ▸ he.1)⟩
          have hinc := hall e ⟨Or.inr he.1, heX⟩
          have hins_eq : insert e X = insert p (insert e F) := by
            rw [hXeq, Set.insert_comm]
          rw [hins_eq, crapoExtend_rk_insert hcut hr hp (Set.insert_subset he.1 hFE), hXrk] at hinc
          have hmono : rk M F ≤ rk M (insert e F) := rk_mono M (Set.subset_insert e F)
          have hadd1 : rk M (insert e F) ≤ rk M F + 1 := by
            rw [← ENat.natCast_le_natCast, Nat.cast_add, Nat.cast_one, coe_rk_eq_eRk, coe_rk_eq_eRk]
            exact M.eRk_insert_le_add_one e F
          split_ifs at hinc <;> omega
        refine ⟨hFflat, hFsmall, ?_⟩
        rintro ⟨hrF, H, hH, hFH⟩
        have hFneH : F ≠ H := fun heq => by
          have := hcut.mem_rk H hH; rw [← heq, hrF] at this; omega
        obtain ⟨e, heH, heF⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨hFH, hFneH⟩)
        have heE : e ∈ M.E := (hcut.mem_isFlat H hH).subset_ground heH
        have heX : e ∉ X := fun h => heF ⟨h, fun h' => hp (h' ▸ heE)⟩
        have hinc := hall e ⟨Or.inr heE, heX⟩
        have hins_eq : insert e X = insert p (insert e F) := by rw [hXeq, Set.insert_comm]
        have hrk_eF : rk M (insert e F) = rank M - 1 := by
          rw [rk_insert_eq_add_one M ⟨heE, by rw [hFflat.closure]; exact heF⟩, hrF]; omega
        rw [hins_eq, crapoExtend_rk_insert hcut hr hp (Set.insert_subset heE hFE), hXrk] at hinc
        rw [if_neg (by omega), if_pos ⟨hrk_eF, H, hH, Set.insert_subset heH hFH⟩] at hinc
        omega
      · left
        rw [if_neg hFsmall] at hXlt
        split_ifs at hXlt with h2
        · obtain ⟨hrF, H, hH, hFH⟩ := h2
          have hXrk : rk M' X = rank M - 1 := by
            rw [hXeq, crapoExtend_rk_insert hcut hr hp hFE, if_neg hFsmall, if_pos ⟨hrF, H, hH, hFH⟩]
          have hFeqH : F = H := by
            by_contra hne
            obtain ⟨e, heH, heF⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨hFH, hne⟩)
            have heE : e ∈ M.E := (hcut.mem_isFlat H hH).subset_ground heH
            have heX : e ∉ X := fun h => heF ⟨h, fun h' => hp (h' ▸ heE)⟩
            have hinc := hall e ⟨Or.inr heE, heX⟩
            have hins_eq : insert e X = insert p (insert e F) := by rw [hXeq, Set.insert_comm]
            have hrk_eF : rk M (insert e F) = rank M - 1 := by
              have h1 : rk M F ≤ rk M (insert e F) := rk_mono M (Set.subset_insert e F)
              have h2' : rk M (insert e F) ≤ rk M H := rk_mono M (Set.insert_subset heH hFH)
              rw [hcut.mem_rk H hH] at h2'; omega
            rw [hins_eq, crapoExtend_rk_insert hcut hr hp (Set.insert_subset heE hFE), hXrk,
                if_neg (by omega), if_pos ⟨hrk_eF, H, hH, Set.insert_subset heH hFH⟩] at hinc
            omega
          rwa [hFeqH]
        · omega
    · rintro (hFH | ⟨hFflat, hFsmall, hFno⟩)
      · intro e ⟨heE', heX⟩
        have hep : e ≠ p := fun h => heX (h ▸ hpX)
        have heE : e ∈ M.E := by rcases heE' with rfl | h; exact absurd rfl hep; exact h
        have heF : e ∉ F := fun h => heX h.1
        have hrF : rk M F = rank M - 1 := hcut.mem_rk F hFH
        have hXrk : rk M' X = rank M - 1 := by
          rw [hXeq, crapoExtend_rk_insert hcut hr hp hFE, if_neg (by omega), if_pos ⟨hrF, F, hFH, Set.Subset.rfl⟩]
        have hins_eq : insert e X = insert p (insert e F) := by rw [hXeq, Set.insert_comm]
        have hr_eF : rk M (insert e F) = rank M := by
          rw [rk_insert_eq_add_one M ⟨heE, by rw [(hcut.mem_isFlat F hFH).closure]; exact heF⟩, hrF]; omega
        rw [hins_eq, crapoExtend_rk_insert hcut hr hp (Set.insert_subset heE hFE),
            if_neg (by omega), if_neg (by rintro ⟨h1, _⟩; omega), hXrk]
        omega
      · intro e ⟨heE', heX⟩
        have hep : e ≠ p := fun h => heX (h ▸ hpX)
        have heE : e ∈ M.E := by rcases heE' with rfl | h; exact absurd rfl hep; exact h
        have heF : e ∉ F := fun h => heX h.1
        have hXrk : rk M' X = rk M F + 1 := by
          rw [hXeq, crapoExtend_rk_insert hcut hr hp hFE, if_pos hFsmall]
        have hins_eq : insert e X = insert p (insert e F) := by rw [hXeq, Set.insert_comm]
        have hr_eF : rk M (insert e F) = rk M F + 1 :=
          rk_insert_eq_add_one M ⟨heE, by rw [hFflat.closure]; exact heF⟩
        rw [hins_eq, crapoExtend_rk_insert hcut hr hp (Set.insert_subset heE hFE), hXrk]
        by_cases hlt2 : rk M F + 1 ≤ rank M - 2
        · rw [if_pos (by omega), hr_eF]
        · have hrF : rk M F = rank M - 2 := by omega
          have hno' : ¬ ∃ H ∈ ℋ, insert e F ⊆ H := by
            rintro ⟨H, hH, hsub⟩
            exact hFno ⟨hrF, H, hH, (Set.subset_insert e F).trans hsub⟩
          rw [if_neg (by omega), if_neg (fun ⟨_, h⟩ => hno' h)]
          omega
  · -- Case `p ∉ X`
    rw [if_neg hpX]
    have hXsubE : X ⊆ M.E := fun x hx => by
      rcases hXE hx with rfl | hxE; exact absurd hx hpX; exact hxE
    have hXrk : rk M' X = rk M X := crapoExtend_rk_of_subset_E hcut hr hp hXsubE
    constructor
    · intro hall
      have hXflat : M.IsFlat X := by
        rw [isFlat_iff_forall_insert_rk M]
        refine ⟨hXsubE, fun e he => ?_⟩
        have hinc := hall e ⟨Or.inr he.1, he.2⟩
        rw [crapoExtend_rk_of_subset_E hcut hr hp (Set.insert_subset he.1 hXsubE), hXrk] at hinc
        exact hinc
      have hXneE : X ≠ M.E := by
        intro heq
        have hinc := hall p ⟨Set.mem_insert p M.E, hpX⟩
        rw [hXrk, heq, crapoExtend_rk_insert hcut hr hp Set.Subset.rfl, rk_ground,
            if_neg (by omega), if_neg (by rintro ⟨h1, _⟩; omega)] at hinc
        omega
      refine ⟨hXflat, hXneE, fun hXH => ?_⟩
      have hinc := hall p ⟨Set.mem_insert p M.E, hpX⟩
      have hrX : rk M X = rank M - 1 := hcut.mem_rk X hXH
      rw [crapoExtend_rk_insert hcut hr hp hXsubE, if_neg (by omega),
          if_pos ⟨hrX, X, hXH, Set.Subset.rfl⟩, hXrk, hrX] at hinc
      omega
    · rintro ⟨hXflat, hXneE, hXno⟩ e ⟨heE', heX⟩
      by_cases hep : e = p
      · subst hep
        rw [crapoExtend_rk_insert hcut hr hp hXsubE, hXrk]
        have hXlt : rk M X < rank M := by
          have hle := rk_le_rank M X
          by_contra hge
          exact hXneE ((isFlat_eq_ground_iff_rk_eq_rank hXflat).2 (by omega))
        by_cases hXsmall : rk M X ≤ rank M - 2
        · rw [if_pos hXsmall]
        · have hrX : rk M X = rank M - 1 := by omega
          have hnoH : ¬ ∃ H ∈ ℋ, X ⊆ H := by
            rintro ⟨H, hH, hXH⟩
            have hXeqH : X = H :=
              isFlat_eq_of_subset_of_rk_ge hXflat (hcut.mem_isFlat H hH) hXH
                (by rw [hrX, hcut.mem_rk H hH])
            exact hXno (hXeqH ▸ hH)
          rw [if_neg hXsmall, if_neg (fun ⟨_, h⟩ => hnoH h)]
          omega
      · have heE : e ∈ M.E := by rcases heE' with rfl | h; exact absurd rfl hep; exact h
        rw [crapoExtend_rk_of_subset_E hcut hr hp (Set.insert_subset heE hXsubE), hXrk]
        exact rk_insert_eq_add_one M ⟨heE, by rw [hXflat.closure]; exact heX⟩

end CrapoExtension

/-! ### Sequential Absorption (Lemma 2.1) -/

section SequentialAbsorption

variable {α : Type*}

/-- Valid input data for sequential hyperplane absorption on a finite matroid `M₀` of rank `≥ 3`
along a `Nodup` list `L` of new elements disjoint from `M₀.E`. -/
structure SeqAbsorbData (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α)) : Prop where
  rank_ge_three : 3 ≤ rank M₀
  nodup : L.Nodup
  disjoint_ground : ∀ p ∈ L, p ∉ M₀.E
  cuts : ∀ p ∈ L, HyperplaneCut M₀ (ℋ p)
  cuts_disjoint : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → Disjoint (ℋ p) (ℋ q)

/-- The flat classification predicate of Lemma 2.1 for a proper subset `X ⊂ M₀.E ∪ L`
with `F := X ∩ M₀.E` and `S := X ∩ {p | p ∈ L}`. -/
def SeqAbsorbFlat (M₀ : Matroid α) (L : List α) (ℋ : α → Set (Set α)) (X : Set α) : Prop :=
  X ⊆ M₀.E ∪ {p | p ∈ L} ∧ X ≠ M₀.E ∪ {p | p ∈ L} ∧
  let F := X ∩ M₀.E
  let S := X ∩ {p | p ∈ L}
  ( -- Type I: `F` flat of rank `≤ r - 2`, `rk F + |S| ≤ r - 1`, not excluded `(F, {p})`
    M₀.IsFlat F ∧ rk M₀ F ≤ rank M₀ - 2 ∧ rk M₀ F + S.ncard ≤ rank M₀ - 1 ∧
    ¬ (rk M₀ F = rank M₀ - 2 ∧ ∃ p ∈ L, S = {p} ∧ ∃ H ∈ ℋ p, F ⊆ H) )
  ∨
  ( -- Type II: unabsorbed hyperplane `H` of `M₀`
    S = ∅ ∧ M₀.IsFlat F ∧ rk M₀ F = rank M₀ - 1 ∧ ∀ p ∈ L, F ∉ ℋ p )
  ∨
  ( -- Type III: absorbed hyperplane `H ∪ {p}`
    ∃ p ∈ L, S = {p} ∧ F ∈ ℋ p )

/-- Construct `seqAbsorb M₀ L ℋ` sequentially along `L` together with its exact invariants
(ground set, finiteness, rank, restriction rank on `M₀.E`, and Lemma 2.1 flat classification). -/
noncomputable def seqAbsorbWithSpec (M₀ : Matroid α) [M₀.Finite] :
    ∀ (L : List α) (ℋ : α → Set (Set α)), SeqAbsorbData M₀ L ℋ →
      { M : Matroid α //
          M.E = M₀.E ∪ {p | p ∈ L} ∧
          M.Finite ∧
          rank M = rank M₀ ∧
          (∀ X ⊆ M₀.E, rk M X = rk M₀ X) ∧
          (IsSimple M₀ → IsSimple M) ∧
          (∀ X, X ⊆ M.E → X ≠ M.E → (M.IsFlat X ↔ SeqAbsorbFlat M₀ L ℋ X)) ∧
          (∀ X, SeqAbsorbFlat M₀ L ℋ X →
            rk M X = if rk M₀ (X ∩ M₀.E) ≤ rank M₀ - 2
                     then rk M₀ (X ∩ M₀.E) + (X ∩ {p | p ∈ L}).ncard
                     else rank M₀ - 1) }
  | [], ℋ, hdata =>
    ⟨M₀, by simp, inferInstance, rfl, fun _ _ => rfl, id,
     by
       intro X hXE hXne
       have hXE0 : X ⊆ M₀.E := by simpa using hXE
       have hXne0 : X ≠ M₀.E := by simpa using hXne
       unfold SeqAbsorbFlat
       simp only [List.not_mem_nil, Set.ofPred_false, Set.union_empty, Set.inter_empty,
         Set.ncard_empty, add_zero, exists_false, false_and, or_false,
         IsEmpty.forall_iff, Set.inter_eq_left.2 hXE0]
       have hr3 := hdata.rank_ge_three
       constructor
       · intro hflat
         refine ⟨hXE0, hXne0, ?_⟩
         have hlt : rk M₀ X < rank M₀ := by
           have := rk_le_rank M₀ X
           by_contra hge
           exact hXne0 ((isFlat_eq_ground_iff_rk_eq_rank hflat).2 (by omega))
         by_cases hle : rk M₀ X ≤ rank M₀ - 2
         · left; exact ⟨hflat, hle, by omega, fun h => h.2⟩
         · right; exact ⟨trivial, hflat, by omega, fun _ => trivial⟩
       · rintro ⟨_, _, h1 | h2⟩
         · exact h1.1
         · exact h2.2.1,
     by
       intro X hspec
       have hXE0 : X ⊆ M₀.E := by simpa using hspec.1
       simp only [List.not_mem_nil, Set.ofPred_false, Set.inter_empty, Set.ncard_empty,
         add_zero, Set.inter_eq_left.2 hXE0]
       rcases hspec.2.2 with h1 | h2 | ⟨_, hp, _⟩
       · simp only [List.not_mem_nil, Set.ofPred_false, Set.inter_eq_left.2 hXE0] at h1
         rw [if_pos h1.2.1]
       · simp only [List.not_mem_nil, Set.ofPred_false, Set.inter_eq_left.2 hXE0] at h2
         have hr3 := hdata.rank_ge_three
         rw [if_neg (by omega), h2.2.2.1]
       · cases hp⟩
  | p :: L', ℋ, hdata =>
    have hnodup : p ∉ L' ∧ L'.Nodup := List.nodup_cons.1 hdata.nodup
    have hdata' : SeqAbsorbData M₀ L' ℋ :=
      { rank_ge_three := hdata.rank_ge_three
        nodup := hnodup.2
        disjoint_ground := fun q hq => hdata.disjoint_ground q (List.mem_cons_of_mem p hq)
        cuts := fun q hq => hdata.cuts q (List.mem_cons_of_mem p hq)
        cuts_disjoint := fun q₁ hq₁ q₂ hq₂ hne =>
          hdata.cuts_disjoint q₁ (List.mem_cons_of_mem p hq₁) q₂ (List.mem_cons_of_mem p hq₂) hne }
    let prev := seqAbsorbWithSpec M₀ L' ℋ hdata'
    let M' := prev.1
    have hE' : M'.E = M₀.E ∪ {q | q ∈ L'} := prev.2.1
    haveI : M'.Finite := prev.2.2.1
    have hrk' : rank M' = rank M₀ := prev.2.2.2.1
    have hsubrk' : ∀ X ⊆ M₀.E, rk M' X = rk M₀ X := prev.2.2.2.2.1
    have hsimp' : IsSimple M₀ → IsSimple M' := prev.2.2.2.2.2.1
    have hflat' : ∀ X, X ⊆ M'.E → X ≠ M'.E → (M'.IsFlat X ↔ SeqAbsorbFlat M₀ L' ℋ X) :=
      prev.2.2.2.2.2.2.1
    have hflatrk' : ∀ X, SeqAbsorbFlat M₀ L' ℋ X →
        rk M' X = if rk M₀ (X ∩ M₀.E) ≤ rank M₀ - 2
                  then rk M₀ (X ∩ M₀.E) + (X ∩ {q | q ∈ L'}).ncard
                  else rank M₀ - 1 := prev.2.2.2.2.2.2.2
    have hp_not_E' : p ∉ M'.E := by
      rw [hE']
      rintro (hp0 | hpL')
      · exact hdata.disjoint_ground p List.mem_cons_self hp0
      · exact hnodup.1 hpL'
    have hcut_p0 : HyperplaneCut M₀ (ℋ p) := hdata.cuts p List.mem_cons_self
    have hcut_p : HyperplaneCut M' (ℋ p) :=
      { mem_isFlat := fun H hH => by
          have hH0 : M₀.IsFlat H := hcut_p0.mem_isFlat H hH
          have hHr : rk M₀ H = rank M₀ - 1 := hcut_p0.mem_rk H hH
          have hHE' : H ⊆ M'.E := hE' ▸ hH0.subset_ground.trans Set.subset_union_left
          have hHne' : H ≠ M'.E := by
            intro heq
            have hr0 : rk M' H = rk M₀ H := hsubrk' H hH0.subset_ground
            rw [hHr] at hr0
            rw [heq, rk_ground, hrk'] at hr0
            have := hdata.rank_ge_three; omega
          rw [hflat' H hHE' hHne']
          refine ⟨hE' ▸ hHE', hE' ▸ hHne', Or.inr (Or.inl ?_)⟩
          have hH_inter_E0 : H ∩ M₀.E = H := Set.inter_eq_left.2 hH0.subset_ground
          have hH_inter_L' : H ∩ {q | q ∈ L'} = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hxH hxL'
            exact hdata'.disjoint_ground x hxL' (hH0.subset_ground hxH)
          refine ⟨hH_inter_L', by rw [hH_inter_E0]; exact hH0, by rw [hH_inter_E0]; exact hHr, fun q hq => ?_⟩
          rw [hH_inter_E0]
          have hpq : p ≠ q := fun h => hnodup.1 (h ▸ hq)
          exact Set.disjoint_left.1 (hdata.cuts_disjoint p List.mem_cons_self q (List.mem_cons_of_mem p hq) hpq) hH
        mem_rk := fun H hH => by
          rw [hsubrk' H (hcut_p0.mem_isFlat H hH).subset_ground, hrk']
          exact hcut_p0.mem_rk H hH
        inter_rk := fun H₁ hH₁ H₂ hH₂ hne => by
          have hsub : H₁ ∩ H₂ ⊆ M₀.E :=
            Set.inter_subset_left.trans (hcut_p0.mem_isFlat H₁ hH₁).subset_ground
          rw [hsubrk' (H₁ ∩ H₂) hsub, hrk']
          exact hcut_p0.inter_rk H₁ hH₁ H₂ hH₂ hne }
    have hr' : 3 ≤ rank M' := hrk' ▸ hdata.rank_ge_three
    let M := crapoExtend M' (ℋ p) p hcut_p hr' hp_not_E'
    have hE_eq : M.E = M₀.E ∪ {q | q ∈ p :: L'} := by
      rw [crapoExtend_E, hE']
      ext x; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]; tauto
    have hM_fin : M.Finite := crapoExtend_finite hcut_p hr' hp_not_E'
    have hM_rk : rank M = rank M₀ := by rw [crapoExtend_rank, hrk']
    have hM_subrk : ∀ X ⊆ M₀.E, rk M X = rk M₀ X := fun X hX => by
      rw [crapoExtend_rk_of_subset_E hcut_p hr' hp_not_E' (hE' ▸ hX.trans Set.subset_union_left),
          hsubrk' X hX]
    have hM_simp : IsSimple M₀ → IsSimple M := fun h => crapoExtend_isSimple hcut_p hr' hp_not_E' (hsimp' h)
    have hM_flat : ∀ X, X ⊆ M.E → X ≠ M.E → (M.IsFlat X ↔ SeqAbsorbFlat M₀ (p :: L') ℋ X) := by
      intro X hXE hXne
      have hXE_ins : X ⊆ insert p M'.E := by rwa [← crapoExtend_E hcut_p hr' hp_not_E']
      have hXne_ins : X ≠ insert p M'.E := by rwa [← crapoExtend_E hcut_p hr' hp_not_E']
      rw [crapoExtend_isFlat_iff hcut_p hr' hp_not_E' hXE_ins hXne_ins]
      have hr3 := hdata.rank_ge_three
      by_cases hpX : p ∈ X
      · rw [if_pos hpX]
        set Y := X \ {p}
        have hYE' : Y ⊆ M'.E := fun x hx => by
          rcases hXE_ins hx.1 with rfl | h; exact absurd rfl hx.2; exact h
        have hYne' : Y ≠ M'.E := fun heq => by
          apply hXne_ins
          rw [← heq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hpX]
        have hF_eq : X ∩ M₀.E = Y ∩ M₀.E := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Y]
          exact ⟨fun ⟨hxX, hx0⟩ => ⟨⟨hxX, fun h => hdata.disjoint_ground p List.mem_cons_self (h ▸ hx0)⟩, hx0⟩,
                 fun ⟨⟨hxX, _⟩, hx0⟩ => ⟨hxX, hx0⟩⟩
        have hS_eq : X ∩ {q | q ∈ p :: L'} = insert p (Y ∩ {q | q ∈ L'}) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
            Set.mem_sdiff, Set.mem_singleton_iff, Y]
          constructor
          · rintro ⟨hxX, rfl | hxL'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hxX, fun h => hnodup.1 (h ▸ hxL')⟩, hxL'⟩
          · rintro (rfl | ⟨⟨hxX, _⟩, hxL'⟩)
            · exact ⟨hpX, Or.inl rfl⟩
            · exact ⟨hxX, Or.inr hxL'⟩
        have hp_not_SL' : p ∉ Y ∩ {q | q ∈ L'} := fun h => hnodup.1 h.2
        have hSL'_fin : (Y ∩ {q | q ∈ L'}).Finite :=
          (List.finite_toSet L').subset Set.inter_subset_right
        have hScard : (X ∩ {q | q ∈ p :: L'}).ncard = (Y ∩ {q | q ∈ L'}).ncard + 1 := by
          rw [hS_eq, Set.ncard_insert_of_notMem hp_not_SL' hSL'_fin]
        constructor
        · rintro (hYH | ⟨hYflat, hYrk, hYno⟩)
          · have hY0 : Y ⊆ M₀.E := (hcut_p0.mem_isFlat Y hYH).subset_ground
            have hYL' : Y ∩ {q | q ∈ L'} = ∅ := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hxY hxL'; exact hdata'.disjoint_ground x hxL' (hY0 hxY)
            refine ⟨hE_eq ▸ hXE, hE_eq ▸ hXne, Or.inr (Or.inr ⟨p, List.mem_cons_self, ?_, ?_⟩)⟩
            · rw [hS_eq, hYL']; ext z; simp
            · rw [hF_eq, Set.inter_eq_left.2 hY0]; exact hYH
          · have hYspec : SeqAbsorbFlat M₀ L' ℋ Y := (hflat' Y hYE' hYne').1 hYflat
            have hYrk_val := hflatrk' Y hYspec
            rw [hrk'] at hYrk hYno
            have hY_typeI : M₀.IsFlat (Y ∩ M₀.E) ∧ rk M₀ (Y ∩ M₀.E) ≤ rank M₀ - 2 ∧
                rk M₀ (Y ∩ M₀.E) + (Y ∩ {q | q ∈ L'}).ncard ≤ rank M₀ - 2 := by
              rcases hYspec.2.2 with h1 | h2 | ⟨q, hqL', _, hH⟩
              · rw [if_pos h1.2.1] at hYrk_val
                exact ⟨h1.1, h1.2.1, by omega⟩
              · rw [if_neg (by have := h2.2.2.1; omega)] at hYrk_val; omega
              · have hqH := (hdata'.cuts q hqL').mem_rk _ hH
                rw [if_neg (by omega)] at hYrk_val; omega
            refine ⟨hE_eq ▸ hXE, hE_eq ▸ hXne, Or.inl ⟨hF_eq ▸ hY_typeI.1, hF_eq ▸ hY_typeI.2.1, ?_, ?_⟩⟩
            · rw [hF_eq, hScard]; omega
            · rintro ⟨hFrk, q, hqL, hSq, H, hHq, hFH⟩
              have hp_in_S : p ∈ X ∩ {r | r ∈ p :: L'} := ⟨hpX, List.mem_cons_self⟩
              rw [hSq, Set.mem_singleton_iff] at hp_in_S
              subst hp_in_S
              have hYL'_emp : Y ∩ {r | r ∈ L'} = ∅ := by
                ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro hzY hzL'
                have hzS : z ∈ X ∩ {r | r ∈ p :: L'} := ⟨hzY.1, List.mem_cons_of_mem p hzL'⟩
                rw [hSq, Set.mem_singleton_iff] at hzS
                exact hnodup.1 (hzS ▸ hzL')
              have hYeqF : Y = X ∩ M₀.E := by
                rw [hF_eq]; apply Set.Subset.antisymm _ Set.inter_subset_left
                intro z hzY
                rcases hE' ▸ hYE' hzY with hz0 | hzL'
                · exact ⟨hzY, hz0⟩
                · have : z ∈ Y ∩ {r | r ∈ L'} := ⟨hzY, hzL'⟩
                  rw [hYL'_emp] at this; exact this.elim
              have hYrk_eq : rk M' Y = rank M₀ - 2 := by
                rw [hYrk_val, if_pos hY_typeI.2.1, hYL'_emp, Set.ncard_empty, add_zero, ← hF_eq, hFrk]
              exact hYno ⟨hYrk_eq, H, hHq, hYeqF ▸ hFH⟩
        · intro hspec
          rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, hSq, hFH⟩
          · right
            have hFflat0 : M₀.IsFlat (Y ∩ M₀.E) := hF_eq ▸ h1.1
            have hFrk_le : rk M₀ (Y ∩ M₀.E) ≤ rank M₀ - 2 := hF_eq ▸ h1.2.1
            have hFsum_le : rk M₀ (Y ∩ M₀.E) + (Y ∩ {q | q ∈ L'}).ncard ≤ rank M₀ - 2 := by
              have := h1.2.2.1; rw [hF_eq, hScard] at this; omega
            have hYspec : SeqAbsorbFlat M₀ L' ℋ Y := by
              refine ⟨hE' ▸ hYE', hE' ▸ hYne', Or.inl ⟨hFflat0, hFrk_le, by omega, ?_⟩⟩
              rintro ⟨hFrk, q, hqL', hSq', _⟩
              have hS1 : (Y ∩ {r | r ∈ L'}).ncard = 1 := by rw [hSq', Set.ncard_singleton]
              omega
            have hYflat' : M'.IsFlat Y := (hflat' Y hYE' hYne').2 hYspec
            have hYrk' : rk M' Y = rk M₀ (Y ∩ M₀.E) + (Y ∩ {q | q ∈ L'}).ncard := by
              rw [hflatrk' Y hYspec, if_pos hFrk_le]
            refine ⟨hYflat', by rw [hrk']; omega, ?_⟩
            rintro ⟨hYrk_eq, H, hHp, hYH⟩
            rw [hrk'] at hYrk_eq
            have hYL'_emp : Y ∩ {r | r ∈ L'} = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hzY hzL'
              exact hdata'.disjoint_ground z hzL' ((hcut_p0.mem_isFlat H hHp).subset_ground (hYH hzY))
            have hFrk_eq : rk M₀ (X ∩ M₀.E) = rank M₀ - 2 := by
              rw [hF_eq]; rw [hYrk', hYL'_emp, Set.ncard_empty, add_zero] at hYrk_eq; omega
            have hSp : X ∩ {r | r ∈ p :: L'} = {p} := by rw [hS_eq, hYL'_emp]; ext z; simp
            exact h1.2.2.2 ⟨hFrk_eq, p, List.mem_cons_self, hSp, H, hHp,
              by rw [hF_eq]; exact Set.inter_subset_left.trans hYH⟩
          · have : p ∈ X ∩ {q | q ∈ p :: L'} := ⟨hpX, List.mem_cons_self⟩
            rw [h2.1] at this; exact this.elim
          · left
            have hp_in_S : p ∈ X ∩ {r | r ∈ p :: L'} := ⟨hpX, List.mem_cons_self⟩
            rw [hSq, Set.mem_singleton_iff] at hp_in_S
            subst hp_in_S
            have hYL'_emp : Y ∩ {r | r ∈ L'} = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hzY hzL'
              have hzS : z ∈ X ∩ {r | r ∈ p :: L'} := ⟨hzY.1, List.mem_cons_of_mem p hzL'⟩
              rw [hSq, Set.mem_singleton_iff] at hzS
              exact hnodup.1 (hzS ▸ hzL')
            have hYeqF : Y = X ∩ M₀.E := by
              rw [hF_eq]; apply Set.Subset.antisymm _ Set.inter_subset_left
              intro z hzY
              rcases hE' ▸ hYE' hzY with hz0 | hzL'
              · exact ⟨hzY, hz0⟩
              · have : z ∈ Y ∩ {r | r ∈ L'} := ⟨hzY, hzL'⟩
                rw [hYL'_emp] at this; exact this.elim
            rwa [hYeqF]
      · rw [if_neg hpX]
        have hXE' : X ⊆ M'.E := fun x hx => by
          rcases hXE_ins hx with rfl | h; exact absurd hx hpX; exact h
        have hS_same : X ∩ {q | q ∈ p :: L'} = X ∩ {q | q ∈ L'} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (fun heq => hpX (heq ▸ hx))⟩,
                 fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
        constructor
        · rintro ⟨hXflat', hXne', hXno⟩
          have hspec' := (hflat' X hXE' hXne').1 hXflat'
          refine ⟨hE_eq ▸ hXE, hE_eq ▸ hXne, ?_⟩
          rcases hspec'.2.2 with h1 | h2 | ⟨q, hqL', hSq, hFH⟩
          · left
            rw [hS_same]
            refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
            rintro ⟨hFrk, q, hqL, hSq, H, hHq, hFH⟩
            rcases List.mem_cons.1 hqL with rfl | hqL'
            · have : q ∈ X ∩ {r | r ∈ L'} := by rw [hSq]; exact rfl
              exact hpX this.1
            · exact h1.2.2.2 ⟨hFrk, q, hqL', hSq, H, hHq, hFH⟩
          · right; left
            rw [hS_same]
            refine ⟨h2.1, h2.2.1, h2.2.2.1, fun q hqL => ?_⟩
            rcases List.mem_cons.1 hqL with rfl | hqL'
            · have hXeqF : X = X ∩ M₀.E := by
                apply Set.Subset.antisymm _ Set.inter_subset_left
                intro z hzX
                rcases hE' ▸ hXE' hzX with hz0 | hzL'
                · exact ⟨hzX, hz0⟩
                · have : z ∈ X ∩ {r | r ∈ L'} := ⟨hzX, hzL'⟩
                  rw [h2.1] at this; exact this.elim
              rwa [← hXeqF]
            · exact h2.2.2.2 q hqL'
          · right; right
            rw [hS_same]
            exact ⟨q, List.mem_cons_of_mem p hqL', hSq, hFH⟩
        · intro hspec
          have hXne' : X ≠ M'.E := by
            intro heq
            have hF0 : X ∩ M₀.E = M₀.E := by
              rw [heq, hE']; exact Set.inter_eq_right.2 Set.subset_union_left
            have hr0 : rk M₀ (X ∩ M₀.E) = rank M₀ := by rw [hF0, rk_ground]
            rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, _, hFH⟩
            · omega
            · have := h2.2.2.1; omega
            · have := (hdata.cuts q hqL).mem_rk _ hFH; omega
          have hspec' : SeqAbsorbFlat M₀ L' ℋ X := by
            refine ⟨hE' ▸ hXE', hE' ▸ hXne', ?_⟩
            rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, hSq, hFH⟩
            · left
              rw [← hS_same]
              exact ⟨h1.1, h1.2.1, h1.2.2.1, fun ⟨hFrk, q, hqL', hSq, H, hHq, hFH⟩ =>
                h1.2.2.2 ⟨hFrk, q, List.mem_cons_of_mem p hqL', hSq, H, hHq, hFH⟩⟩
            · right; left
              rw [← hS_same]
              exact ⟨h2.1, h2.2.1, h2.2.2.1, fun q hqL' => h2.2.2.2 q (List.mem_cons_of_mem p hqL')⟩
            · right; right
              rw [← hS_same]
              rcases List.mem_cons.1 hqL with rfl | hqL'
              · have : q ∈ X ∩ {r | r ∈ q :: L'} := by rw [hSq]; exact rfl
                exact absurd this.1 hpX
              · exact ⟨q, hqL', hSq, hFH⟩
          refine ⟨(hflat' X hXE' hXne').2 hspec', hXne', fun hXp => ?_⟩
          have hX0 : X ⊆ M₀.E := (hcut_p0.mem_isFlat X hXp).subset_ground
          have hF_eq : X ∩ M₀.E = X := Set.inter_eq_left.2 hX0
          have hHr : rk M₀ X = rank M₀ - 1 := hcut_p0.mem_rk X hXp
          rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, hSq, _⟩
          · rw [hF_eq, hHr] at h1; omega
          · rw [hF_eq] at h2; exact h2.2.2.2 p List.mem_cons_self hXp
          · have hqX : q ∈ X := by
              have : q ∈ X ∩ {r | r ∈ p :: L'} := by rw [hSq]; exact rfl
              exact this.1
            exact hdata.disjoint_ground q hqL (hX0 hqX)
    have hM_flatrk : ∀ X, SeqAbsorbFlat M₀ (p :: L') ℋ X →
        rk M X = if rk M₀ (X ∩ M₀.E) ≤ rank M₀ - 2
                 then rk M₀ (X ∩ M₀.E) + (X ∩ {q | q ∈ p :: L'}).ncard
                 else rank M₀ - 1 := by
      intro X hspec
      have hr3 := hdata.rank_ge_three
      by_cases hpX : p ∈ X
      · set Y := X \ {p}
        have hXE_ins : X ⊆ insert p M'.E := by
          rw [← crapoExtend_E hcut_p hr' hp_not_E', hE_eq]; exact hspec.1
        have hYE' : Y ⊆ M'.E := fun x hx => by
          rcases hXE_ins hx.1 with rfl | h; exact absurd rfl hx.2; exact h
        have hXeq : X = insert p Y := (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hpX)).symm
        have hF_eq : X ∩ M₀.E = Y ∩ M₀.E := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Y]
          exact ⟨fun ⟨hxX, hx0⟩ => ⟨⟨hxX, fun h => hdata.disjoint_ground p List.mem_cons_self (h ▸ hx0)⟩, hx0⟩,
                 fun ⟨⟨hxX, _⟩, hx0⟩ => ⟨hxX, hx0⟩⟩
        have hS_eq : X ∩ {q | q ∈ p :: L'} = insert p (Y ∩ {q | q ∈ L'}) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
            Set.mem_sdiff, Set.mem_singleton_iff, Y]
          constructor
          · rintro ⟨hxX, rfl | hxL'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hxX, fun h => hnodup.1 (h ▸ hxL')⟩, hxL'⟩
          · rintro (rfl | ⟨⟨hxX, _⟩, hxL'⟩)
            · exact ⟨hpX, Or.inl rfl⟩
            · exact ⟨hxX, Or.inr hxL'⟩
        have hp_not_SL' : p ∉ Y ∩ {q | q ∈ L'} := fun h => hnodup.1 h.2
        have hSL'_fin : (Y ∩ {q | q ∈ L'}).Finite :=
          (List.finite_toSet L').subset Set.inter_subset_right
        have hScard : (X ∩ {q | q ∈ p :: L'}).ncard = (Y ∩ {q | q ∈ L'}).ncard + 1 := by
          rw [hS_eq, Set.ncard_insert_of_notMem hp_not_SL' hSL'_fin]
        have hM_rk_X : rk M X = rk M (insert p Y) := congrArg (rk M) hXeq
        rw [hM_rk_X, crapoExtend_rk_insert hcut_p hr' hp_not_E' hYE']
        rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, hSq, hFH⟩
        · have hYne' : Y ≠ M'.E := fun heq => hspec.2.1 (by rw [hXeq, heq, ← crapoExtend_E hcut_p hr' hp_not_E', hE_eq])
          have hYspec : SeqAbsorbFlat M₀ L' ℋ Y := by
            refine ⟨hE' ▸ hYE', hE' ▸ hYne', Or.inl ⟨hF_eq ▸ h1.1, hF_eq ▸ h1.2.1, ?_, ?_⟩⟩
            · have := h1.2.2.1; rw [hF_eq, hScard] at this; omega
            · rintro ⟨hFrk, q, hqL', hSq', _⟩
              have hS1 : (Y ∩ {r | r ∈ L'}).ncard = 1 := by rw [hSq', Set.ncard_singleton]
              have := h1.2.2.1; rw [hF_eq, hScard, hS1] at this; omega
          have hYrk' : rk M' Y = rk M₀ (Y ∩ M₀.E) + (Y ∩ {q | q ∈ L'}).ncard := by
            rw [hflatrk' Y hYspec, if_pos (hF_eq ▸ h1.2.1)]
          have hle2 : rk M' Y ≤ rank M' - 2 := by
            rw [hYrk', hrk', ← hF_eq]; have := h1.2.2.1; rw [hScard] at this; omega
          rw [if_pos hle2, if_pos h1.2.1, hYrk', ← hF_eq, hScard]; omega
        · have : p ∈ X ∩ {q | q ∈ p :: L'} := ⟨hpX, List.mem_cons_self⟩
          rw [h2.1] at this; exact this.elim
        · have hp_in_S : p ∈ X ∩ {r | r ∈ p :: L'} := ⟨hpX, List.mem_cons_self⟩
          rw [hSq, Set.mem_singleton_iff] at hp_in_S
          subst hp_in_S
          have hYL'_emp : Y ∩ {r | r ∈ L'} = ∅ := by
            ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hzY hzL'
            have hzS : z ∈ X ∩ {r | r ∈ p :: L'} := ⟨hzY.1, List.mem_cons_of_mem p hzL'⟩
            rw [hSq, Set.mem_singleton_iff] at hzS
            exact hnodup.1 (hzS ▸ hzL')
          have hYeqF : Y = X ∩ M₀.E := by
            rw [hF_eq]; apply Set.Subset.antisymm _ Set.inter_subset_left
            intro z hzY
            rcases hE' ▸ hYE' hzY with hz0 | hzL'
            · exact ⟨hzY, hz0⟩
            · have : z ∈ Y ∩ {r | r ∈ L'} := ⟨hzY, hzL'⟩
              rw [hYL'_emp] at this; exact this.elim
          have hYp : Y ∈ ℋ p := hYeqF ▸ hFH
          have hYrk' : rk M' Y = rank M' - 1 := hcut_p.mem_rk Y hYp
          have hFrk : rk M₀ (X ∩ M₀.E) = rank M₀ - 1 := hcut_p0.mem_rk _ hFH
          rw [if_neg (by rw [hYrk', hrk']; omega), if_pos ⟨hYrk', Y, hYp, Set.Subset.rfl⟩,
              if_neg (by omega), hrk']
      · have hXE' : X ⊆ M'.E := fun x hx => by
          rcases hspec.1 hx with h0 | hL
          · rw [hE']; exact Or.inl h0
          · rcases List.mem_cons.1 hL with rfl | hL'
            · exact absurd hx hpX
            · rw [hE']; exact Or.inr hL'
        have hS_same : X ∩ {q | q ∈ p :: L'} = X ∩ {q | q ∈ L'} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (fun heq => hpX (heq ▸ hx))⟩,
                 fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
        have hXne' : X ≠ M'.E := by
          intro heq
          have hF0 : X ∩ M₀.E = M₀.E := by
            rw [heq, hE']; exact Set.inter_eq_right.2 Set.subset_union_left
          have hr0 : rk M₀ (X ∩ M₀.E) = rank M₀ := by rw [hF0, rk_ground]
          rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, _, hFH⟩
          · omega
          · have := h2.2.2.1; omega
          · have := (hdata.cuts q hqL).mem_rk _ hFH; omega
        have hspec' : SeqAbsorbFlat M₀ L' ℋ X := by
          refine ⟨hE' ▸ hXE', hE' ▸ hXne', ?_⟩
          rcases hspec.2.2 with h1 | h2 | ⟨q, hqL, hSq, hFH⟩
          · left; rw [← hS_same]
            exact ⟨h1.1, h1.2.1, h1.2.2.1, fun ⟨hFrk, q, hqL', hSq, H, hHq, hFH⟩ =>
              h1.2.2.2 ⟨hFrk, q, List.mem_cons_of_mem p hqL', hSq, H, hHq, hFH⟩⟩
          · right; left; rw [← hS_same]
            exact ⟨h2.1, h2.2.1, h2.2.2.1, fun q hqL' => h2.2.2.2 q (List.mem_cons_of_mem p hqL')⟩
          · right; right; rw [← hS_same]
            rcases List.mem_cons.1 hqL with rfl | hqL'
            · have : q ∈ X ∩ {r | r ∈ q :: L'} := by rw [hSq]; exact rfl
              exact absurd this.1 hpX
            · exact ⟨q, hqL', hSq, hFH⟩
        rw [crapoExtend_rk_of_subset_E hcut_p hr' hp_not_E' hXE', hflatrk' X hspec', hS_same]
    ⟨M, hE_eq, hM_fin, hM_rk, hM_subrk, hM_simp, hM_flat, hM_flatrk⟩

/-- The sequentially absorbed Mathlib `Matroid` `M_m` of Lemma 2.1. -/
noncomputable def seqAbsorb (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α))
    (hdata : SeqAbsorbData M₀ L ℋ) : Matroid α :=
  (seqAbsorbWithSpec M₀ L ℋ hdata).1

instance seqAbsorb_finite (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α))
    (hdata : SeqAbsorbData M₀ L ℋ) : (seqAbsorb M₀ L ℋ hdata).Finite :=
  (seqAbsorbWithSpec M₀ L ℋ hdata).2.2.1

lemma seqAbsorb_E (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α))
    (hdata : SeqAbsorbData M₀ L ℋ) :
    (seqAbsorb M₀ L ℋ hdata).E = M₀.E ∪ {p | p ∈ L} :=
  (seqAbsorbWithSpec M₀ L ℋ hdata).2.1

lemma seqAbsorb_rank (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α))
    (hdata : SeqAbsorbData M₀ L ℋ) :
    rank (seqAbsorb M₀ L ℋ hdata) = rank M₀ :=
  (seqAbsorbWithSpec M₀ L ℋ hdata).2.2.2.1

lemma seqAbsorb_isSimple (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α))
    (hdata : SeqAbsorbData M₀ L ℋ) (hsimp : IsSimple M₀) :
    IsSimple (seqAbsorb M₀ L ℋ hdata) :=
  (seqAbsorbWithSpec M₀ L ℋ hdata).2.2.2.2.2.1 hsimp

/-- **Lemma 2.1 (Exact Flat Classification of Sequential Absorption):** -/
theorem seqAbsorb_isFlat_iff (M₀ : Matroid α) [M₀.Finite] (L : List α) (ℋ : α → Set (Set α))
    (hdata : SeqAbsorbData M₀ L ℋ) {X : Set α}
    (hXE : X ⊆ (seqAbsorb M₀ L ℋ hdata).E) (hXne : X ≠ (seqAbsorb M₀ L ℋ hdata).E) :
    (seqAbsorb M₀ L ℋ hdata).IsFlat X ↔ SeqAbsorbFlat M₀ L ℋ X :=
  (seqAbsorbWithSpec M₀ L ℋ hdata).2.2.2.2.2.2.1 X hXE hXne

end SequentialAbsorption

/-! ### Multichain Counting, Binomial Inversion, and Exact Absorption Formulas (Eqs. (1)–(2)) -/

section Multichains

variable {α : Type*}

/-- A `t`-multichain `\hat{0} ≤ X_1 ≤ ... ≤ X_t < \hat{1}` in `L(M) \setminus \{\hat{1}\}`. -/
def ProperMultichain (M : Matroid α) (t : ℕ) : Type _ :=
  { c : Fin t → { F : Flat M // F < Flat.top M } // Monotone c }

instance (M : Matroid α) [M.Finite] (t : ℕ) : Finite (ProperMultichain M t) := Subtype.finite

/-- `A_M(t)`: the number of `t`-multichains in `L(M) \setminus \{\hat{1}\}` (`A_M(0) = 1`). -/
noncomputable def multichainCount (M : Matroid α) (t : ℕ) : ℕ :=
  Nat.card (ProperMultichain M t)

/-- Number of `t`-multichains in `L(M)` ending at a fixed flat `F` (`t ≥ 1`). -/
noncomputable def multichainsEndingAt (M : Matroid α) (F : Flat M) (t : ℕ) : ℕ :=
  if ht : t = 0 then 0
  else Nat.card { c : Fin t → Flat M // Monotone c ∧ c ⟨t - 1, by omega⟩ = F }

/-- Number of `t`-multichains in `L(M)` ending at a flat of rank `d`. -/
noncomputable def multichainsAtRank (M : Matroid α) (d t : ℕ) : ℕ :=
  if ht : t = 0 then (if d = 0 then 1 else 0)
  else Nat.card { c : Fin t → Flat M // Monotone c ∧ rk M (c ⟨t - 1, by omega⟩).1 = d }

/-- Number of `t`-multichains inside `[\hat{0}, H]_{L(M)}` ending at a flat of rank `d`. -/
noncomputable def multichainsInHyperplaneAtRank (M : Matroid α) (H : Flat M) (d t : ℕ) : ℕ :=
  if ht : t = 0 then (if d = 0 then 1 else 0)
  else Nat.card { c : Fin t → Flat M // Monotone c ∧ c ⟨t - 1, by omega⟩ ≤ H ∧
    rk M (c ⟨t - 1, by omega⟩).1 = d }

/-- Exact absorbed-hyperplane multichain recursion `B_H^{abs}(t)` of Eq. (1). -/
noncomputable def BAbs (M : Matroid α) (H : Flat M) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | t + 2 =>
      BAbs M H (t + 1)
      + (∑ d ∈ Finset.range (rank M - 1), multichainsInHyperplaneAtRank M H d (t + 1))
      + (t + 1) * (∑ d ∈ Finset.range (rank M - 2), multichainsInHyperplaneAtRank M H d (t + 1))

/-- Universal decomposition `A_M(t) = ∑_{j=0}^t C(t, j) c_j(\bar{L})` for every finite matroid `M`. -/
theorem multichainCount_eq_sum_choose_properChainCount (M : Matroid α) [M.Finite]
    (hr : 1 ≤ rank M) (t : ℕ) :
    multichainCount M t = ∑ j ∈ Finset.range (t + 1), Nat.choose t j * properChainCount M j := by
  classical
  let _ : Fintype (ProperMultichain M t) := Fintype.ofFinite _
  let _ (j : ℕ) : Fintype (ProperChain M j) := Fintype.ofFinite _
  unfold multichainCount properChainCount
  simp only [Nat.card_eq_fintype_card]
  let botLT : { F : Flat M // F < Flat.top M } :=
    ⟨Flat.bot M, lt_of_le_of_ne (Flat.bot_le (Flat.top M)) (fun heq => by
      have h0 : rk M (Flat.bot M).1 = 0 := by simp [Flat.bot]
      have h1 : rk M (Flat.top M).1 = rank M := by simp [Flat.top]
      rw [heq] at h0; omega)⟩
  let jumpSet (c : ProperMultichain M t) : Finset (Fin t) :=
    Finset.univ.filter (fun i : Fin t =>
      c.1 i ≠ botLT ∧ ∀ h : 0 < i.1, c.1 ⟨i.1 - 1, by omega⟩ < c.1 i)
  let toProper (F : { F : Flat M // F < Flat.top M }) (hnb : F ≠ botLT) : ProperFlat M :=
    ⟨F.1.1, F.1.2,
      fun h0 => hnb (Subtype.ext (Flat.ext h0)),
      fun htop => F.2.ne (Flat.ext htop)⟩
  have hord_eq : ∀ {A B : Finset (Fin t)} (hAB : A = B) {k : ℕ} (h1 : k < A.card) (h2 : k < B.card),
      A.orderEmbOfFin rfl ⟨k, h1⟩ = B.orderEmbOfFin rfl ⟨k, h2⟩ := by
    rintro A _ rfl k h1 h2; rfl
  let e : ProperMultichain M t ≃ Σ S : Finset (Fin t), ProperChain M S.card :=
    { toFun := fun c =>
        let S := jumpSet c
        let emb := S.orderEmbOfFin rfl
        ⟨S, ⟨fun k =>
          have hmem : emb k ∈ S := S.orderEmbOfFin_mem rfl k
          toProper (c.1 (emb k)) (Finset.mem_filter.1 hmem).2.1,
         fun a b hab => by
           have hlt : emb a < emb b := emb.strictMono hab
           have hb_mem := (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl b)).2.2
           have hpos : 0 < (emb b).1 := by
             have : (emb a).1 < (emb b).1 := hlt; omega
           have hle : emb a ≤ ⟨(emb b).1 - 1, by omega⟩ := by
             change (emb a).1 ≤ (emb b).1 - 1; have : (emb a).1 < (emb b).1 := hlt; omega
           change (c.1 (emb a)).1.1 ⊂ (c.1 (emb b)).1.1
           exact lt_of_le_of_lt (c.2 hle) (hb_mem hpos)⟩⟩
      invFun := fun ⟨S, p⟩ =>
        let cnt (i : Fin t) : ℕ := (S.filter (· ≤ i)).card
        have hcnt_le : ∀ i : Fin t, cnt i ≤ S.card := fun i => Finset.card_le_card (Finset.filter_subset _ _)
        have hcnt_mono : Monotone cnt := fun i j hij =>
          Finset.card_le_card (fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
            le_trans (Finset.mem_filter.1 hx).2 hij⟩)
        let f : Fin t → { F : Flat M // F < Flat.top M } := fun i =>
          if h0 : cnt i = 0 then botLT
          else
            let pf := p.1 ⟨cnt i - 1, by have := hcnt_le i; omega⟩
            ⟨pf.toFlat, lt_of_le_of_ne (Flat.le_top _) (fun heq => pf.2.2.2 (congrArg Subtype.val heq))⟩
        have hf_mono : Monotone f := by
          intro i j hij
          have hcm : cnt i ≤ cnt j := hcnt_mono hij
          dsimp only [f]
          split_ifs with hi hj
          · exact le_rfl
          · exact Flat.bot_le _
          · omega
          · exact p.2.monotone (show (⟨cnt i - 1, by have := hcnt_le i; omega⟩ : Fin S.card) ≤
              ⟨cnt j - 1, by have := hcnt_le j; omega⟩ by change cnt i - 1 ≤ cnt j - 1; omega)
        ⟨f, hf_mono⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i
        dsimp only
        set S := jumpSet c
        have hlast_eq : ∀ (j : Fin t),
            (if h0 : (S.filter (· ≤ j)).card = 0 then botLT
             else
               let pf := toProper (c.1 (S.orderEmbOfFin rfl ⟨(S.filter (· ≤ j)).card - 1,
                 by have := Finset.card_le_card (Finset.filter_subset (· ≤ j) S); omega⟩))
                 (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl _)).2.1
               ⟨pf.toFlat, lt_of_le_of_ne (Flat.le_top _) (fun heq => pf.2.2.2 (congrArg Subtype.val heq))⟩)
            = c.1 j := by
          intro ⟨j, hj⟩
          induction j with
          | zero =>
            by_cases h0bot : c.1 ⟨0, hj⟩ = botLT
            · have hemp : S.filter (· ≤ (⟨0, hj⟩ : Fin t)) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hxS hxle
                have hxv : x.1 ≤ 0 := hxle
                have hx0 : x = ⟨0, hj⟩ := Fin.ext (by dsimp only; omega)
                subst hx0
                exact (Finset.mem_filter.1 hxS).2.1 h0bot
              rw [dif_pos (by rw [hemp, Finset.card_empty]), h0bot]
            · have h0mem : (⟨0, hj⟩ : Fin t) ∈ S :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h0bot, fun h => absurd h (lt_irrefl 0)⟩
              have hfilt : S.filter (· ≤ (⟨0, hj⟩ : Fin t)) = {⟨0, hj⟩} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · intro ⟨_, hxle⟩; have hxv : x.1 ≤ 0 := hxle; exact Fin.ext (by dsimp only; omega)
                · rintro rfl; exact ⟨h0mem, le_rfl⟩
              have hcard1 : (S.filter (· ≤ (⟨0, hj⟩ : Fin t))).card = 1 := by
                rw [hfilt, Finset.card_singleton]
              have hScard_pos : 0 < S.card := Finset.card_pos.2 ⟨⟨0, hj⟩, h0mem⟩
              rw [dif_neg (by omega)]
              have hemb0 : S.orderEmbOfFin rfl ⟨(S.filter (· ≤ (⟨0, hj⟩ : Fin t))).card - 1,
                  by have := Finset.card_le_card (Finset.filter_subset (· ≤ (⟨0, hj⟩ : Fin t)) S); omega⟩ = ⟨0, hj⟩ := by
                have hle0 : (⟨0, hj⟩ : Fin t) ≤ S.orderEmbOfFin rfl ⟨0, hScard_pos⟩ :=
                  show 0 ≤ (S.orderEmbOfFin rfl ⟨0, hScard_pos⟩).1 from Nat.zero_le _
                have hge0 : S.orderEmbOfFin rfl ⟨0, hScard_pos⟩ ≤ ⟨0, hj⟩ := by
                  have hmem_coe : (⟨0, hj⟩ : Fin t) ∈ (S : Set (Fin t)) := h0mem
                  rw [← Finset.range_orderEmbOfFin S rfl] at hmem_coe
                  obtain ⟨k, hk⟩ := hmem_coe
                  calc S.orderEmbOfFin rfl ⟨0, hScard_pos⟩
                      ≤ S.orderEmbOfFin rfl k := (S.orderEmbOfFin rfl).monotone (show (0 : ℕ) ≤ k.1 from Nat.zero_le _)
                    _ = ⟨0, hj⟩ := hk
                have heq0 : S.orderEmbOfFin rfl ⟨0, hScard_pos⟩ = ⟨0, hj⟩ := le_antisymm hge0 hle0
                convert heq0 using 2
                ext; dsimp only; omega
              apply Subtype.ext; apply Flat.ext
              dsimp only [toProper, ProperFlat.toFlat]
              rw [hemb0]
          | succ m ih =>
            have hprev := ih (by omega)
            by_cases hjump : c.1 ⟨m, by omega⟩ < c.1 ⟨m + 1, hj⟩
            · have hnb : c.1 ⟨m + 1, hj⟩ ≠ botLT := fun h => by
                rw [h] at hjump
                exact not_lt_of_ge (Flat.bot_le (c.1 ⟨m, by omega⟩).1) hjump
              have hmem : (⟨m + 1, hj⟩ : Fin t) ∈ S :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hnb, fun _ => by simpa using hjump⟩
              have hcard_pos : 0 < (S.filter (· ≤ (⟨m + 1, hj⟩ : Fin t))).card :=
                Finset.card_pos.2 ⟨⟨m + 1, hj⟩, Finset.mem_filter.2 ⟨hmem, le_rfl⟩⟩
              rw [dif_neg (by omega)]
              have hemb_eq : S.orderEmbOfFin rfl ⟨(S.filter (· ≤ (⟨m + 1, hj⟩ : Fin t))).card - 1,
                  by have := Finset.card_le_card (Finset.filter_subset (· ≤ (⟨m + 1, hj⟩ : Fin t)) S); omega⟩ =
                  ⟨m + 1, hj⟩ := by
                have hmem_coe : (⟨m + 1, hj⟩ : Fin t) ∈ (S : Set (Fin t)) := hmem
                rw [← Finset.range_orderEmbOfFin S rfl] at hmem_coe
                obtain ⟨k, hk⟩ := hmem_coe
                have hfk : S.filter (· ≤ (⟨m + 1, hj⟩ : Fin t)) =
                    (Finset.univ.filter (fun r : Fin S.card => r ≤ k)).image (S.orderEmbOfFin rfl) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                  constructor
                  · intro ⟨hxS, hxle⟩
                    have hx_coe : x ∈ (S : Set (Fin t)) := hxS
                    rw [← Finset.range_orderEmbOfFin S rfl] at hx_coe
                    obtain ⟨r, hr_eq⟩ := hx_coe
                    refine ⟨r, ?_, hr_eq⟩
                    rw [← (S.orderEmbOfFin rfl).le_iff_le, hr_eq, hk]
                    exact hxle
                  · rintro ⟨r, hrk, rfl⟩
                    refine ⟨S.orderEmbOfFin_mem rfl r, ?_⟩
                    rw [← hk]
                    exact (S.orderEmbOfFin rfl).monotone hrk
                have hck : (S.filter (· ≤ (⟨m + 1, hj⟩ : Fin t))).card = k.1 + 1 := by
                  rw [hfk, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
                  have hbi : Finset.univ.filter (fun r : Fin S.card => r ≤ k) =
                      (Finset.range (k.1 + 1)).attach.image (fun ⟨u, hu⟩ =>
                        (⟨u, by have := Finset.mem_range.1 hu; have := k.2; omega⟩ : Fin S.card)) := by
                    ext ⟨r, hr_lt⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                      Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
                    exact ⟨fun h => ⟨r, by change r ≤ k.1 at h; omega, rfl⟩,
                           fun ⟨u, hu, hur⟩ => by change r ≤ k.1; omega⟩
                  rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
                      Finset.card_attach, Finset.card_range]
                have hk_eq : (⟨(S.filter (· ≤ (⟨m + 1, hj⟩ : Fin t))).card - 1,
                    by have := Finset.card_le_card (Finset.filter_subset (· ≤ (⟨m + 1, hj⟩ : Fin t)) S); omega⟩ : Fin S.card) = k :=
                  Fin.ext (by dsimp only; omega)
                rw [hk_eq, hk]
              apply Subtype.ext; apply Flat.ext
              dsimp only [toProper, ProperFlat.toFlat]
              rw [hemb_eq]
            · have hle_m : c.1 ⟨m, by omega⟩ ≤ c.1 ⟨m + 1, hj⟩ :=
                c.2 (show (⟨m, by omega⟩ : Fin t) ≤ ⟨m + 1, hj⟩ from Nat.le_succ m)
              have heq_m : c.1 ⟨m + 1, hj⟩ = c.1 ⟨m, by omega⟩ := by
                by_contra hne
                exact hjump (lt_of_le_of_ne hle_m (Ne.symm hne))
              have hnotmem : (⟨m + 1, hj⟩ : Fin t) ∉ S := by
                intro hm
                have := (Finset.mem_filter.1 hm).2.2 (Nat.succ_pos m)
                exact hjump (by simpa using this)
              have hfilt_eq : S.filter (· ≤ (⟨m + 1, hj⟩ : Fin t)) = S.filter (· ≤ (⟨m, by omega⟩ : Fin t)) := by
                ext x; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hxS, hxle⟩
                  refine ⟨hxS, ?_⟩
                  have hxne : x ≠ ⟨m + 1, hj⟩ := fun h => hnotmem (h ▸ hxS)
                  change x.1 ≤ m
                  have : x.1 ≤ m + 1 := hxle
                  have : x.1 ≠ m + 1 := fun h => hxne (Fin.ext h)
                  omega
                · rintro ⟨hxS, hxle⟩
                  exact ⟨hxS, le_trans hxle (Nat.le_succ m)⟩
              rw [heq_m, ← hprev]
              simp only [hfilt_eq]
        exact hlast_eq i
      right_inv := fun ⟨S, p⟩ => by
        let cnt (i : Fin t) : ℕ := (S.filter (· ≤ i)).card
        have hcnt_le : ∀ i : Fin t, cnt i ≤ S.card := fun i => Finset.card_le_card (Finset.filter_subset _ _)
        have hcnt_emb : ∀ k : Fin S.card, cnt (S.orderEmbOfFin rfl k) = k.1 + 1 := by
          intro k
          dsimp only [cnt]
          have hfk : S.filter (· ≤ S.orderEmbOfFin rfl k) =
              (Finset.univ.filter (fun r : Fin S.card => r ≤ k)).image (S.orderEmbOfFin rfl) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hxS, hxle⟩
              have hx_coe : x ∈ (S : Set (Fin t)) := hxS
              rw [← Finset.range_orderEmbOfFin S rfl] at hx_coe
              obtain ⟨r, hr_eq⟩ := hx_coe
              refine ⟨r, ?_, hr_eq⟩
              rwa [← (S.orderEmbOfFin rfl).le_iff_le, hr_eq]
            · rintro ⟨r, hrk, rfl⟩
              exact ⟨S.orderEmbOfFin_mem rfl r, (S.orderEmbOfFin rfl).monotone hrk⟩
          rw [hfk, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
          have hbi : Finset.univ.filter (fun r : Fin S.card => r ≤ k) =
              (Finset.range (k.1 + 1)).attach.image (fun ⟨u, hu⟩ =>
                (⟨u, by have := Finset.mem_range.1 hu; have := k.2; omega⟩ : Fin S.card)) := by
            ext ⟨r, hr_lt⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨r, by change r ≤ k.1 at h; omega, rfl⟩,
                   fun ⟨u, hu, hur⟩ => by change r ≤ k.1; omega⟩
          rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
        have hcnt_step : ∀ (i : Fin t) (hi : 0 < i.1),
            cnt i = cnt ⟨i.1 - 1, by omega⟩ + if i ∈ S then 1 else 0 := by
          intro i hi
          dsimp only [cnt]
          by_cases hiS : i ∈ S
          · rw [if_pos hiS]
            have heq : S.filter (· ≤ i) = insert i (S.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin t))) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hxS, hxle⟩
                by_cases hxi : x = i
                · exact Or.inl hxi
                · right; refine ⟨hxS, ?_⟩
                  change x.1 ≤ i.1 - 1
                  have : x.1 ≤ i.1 := hxle
                  have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h)
                  omega
              · rintro (rfl | ⟨hxS, hxle⟩)
                · exact ⟨hiS, le_rfl⟩
                · exact ⟨hxS, le_trans hxle (by change i.1 - 1 ≤ i.1; omega)⟩
            have hnot : i ∉ S.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin t)) := by
              simp only [Finset.mem_filter, not_and]; intro _ hle
              change i.1 ≤ i.1 - 1 at hle; omega
            rw [heq, Finset.card_insert_of_notMem hnot]
          · rw [if_neg hiS, add_zero]
            congr 1; ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxS, hxle⟩
              have hxne : x ≠ i := fun h => hiS (h ▸ hxS)
              refine ⟨hxS, ?_⟩
              change x.1 ≤ i.1 - 1
              have : x.1 ≤ i.1 := hxle
              have : x.1 ≠ i.1 := fun h => hxne (Fin.ext h)
              omega
            · rintro ⟨hxS, hxle⟩
              exact ⟨hxS, le_trans hxle (by change i.1 - 1 ≤ i.1; omega)⟩
        let f : Fin t → { F : Flat M // F < Flat.top M } := fun i =>
          if h0 : cnt i = 0 then botLT
          else
            let pf := p.1 ⟨cnt i - 1, by have := hcnt_le i; omega⟩
            ⟨pf.toFlat, lt_of_le_of_ne (Flat.le_top _) (fun heq => pf.2.2.2 (congrArg Subtype.val heq))⟩
        have hf_mono : Monotone f := by
          intro i j hij
          have hcm : cnt i ≤ cnt j := Finset.card_le_card (fun x hx =>
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, le_trans (Finset.mem_filter.1 hx).2 hij⟩)
          dsimp only [f]
          split_ifs with hi hj
          · exact le_rfl
          · exact Flat.bot_le _
          · omega
          · exact p.2.monotone (show (⟨cnt i - 1, by have := hcnt_le i; omega⟩ : Fin S.card) ≤
              ⟨cnt j - 1, by have := hcnt_le j; omega⟩ by change cnt i - 1 ≤ cnt j - 1; omega)
        have hS_eq : jumpSet ⟨f, hf_mono⟩ = S := by
          ext i
          simp only [jumpSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hnb, hlt⟩
            by_contra hiS
            by_cases hi0 : i.1 = 0
            · have hc0 : cnt i = 0 := by
                dsimp only [cnt]
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro x hxS hxle
                have hxi : x = i := Fin.ext (by change x.1 ≤ i.1 at hxle; omega)
                exact hiS (hxi ▸ hxS)
              dsimp only [f] at hnb
              rw [dif_pos hc0] at hnb
              exact hnb rfl
            · have hstep := hcnt_step i (by omega)
              rw [if_neg hiS, add_zero] at hstep
              have hlt' := hlt (by omega)
              have heq_f : f ⟨i.1 - 1, by omega⟩ = f i := by
                dsimp only [f]; simp only [hstep]
              exact (lt_irrefl _) (heq_f ▸ hlt')
          · intro hiS
            have hpos : 0 < cnt i := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hiS, le_rfl⟩⟩
            refine ⟨?_, ?_⟩
            · dsimp only [f]
              rw [dif_neg (by omega)]
              intro heq
              exact (p.1 ⟨cnt i - 1, by have := hcnt_le i; omega⟩).2.2.1 (congrArg (fun q => q.1.1) heq)
            · intro hi_pos
              have hstep := hcnt_step i hi_pos
              rw [if_pos hiS] at hstep
              dsimp only [f]
              by_cases hcprev : cnt ⟨i.1 - 1, by omega⟩ = 0
              · rw [dif_pos hcprev, dif_neg (by omega : cnt i ≠ 0)]
                exact lt_of_le_of_ne (Flat.bot_le _) (fun heq =>
                  (p.1 ⟨cnt i - 1, by have := hcnt_le i; omega⟩).2.2.1 (congrArg (fun q => q.1.1) heq).symm)
              · rw [dif_neg hcprev, dif_neg (by omega : cnt i ≠ 0)]
                exact p.2 (show (⟨cnt ⟨i.1 - 1, by omega⟩ - 1, by have := hcnt_le ⟨i.1 - 1, by omega⟩; omega⟩ : Fin S.card) <
                  ⟨cnt i - 1, by have := hcnt_le i; omega⟩ by change cnt ⟨i.1 - 1, by omega⟩ - 1 < cnt i - 1; omega)
        have hsig_ext : ∀ {S₁ S₂ : Finset (Fin t)} {p₁ : ProperChain M S₁.card} {p₂ : ProperChain M S₂.card},
            S₁ = S₂ →
            (∀ (k : ℕ) (hk₁ : k < S₁.card) (hk₂ : k < S₂.card), (p₁.1 ⟨k, hk₁⟩).1 = (p₂.1 ⟨k, hk₂⟩).1) →
            (⟨S₁, p₁⟩ : Σ S : Finset (Fin t), ProperChain M S.card) = ⟨S₂, p₂⟩ := by
          intro S₁ S₂ p₁ p₂ hS hp
          subst hS
          congr 1
          apply Subtype.ext; funext ⟨k, hk⟩
          exact ProperFlat.ext (hp k hk hk)
        dsimp only
        refine hsig_ext hS_eq (fun k hk₁ hk₂ => ?_)
        have hemb_eq : (jumpSet ⟨f, hf_mono⟩).orderEmbOfFin rfl ⟨k, hk₁⟩ = S.orderEmbOfFin rfl ⟨k, hk₂⟩ :=
          hord_eq hS_eq hk₁ hk₂
        dsimp only [toProper]
        rw [hemb_eq]
        have hck : cnt (S.orderEmbOfFin rfl ⟨k, hk₂⟩) = k + 1 := hcnt_emb ⟨k, hk₂⟩
        change (if h0 : cnt (S.orderEmbOfFin rfl ⟨k, hk₂⟩) = 0 then botLT
          else
            let pf := p.1 ⟨cnt (S.orderEmbOfFin rfl ⟨k, hk₂⟩) - 1,
              by have := hcnt_le (S.orderEmbOfFin rfl ⟨k, hk₂⟩); omega⟩
            ⟨pf.toFlat, lt_of_le_of_ne (Flat.le_top _) (fun heq => pf.2.2.2 (congrArg Subtype.val heq))⟩).1.1 =
          (p.1 ⟨k, hk₂⟩).1
        rw [dif_neg (by omega)]
        dsimp only [ProperFlat.toFlat]
        have hidx : (⟨cnt (S.orderEmbOfFin rfl ⟨k, hk₂⟩) - 1,
            by have := hcnt_le (S.orderEmbOfFin rfl ⟨k, hk₂⟩); omega⟩ : Fin S.card) = ⟨k, hk₂⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hgroup : ∑ S : Finset (Fin t), Fintype.card (ProperChain M S.card) =
      ∑ j ∈ Finset.range (t + 1),
        ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin t) => S.card = j), Fintype.card (ProperChain M j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (t + 1))
        (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro S hS
    rw [(Finset.mem_filter.1 hS).2]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, smul_eq_mul]
  congr 1
  have hpow : Finset.univ.filter (fun S : Finset (Fin t) => S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin t)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Universal binomial inversion: for every finite matroid `M` of rank `≥ 1`,
`c_k(\bar{L}) = ∑_{t=0}^k (-1)^{k - t} C(k, t) A_M(t)`. -/
theorem properChainCount_eq_alternating_multichainCount (M : Matroid α) [M.Finite]
    (hr : 1 ≤ rank M) (k : ℕ) :
    (properChainCount M k : ℤ) =
      ∑ t ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * (multichainCount M t : ℤ) := by
  simp_rw [multichainCount_eq_sum_choose_properChainCount M hr, Nat.cast_sum, Nat.cast_mul,
    Finset.mul_sum]
  -- Swap sum over `t ≤ k` and `j ≤ t`
  have hswap :
      (∑ t ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * ((Nat.choose t j : ℤ) * (properChainCount M j : ℤ))) =
      ∑ j ∈ Finset.range (k + 1),
        (∑ t ∈ Finset.Icc j k,
          (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * (Nat.choose t j : ℤ)) * (properChainCount M j : ℤ) := by
    have h1 : ∀ t ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * ((Nat.choose t j : ℤ) * (properChainCount M j : ℤ))) =
        ∑ j ∈ Finset.range (k + 1),
          if j ≤ t then (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * (Nat.choose t j : ℤ) * (properChainCount M j : ℤ)
          else 0 := by
      intro t ht
      have htk : t ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (k + 1)).filter (· ≤ t) = Finset.range (t + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hfilt : (Finset.range (k + 1)).filter (fun t => j ≤ t) = Finset.Icc j k := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
  rw [hswap]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hjk
    have hzero : ∑ t ∈ Finset.Icc j k,
        (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) * (Nat.choose t j : ℤ) = 0 := by
      have hre : Finset.Icc j k = (Finset.range (k - j + 1)).image (fun u => j + u) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨t - j, by omega, by omega⟩, fun ⟨u, hu, hut⟩ => by omega⟩
      rw [hre, Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
      have hterm : ∀ u ∈ Finset.range (k - j + 1),
          (-1 : ℤ) ^ (k - (j + u)) * (Nat.choose k (j + u) : ℤ) * (Nat.choose (j + u) j : ℤ) =
          (Nat.choose k j : ℤ) * ((-1 : ℤ) ^ (k - j) * ((-1 : ℤ) ^ u * (Nat.choose (k - j) u : ℤ))) := by
        intro u hu
        have hu_le : u ≤ k - j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
        have hch : Nat.choose k (j + u) * Nat.choose (j + u) j = Nat.choose k j * Nat.choose (k - j) u := by
          have h2 := Nat.choose_mul (n := k) (k := j + u) (s := j) (by omega)
          rw [show j + u - j = u by omega] at h2
          exact h2
        have hsign : (-1 : ℤ) ^ (k - (j + u)) = (-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ u := by
          have hsum : (k - (j + u)) + u = k - j := by omega
          have h1 : (-1 : ℤ) ^ (k - (j + u)) * (-1 : ℤ) ^ u = (-1 : ℤ) ^ (k - j) := by
            rw [← pow_add, hsum]
          have hsq : (-1 : ℤ) ^ u * (-1 : ℤ) ^ u = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℤ) ^ (k - (j + u))
              = (-1 : ℤ) ^ (k - (j + u)) * ((-1 : ℤ) ^ u * (-1 : ℤ) ^ u) := by rw [hsq, mul_one]
            _ = ((-1 : ℤ) ^ (k - (j + u)) * (-1 : ℤ) ^ u) * (-1 : ℤ) ^ u := by ring
            _ = (-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ u := by rw [h1]
        have hchz : (Nat.choose k (j + u) : ℤ) * (Nat.choose (j + u) j : ℤ) =
            (Nat.choose k j : ℤ) * (Nat.choose (k - j) u : ℤ) := by exact_mod_cast hch
        calc (-1 : ℤ) ^ (k - (j + u)) * (Nat.choose k (j + u) : ℤ) * (Nat.choose (j + u) j : ℤ)
            = (-1 : ℤ) ^ (k - (j + u)) * ((Nat.choose k (j + u) : ℤ) * (Nat.choose (j + u) j : ℤ)) := by ring
          _ = ((-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ u) * ((Nat.choose k j : ℤ) * (Nat.choose (k - j) u : ℤ)) := by
              rw [hsign, hchz]
          _ = (Nat.choose k j : ℤ) * ((-1 : ℤ) ^ (k - j) * ((-1 : ℤ) ^ u * (Nat.choose (k - j) u : ℤ))) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
      have halt := Int.alternating_sum_range_choose_of_ne (n := k - j) (by omega)
      simp only [halt, mul_zero]
    rw [hzero, zero_mul]
  · intro hk'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hk'

/-- Number of `t`-multichains in the Boolean lattice `2^S` (`S : Finset α`) ending at `S` is `t ^ S.card`. -/
lemma card_boolean_multichains_ending_at {S : Finset α} {t : ℕ} (ht : 1 ≤ t) :
    Nat.card { c : Fin t → Finset α // Monotone c ∧ c ⟨t - 1, by omega⟩ = S } = t ^ S.card := by
  classical
  let T := { c : Fin t → Finset α // Monotone c ∧ c ⟨t - 1, by omega⟩ = S }
  have hsub : ∀ c : T, ∀ i : Fin t, c.1 i ⊆ S := fun c i =>
    le_trans (c.2.1 (show i ≤ ⟨t - 1, by omega⟩ by change i.1 ≤ t - 1; have := i.2; omega)) c.2.2.le
  let e : T ≃ (S → Fin t) :=
    { toFun := fun c x =>
        have hex : ∃ i : Fin t, x.1 ∈ c.1 i := ⟨⟨t - 1, by omega⟩, by rw [c.2.2]; exact x.2⟩
        let Sx := Finset.univ.filter (fun i : Fin t => x.1 ∈ c.1 i)
        Sx.min' (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
      invFun := fun f =>
        ⟨fun i => S.attach.filter (fun x => f x ≤ i) |>.map ⟨Subtype.val, Subtype.val_injective⟩,
         ⟨fun i j hij x hx => by
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
              Function.Embedding.coeFn_mk] at hx ⊢
            obtain ⟨y, hy, rfl⟩ := hx
            exact ⟨y, le_trans hy hij, rfl⟩,
          by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
              Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, by
              change (f ⟨x, hx⟩).1 ≤ t - 1; have := (f ⟨x, hx⟩).2; omega, rfl⟩⟩⟩⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i; ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨y, hy⟩, hle, rfl⟩
          let Sy := Finset.univ.filter (fun j : Fin t => y ∈ c.1 j)
          have hSy : Sy.Nonempty := ⟨⟨t - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [c.2.2]; exact hy⟩⟩
          have hmem : y ∈ c.1 (Sy.min' hSy) := (Finset.mem_filter.1 (Finset.min'_mem Sy hSy)).2
          exact c.2.1 hle hmem
        · intro hx
          refine ⟨⟨x, hsub c i hx⟩, ?_, rfl⟩
          exact Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
      right_inv := fun f => by
        funext x
        let Sx : Finset (Fin t) := Finset.univ.filter (fun i : Fin t =>
          x.1 ∈ (S.attach.filter (fun y => f y ≤ i)).map ⟨Subtype.val, Subtype.val_injective⟩)
        have hfx : f x ∈ Sx := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨x, le_rfl, rfl⟩⟩
        have hSx : Sx.Nonempty := ⟨f x, hfx⟩
        apply le_antisymm
        · exact Finset.min'_le Sx (f x) hfx
        · have hmem := (Finset.mem_filter.1 (Finset.min'_mem Sx hSx)).2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk] at hmem
          obtain ⟨y, hy, hyx⟩ := hmem
          have : y = x := Subtype.ext hyx
          subst this; exact hy }
  let _ : Fintype T := Fintype.ofEquiv _ e.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- **Unconditional Multichain Absorption Identity (Eq. (1)):**
For any valid sequential hyperplane absorption `M = seqAbsorb M₀ L ℋ` (`M₀` finite, `rank M₀ ≥ 3`)
and every `t ≥ 1`:
`A_M(t) + ∑_{H ∈ ℋ_all} N_H(r - 2, t) * t = ∑_{d=0}^{r-2} ∑_{s=0}^{r-1-d} N_0(d, t) C(m, s) t^s
  + ∑_{H ∈ 𝒰} N_H(r - 1, t) + ∑_{H ∈ ℋ_all} B_H^{abs}(t)`
(stated subtraction-free in `ℕ` for maximum generality and cleanliness). -/
theorem seqAbsorb_multichainCount_eq (M₀ : Matroid α) [M₀.Finite] [Fintype (Flat M₀)]
    (L : List α) (ℋ : α → Set (Set α)) (hdata : SeqAbsorbData M₀ L ℋ)
    {t : ℕ} (ht : 1 ≤ t) :
    let M := seqAbsorb M₀ L ℋ hdata
    let r := rank M₀
    let m := L.length
    let absorbed := Finset.univ.filter (fun H : Flat M₀ => ∃ p ∈ L, H.1 ∈ ℋ p)
    let unabsorbed := Finset.univ.filter (fun H : Flat M₀ => rk M₀ H.1 = r - 1 ∧ ∀ p ∈ L, H.1 ∉ ℋ p)
    multichainCount M t
      + (∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 2) t * t) =
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          multichainsAtRank M₀ d t * Nat.choose m s * t ^ s)
      + (∑ H ∈ unabsorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t)
      + (∑ H ∈ absorbed, BAbs M₀ H t) := by
  classical
  intro M r m absorbed unabsorbed
  let _ : Fintype (Flat M) := Fintype.ofFinite _
  let _ : Fintype (ProperMultichain M t) := Fintype.ofFinite _
  let _ : Fintype { F : Flat M // F < Flat.top M } := Fintype.ofFinite _
  have hE : M.E = M₀.E ∪ {p | p ∈ L} := seqAbsorb_E M₀ L ℋ hdata
  have hr3 : 3 ≤ r := hdata.rank_ge_three
  have hflat : ∀ X, X ⊆ M.E → X ≠ M.E → (M.IsFlat X ↔ SeqAbsorbFlat M₀ L ℋ X) :=
    fun X h1 h2 => seqAbsorb_isFlat_iff M₀ L ℋ hdata h1 h2
  -- Partition `ProperMultichain M t` by the top flat `X_t < Flat.top M`
  have htop_part : multichainCount M t =
      ∑ X : { F : Flat M // F < Flat.top M }, multichainsEndingAt M X.1 t := by
    unfold multichainCount multichainsEndingAt
    simp only [dif_neg (by omega : t ≠ 0)]
    let _ : ∀ X : { F : Flat M // F < Flat.top M },
        Fintype { c : Fin t → Flat M // Monotone c ∧ c ⟨t - 1, by omega⟩ = X.1 } :=
      fun _ => Fintype.ofFinite _
    simp_rw [Nat.card_eq_fintype_card]
    let e : ProperMultichain M t ≃
        Σ X : { F : Flat M // F < Flat.top M },
          { c : Fin t → Flat M // Monotone c ∧ c ⟨t - 1, by omega⟩ = X.1 } :=
      { toFun := fun c =>
          ⟨c.1 ⟨t - 1, by omega⟩,
           ⟨fun i => (c.1 i).1, fun _ _ h => c.2 h, rfl⟩⟩
        invFun := fun ⟨X, ⟨c, hmono, hlast⟩⟩ =>
          ⟨fun i => ⟨c i, lt_of_le_of_lt
            (by rw [← hlast]; exact hmono (show i ≤ ⟨t - 1, by omega⟩ by change i.1 ≤ t - 1; have := i.2; omega))
            X.2⟩, fun _ _ h => hmono h⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, hlast⟩⟩ => by dsimp only at hlast; subst hlast; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [htop_part]
  -- Partition `{ F : Flat M // F < Flat.top M }` into Types I, II, III using Lemma 2.1
  let isT1 (X : { F : Flat M // F < Flat.top M }) : Prop :=
    rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2
  let isT2 (X : { F : Flat M // F < Flat.top M }) : Prop :=
    rk M₀ (X.1.1 ∩ M₀.E) = r - 1 ∧ X.1.1 ∩ {p | p ∈ L} = ∅
  let isT3 (X : { F : Flat M // F < Flat.top M }) : Prop :=
    rk M₀ (X.1.1 ∩ M₀.E) = r - 1 ∧ X.1.1 ∩ {p | p ∈ L} ≠ ∅
  have hX_spec : ∀ X : { F : Flat M // F < Flat.top M }, SeqAbsorbFlat M₀ L ℋ X.1.1 :=
    fun X => (hflat X.1.1 X.1.2.subset_ground (fun heq => X.2.ne (Flat.ext heq))).1 X.1.2
  have hX_rk_le : ∀ X : { F : Flat M // F < Flat.top M }, rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 1 := by
    intro X
    rcases (hX_spec X).2.2 with h1 | h2 | ⟨p, hpL, _, hFH⟩
    · omega
    · omega
    · have := (hdata.cuts p hpL).mem_rk _ hFH; omega
  let U1 := Finset.univ.filter isT1
  let U2 := Finset.univ.filter isT2
  let U3 := Finset.univ.filter isT3
  have hU_part :
      (∑ X : { F : Flat M // F < Flat.top M }, multichainsEndingAt M X.1 t) =
      (∑ X ∈ U1, multichainsEndingAt M X.1 t) +
      (∑ X ∈ U2, multichainsEndingAt M X.1 t) +
      (∑ X ∈ U3, multichainsEndingAt M X.1 t) := by
    have hd12 : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]; intro X h1 h2
      simp only [U1, U2, Finset.mem_filter, isT1, isT2] at h1 h2; omega
    have hd13 : Disjoint U1 U3 := by
      rw [Finset.disjoint_left]; intro X h1 h3
      simp only [U1, U3, Finset.mem_filter, isT1, isT3] at h1 h3; omega
    have hd23 : Disjoint U2 U3 := by
      rw [Finset.disjoint_left]; intro X h2 h3
      simp only [U2, U3, Finset.mem_filter, isT2, isT3] at h2 h3; exact h3.2.2 h2.2.2
    have hunion : (U1 ∪ U2) ∪ U3 = Finset.univ := by
      ext X
      simp only [U1, U2, U3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true, isT1, isT2, isT3]
      have hle := hX_rk_le X
      by_cases h1 : rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : X.1.1 ∩ {p | p ∈ L} = ∅
        · exact Or.inl (Or.inr ⟨by omega, h2⟩)
        · exact Or.inr ⟨by omega, h2⟩
    rw [← Finset.sum_union hd12, ← Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd13, hd23⟩), hunion]
  rw [hU_part]
  -- Helper: multichains ending at any valid Type I flat `X = F ∪ S` equal `multichainsEndingAt M₀ F s * s ^ S.card`
  have hT1_ending : ∀ (s : ℕ), 1 ≤ s → ∀ (X : { F : Flat M // F < Flat.top M }), isT1 X →
      ∀ (F : Flat M₀) (S : Finset α),
        X.1.1 ∩ M₀.E = F.1 → X.1.1 ∩ {p | p ∈ L} = (S : Set α) →
        multichainsEndingAt M X.1 s = multichainsEndingAt M₀ F s * s ^ S.card := by
    intro s hs X hT1 F S hF_eq hS_eq
    unfold multichainsEndingAt
    rw [dif_neg (by omega : s ≠ 0), dif_neg (by omega : s ≠ 0), ← card_boolean_multichains_ending_at (S := S) hs]
    let A1 := { c : Fin s → Flat M // Monotone c ∧ c ⟨s - 1, by omega⟩ = X.1 }
    let A2 := { c : Fin s → Flat M₀ // Monotone c ∧ c ⟨s - 1, by omega⟩ = F }
    let A3 := { c : Fin s → Finset α // Monotone c ∧ c ⟨s - 1, by omega⟩ = S }
    have hA3_fin : Finite A3 := Finite.of_injective
      (fun (c : A3) => (fun i => (⟨c.1 i, Finset.mem_powerset.2
        (le_trans (c.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) c.2.2.le)⟩ : S.powerset)))
      (fun c₁ c₂ h => Subtype.ext (funext fun i => congrArg (fun f => (f i).1) h))
    let _ : Fintype A1 := Fintype.ofFinite _
    let _ : Fintype A2 := Fintype.ofFinite _
    let _ : Fintype A3 := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card, ← Fintype.card_prod]
    have hX_union : X.1.1 = F.1 ∪ (S : Set α) := by
      rw [← hF_eq, ← hS_eq, ← Set.inter_union_distrib_left, ← hE]
      exact (Set.inter_eq_left.2 X.1.2.subset_ground).symm
    have hS_sub_L : (S : Set α) ⊆ {p | p ∈ L} := hS_eq ▸ Set.inter_subset_right
    have hspecX := hX_spec X
    have hX_t1 : M₀.IsFlat F.1 ∧ rk M₀ F.1 ≤ r - 2 ∧ rk M₀ F.1 + S.card ≤ r - 1 := by
      rcases hspecX.2.2 with h1 | h2 | ⟨p, hpL, _, hFH⟩
      · rw [hF_eq, hS_eq, Set.ncard_coe_finset] at h1; exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      · change rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 at hT1; omega
      · have := (hdata.cuts p hpL).mem_rk _ hFH; change rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 at hT1; omega
    have hsub_flat : ∀ (F' : Flat M₀) (S' : Finset α), F' ≤ F → S' ⊆ S →
        M.IsFlat (F'.1 ∪ (S' : Set α)) := by
      intro F' S' hF' hS'
      have hsubX : F'.1 ∪ (S' : Set α) ⊆ X.1.1 := by
        rw [hX_union]; exact Set.union_subset_union hF' (Finset.coe_subset.2 hS')
      have hsubE : F'.1 ∪ (S' : Set α) ⊆ M.E := hsubX.trans X.1.2.subset_ground
      have hneE : F'.1 ∪ (S' : Set α) ≠ M.E := fun heq =>
        X.2.ne (Flat.ext (Set.Subset.antisymm X.1.2.subset_ground (by change M.E ⊆ X.1.1; rw [← heq]; exact hsubX)))
      rw [hflat _ hsubE hneE]
      have hI0 : (F'.1 ∪ (S' : Set α)) ∩ M₀.E = F'.1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union, Finset.mem_coe]
        exact ⟨fun ⟨hx, hx0⟩ => hx.resolve_right (fun hxS' => hdata.disjoint_ground x (hS_sub_L (hS' hxS')) hx0),
               fun hxF' => ⟨Or.inl hxF', F'.2.subset_ground hxF'⟩⟩
      have hIL : (F'.1 ∪ (S' : Set α)) ∩ {p | p ∈ L} = (S' : Set α) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
        exact ⟨fun ⟨hx, hxL⟩ => hx.resolve_left (fun hxF' => hdata.disjoint_ground x hxL (F'.2.subset_ground hxF')),
               fun hxS' => ⟨Or.inr hxS', hS_sub_L (hS' hxS')⟩⟩
      refine ⟨hE ▸ hsubE, hE ▸ hneE, Or.inl ?_⟩
      rw [hI0, hIL, Set.ncard_coe_finset]
      have hF'rk : rk M₀ F'.1 ≤ rk M₀ F.1 := rk_mono M₀ hF'
      have hS'c : S'.card ≤ S.card := Finset.card_le_card hS'
      refine ⟨F'.2, by omega, by omega, ?_⟩
      rintro ⟨hF'eq, p, hpL, hS'p, H, hHp, hF'H⟩
      have hFeqF' : F' = F := Flat.ext (isFlat_eq_of_subset_of_rk_ge F'.2 F.2 hF' (by omega))
      have hS'1 : S'.card = 1 := by rw [← Set.ncard_coe_finset, hS'p, Set.ncard_singleton]
      have hSeqS' : S = S' := (Finset.eq_of_subset_of_card_le hS' (by omega)).symm
      rcases hspecX.2.2 with h1 | h2 | ⟨q, hqL, _, hqH⟩
      · rw [hF_eq, hS_eq, hSeqS', ← hFeqF'] at h1
        exact h1.2.2.2 ⟨hF'eq, p, hpL, hS'p, H, hHp, hF'H⟩
      · change rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 at hT1; omega
      · have := (hdata.cuts q hqL).mem_rk _ hqH; change rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 at hT1; omega
    let e : A1 ≃ A2 × A3 :=
      { toFun := fun c =>
          (⟨fun i =>
              have hci_le : c.1 i ≤ X.1 :=
                le_trans (c.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) c.2.2.le
              have hci_lt : c.1 i < Flat.top M := lt_of_le_of_lt hci_le X.2
              have hci_rk : rk M₀ ((c.1 i).1 ∩ M₀.E) ≤ r - 2 :=
                (rk_mono M₀ (Set.inter_subset_inter_left M₀.E hci_le)).trans hT1
              have hci_flat : M₀.IsFlat ((c.1 i).1 ∩ M₀.E) := by
                rcases (hX_spec ⟨c.1 i, hci_lt⟩).2.2 with h1 | h2 | ⟨p, hpL, _, hFH⟩
                · exact h1.1
                · dsimp only at h2; omega
                · have := (hdata.cuts p hpL).mem_rk _ hFH; dsimp only at this; omega
              ⟨(c.1 i).1 ∩ M₀.E, hci_flat⟩,
            ⟨fun i j hij => Set.inter_subset_inter_left M₀.E (c.2.1 hij),
             Flat.ext (by dsimp only; rw [c.2.2, hF_eq])⟩⟩,
           ⟨fun i => S.filter (fun p => p ∈ (c.1 i).1),
            ⟨fun i j hij x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, c.2.1 hij (Finset.mem_filter.1 hx).2⟩,
             by ext x; simp only [Finset.mem_filter, c.2.2, hX_union, Set.mem_union, Finset.mem_coe]
                exact ⟨fun h => h.1, fun hx => ⟨hx, Or.inr hx⟩⟩⟩⟩)
        invFun := fun ⟨cF, cS⟩ =>
          ⟨fun i =>
            have hFi : cF.1 i ≤ F :=
              le_trans (cF.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) cF.2.2.le
            have hSi : cS.1 i ⊆ S :=
              le_trans (cS.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) cS.2.2.le
            ⟨(cF.1 i).1 ∪ (cS.1 i : Set α), hsub_flat (cF.1 i) (cS.1 i) hFi hSi⟩,
           ⟨fun i j hij => Set.union_subset_union (cF.2.1 hij) (Finset.coe_subset.2 (cS.2.1 hij)),
            Flat.ext (by dsimp only; rw [cF.2.2, cS.2.2, ← hX_union])⟩⟩
        left_inv := fun c => by
          apply Subtype.ext; funext i; apply Flat.ext
          dsimp only
          have hci_le : (c.1 i).1 ⊆ X.1.1 :=
            le_trans (c.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) c.2.2.le
          ext x
          simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨_, hx⟩) <;> exact hx
          · intro hx
            rcases hX_union ▸ hci_le hx with hxF | hxS
            · exact Or.inl ⟨hx, F.2.subset_ground hxF⟩
            · exact Or.inr ⟨hxS, hx⟩
        right_inv := fun ⟨cF, cS⟩ => by
          apply Prod.ext
          · apply Subtype.ext; funext i; apply Flat.ext
            dsimp only
            have hSi : cS.1 i ⊆ S :=
              le_trans (cS.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) cS.2.2.le
            ext x; simp only [Set.mem_inter_iff, Set.mem_union, Finset.mem_coe]
            exact ⟨fun ⟨hx, hx0⟩ => hx.resolve_right (fun hxS => hdata.disjoint_ground x (hS_sub_L (hSi hxS)) hx0),
                   fun hx => ⟨Or.inl hx, (cF.1 i).2.subset_ground hx⟩⟩
          · apply Subtype.ext; funext i; ext x
            dsimp only
            have hSi : cS.1 i ⊆ S :=
              le_trans (cS.2.1 (show i ≤ ⟨s - 1, by omega⟩ by change i.1 ≤ s - 1; have := i.2; omega)) cS.2.2.le
            simp only [Finset.mem_filter, Set.mem_union, Finset.mem_coe]
            exact ⟨fun ⟨hxS, hx⟩ => hx.resolve_left (fun hxF => hdata.disjoint_ground x (hS_sub_L hxS) ((cF.1 i).2.subset_ground hxF)),
                   fun hx => ⟨hSi hx, Or.inr hx⟩⟩ }
    exact Fintype.card_congr e
  -- Piece 2: `U2` bijects with `unabsorbed`
  have hPiece2 : (∑ X ∈ U2, multichainsEndingAt M X.1 t) =
      ∑ H ∈ unabsorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t := by
    refine Finset.sum_bij (fun X hX =>
        have hspec := hX_spec X
        have hT2 := (Finset.mem_filter.1 hX).2
        have hFflat : M₀.IsFlat (X.1.1 ∩ M₀.E) := by
          rcases hspec.2.2 with h1 | h2 | ⟨p, hpL, hSp, _⟩
          · omega
          · exact h2.2.1
          · rw [hT2.2] at hSp; exact absurd hSp.symm (Set.singleton_ne_empty p)
        (⟨X.1.1 ∩ M₀.E, hFflat⟩ : Flat M₀)) ?_ ?_ ?_ ?_
    · intro X hX
      have hspec := hX_spec X
      have hT2 := (Finset.mem_filter.1 hX).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hT2.1, ?_⟩
      rcases hspec.2.2 with h1 | h2 | ⟨p, hpL, hSp, _⟩
      · omega
      · exact h2.2.2.2
      · rw [hT2.2] at hSp; exact absurd hSp.symm (Set.singleton_ne_empty p)
    · intro X₁ hX₁ X₂ hX₂ heq
      have h1 : X₁.1.1 ∩ M₀.E = X₂.1.1 ∩ M₀.E := congrArg Subtype.val heq
      have hS1 := (Finset.mem_filter.1 hX₁).2.2
      have hS2 := (Finset.mem_filter.1 hX₂).2.2
      have hEq1 : X₁.1.1 = X₁.1.1 ∩ M₀.E := by
        have := Set.inter_eq_left.2 X₁.1.2.subset_ground
        rw [hE, Set.inter_union_distrib_left, hS1, Set.union_empty] at this
        exact this.symm
      have hEq2 : X₂.1.1 = X₂.1.1 ∩ M₀.E := by
        have := Set.inter_eq_left.2 X₂.1.2.subset_ground
        rw [hE, Set.inter_union_distrib_left, hS2, Set.union_empty] at this
        exact this.symm
      exact Subtype.ext (Flat.ext (by rw [hEq1, hEq2, h1]))
    · intro H hH
      have hH_rk := (Finset.mem_filter.1 hH).2.1
      have hH_no := (Finset.mem_filter.1 hH).2.2
      have hHE : H.1 ⊆ M.E := hE ▸ H.2.subset_ground.trans Set.subset_union_left
      have hHne : H.1 ≠ M.E := by
        intro heq
        have hr0 : rk M H.1 = rk M₀ H.1 := (seqAbsorbWithSpec M₀ L ℋ hdata).2.2.2.2.1 H.1 H.2.subset_ground
        rw [hH_rk] at hr0
        rw [heq, rk_ground, seqAbsorb_rank] at hr0; omega
      have hH_inter0 : H.1 ∩ M₀.E = H.1 := Set.inter_eq_left.2 H.2.subset_ground
      have hH_interL : H.1 ∩ {p | p ∈ L} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxH hxL; exact hdata.disjoint_ground x hxL (H.2.subset_ground hxH)
      have hHflatM : M.IsFlat H.1 := (hflat H.1 hHE hHne).2 ⟨hE ▸ hHE, hE ▸ hHne,
        Or.inr (Or.inl ⟨hH_interL, by rw [hH_inter0]; exact H.2, by rw [hH_inter0]; exact hH_rk,
          fun p hp => by rw [hH_inter0]; exact hH_no p hp⟩)⟩
      refine ⟨⟨⟨H.1, hHflatM⟩, lt_of_le_of_ne hHE (fun heq => hHne (congrArg Subtype.val heq))⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; rw [hH_inter0]; exact hH_rk, hH_interL⟩,
        Flat.ext hH_inter0⟩
    · intro X hX
      have hT2 := (Finset.mem_filter.1 hX).2
      have hEq : X.1.1 = X.1.1 ∩ M₀.E := by
        have := Set.inter_eq_left.2 X.1.2.subset_ground
        rw [hE, Set.inter_union_distrib_left, hT2.2, Set.union_empty] at this
        exact this.symm
      unfold multichainsEndingAt multichainsInHyperplaneAtRank
      rw [dif_neg (by omega : t ≠ 0), dif_neg (by omega : t ≠ 0)]
      let H0 : Flat M₀ := ⟨X.1.1 ∩ M₀.E, by
        rcases (hX_spec X).2.2 with h1 | h2 | ⟨p, _, hSp, _⟩
        · omega
        · exact h2.2.1
        · rw [hT2.2] at hSp; exact absurd hSp.symm (Set.singleton_ne_empty p)⟩
      let L1 := { c : Fin t → Flat M // Monotone c ∧ c ⟨t - 1, by omega⟩ = X.1 }
      let L2 := { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ ≤ H0 ∧
        rk M₀ (c ⟨t - 1, by omega⟩).1 = r - 1 }
      let _ : Fintype L1 := Fintype.ofFinite _
      let _ : Fintype L2 := Fintype.ofFinite _
      simp only [Nat.card_eq_fintype_card]
      let e : L1 ≃ L2 :=
        { toFun := fun c =>
            ⟨fun i =>
              have hci_leX : c.1 i ≤ X.1 :=
                le_trans (c.2.1 (show i ≤ ⟨t - 1, by omega⟩ by change i.1 ≤ t - 1; have := i.2; omega)) c.2.2.le
              have hci : (c.1 i).1 ⊆ H0.1 := Set.Subset.trans hci_leX hEq.subset
              have hci_L : (c.1 i).1 ∩ {p | p ∈ L} = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro hx hxL; exact hdata.disjoint_ground x hxL (H0.2.subset_ground (hci hx))
              have hci_0 : (c.1 i).1 ∩ M₀.E = (c.1 i).1 := Set.inter_eq_left.2 (hci.trans H0.2.subset_ground)
              have hci_lt : c.1 i < Flat.top M := lt_of_le_of_lt hci_leX X.2
              ⟨(c.1 i).1, by
                rcases (hX_spec ⟨c.1 i, hci_lt⟩).2.2 with h1 | h2 | ⟨p, _, hSp, _⟩
                · exact hci_0 ▸ h1.1
                · exact hci_0 ▸ h2.2.1
                · rw [hci_L] at hSp; exact absurd hSp.symm (Set.singleton_ne_empty p)⟩,
             ⟨fun _ _ h => c.2.1 h,
              show (c.1 ⟨t - 1, by omega⟩).1 ⊆ H0.1 from
                (le_of_eq (congrArg Subtype.val c.2.2)).trans hEq.subset,
              show rk M₀ (c.1 ⟨t - 1, by omega⟩).1 = r - 1 by
                rw [congrArg Subtype.val c.2.2, hEq]; exact hT2.1⟩⟩
          invFun := fun c =>
            have hH0_rk : rk M₀ H0.1 = r - 1 := hT2.1
            have hlast : c.1 ⟨t - 1, by omega⟩ = H0 :=
              Flat.ext (isFlat_eq_of_subset_of_rk_ge (c.1 _).2 H0.2 c.2.2.1 (by rw [c.2.2.2, hH0_rk]))
            ⟨fun i =>
              have hci_sub : (c.1 i).1 ⊆ H0.1 := by
                have := c.2.1 (show i ≤ ⟨t - 1, by omega⟩ by change i.1 ≤ t - 1; have := i.2; omega)
                rw [hlast] at this; exact this
              have hci_E : (c.1 i).1 ⊆ M.E := hE ▸ (hci_sub.trans H0.2.subset_ground).trans Set.subset_union_left
              have hci_ne : (c.1 i).1 ≠ M.E := fun heq =>
                X.2.ne (Flat.ext (Set.Subset.antisymm X.1.2.subset_ground
                  (by change M.E ⊆ X.1.1; rw [← heq]; exact hci_sub.trans (by rw [hEq]))))
              have hci_0 : (c.1 i).1 ∩ M₀.E = (c.1 i).1 := Set.inter_eq_left.2 (c.1 i).2.subset_ground
              have hci_L : (c.1 i).1 ∩ {p | p ∈ L} = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro hx hxL; exact hdata.disjoint_ground x hxL ((c.1 i).2.subset_ground hx)
              ⟨(c.1 i).1, (hflat _ hci_E hci_ne).2 ⟨hE ▸ hci_E, hE ▸ hci_ne, by
                have hrk_le : rk M₀ (c.1 i).1 ≤ r - 1 := by
                  have := rk_mono M₀ hci_sub; exact this.trans hT2.1.le
                by_cases hle2 : rk M₀ (c.1 i).1 ≤ r - 2
                · left; rw [hci_0, hci_L, Set.ncard_empty, add_zero]
                  exact ⟨(c.1 i).2, hle2, by omega, fun ⟨_, p, _, hSp, _⟩ => Set.singleton_ne_empty p hSp.symm⟩
                · right; left; rw [hci_0, hci_L]
                  have heqH0 : (c.1 i).1 = H0.1 := isFlat_eq_of_subset_of_rk_ge (c.1 i).2 H0.2 hci_sub (by rw [hH0_rk]; omega)
                  refine ⟨rfl, (c.1 i).2, by omega, fun p hpL => ?_⟩
                  rw [heqH0]
                  rcases (hX_spec X).2.2 with h1 | h2 | ⟨q, _, hSq, _⟩
                  · omega
                  · exact h2.2.2.2 p hpL
                  · rw [hT2.2] at hSq; exact absurd hSq.symm (Set.singleton_ne_empty q)⟩⟩,
             ⟨fun _ _ h => c.2.1 h, Flat.ext (by dsimp only; rw [hlast]; exact hEq.symm)⟩⟩
          left_inv := fun _ => by apply Subtype.ext; funext i; apply Flat.ext; rfl
          right_inv := fun _ => by apply Subtype.ext; funext i; apply Flat.ext; rfl }
      exact Fintype.card_congr e
  -- Piece 3 helper: Type III flats `H ∪ {p}` (`H ∈ absorbed`) satisfy `multichainsEndingAt M (H ∪ {p}) s = BAbs M₀ H s`
  have hT3_ending : ∀ (H : Flat M₀) (p : α) (hpL : p ∈ L) (hHp : H.1 ∈ ℋ p)
      (X : { F : Flat M // F < Flat.top M }), X.1.1 = insert p H.1 →
      ∀ s : ℕ, 1 ≤ s → multichainsEndingAt M X.1 s = BAbs M₀ H s := by
    intro H p hpL hHp X hXeq s
    have hH0 : M₀.IsFlat H.1 := (hdata.cuts p hpL).mem_isFlat H.1 hHp
    have hHr : rk M₀ H.1 = r - 1 := (hdata.cuts p hpL).mem_rk H.1 hHp
    have hX_inter0 : X.1.1 ∩ M₀.E = H.1 := by
      rw [hXeq]; ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      exact ⟨fun ⟨hx, hx0⟩ => hx.resolve_left (fun h => hdata.disjoint_ground p hpL (h ▸ hx0)),
             fun hx => ⟨Or.inr hx, hH0.subset_ground hx⟩⟩
    have hX_interL : X.1.1 ∩ {q | q ∈ L} = {p} := by
      rw [hXeq]; ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · exact fun ⟨hx, hxL⟩ => hx.resolve_right (fun hxH => hdata.disjoint_ground x hxL (hH0.subset_ground hxH))
      · rintro rfl; exact ⟨Or.inl rfl, hpL⟩
    induction s with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        unfold multichainsEndingAt BAbs
        rw [dif_neg (by omega : 1 ≠ 0)]
        have : Unique { c : Fin 1 → Flat M // Monotone c ∧ c ⟨0, by omega⟩ = X.1 } :=
          { default := ⟨fun _ => X.1, fun _ _ _ => le_rfl, rfl⟩
            uniq := fun ⟨c, _, hc0⟩ => Subtype.ext (funext fun i => by
              have : i = ⟨0, by omega⟩ := Subsingleton.elim i _; rwa [this]) }
        exact Nat.card_unique
      | succ k' =>
        let s' := k' + 1
        unfold BAbs
        rw [← ih (by omega : 1 ≤ s')]
        have hstep : multichainsEndingAt M X.1 (s' + 1) =
            ∑ Y ∈ Finset.univ.filter (fun Y : Flat M => Y ≤ X.1), multichainsEndingAt M Y s' := by
          unfold multichainsEndingAt
          simp only [dif_neg (by omega : s' + 1 ≠ 0), dif_neg (by omega : s' ≠ 0)]
          let _ : Fintype { c : Fin (s' + 1) → Flat M // Monotone c ∧ c ⟨s', by omega⟩ = X.1 } :=
            Fintype.ofFinite _
          let _ : ∀ Y : Flat M, Fintype { c : Fin s' → Flat M // Monotone c ∧ c ⟨s' - 1, by omega⟩ = Y } :=
            fun _ => Fintype.ofFinite _
          simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun c _ =>
              ⟨c.1 ⟨s' - 1, by omega⟩,
               ⟨fun i => c.1 ⟨i.1, by have := i.2; omega⟩,
                fun _ _ h => c.2.1 h, rfl⟩⟩) ?_ ?_ ?_
          · intro c _
            refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
            have hclast : c.1 ⟨s', by omega⟩ = X.1 := by convert c.2.2; omega
            exact le_trans (c.2.1 (show (⟨s' - 1, by omega⟩ : Fin (s' + 1)) ≤ ⟨s', by omega⟩ by change s' - 1 ≤ s'; omega)) hclast.le
          · intro c₁ _ c₂ _ h
            have hpre := congrArg (fun p : Σ Y : Flat M, { c : Fin s' → Flat M // Monotone c ∧ c ⟨s' - 1, by omega⟩ = Y } => p.2.1) h
            have hc₁ : c₁.1 ⟨s', by omega⟩ = X.1 := by convert c₁.2.2; omega
            have hc₂ : c₂.1 ⟨s', by omega⟩ = X.1 := by convert c₂.2.2; omega
            apply Subtype.ext; funext ⟨j, hj⟩
            by_cases hlast : j = s'
            · have : (⟨j, hj⟩ : Fin (s' + 1)) = ⟨s', by omega⟩ := Fin.ext hlast
              rw [this, hc₁, hc₂]
            · have hj' : j < s' := by omega
              exact congrFun hpre ⟨j, hj'⟩
          · intro ⟨Y, c⟩ hmem
            have hYX : Y ≤ X.1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hmem).1).2
            let f : Fin (s' + 1) → Flat M := fun ⟨j, hj⟩ =>
              if hlast : j = s' then X.1 else c.1 ⟨j, by omega⟩
            have hf_mono : Monotone f := by
              intro ⟨a, ha⟩ ⟨b, hb⟩ hab
              change a ≤ b at hab
              dsimp only [f]
              by_cases hbl : b = s'
              · rw [dif_pos hbl]
                by_cases hal : a = s'
                · rw [dif_pos hal]
                · rw [dif_neg hal]
                  exact le_trans (le_trans (c.2.1 (show (⟨a, by omega⟩ : Fin s') ≤ ⟨s' - 1, by omega⟩ by change a ≤ s' - 1; omega)) c.2.2.le) hYX
              · rw [dif_neg (by omega), dif_neg hbl]
                exact c.2.1 hab
            refine ⟨⟨f, hf_mono, by simp [f]⟩, Finset.mem_univ _, ?_⟩
            have hsig : ∀ {A B : Flat M}
                {p₁ : { c : Fin s' → Flat M // Monotone c ∧ c ⟨s' - 1, by omega⟩ = A }}
                {p₂ : { c : Fin s' → Flat M // Monotone c ∧ c ⟨s' - 1, by omega⟩ = B }},
                A = B → p₁.1 = p₂.1 →
                (⟨A, p₁⟩ : Σ Y : Flat M, { c : Fin s' → Flat M // Monotone c ∧ c ⟨s' - 1, by omega⟩ = Y }) = ⟨B, p₂⟩ := by
              rintro A _ p₁ p₂ rfl hp; congr 1; exact Subtype.ext hp
            refine hsig (by dsimp only [f]; rw [dif_neg (by omega)]; exact c.2.2) ?_
            funext ⟨j, hj⟩; dsimp only [f]; rw [dif_neg (by omega)]
        rw [hstep]
        let S_all := Finset.univ.filter (fun Y : Flat M => Y ≤ X.1)
        let S_eq := ({X.1} : Finset (Flat M))
        let S_nop := S_all.filter (fun Y => Y ≠ X.1 ∧ p ∉ Y.1)
        let S_hasp := S_all.filter (fun Y => Y ≠ X.1 ∧ p ∈ Y.1)
        have hpartY : ∑ Y ∈ S_all, multichainsEndingAt M Y s' =
            multichainsEndingAt M X.1 s' +
            (∑ Y ∈ S_nop, multichainsEndingAt M Y s') +
            (∑ Y ∈ S_hasp, multichainsEndingAt M Y s') := by
          have hd1 : Disjoint S_eq S_nop := by
            rw [Finset.disjoint_left]; intro Y h1 h2
            rw [Finset.mem_singleton] at h1; exact (Finset.mem_filter.1 h2).2.1 h1
          have hd2 : Disjoint S_eq S_hasp := by
            rw [Finset.disjoint_left]; intro Y h1 h2
            rw [Finset.mem_singleton] at h1; exact (Finset.mem_filter.1 h2).2.1 h1
          have hd3 : Disjoint S_nop S_hasp := by
            rw [Finset.disjoint_left]; intro Y h1 h2
            exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2
          have hu : (S_eq ∪ S_nop) ∪ S_hasp = S_all := by
            ext Y; simp only [S_eq, S_nop, S_hasp, S_all, Finset.mem_union, Finset.mem_singleton,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ((rfl | ⟨h, _, _⟩) | ⟨h, _, _⟩)
              · exact le_rfl
              · exact h
              · exact h
            · intro hle
              by_cases heq : Y = X.1
              · exact Or.inl (Or.inl heq)
              · by_cases hpY : p ∈ Y.1
                · exact Or.inr ⟨hle, heq, hpY⟩
                · exact Or.inl (Or.inr ⟨hle, heq, hpY⟩)
          rw [← hu, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd2, hd3⟩),
              Finset.sum_union hd1, Finset.sum_singleton]
        rw [hpartY]
        have hnop : (∑ Y ∈ S_nop, multichainsEndingAt M Y s') =
            ∑ d ∈ Finset.range (r - 1), multichainsInHyperplaneAtRank M₀ H d s' := by
          have hsub_nop : ∀ Y ∈ S_nop, Y.1 ⊆ H.1 ∧ M₀.IsFlat Y.1 ∧ rk M₀ Y.1 < r - 1 := by
            intro Y hY
            have hYX : Y ≤ X.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).2
            have hpY : p ∉ Y.1 := (Finset.mem_filter.1 hY).2.2
            have hYH : Y.1 ⊆ H.1 := fun x hx => by
              rcases hXeq ▸ hYX hx with rfl | hxH; exact absurd hx hpY; exact hxH
            have hY_0 : Y.1 ∩ M₀.E = Y.1 := Set.inter_eq_left.2 (hYH.trans hH0.subset_ground)
            have hY_L : Y.1 ∩ {q | q ∈ L} = ∅ := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hx hxL; exact hdata.disjoint_ground x hxL (hH0.subset_ground (hYH hx))
            have hYlt : Y < Flat.top M := lt_of_le_of_lt hYX X.2
            rcases (hX_spec ⟨Y, hYlt⟩).2.2 with h1 | h2 | ⟨q, _, hSq, _⟩
            · dsimp only at h1; rw [hY_0] at h1; exact ⟨hYH, h1.1, by omega⟩
            · dsimp only at h2; rw [hY_0] at h2
              have hYeqH : Y.1 = H.1 := isFlat_eq_of_subset_of_rk_ge h2.2.1 hH0 hYH (by omega)
              exact absurd (hYeqH ▸ hHp) (h2.2.2.2 p hpL)
            · dsimp only at hSq; rw [hY_L] at hSq; exact absurd hSq.symm (Set.singleton_ne_empty q)
          have hrhs_eq : (∑ d ∈ Finset.range (r - 1), multichainsInHyperplaneAtRank M₀ H d s') =
              ∑ F ∈ Finset.univ.filter (fun F : Flat M₀ => F < H), multichainsEndingAt M₀ F s' := by
            have hfiber : ∀ d ∈ Finset.range (r - 1),
                multichainsInHyperplaneAtRank M₀ H d s' =
                ∑ F ∈ (Finset.univ.filter (fun F : Flat M₀ => F < H)).filter (fun F => rk M₀ F.1 = d),
                  multichainsEndingAt M₀ F s' := by
              intro d hd
              have hd_lt : d < r - 1 := Finset.mem_range.1 hd
              unfold multichainsInHyperplaneAtRank multichainsEndingAt
              simp only [dif_neg (by omega : s' ≠ 0)]
              let _ : Fintype { c : Fin s' → Flat M₀ // Monotone c ∧ c ⟨s' - 1, by omega⟩ ≤ H ∧ rk M₀ (c ⟨s' - 1, by omega⟩).1 = d } :=
                Fintype.ofFinite _
              let _ : ∀ F : Flat M₀, Fintype { c : Fin s' → Flat M₀ // Monotone c ∧ c ⟨s' - 1, by omega⟩ = F } :=
                fun _ => Fintype.ofFinite _
              simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun c _ => ⟨c.1 ⟨s' - 1, by omega⟩, ⟨c.1, c.2.1, rfl⟩⟩) ?_ ?_ ?_
              · intro c _
                have hltH : c.1 ⟨s' - 1, by omega⟩ < H :=
                  lt_of_le_of_ne c.2.2.1 (fun heq => by have := c.2.2.2; rw [heq, hHr] at this; omega)
                exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hltH⟩, c.2.2.2⟩, Finset.mem_univ _⟩
              · intro c₁ _ c₂ _ h
                exact Subtype.ext (congrArg (fun p : Σ F : Flat M₀, { c : Fin s' → Flat M₀ // Monotone c ∧ c ⟨s' - 1, by omega⟩ = F } => p.2.1) h)
              · intro ⟨F, ⟨f, hmono, hlast⟩⟩ hm
                have hFm := Finset.mem_filter.1 (Finset.mem_sigma.1 hm).1
                have hFH : F < H := (Finset.mem_filter.1 hFm.1).2
                subst hlast
                exact ⟨⟨f, hmono, hFH.le, hFm.2⟩, Finset.mem_univ _, rfl⟩
            rw [Finset.sum_congr rfl hfiber, ← Finset.sum_fiberwise_of_maps_to (g := fun F : Flat M₀ => rk M₀ F.1)]
            intro F hF
            have hFH : F < H := (Finset.mem_filter.1 hF).2
            have hlt := rk_lt_of_isFlat_ssubset F.2 H.2 hFH
            exact Finset.mem_range.2 (by omega)
          rw [hrhs_eq]
          refine Finset.sum_bij (fun Y hY => (⟨Y.1, (hsub_nop Y hY).2.1⟩ : Flat M₀)) ?_ ?_ ?_ ?_
          · intro Y hY
            have h := hsub_nop Y hY
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne h.1 (fun heq => by
              have hYH : Y.1 = H.1 := congrArg Subtype.val heq
              rw [hYH, hHr] at h; omega)⟩
          · intro Y₁ _ Y₂ _ h; exact Flat.ext (congrArg (fun F : Flat M₀ => F.1) h)
          · intro F hF
            have hFH : F < H := (Finset.mem_filter.1 hF).2
            have hFrk : rk M₀ F.1 ≤ r - 2 := by have := rk_lt_of_isFlat_ssubset F.2 H.2 hFH; omega
            have hFE : F.1 ⊆ M.E := hE ▸ F.2.subset_ground.trans Set.subset_union_left
            have hFX : F.1 ⊆ X.1.1 := Set.Subset.trans hFH.le (hXeq ▸ Set.subset_insert p H.1)
            have hFne : F.1 ≠ M.E := fun heq =>
              X.2.ne (Flat.ext (Set.Subset.antisymm X.1.2.subset_ground (by change M.E ⊆ X.1.1; rw [← heq]; exact hFX)))
            have hF0 : F.1 ∩ M₀.E = F.1 := Set.inter_eq_left.2 F.2.subset_ground
            have hFL : F.1 ∩ {q | q ∈ L} = ∅ := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hx hxL; exact hdata.disjoint_ground x hxL (F.2.subset_ground hx)
            have hFm : M.IsFlat F.1 := (hflat F.1 hFE hFne).2 ⟨hE ▸ hFE, hE ▸ hFne,
              Or.inl (by rw [hF0, hFL, Set.ncard_empty, add_zero]; exact ⟨F.2, hFrk, by omega, fun ⟨_, q, _, hSq, _⟩ => Set.singleton_ne_empty q hSq.symm⟩)⟩
            have hpF : p ∉ F.1 := fun hp' => hdata.disjoint_ground p hpL (F.2.subset_ground hp')
            refine ⟨⟨F.1, hFm⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hFX⟩,
              fun heq => hpF (by rw [show F.1 = X.1.1 from congrArg Subtype.val heq, hXeq]; exact Set.mem_insert p H.1),
              hpF⟩, Flat.ext rfl⟩
          · intro Y hY
            have h := hsub_nop Y hY
            have hY0 : Y.1 ∩ M₀.E = Y.1 := Set.inter_eq_left.2 (h.1.trans hH0.subset_ground)
            have hYL : Y.1 ∩ {q | q ∈ L} = (∅ : Finset α) := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_empty, Set.mem_empty_iff_false, iff_false, not_and]
              intro hx hxL; exact hdata.disjoint_ground x hxL (hH0.subset_ground (h.1 hx))
            have hYlt : Y < Flat.top M := lt_of_le_of_lt (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).2 X.2
            have heq := hT1_ending s' (by omega) ⟨Y, hYlt⟩ (by change rk M₀ (Y.1 ∩ M₀.E) ≤ r - 2; rw [hY0]; omega)
              ⟨Y.1, h.2.1⟩ ∅ hY0 hYL
            simpa only [Finset.card_empty, pow_zero, mul_one] using heq
        have hhasp : (∑ Y ∈ S_hasp, multichainsEndingAt M Y s') =
            s' * ∑ d ∈ Finset.range (r - 2), multichainsInHyperplaneAtRank M₀ H d s' := by
          have hsub_hasp : ∀ Y ∈ S_hasp, Y.1 ∩ M₀.E ⊆ H.1 ∧ M₀.IsFlat (Y.1 ∩ M₀.E) ∧
              rk M₀ (Y.1 ∩ M₀.E) < r - 2 ∧ Y.1 ∩ {q | q ∈ L} = {p} ∧ Y.1 = insert p (Y.1 ∩ M₀.E) := by
            intro Y hY
            have hYX : Y ≤ X.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).2
            have hYne : Y ≠ X.1 := (Finset.mem_filter.1 hY).2.1
            have hpY : p ∈ Y.1 := (Finset.mem_filter.1 hY).2.2
            have hY0_sub : Y.1 ∩ M₀.E ⊆ H.1 := fun x hx => by
              rcases hXeq ▸ hYX hx.1 with rfl | hxH
              · exact absurd hx.2 (hdata.disjoint_ground x hpL)
              · exact hxH
            have hYL : Y.1 ∩ {q | q ∈ L} = {p} := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
              constructor
              · rintro ⟨hxY, hxL⟩
                rcases hXeq ▸ hYX hxY with rfl | hxH
                · rfl
                · exact absurd (hH0.subset_ground hxH) (hdata.disjoint_ground x hxL)
              · rintro rfl; exact ⟨hpY, hpL⟩
            have hYeq : Y.1 = insert p (Y.1 ∩ M₀.E) := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_inter_iff]
              constructor
              · intro hxY
                rcases hXeq ▸ hYX hxY with rfl | hxH
                · exact Or.inl rfl
                · exact Or.inr ⟨hxY, hH0.subset_ground hxH⟩
              · rintro (rfl | ⟨hxY, _⟩); exact hpY; exact hxY
            have hYlt : Y < Flat.top M := lt_of_le_of_lt hYX X.2
            rcases (hX_spec ⟨Y, hYlt⟩).2.2 with h1 | h2 | ⟨q, hqL, hSq, hFH⟩
            · dsimp only at h1
              have hne2 : rk M₀ (Y.1 ∩ M₀.E) ≠ r - 2 := fun h2eq =>
                h1.2.2.2 ⟨h2eq, p, hpL, hYL, H.1, hHp, hY0_sub⟩
              exact ⟨hY0_sub, h1.1, by omega, hYL, hYeq⟩
            · dsimp only at h2; rw [hYL] at h2; exact absurd h2.1 (Set.singleton_ne_empty p)
            · dsimp only at hSq hFH
              have hqp : q = p := by
                have : q ∈ ({p} : Set α) := by rw [← hYL, hSq]; exact rfl
                exact this
              subst hqp
              have hF_rk : rk M₀ (Y.1 ∩ M₀.E) = r - 1 := (hdata.cuts q hpL).mem_rk _ hFH
              have hFeqH : Y.1 ∩ M₀.E = H.1 :=
                isFlat_eq_of_subset_of_rk_ge ((hdata.cuts q hpL).mem_isFlat _ hFH) hH0 hY0_sub (by omega)
              exact absurd (Flat.ext (by rw [hYeq, hFeqH, ← hXeq])) hYne
          have hrhs_eq : (∑ d ∈ Finset.range (r - 2), multichainsInHyperplaneAtRank M₀ H d s') =
              ∑ F ∈ Finset.univ.filter (fun F : Flat M₀ => F ≤ H ∧ rk M₀ F.1 < r - 2),
                multichainsEndingAt M₀ F s' := by
            have hfiber : ∀ d ∈ Finset.range (r - 2),
                multichainsInHyperplaneAtRank M₀ H d s' =
                ∑ F ∈ (Finset.univ.filter (fun F : Flat M₀ => F ≤ H ∧ rk M₀ F.1 < r - 2)).filter
                    (fun F => rk M₀ F.1 = d), multichainsEndingAt M₀ F s' := by
              intro d hd
              have hd_lt : d < r - 2 := Finset.mem_range.1 hd
              unfold multichainsInHyperplaneAtRank multichainsEndingAt
              simp only [dif_neg (by omega : s' ≠ 0)]
              let _ : Fintype { c : Fin s' → Flat M₀ // Monotone c ∧ c ⟨s' - 1, by omega⟩ ≤ H ∧ rk M₀ (c ⟨s' - 1, by omega⟩).1 = d } :=
                Fintype.ofFinite _
              let _ : ∀ F : Flat M₀, Fintype { c : Fin s' → Flat M₀ // Monotone c ∧ c ⟨s' - 1, by omega⟩ = F } :=
                fun _ => Fintype.ofFinite _
              simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun c _ => ⟨c.1 ⟨s' - 1, by omega⟩, ⟨c.1, c.2.1, rfl⟩⟩) ?_ ?_ ?_
              · intro c _
                exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  c.2.2.1, by rw [c.2.2.2]; exact hd_lt⟩, c.2.2.2⟩, Finset.mem_univ _⟩
              · intro c₁ _ c₂ _ h
                exact Subtype.ext (congrArg (fun p : Σ F : Flat M₀, { c : Fin s' → Flat M₀ // Monotone c ∧ c ⟨s' - 1, by omega⟩ = F } => p.2.1) h)
              · intro ⟨F, ⟨f, hmono, hlast⟩⟩ hm
                have hFm := Finset.mem_filter.1 (Finset.mem_sigma.1 hm).1
                have hFH := (Finset.mem_filter.1 hFm.1).2.1
                subst hlast
                exact ⟨⟨f, hmono, hFH, hFm.2⟩, Finset.mem_univ _, rfl⟩
            rw [Finset.sum_congr rfl hfiber, ← Finset.sum_fiberwise_of_maps_to (g := fun F : Flat M₀ => rk M₀ F.1)]
            intro F hF
            exact Finset.mem_range.2 (Finset.mem_filter.1 hF).2.2
          rw [hrhs_eq, Finset.mul_sum]
          refine Finset.sum_bij (fun Y hY => (⟨Y.1 ∩ M₀.E, (hsub_hasp Y hY).2.1⟩ : Flat M₀)) ?_ ?_ ?_ ?_
          · intro Y hY
            have h := hsub_hasp Y hY
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1, h.2.2.1⟩
          · intro Y₁ hY₁ Y₂ hY₂ h
            have h1 := (hsub_hasp Y₁ hY₁).2.2.2.2
            have h2 := (hsub_hasp Y₂ hY₂).2.2.2.2
            have hval : Y₁.1 ∩ M₀.E = Y₂.1 ∩ M₀.E := congrArg (fun F : Flat M₀ => F.1) h
            exact Flat.ext (by rw [h1, h2, hval])
          · intro F hF
            have hFH : F ≤ H := (Finset.mem_filter.1 hF).2.1
            have hFrk : rk M₀ F.1 < r - 2 := (Finset.mem_filter.1 hF).2.2
            have hFE : insert p F.1 ⊆ M.E := by
              rw [hE]; intro x hx; rcases hx with rfl | hxF
              · exact Or.inr hpL
              · exact Or.inl (F.2.subset_ground hxF)
            have hFX : insert p F.1 ⊆ X.1.1 := by
              rw [hXeq]; exact Set.insert_subset_insert hFH
            have hFne : insert p F.1 ≠ M.E := fun heq =>
              X.2.ne (Flat.ext (Set.Subset.antisymm X.1.2.subset_ground (by change M.E ⊆ X.1.1; rw [← heq]; exact hFX)))
            have hF0 : insert p F.1 ∩ M₀.E = F.1 := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
              exact ⟨fun ⟨hx, hx0⟩ => hx.resolve_left (fun h => hdata.disjoint_ground p hpL (h ▸ hx0)),
                     fun hxF => ⟨Or.inr hxF, F.2.subset_ground hxF⟩⟩
            have hFL : insert p F.1 ∩ {q | q ∈ L} = {p} := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
              constructor
              · exact fun ⟨hx, hxL⟩ => hx.resolve_right (fun hxF => hdata.disjoint_ground x hxL (F.2.subset_ground hxF))
              · rintro rfl; exact ⟨Or.inl rfl, hpL⟩
            have hFm : M.IsFlat (insert p F.1) := (hflat _ hFE hFne).2 ⟨hE ▸ hFE, hE ▸ hFne,
              Or.inl (by rw [hF0, hFL, Set.ncard_singleton]; exact ⟨F.2, by omega, by omega, fun h => by omega⟩)⟩
            have hneX : (⟨insert p F.1, hFm⟩ : Flat M) ≠ X.1 := fun heq => by
              have h0 : F.1 = H.1 := by rw [← hF0, show insert p F.1 = X.1.1 from congrArg Subtype.val heq, hX_inter0]
              rw [h0, hHr] at hFrk; omega
            refine ⟨⟨insert p F.1, hFm⟩,
              Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hFX⟩, hneX, Set.mem_insert p F.1⟩,
              Flat.ext hF0⟩
          · intro Y hY
            have h := hsub_hasp Y hY
            have hYlt : Y < Flat.top M := lt_of_le_of_lt (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).2 X.2
            have heq := hT1_ending s' (by omega) ⟨Y, hYlt⟩
              (by change rk M₀ (Y.1 ∩ M₀.E) ≤ r - 2; omega)
              ⟨Y.1 ∩ M₀.E, h.2.1⟩ {p} rfl (by simpa only [Finset.coe_singleton] using h.2.2.2.1)
            rw [heq, Finset.card_singleton, pow_one, mul_comm]
        rw [hnop, hhasp]
  -- Piece 3: `U3` bijects with `absorbed`
  have hPiece3 : (∑ X ∈ U3, multichainsEndingAt M X.1 t) = ∑ H ∈ absorbed, BAbs M₀ H t := by
    have hU3_char : ∀ X ∈ U3, ∃ p ∈ L, X.1.1 ∩ {q | q ∈ L} = {p} ∧ X.1.1 ∩ M₀.E ∈ ℋ p ∧
        X.1.1 = insert p (X.1.1 ∩ M₀.E) := by
      intro X hX
      have hT3 := (Finset.mem_filter.1 hX).2
      rcases (hX_spec X).2.2 with h1 | h2 | ⟨p, hpL, hSp, hFH⟩
      · omega
      · exact absurd h2.1 hT3.2
      · refine ⟨p, hpL, hSp, hFH, ?_⟩
        ext x; simp only [Set.mem_insert_iff, Set.mem_inter_iff]
        constructor
        · intro hxX
          rcases hE ▸ X.1.2.subset_ground hxX with hx0 | hxL
          · exact Or.inr ⟨hxX, hx0⟩
          · have : x ∈ ({p} : Set α) := by rw [← hSp]; exact ⟨hxX, hxL⟩
            exact Or.inl this
        · rintro (rfl | ⟨hxX, _⟩)
          · have : x ∈ X.1.1 ∩ {q | q ∈ L} := by rw [hSp]; exact rfl
            exact this.1
          · exact hxX
    refine Finset.sum_bij (fun X hX =>
        have hex := hU3_char X hX
        let p := Classical.choose hex
        have hp := Classical.choose_spec hex
        (⟨X.1.1 ∩ M₀.E, (hdata.cuts p hp.1).mem_isFlat _ hp.2.2.1⟩ : Flat M₀)) ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨p, hpL, _, hFH, _⟩ := hU3_char X hX
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hpL, hFH⟩
    · intro X₁ hX₁ X₂ hX₂ heq
      have hF : X₁.1.1 ∩ M₀.E = X₂.1.1 ∩ M₀.E := congrArg Subtype.val heq
      obtain ⟨p₁, hp₁L, _, hF₁, hX₁eq⟩ := hU3_char X₁ hX₁
      obtain ⟨p₂, hp₂L, _, hF₂, hX₂eq⟩ := hU3_char X₂ hX₂
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        exact Set.disjoint_left.1 (hdata.cuts_disjoint p₁ hp₁L p₂ hp₂L hne) hF₁ (hF ▸ hF₂)
      exact Subtype.ext (Flat.ext (by rw [hX₁eq, hX₂eq, hp_eq, hF]))
    · intro H hH
      obtain ⟨p, hpL, hHp⟩ := (Finset.mem_filter.1 hH).2
      have hH0 := (hdata.cuts p hpL).mem_isFlat H.1 hHp
      have hHr := (hdata.cuts p hpL).mem_rk H.1 hHp
      have hXE : insert p H.1 ⊆ M.E := by
        rw [hE]; intro x hx; rcases hx with rfl | hxH
        · exact Or.inr hpL
        · exact Or.inl (hH0.subset_ground hxH)
      have hX0 : insert p H.1 ∩ M₀.E = H.1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hx, hx0⟩ => hx.resolve_left (fun h => hdata.disjoint_ground p hpL (h ▸ hx0)),
               fun hxH => ⟨Or.inr hxH, hH0.subset_ground hxH⟩⟩
      have hXL : insert p H.1 ∩ {q | q ∈ L} = {p} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · exact fun ⟨hx, hxL⟩ => hx.resolve_right (fun hxH => hdata.disjoint_ground x hxL (hH0.subset_ground hxH))
        · rintro rfl; exact ⟨Or.inl rfl, hpL⟩
      have hXne : insert p H.1 ≠ M.E := by
        intro heq
        have h0 : H.1 = M₀.E := by
          rw [← hX0, heq, hE]; exact Set.inter_eq_right.2 Set.subset_union_left
        rw [h0, rk_ground] at hHr; omega
      have hXm : M.IsFlat (insert p H.1) := (hflat _ hXE hXne).2 ⟨hE ▸ hXE, hE ▸ hXne,
        Or.inr (Or.inr ⟨p, hpL, hXL, by rw [hX0]; exact hHp⟩)⟩
      refine ⟨⟨⟨insert p H.1, hXm⟩, lt_of_le_of_ne hXE (fun heq => hXne (congrArg Subtype.val heq))⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; rw [hX0]; exact hHr,
          by dsimp only; rw [hXL]; exact Set.singleton_ne_empty p⟩,
        Flat.ext hX0⟩
    · intro X hX
      obtain ⟨p, hpL, _, hFH, hXeq⟩ := hU3_char X hX
      exact hT3_ending ⟨X.1.1 ∩ M₀.E, (hdata.cuts p hpL).mem_isFlat _ hFH⟩ p hpL hFH X hXeq t ht
  -- Piece 1: `U1 + excluded = unrestricted double sum`
  have hPiece1 : (∑ X ∈ U1, multichainsEndingAt M X.1 t) +
      (∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 2) t * t) =
      ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
        multichainsAtRank M₀ d t * Nat.choose m s * t ^ s := by
    let Lfs : Finset α := L.toFinset
    have hLfs_card : Lfs.card = m := List.toFinset_card_of_nodup hdata.nodup
    have hLfs_coe : (Lfs : Set α) = {p | p ∈ L} := by ext x; simp [Lfs]
    let F_le2 : Finset (Flat M₀) := Finset.univ.filter (fun F : Flat M₀ => rk M₀ F.1 ≤ r - 2)
    let AllPairs : Finset (Flat M₀ × Finset α) :=
      (F_le2 ×ˢ Lfs.powerset).filter (fun p => rk M₀ p.1.1 + p.2.card ≤ r - 1)
    let isExcl (p : Flat M₀ × Finset α) : Prop :=
      rk M₀ p.1.1 = r - 2 ∧ ∃ q ∈ L, (p.2 : Set α) = {q} ∧ ∃ H ∈ ℋ q, p.1.1 ⊆ H
    let w (p : Flat M₀ × Finset α) : ℕ := multichainsEndingAt M₀ p.1 t * t ^ p.2.card
    have hAll_eq : (∑ p ∈ AllPairs, w p) =
        ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          multichainsAtRank M₀ d t * Nat.choose m s * t ^ s := by
      have hgroup1 : (∑ p ∈ AllPairs, w p) =
          ∑ F ∈ F_le2, ∑ S ∈ Lfs.powerset.filter (fun S => rk M₀ F.1 + S.card ≤ r - 1),
            multichainsEndingAt M₀ F t * t ^ S.card := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨F, S⟩ hp
          have hm := Finset.mem_filter.1 hp
          have hmem := Finset.mem_product.1 hm.1
          exact Finset.mem_sigma.2 ⟨hmem.1, Finset.mem_filter.2 ⟨hmem.2, hm.2⟩⟩
        · intro ⟨F₁, S₁⟩ _ ⟨F₂, S₂⟩ _ h
          have h1 := Sigma.mk.inj_iff.1 h
          exact Prod.ext h1.1 (eq_of_heq h1.2)
        · intro ⟨F, S⟩ hmem
          have hm := Finset.mem_sigma.1 hmem
          have hS := Finset.mem_filter.1 hm.2
          exact ⟨(F, S), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hm.1, hS.1⟩, hS.2⟩, rfl⟩
        · intro ⟨_, _⟩ _; rfl
      rw [hgroup1]
      have hinner : ∀ F ∈ F_le2,
          (∑ S ∈ Lfs.powerset.filter (fun S => rk M₀ F.1 + S.card ≤ r - 1),
            multichainsEndingAt M₀ F t * t ^ S.card) =
          multichainsEndingAt M₀ F t *
            ∑ s ∈ Finset.range (r - rk M₀ F.1), Nat.choose m s * t ^ s := by
        intro F hF
        have hFrk : rk M₀ F.1 ≤ r - 2 := (Finset.mem_filter.1 hF).2
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (r - rk M₀ F.1))
            (g := fun S : Finset α => S.card)]
        · apply Finset.sum_congr rfl
          intro s hs
          have hs_lt : s < r - rk M₀ F.1 := Finset.mem_range.1 hs
          have hfilt : (Lfs.powerset.filter (fun S => rk M₀ F.1 + S.card ≤ r - 1)).filter
              (fun S => S.card = s) = Lfs.powersetCard s := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨hS, _⟩, hcard⟩ => ⟨hS, hcard⟩, fun ⟨hS, hcard⟩ => ⟨⟨hS, by omega⟩, hcard⟩⟩
          rw [hfilt]
          calc ∑ S ∈ Lfs.powersetCard s, t ^ S.card
              = ∑ _S ∈ Lfs.powersetCard s, t ^ s := Finset.sum_congr rfl (fun S hS => by
                  rw [(Finset.mem_powersetCard.1 hS).2])
            _ = (Lfs.powersetCard s).card * t ^ s := by rw [Finset.sum_const, smul_eq_mul]
            _ = Nat.choose m s * t ^ s := by rw [Finset.card_powersetCard, hLfs_card]
        · intro S hS
          have := (Finset.mem_filter.1 hS).2
          exact Finset.mem_range.2 (by omega)
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (r - 1)) (g := fun F : Flat M₀ => rk M₀ F.1)]
      · apply Finset.sum_congr rfl
        intro d hd
        have hd_lt : d < r - 1 := Finset.mem_range.1 hd
        have hconst : (∑ F ∈ F_le2.filter (fun F => rk M₀ F.1 = d),
            multichainsEndingAt M₀ F t * ∑ s ∈ Finset.range (r - rk M₀ F.1), Nat.choose m s * t ^ s) =
            (∑ F ∈ F_le2.filter (fun F => rk M₀ F.1 = d), multichainsEndingAt M₀ F t) *
              ∑ s ∈ Finset.range (r - d), Nat.choose m s * t ^ s := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro F hF; rw [(Finset.mem_filter.1 hF).2]
        rw [hconst, Finset.mul_sum]
        have hN0 : (∑ F ∈ F_le2.filter (fun F => rk M₀ F.1 = d), multichainsEndingAt M₀ F t) =
            multichainsAtRank M₀ d t := by
          unfold multichainsAtRank multichainsEndingAt
          simp only [dif_neg (by omega : t ≠ 0)]
          let _ : Fintype { c : Fin t → Flat M₀ // Monotone c ∧ rk M₀ (c ⟨t - 1, by omega⟩).1 = d } :=
            Fintype.ofFinite _
          let _ : ∀ F : Flat M₀, Fintype { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = F } :=
            fun _ => Fintype.ofFinite _
          simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          rw [← Finset.card_sigma]
          symm
          refine Finset.card_bij (fun c _ => ⟨c.1 ⟨t - 1, by omega⟩, ⟨c.1, c.2.1, rfl⟩⟩) ?_ ?_ ?_
          · intro c _
            exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by rw [c.2.2]; omega⟩, c.2.2⟩, Finset.mem_univ _⟩
          · intro c₁ _ c₂ _ h
            exact Subtype.ext (congrArg (fun p : Σ F : Flat M₀, { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = F } => p.2.1) h)
          · intro ⟨F, ⟨f, hmono, hlast⟩⟩ hm
            have hFd := (Finset.mem_filter.1 (Finset.mem_sigma.1 hm).1).2
            subst hlast
            exact ⟨⟨f, hmono, hFd⟩, Finset.mem_univ _, rfl⟩
        rw [hN0]
        apply Finset.sum_congr rfl; intro s _; ring
      · intro F hF; exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 hF).2; omega)
    have hsplit : (∑ p ∈ AllPairs.filter (fun p => ¬ isExcl p), w p) +
        (∑ p ∈ AllPairs.filter isExcl, w p) = ∑ p ∈ AllPairs, w p := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    have hU1_eq : (∑ X ∈ U1, multichainsEndingAt M X.1 t) =
        ∑ p ∈ AllPairs.filter (fun p => ¬ isExcl p), w p := by
      refine Finset.sum_bij (fun X hX =>
          have hT1 : rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 := (Finset.mem_filter.1 hX).2
          have hFflat : M₀.IsFlat (X.1.1 ∩ M₀.E) := by
            rcases (hX_spec X).2.2 with h1 | h2 | ⟨p, hpL, _, hFH⟩
            · exact h1.1
            · omega
            · have := (hdata.cuts p hpL).mem_rk _ hFH; omega
          (⟨X.1.1 ∩ M₀.E, hFflat⟩, Lfs.filter (fun p => p ∈ X.1.1))) ?_ ?_ ?_ ?_
      · intro X hX
        have hT1 : rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 := (Finset.mem_filter.1 hX).2
        have hS_coe : ((Lfs.filter (fun p => p ∈ X.1.1) : Finset α) : Set α) = X.1.1 ∩ {p | p ∈ L} := by
          ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq, List.mem_toFinset,
            Set.mem_inter_iff, Lfs]; tauto
        rcases (hX_spec X).2.2 with h1 | h2 | ⟨p, hpL, _, hFH⟩
        · have hScard : (Lfs.filter (fun p => p ∈ X.1.1)).card = (X.1.1 ∩ {p | p ∈ L}).ncard := by
            rw [← hS_coe, Set.ncard_coe_finset]
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hT1⟩,
             Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩,
            by dsimp only; rw [hScard]; exact h1.2.2.1⟩, ?_⟩
          intro hex
          dsimp only [isExcl] at hex
          rw [hS_coe] at hex
          exact h1.2.2.2 hex
        · omega
        · have := (hdata.cuts p hpL).mem_rk _ hFH; omega
      · intro X₁ _ X₂ _ h
        have hF : X₁.1.1 ∩ M₀.E = X₂.1.1 ∩ M₀.E := congrArg (fun p => p.1.1) h
        have hS : Lfs.filter (fun p => p ∈ X₁.1.1) = Lfs.filter (fun p => p ∈ X₂.1.1) := congrArg Prod.snd h
        have hS' : X₁.1.1 ∩ {p | p ∈ L} = X₂.1.1 ∩ {p | p ∈ L} := by
          ext x
          have hx := Finset.ext_iff.1 hS x
          simp only [Finset.mem_filter, List.mem_toFinset, Lfs] at hx
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        have hX1 : X₁.1.1 = (X₁.1.1 ∩ M₀.E) ∪ (X₁.1.1 ∩ {p | p ∈ L}) := by
          rw [← Set.inter_union_distrib_left, ← hE]; exact (Set.inter_eq_left.2 X₁.1.2.subset_ground).symm
        have hX2 : X₂.1.1 = (X₂.1.1 ∩ M₀.E) ∪ (X₂.1.1 ∩ {p | p ∈ L}) := by
          rw [← Set.inter_union_distrib_left, ← hE]; exact (Set.inter_eq_left.2 X₂.1.2.subset_ground).symm
        exact Subtype.ext (Flat.ext (by rw [hX1, hX2, hF, hS']))
      · intro ⟨F, S⟩ hp
        have hnot := (Finset.mem_filter.1 hp).2
        have hall := Finset.mem_filter.1 (Finset.mem_filter.1 hp).1
        have hprod := Finset.mem_product.1 hall.1
        have hFrk : rk M₀ F.1 ≤ r - 2 := (Finset.mem_filter.1 hprod.1).2
        have hSL : S ⊆ Lfs := Finset.mem_powerset.1 hprod.2
        have hS_sub : (S : Set α) ⊆ {p | p ∈ L} := by rw [← hLfs_coe]; exact Finset.coe_subset.2 hSL
        have hsum : rk M₀ F.1 + S.card ≤ r - 1 := hall.2
        have hXE : F.1 ∪ (S : Set α) ⊆ M.E := by
          rw [hE]; exact Set.union_subset_union F.2.subset_ground hS_sub
        have hX0 : (F.1 ∪ (S : Set α)) ∩ M₀.E = F.1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_union, Finset.mem_coe]
          exact ⟨fun ⟨hx, hx0⟩ => hx.resolve_right (fun hxS => hdata.disjoint_ground x (hS_sub hxS) hx0),
                 fun hxF => ⟨Or.inl hxF, F.2.subset_ground hxF⟩⟩
        have hXL : (F.1 ∪ (S : Set α)) ∩ {p | p ∈ L} = (S : Set α) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
          exact ⟨fun ⟨hx, hxL⟩ => hx.resolve_left (fun hxF => hdata.disjoint_ground x hxL (F.2.subset_ground hxF)),
                 fun hxS => ⟨Or.inr hxS, hS_sub hxS⟩⟩
        have hXne : F.1 ∪ (S : Set α) ≠ M.E := by
          intro heq
          have h0 : F.1 = M₀.E := by rw [← hX0, heq, hE]; exact Set.inter_eq_right.2 Set.subset_union_left
          rw [h0, rk_ground] at hFrk; omega
        have hXm : M.IsFlat (F.1 ∪ (S : Set α)) := (hflat _ hXE hXne).2 ⟨hE ▸ hXE, hE ▸ hXne,
          Or.inl (by rw [hX0, hXL, Set.ncard_coe_finset]; exact ⟨F.2, hFrk, hsum, hnot⟩)⟩
        refine ⟨⟨⟨F.1 ∪ (S : Set α), hXm⟩, lt_of_le_of_ne hXE (fun heq => hXne (congrArg Subtype.val heq))⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            show rk M₀ ((F.1 ∪ (S : Set α)) ∩ M₀.E) ≤ r - 2; rw [hX0]; exact hFrk⟩, ?_⟩
        apply Prod.ext
        · exact Flat.ext hX0
        · ext x; simp only [Finset.mem_filter, Set.mem_union, Finset.mem_coe]
          exact ⟨fun ⟨hxL, hx⟩ => hx.resolve_left (fun hxF => hdata.disjoint_ground x (List.mem_toFinset.1 hxL) (F.2.subset_ground hxF)),
                 fun hxS => ⟨hSL hxS, Or.inr hxS⟩⟩
      · intro X hX
        have hT1 : rk M₀ (X.1.1 ∩ M₀.E) ≤ r - 2 := (Finset.mem_filter.1 hX).2
        have hFflat : M₀.IsFlat (X.1.1 ∩ M₀.E) := by
          rcases (hX_spec X).2.2 with h1 | h2 | ⟨p, hpL, _, hFH⟩
          · exact h1.1
          · omega
          · have := (hdata.cuts p hpL).mem_rk _ hFH; omega
        have hS_coe : ((Lfs.filter (fun p => p ∈ X.1.1) : Finset α) : Set α) = X.1.1 ∩ {p | p ∈ L} := by
          ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq, List.mem_toFinset,
            Set.mem_inter_iff, Lfs]; tauto
        exact hT1_ending t ht X hT1 ⟨X.1.1 ∩ M₀.E, hFflat⟩ (Lfs.filter (fun p => p ∈ X.1.1)) rfl hS_coe.symm
    have hExcl_eq : (∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 2) t * t) =
        ∑ p ∈ AllPairs.filter isExcl, w p := by
      have hH_sum : ∀ H ∈ absorbed,
          multichainsInHyperplaneAtRank M₀ H (r - 2) t * t =
          ∑ F ∈ Finset.univ.filter (fun F : Flat M₀ => F ≤ H ∧ rk M₀ F.1 = r - 2),
            multichainsEndingAt M₀ F t * t := by
        intro H _
        rw [← Finset.sum_mul]
        congr 1
        unfold multichainsInHyperplaneAtRank multichainsEndingAt
        simp only [dif_neg (by omega : t ≠ 0)]
        let _ : Fintype { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ ≤ H ∧ rk M₀ (c ⟨t - 1, by omega⟩).1 = r - 2 } :=
          Fintype.ofFinite _
        let _ : ∀ F : Flat M₀, Fintype { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = F } :=
          fun _ => Fintype.ofFinite _
        simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun c _ => ⟨c.1 ⟨t - 1, by omega⟩, ⟨c.1, c.2.1, rfl⟩⟩) ?_ ?_ ?_
        · intro c _
          exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, c.2.2.1, c.2.2.2⟩, Finset.mem_univ _⟩
        · intro c₁ _ c₂ _ h
          exact Subtype.ext (congrArg (fun p : Σ F : Flat M₀, { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = F } => p.2.1) h)
        · intro ⟨F, ⟨f, hmono, hlast⟩⟩ hm
          have hFm := (Finset.mem_filter.1 (Finset.mem_sigma.1 hm).1).2
          subst hlast
          exact ⟨⟨f, hmono, hFm.1, hFm.2⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_congr rfl hH_sum, Finset.sum_sigma']
      refine Finset.sum_bij (fun x hx =>
          have hH := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).1).2
          let q := Classical.choose hH
          (x.2, ({q} : Finset α))) ?_ ?_ ?_ ?_
      · intro ⟨H, F⟩ hx
        have hH := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).1).2
        have hF := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
        have hFrk : rk M₀ F.1 = r - 2 := hF.2
        let q := Classical.choose hH
        have hq := Classical.choose_spec hH
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩,
           Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 (List.mem_toFinset.2 hq.1))⟩,
          by dsimp only; rw [Finset.card_singleton]; omega⟩,
          ⟨hFrk, q, hq.1, Finset.coe_singleton q, H.1, hq.2, hF.1⟩⟩
      · intro ⟨H₁, F₁⟩ hx₁ ⟨H₂, F₂⟩ hx₂ heq
        have hF_eq : F₁ = F₂ := congrArg Prod.fst heq
        subst hF_eq
        have hH₁ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx₁).1).2
        have hH₂ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx₂).1).2
        have hF₁ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx₁).2).2
        have hF₂ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx₂).2).2
        let q₁ := Classical.choose hH₁
        have hq₁ := Classical.choose_spec hH₁
        let q₂ := Classical.choose hH₂
        have hq₂ := Classical.choose_spec hH₂
        have hq_eq : q₁ = q₂ := Finset.singleton_injective (congrArg Prod.snd heq)
        have hH_eq : H₁ = H₂ := by
          by_contra hne
          have hHne : H₁.1 ≠ H₂.1 := fun h => hne (Flat.ext h)
          have hinter := (hdata.cuts q₁ hq₁.1).inter_rk H₁.1 hq₁.2 H₂.1 (hq_eq ▸ hq₂.2) hHne
          have hsub : F₁.1 ⊆ H₁.1 ∩ H₂.1 := Set.subset_inter hF₁.1 hF₂.1
          have hrk_le := rk_mono M₀ hsub
          have hF₁rk : rk M₀ F₁.1 = rank M₀ - 2 := hF₁.2
          omega
        exact Sigma.ext hH_eq (by subst hH_eq; rfl)
      · intro ⟨F, S⟩ hp
        obtain ⟨hFrk, q, hqL, hSq, Hset, hHq, hFH⟩ := (Finset.mem_filter.1 hp).2
        have hHflat : M₀.IsFlat Hset := (hdata.cuts q hqL).mem_isFlat Hset hHq
        let H : Flat M₀ := ⟨Hset, hHflat⟩
        have hHmem : H ∈ absorbed := Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hqL, hHq⟩
        have hFmem : F ∈ Finset.univ.filter (fun F' : Flat M₀ => F' ≤ H ∧ rk M₀ F'.1 = r - 2) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hFH, hFrk⟩
        refine ⟨⟨H, F⟩, Finset.mem_sigma.2 ⟨hHmem, hFmem⟩, ?_⟩
        dsimp only
        refine Prod.ext rfl ?_
        have hHmem' : ∃ p ∈ L, H.1 ∈ ℋ p := ⟨q, hqL, hHq⟩
        have hqq' : Classical.choose hHmem' = q := by
          have hq' := Classical.choose_spec hHmem'
          by_contra hne
          exact Set.disjoint_left.1 (hdata.cuts_disjoint _ hq'.1 q hqL hne) hq'.2 hHq
        rw [hqq']
        exact Finset.coe_injective (by rw [Finset.coe_singleton, hSq])
      · intro ⟨_, F⟩ _
        dsimp only [w]
        rw [Finset.card_singleton, pow_one]
    rw [hU1_eq, hExcl_eq, hsplit, hAll_eq]
  rw [hPiece2, hPiece3]
  omega

/-- Computable hyperplane-homogeneous `BAbsOf r NH t` recursion for Eq. (2). -/
def BAbsOf (r : ℕ) (NH : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | t + 2 =>
      BAbsOf r NH (t + 1)
      + (∑ d ∈ Finset.range (r - 1), NH d (t + 1))
      + (t + 1) * (∑ d ∈ Finset.range (r - 2), NH d (t + 1))

lemma BAbs_eq_BAbsOf (M₀ : Matroid α) [M₀.Finite] (H : Flat M₀) (NH : ℕ → ℕ → ℕ)
    (hNH : ∀ d < rank M₀ - 1, ∀ t, 1 ≤ t → multichainsInHyperplaneAtRank M₀ H d t = NH d t) :
    ∀ t, BAbs M₀ H t = BAbsOf (rank M₀) NH t
  | 0 => rfl
  | 1 => rfl
  | t + 2 => by
    unfold BAbs BAbsOf
    rw [BAbs_eq_BAbsOf M₀ H NH hNH (t + 1)]
    have hs1 : (∑ d ∈ Finset.range (rank M₀ - 1), multichainsInHyperplaneAtRank M₀ H d (t + 1)) =
        ∑ d ∈ Finset.range (rank M₀ - 1), NH d (t + 1) :=
      Finset.sum_congr rfl fun d hd => hNH d (Finset.mem_range.1 hd) (t + 1) (by omega)
    have hs2 : (∑ d ∈ Finset.range (rank M₀ - 2), multichainsInHyperplaneAtRank M₀ H d (t + 1)) =
        ∑ d ∈ Finset.range (rank M₀ - 2), NH d (t + 1) :=
      Finset.sum_congr rfl fun d hd => hNH d (by have := Finset.mem_range.1 hd; omega) (t + 1) (by omega)
    rw [hs1, hs2]

/-- **Hyperplane-Homogeneous Closed Form (Eq. (2)):**
When every hyperplane `H` of `M₀` has the same internal multichain counts `NH d t`
(`d < rank M₀`, `t ≥ 1`) and `h_abs` hyperplanes are absorbed in total,
`A_M(t)` is given in closed form over `ℤ` solely in terms of `multichainsAtRank M₀`, `m`, `h_abs`, `NH`, and `BAbsOf`. -/
theorem seqAbsorb_multichainCount_hom (M₀ : Matroid α) [M₀.Finite]
    (L : List α) (ℋ : α → Set (Set α)) (hdata : SeqAbsorbData M₀ L ℋ)
    (NH : ℕ → ℕ → ℕ) (h_abs : ℕ)
    (hNH : ∀ H : Flat M₀, rk M₀ H.1 = rank M₀ - 1 →
      ∀ d < rank M₀, ∀ t, 1 ≤ t → multichainsInHyperplaneAtRank M₀ H d t = NH d t)
    (hcard : Nat.card { H : Flat M₀ // ∃ p ∈ L, H.1 ∈ ℋ p } = h_abs)
    {t : ℕ} (ht : 1 ≤ t) :
    let M := seqAbsorb M₀ L ℋ hdata
    let r := rank M₀
    let m := L.length
    (multichainCount M t : ℤ) =
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          (multichainsAtRank M₀ d t : ℤ) * (Nat.choose m s : ℤ) * (t : ℤ) ^ s)
      + (multichainsAtRank M₀ (r - 1) t : ℤ)
      + (h_abs : ℤ) * ((BAbsOf r NH t : ℤ) - (NH (r - 1) t : ℤ) - (NH (r - 2) t : ℤ) * (t : ℤ)) := by
  classical
  let _ : Fintype (Flat M₀) := Fintype.ofFinite _
  intro M r m
  have hr3 : 3 ≤ r := hdata.rank_ge_three
  have h1 := seqAbsorb_multichainCount_eq M₀ L ℋ hdata ht
  dsimp only at h1
  set absorbed := Finset.univ.filter (fun H : Flat M₀ => ∃ p ∈ L, H.1 ∈ ℋ p)
  set unabsorbed := Finset.univ.filter (fun H : Flat M₀ => rk M₀ H.1 = r - 1 ∧ ∀ p ∈ L, H.1 ∉ ℋ p)
  have habs_rk : ∀ H ∈ absorbed, rk M₀ H.1 = r - 1 := by
    intro H hH
    obtain ⟨p, hpL, hHp⟩ := (Finset.mem_filter.1 hH).2
    exact (hdata.cuts p hpL).mem_rk H.1 hHp
  have habs_card : absorbed.card = h_abs := by
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_excl : (∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 2) t * t) =
      h_abs * (NH (r - 2) t * t) := by
    calc ∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 2) t * t
        = ∑ _H ∈ absorbed, NH (r - 2) t * t := Finset.sum_congr rfl (fun H hH => by
            rw [hNH H (habs_rk H hH) (r - 2) (by omega) t ht])
      _ = absorbed.card * (NH (r - 2) t * t) := by rw [Finset.sum_const, smul_eq_mul]
      _ = h_abs * (NH (r - 2) t * t) := by rw [habs_card]
  have hsum_babs : (∑ H ∈ absorbed, BAbs M₀ H t) = h_abs * BAbsOf r NH t := by
    calc ∑ H ∈ absorbed, BAbs M₀ H t
        = ∑ _H ∈ absorbed, BAbsOf r NH t := Finset.sum_congr rfl (fun H hH =>
            BAbs_eq_BAbsOf M₀ H NH (fun d hd s hs => hNH H (habs_rk H hH) d (by omega) s hs) t)
      _ = absorbed.card * BAbsOf r NH t := by rw [Finset.sum_const, smul_eq_mul]
      _ = h_abs * BAbsOf r NH t := by rw [habs_card]
  have hsum_unabs : (∑ H ∈ unabsorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t) +
      h_abs * NH (r - 1) t = multichainsAtRank M₀ (r - 1) t := by
    have habs_r1 : (∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t) =
        h_abs * NH (r - 1) t := by
      calc ∑ H ∈ absorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t
          = ∑ _H ∈ absorbed, NH (r - 1) t := Finset.sum_congr rfl (fun H hH =>
              hNH H (habs_rk H hH) (r - 1) (by omega) t ht)
        _ = absorbed.card * NH (r - 1) t := by rw [Finset.sum_const, smul_eq_mul]
        _ = h_abs * NH (r - 1) t := by rw [habs_card]
    rw [← habs_r1]
    have hdisj : Disjoint unabsorbed absorbed := by
      rw [Finset.disjoint_left]; intro H hu ha
      obtain ⟨p, hpL, hHp⟩ := (Finset.mem_filter.1 ha).2
      exact (Finset.mem_filter.1 hu).2.2 p hpL hHp
    have hunion : unabsorbed ∪ absorbed = Finset.univ.filter (fun H : Flat M₀ => rk M₀ H.1 = r - 1) := by
      ext H; simp only [unabsorbed, absorbed, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨p, hpL, hHp⟩)
        · exact h
        · exact (hdata.cuts p hpL).mem_rk H.1 hHp
      · intro hrk
        by_cases hex : ∃ p ∈ L, H.1 ∈ ℋ p
        · exact Or.inr hex
        · push Not at hex; exact Or.inl ⟨hrk, hex⟩
    rw [← Finset.sum_union hdisj, hunion]
    have heq_end : ∀ H ∈ Finset.univ.filter (fun H : Flat M₀ => rk M₀ H.1 = r - 1),
        multichainsInHyperplaneAtRank M₀ H (r - 1) t = multichainsEndingAt M₀ H t := by
      intro H hH
      have hHrk : rk M₀ H.1 = r - 1 := (Finset.mem_filter.1 hH).2
      unfold multichainsInHyperplaneAtRank multichainsEndingAt
      simp only [dif_neg (by omega : t ≠ 0)]
      let _ : Fintype { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ ≤ H ∧ rk M₀ (c ⟨t - 1, by omega⟩).1 = r - 1 } :=
        Fintype.ofFinite _
      let _ : Fintype { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = H } :=
        Fintype.ofFinite _
      simp only [Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun c => ⟨c.1, c.2.1, Flat.ext (isFlat_eq_of_subset_of_rk_ge (c.1 _).2 H.2 c.2.2.1 (by omega))⟩
          invFun := fun c => ⟨c.1, c.2.1, by rw [c.2.2], by rw [c.2.2]; exact hHrk⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Finset.sum_congr rfl heq_end]
    unfold multichainsAtRank multichainsEndingAt
    simp only [dif_neg (by omega : t ≠ 0)]
    let _ : Fintype { c : Fin t → Flat M₀ // Monotone c ∧ rk M₀ (c ⟨t - 1, by omega⟩).1 = r - 1 } :=
      Fintype.ofFinite _
    let _ : ∀ H : Flat M₀, Fintype { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = H } :=
      fun _ => Fintype.ofFinite _
    simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun c _ => ⟨c.1 ⟨t - 1, by omega⟩, ⟨c.1, c.2.1, rfl⟩⟩) ?_ ?_ ?_
    · intro c _
      exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, c.2.2⟩, Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext (congrArg (fun p : Σ H : Flat M₀, { c : Fin t → Flat M₀ // Monotone c ∧ c ⟨t - 1, by omega⟩ = H } => p.2.1) h)
    · intro ⟨H, ⟨f, hmono, hlast⟩⟩ hm
      have hHrk := (Finset.mem_filter.1 (Finset.mem_sigma.1 hm).1).2
      subst hlast
      exact ⟨⟨f, hmono, hHrk⟩, Finset.mem_univ _, rfl⟩
  rw [hsum_excl, hsum_babs] at h1
  have hz1 : (multichainCount M t : ℤ) + ((h_abs : ℤ) * ((NH (r - 2) t : ℤ) * (t : ℤ))) =
      (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
          (multichainsAtRank M₀ d t : ℤ) * (Nat.choose m s : ℤ) * (t : ℤ) ^ s)
      + ((∑ H ∈ unabsorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t : ℕ) : ℤ)
      + (h_abs : ℤ) * (BAbsOf r NH t : ℤ) := by
    exact_mod_cast h1
  have hz2 : ((∑ H ∈ unabsorbed, multichainsInHyperplaneAtRank M₀ H (r - 1) t : ℕ) : ℤ) +
      (h_abs : ℤ) * (NH (r - 1) t : ℤ) = (multichainsAtRank M₀ (r - 1) t : ℤ) := by
    exact_mod_cast hsum_unabs
  linarith

end Multichains

end GeometricLatticeHPoly
