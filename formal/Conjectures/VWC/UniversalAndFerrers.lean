import Conjectures.VWC.Defs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Full Favaron Characterization, Universal VWC Theorem, Ferrers Poset, and Pigeonhole Tie-Breaking

This module proves:
1. **Berge's (1982) Neighborhood Lemma** (`card_le_card_neighborUnion_of_wellCovered`):
   in any finite well-covered graph without isolated vertices, `|S| ≤ |N(S)|` for every independent set `S`.
2. **Favaron's (1982) Full Characterization** (`favaron_iff_isVeryWellCovered`):
   `IsVeryWellCovered G ↔ Nonempty (FavaronMatching G)` (proved via Mathlib's Hall Marriage Theorem).
3. **Theorem 1.2 (Universal VWC Independence Polynomial Theorem)** (`universal_vwc_theorem`):
   exact `↔` characterization of all independence polynomials realized by VWC graphs on `2m` vertices,
   together with **Corollary 2.4** (`acyclic_eq_corona`).
4. **Lemma 4.1 (Two-Chain Ferrers Tie-Breaking Poset)** (`indepPoly_ferrers_vwc`, `indepPoly_ferrers_corona`):
   for all `d₁, d₂ ≥ 1` and `0 ≤ t ≤ d₁ * d₂`, both `G(P_t, ⊥)` and `comp(P_t) ∘ K₁` have independence
   polynomial `(1 + X)^r + r X (1 + X)^(r - 1) + t X^2 (1 + X)^(r - 2)` where `r = d₁ + d₂`.
5. **Even-`M` Pigeonhole Tie-Breaking Lemma** (`exists_tie_free_ferrers_t`):
   eliminating all adjacent coefficient ties `s_k(t) = s_{k-1}(t)` for `1 ≤ k ≤ m'`.
-/

namespace Conjectures.VWC

open SimpleGraph Polynomial

/-! ### Section 1: Berge's Neighborhood Lemma & Full Favaron (1982) Characterization -/

/-- Open neighborhood union `N(S) = {v ∈ V : ∃ u ∈ S, G.Adj u v}` of a finite vertex set `S`. -/
noncomputable def neighborUnion {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset V :=
  letI := Classical.decPred (fun v : V => ∃ u ∈ S, G.Adj u v)
  Finset.univ.filter (fun v : V => ∃ u ∈ S, G.Adj u v)

/-- Every independent set in a finite graph extends to a maximal independent set. -/
theorem exists_maximal_indepSet_superset {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ∃ M : Finset V, S ⊆ M ∧ Maximal G.IsIndepSet (M : Set V) := by
  classical
  let cands : Finset (Finset V) :=
    Finset.univ.powerset.filter (fun M : Finset V => G.IsIndepSet (M : Set V) ∧ S ⊆ M)
  have hne : cands.Nonempty := ⟨S, by simp [cands, hS]⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hne
  simp only [cands, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hM_mem
  refine ⟨M, hM_mem.2, hM_mem.1, ?_⟩
  intro t ht hMt
  set tf : Finset V := (Set.toFinite t).toFinset
  have htf : (tf : Set V) = t := Set.Finite.coe_toFinset (Set.toFinite t)
  have htf_ind : G.IsIndepSet (tf : Set V) := htf.symm ▸ ht
  have hM_sub_tf : M ⊆ tf := fun x hx => (Set.Finite.mem_toFinset (Set.toFinite t)).mpr (hMt hx)
  have htf_mem : tf ∈ cands := by
    simp only [cands, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨htf_ind, hM_mem.2.trans hM_sub_tf⟩
  have hcard_le : tf.card ≤ M.card := hM_max tf htf_mem
  have heq : M = tf := Finset.eq_of_subset_of_card_le hM_sub_tf hcard_le
  intro x hx
  have hx' : x ∈ tf := (Set.Finite.mem_toFinset (Set.toFinite t)).mpr hx
  rwa [← heq] at hx'

/-- Berge's (1982) Neighborhood Lemma: in any finite well-covered graph without isolated vertices,
    every independent set `S` satisfies `|S| ≤ |N(S)|`. -/
theorem card_le_card_neighborUnion_of_wellCovered {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hwc : IsWellCovered G) (hnoiso : ∀ v : V, ¬ G.IsIsolated v)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ (neighborUnion G S).card := by
  classical
  by_contra hlt
  push Not at hlt
  let indepAll : Finset (Finset V) :=
    Finset.univ.powerset.filter (fun T : Finset V => G.IsIndepSet (T : Set V))
  have hS_mem : S ∈ indepAll := by simp [indepAll, hS]
  let surplus : Finset V → ℕ := fun T => T.card - (neighborUnion G T).card
  obtain ⟨S_top, hStop_mem, hStop_max⟩ :=
    Finset.exists_max_image indepAll surplus ⟨S, hS_mem⟩
  let Δ := surplus S_top
  have hΔ_pos : 1 ≤ Δ := by
    have hle := hStop_max S hS_mem
    dsimp only [Δ, surplus] at hle ⊢
    omega
  let maxers : Finset (Finset V) := indepAll.filter (fun T => surplus T = Δ)
  have hmax_ne : maxers.Nonempty := ⟨S_top, by simp [maxers, hStop_mem, Δ]⟩
  obtain ⟨S₀, hS0_mem, hS0_min⟩ := Finset.exists_min_image maxers Finset.card hmax_ne
  simp only [maxers, indepAll, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and] at hS0_mem
  obtain ⟨hS0_ind, hS0_surp⟩ := hS0_mem
  have hS0_gt : (neighborUnion G S₀).card < S₀.card := by
    dsimp only [surplus] at hS0_surp; omega
  have hS0_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hS0_ne
  obtain ⟨b, hsb⟩ := G.exists_adj_iff_not_isIsolated.mpr (hnoiso s₀)
  have hb_nbr : b ∈ neighborUnion G S₀ := by
    simp only [neighborUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s₀, hs₀, hsb⟩
  obtain ⟨M, hbM, hM_max⟩ := exists_maximal_indepSet_superset G (S := {b})
    (by simp [SimpleGraph.isIndepSet_iff])
  have hb_in_M : b ∈ M := hbM (Finset.mem_singleton_self b)
  have hM_card : M.card = G.indepNum := hwc M hM_max
  set B := neighborUnion G S₀
  set I_B := M ∩ B
  set S_sub := M ∩ S₀
  set R := M \ (S₀ ∪ B)
  have hdisj_S0_B : Disjoint S₀ B := by
    rw [Finset.disjoint_left]
    intro v hvS hvB
    simp only [B, neighborUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
    obtain ⟨u, huS, huv⟩ := hvB
    exact hS0_ind huS hvS (G.ne_of_adj huv) huv
  have hM_part : M.card = I_B.card + S_sub.card + R.card := by
    have hdisj1 : Disjoint I_B S_sub :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_S0_B.symm
    have hdisj2 : Disjoint (I_B ∪ S_sub) R := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [R, Finset.mem_sdiff, Finset.mem_union] at h2
      simp only [I_B, S_sub, Finset.mem_union, Finset.mem_inter] at h1
      rcases h1 with ⟨_, hB⟩ | ⟨_, hS⟩
      · exact h2.2 (Or.inr hB)
      · exact h2.2 (Or.inl hS)
    have hunion : I_B ∪ S_sub ∪ R = M := by
      ext v
      simp only [I_B, S_sub, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hc := Finset.card_union_of_disjoint hdisj2
    rw [hunion, Finset.card_union_of_disjoint hdisj1] at hc
    exact hc
  -- `N(S_sub) ⊆ B \ I_B`
  have hN_sub : neighborUnion G S_sub ⊆ B \ I_B := by
    intro v hv
    simp only [neighborUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, hu, huv⟩ := hv
    simp only [S_sub, Finset.mem_inter] at hu
    simp only [Finset.mem_sdiff, I_B, Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · simp only [B, neighborUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hu.2, huv⟩
    · rintro ⟨hvM, _⟩
      exact hM_max.prop hu.1 hvM (G.ne_of_adj huv) huv
  have hN_card : (neighborUnion G S_sub).card + I_B.card ≤ B.card := by
    have hle := Finset.card_le_card hN_sub
    have hsub : I_B ⊆ B := Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset hsub] at hle
    have hIB_le : I_B.card ≤ B.card := Finset.card_le_card hsub
    omega
  -- `S_sub` is strictly smaller than `S₀` because `s₀ ∈ S₀ \ S_sub`
  have hs0_not_M : s₀ ∉ M := fun hs0M =>
    hM_max.prop hs0M hb_in_M (G.ne_of_adj hsb) hsb
  have hSsub_lt : S_sub.card < S₀.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro heq
    have : s₀ ∈ S_sub := heq ▸ hs₀
    exact hs0_not_M (Finset.mem_inter.mp this).1
  have hSsub_ind : G.IsIndepSet (S_sub : Set V) :=
    hS0_ind.mono (Finset.coe_subset.mpr Finset.inter_subset_right)
  have hSsub_surp_lt : surplus S_sub < Δ := by
    have hle : surplus S_sub ≤ Δ := hStop_max S_sub (by simp [indepAll, hSsub_ind])
    by_contra hge
    have heq : surplus S_sub = Δ := by omega
    have hmem : S_sub ∈ maxers := by simp [maxers, indepAll, hSsub_ind, heq]
    have hmin := hS0_min S_sub hmem
    omega
  have hkey : S_sub.card + I_B.card < S₀.card := by
    dsimp only [surplus, B] at hSsub_surp_lt hS0_surp hN_card
    omega
  -- Now `S₀ ∪ R` is an independent set strictly larger than `G.indepNum`!
  have hS0R_ind : G.IsIndepSet ((S₀ ∪ R : Finset V) : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv huv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
    rcases hu with huS | huR <;> rcases hv with hvS | hvR
    · exact hS0_ind huS hvS huv
    · intro hadj
      have hvB : v ∈ B := by
        simp only [B, neighborUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, huS, hadj⟩
      exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvB)
    · intro hadj
      have huB : u ∈ B := by
        simp only [B, neighborUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hvS, hadj.symm⟩
      exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_union_right _ huB)
    · exact hM_max.prop (Finset.mem_sdiff.mp huR).1 (Finset.mem_sdiff.mp hvR).1 huv
  have hdisj_S0_R : Disjoint S₀ R := by
    rw [Finset.disjoint_left]
    intro v hvS hvR
    exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ hvS)
  have hbig : G.indepNum < (S₀ ∪ R).card := by
    rw [Finset.card_union_of_disjoint hdisj_S0_R]
    omega
  have hle_ind : (S₀ ∪ R).card ≤ G.indepNum := hS0R_ind.card_le_indepNum
  omega

/-- Favaron's (1982) Necessity Theorem: every very well-covered graph admits a `FavaronMatching`. -/
theorem IsVeryWellCovered.exists_favaronMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvwc : IsVeryWellCovered G) : Nonempty (FavaronMatching G) := by
  classical
  obtain ⟨hwc, hnoiso, hcardV⟩ := hvwc
  obtain ⟨Y, hY⟩ := G.exists_isNIndepSet_indepNum
  set X : Finset V := Finset.univ \ Y
  have hcardY : Y.card = G.indepNum := hY.card_eq
  have hcardX : X.card = G.indepNum := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  -- Apply Mathlib's Hall Marriage Theorem between `Y` and `X`
  let nbrX : {v // v ∈ Y} → Finset {v // v ∈ X} :=
    fun y => Finset.univ.filter (fun x => G.Adj y.1 x.1)
  have hHall : ∀ s : Finset {v // v ∈ Y}, s.card ≤ (s.biUnion nbrX).card := by
    intro s
    let s' : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hs'_sub : s' ⊆ Y := by
      intro v hv
      simp only [s', Finset.mem_map, Function.Embedding.coeFn_mk] at hv
      obtain ⟨y, _, rfl⟩ := hv
      exact y.2
    have hs'_ind : G.IsIndepSet (s' : Set V) :=
      hY.isIndepSet.mono (Finset.coe_subset.mpr hs'_sub)
    have hBerge := card_le_card_neighborUnion_of_wellCovered hwc hnoiso hs'_ind
    have hcard_eq : (s.biUnion nbrX).card = (neighborUnion G s').card := by
      have hmap : (s.biUnion nbrX).map ⟨Subtype.val, Subtype.val_injective⟩ = neighborUnion G s' := by
        ext v
        simp only [Finset.mem_map, Finset.mem_biUnion, nbrX, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, neighborUnion, s']
        constructor
        · rintro ⟨⟨x, _⟩, ⟨y, hy, hadj⟩, rfl⟩
          exact ⟨y.1, ⟨y, hy, rfl⟩, hadj⟩
        · rintro ⟨u, ⟨y, hy, rfl⟩, hadj⟩
          have hvX : v ∈ X := by
            simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and]
            intro hvY
            exact hY.isIndepSet y.2 hvY (G.ne_of_adj hadj) hadj
          exact ⟨⟨v, hvX⟩, ⟨y, hy, hadj⟩, rfl⟩
      rw [← hmap, Finset.card_map]
    rw [hcard_eq]
    simpa [s', Finset.card_map] using hBerge
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbrX).mp hHall
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    simp only [Fintype.card_coe, hcardY, hcardX]
  let e : {v // v ∈ Y} ≃ {v // v ∈ X} := Equiv.ofBijective f hf_bij
  have he_adj : ∀ y : {v // v ∈ Y}, G.Adj y.1 (e y).1 := by
    intro y
    have hm := hf_mem y
    simp only [nbrX, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  let mate : V → V := fun v =>
    if hv : v ∈ Y then (e ⟨v, hv⟩).1
    else (e.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1
  have hmate_invol : ∀ v, mate (mate v) = v := by
    intro v
    by_cases hv : v ∈ Y
    · have hmX : (e ⟨v, hv⟩).1 ∈ X := (e ⟨v, hv⟩).2
      have hm_notY : (e ⟨v, hv⟩).1 ∉ Y := (Finset.mem_sdiff.mp hmX).2
      simp only [mate, dif_pos hv, dif_neg hm_notY]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)
    · have hvX : v ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hmY : (e.symm ⟨v, hvX⟩).1 ∈ Y := (e.symm ⟨v, hvX⟩).2
      simp only [mate, dif_neg hv, dif_pos hmY]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hvX⟩)
  have hmate_adj : ∀ v, G.Adj v (mate v) := by
    intro v
    by_cases hv : v ∈ Y
    · simp only [mate, dif_pos hv]
      exact he_adj ⟨v, hv⟩
    · have hvX : v ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      simp only [mate, dif_neg hv]
      have h1 := he_adj (e.symm ⟨v, hvX⟩)
      rw [e.apply_symm_apply] at h1
      exact h1.symm
  have hmate_inj : Function.Injective mate := Function.LeftInverse.injective hmate_invol
  -- Helper: any independent set missing both `v` and `mate v` has size `< G.indepNum`
  have hmiss_lt : ∀ (S : Finset V) (v : V),
      G.IsIndepSet (S : Set V) → v ∉ S → mate v ∉ S → 2 * S.card + 2 ≤ Fintype.card V := by
    intro S v hS hvS hmvS
    have hdisj1 : Disjoint S (S.image mate) := by
      rw [Finset.disjoint_left]
      intro a ha ham
      rw [Finset.mem_image] at ham
      obtain ⟨b, hb, rfl⟩ := ham
      exact hS hb ha (G.ne_of_adj (hmate_adj b)) (hmate_adj b)
    have hdisj2 : Disjoint (S ∪ S.image mate) {v, mate v} := by
      rw [Finset.disjoint_left]
      intro a ha hpair
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
      simp only [Finset.mem_union, Finset.mem_image] at ha
      rcases hpair with rfl | rfl
      · rcases ha with h1 | ⟨b, hb, hbm⟩
        · exact hvS h1
        · have : b = mate a := by rw [← hbm, hmate_invol]
          exact hmvS (this ▸ hb)
      · rcases ha with h1 | ⟨b, hb, hbm⟩
        · exact hmvS h1
        · have : b = v := hmate_inj hbm
          exact hvS (this ▸ hb)
    have hne_pair : v ≠ mate v := G.ne_of_adj (hmate_adj v)
    have hle : ((S ∪ S.image mate) ∪ {v, mate v}).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective _ hmate_inj, Finset.card_pair hne_pair] at hle
    omega
  have hp1 : ∀ v w, ¬ (G.Adj v w ∧ G.Adj (mate v) w) := by
    rintro v w ⟨h1, h2⟩
    obtain ⟨S, hwS, hS_max⟩ := exists_maximal_indepSet_superset G (S := {w})
      (by simp [SimpleGraph.isIndepSet_iff])
    have hw_in : w ∈ S := hwS (Finset.mem_singleton_self w)
    have hv_not : v ∉ S := fun hv => hS_max.prop hv hw_in (G.ne_of_adj h1) h1
    have hmv_not : mate v ∉ S := fun hmv => hS_max.prop hmv hw_in (G.ne_of_adj h2) h2
    have hlt := hmiss_lt S v hS_max.prop hv_not hmv_not
    have hScard : S.card = G.indepNum := hwc S hS_max
    omega
  have hp2 : ∀ v u w, G.Adj v u → u ≠ mate v → G.Adj (mate v) w → w ≠ v → G.Adj u w := by
    intro v u w hvu _ hmvw _
    by_contra hnotadj
    have huw_ne : u ≠ w := fun heq => hp1 v u ⟨hvu, heq ▸ hmvw⟩
    have hind2 : G.IsIndepSet (({u, w} : Finset V) : Set V) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hnotadj
      · exact fun h => hnotadj h.symm
      · exact (hab rfl).elim
    obtain ⟨S, hsub, hS_max⟩ := exists_maximal_indepSet_superset G hind2
    have huS : u ∈ S := hsub (Finset.mem_insert_self u {w})
    have hwS : w ∈ S := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hv_not : v ∉ S := fun hv => hS_max.prop hv huS (G.ne_of_adj hvu) hvu
    have hmv_not : mate v ∉ S := fun hmv => hS_max.prop hmv hwS (G.ne_of_adj hmvw) hmvw
    have hlt := hmiss_lt S v hS_max.prop hv_not hmv_not
    have hScard : S.card = G.indepNum := hwc S hS_max
    omega
  exact ⟨⟨mate, hmate_invol, hmate_adj, hp1, hp2⟩⟩

/-- Favaron's (1982) Full Characterization Theorem: a finite simple graph `G` is very well-covered
    if and only if it admits a `FavaronMatching`. -/
theorem favaron_iff_isVeryWellCovered {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsVeryWellCovered G ↔ Nonempty (FavaronMatching G) :=
  ⟨IsVeryWellCovered.exists_favaronMatching, fun ⟨M⟩ => M.isVeryWellCovered⟩

/-- Every very well-covered graph on `2m` vertices is isomorphic to `vwcGraph D H` for a preorder `D`
    and simple graph `H` on `Fin m` satisfying axioms (A) and (B). -/
theorem isVeryWellCovered_iso_vwcGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvwc : IsVeryWellCovered G) :
    ∃ (D : Fin G.indepNum → Fin G.indepNum → Prop) (H : SimpleGraph (Fin G.indepNum)),
      (∀ u, D u u) ∧
      (∀ a b c, D a b → D b c → D a c) ∧
      (∀ i j, D i j → ¬ H.Adj i j) ∧
      (∀ k i j, H.Adj k i → D i j → H.Adj k j) ∧
      Nonempty (G ≃g vwcGraph D H) := by
  classical
  obtain ⟨M⟩ := hvwc.exists_favaronMatching
  obtain ⟨Y, hY⟩ := G.exists_isNIndepSet_indepNum
  have hY_max : Maximal G.IsIndepSet (Y : Set V) := isNIndepSet_indepNum_maximal hY
  have heq_card : Fintype.card {v // v ∈ Y} = G.indepNum := by
    rw [Fintype.card_coe]; exact hY.card_eq
  let eY : Fin G.indepNum ≃ {v // v ∈ Y} := (Fintype.equivFinOfCardEq heq_card).symm
  let yVert : Fin G.indepNum → V := fun i => (eY i).1
  let xVert : Fin G.indepNum → V := fun i => M.mate (yVert i)
  have hy_mem : ∀ i, yVert i ∈ Y := fun i => (eY i).2
  have hx_not_mem : ∀ i, xVert i ∉ Y := fun i => M.indep_not_both hY.isIndepSet (hy_mem i)
  have hy_inj : Function.Injective yVert := Subtype.val_injective.comp eY.injective
  have hx_inj : Function.Injective xVert := M.mate_injective.comp hy_inj
  -- Build vertex equivalence `Fin G.indepNum × Bool ≃ V`
  let toV : Fin G.indepNum × Bool → V := fun ⟨i, b⟩ => if b then yVert i else xVert i
  have htoV_inj : Function.Injective toV := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    cases b₁ <;> cases b₂
    · exact Prod.ext (hx_inj h) rfl
    · simp only [toV, Bool.false_eq_true, ↓reduceIte] at h; exact (hx_not_mem i₁ (h ▸ hy_mem i₂)).elim
    · simp only [toV, Bool.false_eq_true, ↓reduceIte] at h; exact (hx_not_mem i₂ (h.symm ▸ hy_mem i₁)).elim
    · exact Prod.ext (hy_inj h) rfl
  have htoV_bij : Function.Bijective toV := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨htoV_inj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hvwc.2.2]
    ring
  let equivV : Fin G.indepNum × Bool ≃ V := Equiv.ofBijective toV htoV_bij
  let D : Fin G.indepNum → Fin G.indepNum → Prop := fun i j => G.Adj (yVert i) (xVert j)
  let H : SimpleGraph (Fin G.indepNum) :=
    { Adj := fun i j => G.Adj (xVert i) (xVert j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i => G.loopless.irrefl (xVert i)⟩ }
  have hrefl : ∀ i, D i i := fun i => M.mate_adj (yVert i)
  have htrans : ∀ a b c, D a b → D b c → D a c := by
    intro a b c hab hbc
    by_cases h1 : a = b
    · rwa [h1]
    by_cases h2 : b = c
    · rwa [← h2]
    have hya_ne : yVert a ≠ yVert b := fun h => h1 (hy_inj h)
    have hxc_ne : xVert c ≠ xVert b := fun h => h2 (hx_inj h).symm
    have hmy : M.mate (xVert b) = yVert b := M.mate_invol (yVert b)
    have hstep := M.p2 (xVert b) (yVert a) (xVert c) hab.symm (hmy.symm ▸ hya_ne)
      (hmy ▸ hbc) hxc_ne
    exact hstep
  have hA : ∀ i j, D i j → ¬ H.Adj i j := by
    intro i j hD hH
    exact M.p1 (yVert i) (xVert j) ⟨hD, hH⟩
  have hB : ∀ k i j, H.Adj k i → D i j → H.Adj k j := by
    intro k i j hki hij
    by_cases heq : i = j
    · rwa [← heq]
    have hxk_ne : xVert k ≠ yVert i := fun h => hx_not_mem k (h ▸ hy_mem i)
    have hxj_ne : xVert j ≠ xVert i := fun h => heq (hx_inj h).symm
    have hmy : M.mate (xVert i) = yVert i := M.mate_invol (yVert i)
    exact M.p2 (xVert i) (xVert k) (xVert j) hki.symm (hmy.symm ▸ hxk_ne) (hmy ▸ hij) hxj_ne
  let iso : vwcGraph D H ≃g G :=
    { toEquiv := equivV
      map_rel_iff' := by
        rintro ⟨i, bi⟩ ⟨j, bj⟩
        change G.Adj (toV (i, bi)) (toV (j, bj)) ↔ (vwcGraph D H).Adj (i, bi) (j, bj)
        cases bi <;> cases bj
        · rfl
        · change G.Adj (xVert i) (yVert j) ↔ G.Adj (yVert j) (xVert i)
          exact G.adj_comm _ _
        · rfl
        · simp only [toV, ite_true, vwcGraph, iff_false]
          intro hadj
          exact hY.isIndepSet (hy_mem i) (hy_mem j) (G.ne_of_adj hadj) hadj }
  exact ⟨D, H, hrefl, htrans, hA, hB, ⟨iso.symm⟩⟩

/-! ### Section 2: Universal VWC Independence Polynomial Theorem (Theorem 1.2) -/

/-- `(1 + X)^c - 1` natively in `ℕ[X]` without truncated subtraction. -/
noncomputable def nonemptyBinom (c : ℕ) : Polynomial ℕ :=
  ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset.erase ∅, (Polynomial.X : Polynomial ℕ) ^ S.card

theorem nonemptyBinom_add_one (c : ℕ) :
    nonemptyBinom c + 1 = (1 + Polynomial.X : Polynomial ℕ) ^ c := by
  have h := sum_powerset_X_pow_card (Finset.univ : Finset (Fin c))
  have hemp : (∅ : Finset (Fin c)) ∈ (Finset.univ : Finset (Fin c)).powerset := by simp
  rw [← Finset.add_sum_erase _ _ hemp] at h
  simp only [Finset.card_empty, pow_zero, Finset.card_univ, Fintype.card_fin] at h
  rw [nonemptyBinom, add_comm]
  exact h

theorem nonemptyBinom_one : nonemptyBinom 1 = Polynomial.X := by
  have h := nonemptyBinom_add_one 1
  simp only [pow_one] at h
  have h0 : (nonemptyBinom 1).coeff 0 + 1 = 1 := by
    have := congrArg (fun p : Polynomial ℕ => p.coeff 0) h; simpa using this
  ext k
  have hk := congrArg (fun p : Polynomial ℕ => p.coeff k) h
  rcases k with _ | k'
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_zero] at hk ⊢
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      add_zero] at hk
    simpa using hk

/-- The universal VWC independence polynomial associated with a simple graph `W` on `Fin r`
    and positive twin-class weights `c : Fin r → ℕ`:
    `∑_{U ∈ I(W)} (∏_{i ∈ U} ((1+X)^{c_i} - 1)) * (∏_{j ∉ U} (1+X)^{c_j})`. -/
noncomputable def universalVWCPoly {r : ℕ} (W : SimpleGraph (Fin r)) (c : Fin r → ℕ) :
    Polynomial ℕ :=
  letI := Classical.decRel W.Adj
  ∑ U ∈ Finset.univ.powerset.filter (fun U : Finset (Fin r) => W.IsIndepSet (U : Set (Fin r))),
    (∏ i ∈ U, nonemptyBinom (c i)) * (∏ j ∈ Finset.univ \ U, (1 + Polynomial.X) ^ c j)

/-- Helper: product of `∑_{S ⊆ C_i} f_i(S)` over a finite partition `C` of `U` indexed by `Fin r`. -/
private theorem sum_powerset_block_factor {U : Type*} [Fintype U] [DecidableEq U]
    {r : ℕ} (cls : U → Fin r)
    (P : Fin r → Finset (Finset U))
    (hP_sub : ∀ i S, S ∈ P i → ∀ u ∈ S, cls u = i)
    (w : Fin r → Finset U → Polynomial ℕ) :
    ∑ S ∈ (Finset.univ : Finset U).powerset.filter
        (fun S => ∀ i : Fin r, S.filter (fun u => cls u = i) ∈ P i),
      ∏ i : Fin r, w i (S.filter (fun u => cls u = i)) =
    ∏ i : Fin r, ∑ T ∈ P i, w i T := by
  classical
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun S _ => fun i => S.filter (fun u => cls u = i)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    exact Fintype.mem_piFinset.mpr hS
  · intro S₁ _ S₂ _ h
    ext u
    have hi := Finset.ext_iff.mp (congrFun h (cls u)) u
    simpa using hi
  · intro f hf
    have hf' := Fintype.mem_piFinset.mp hf
    refine ⟨Finset.univ.biUnion f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      intro i
      have heq : (Finset.univ.biUnion f).filter (fun u => cls u = i) = f i := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, huj⟩, hcu⟩
          have hj : j = i := (hP_sub j (f j) (hf' j) u huj).symm.trans hcu
          exact hj ▸ huj
        · intro hui
          exact ⟨⟨i, hui⟩, hP_sub i (f i) (hf' i) u hui⟩
      rw [heq]
      exact hf' i
    · funext i
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, huj⟩, hcu⟩
        have hj : j = i := (hP_sub j (f j) (hf' j) u huj).symm.trans hcu
        exact hj ▸ huj
      · intro hui
        exact ⟨⟨i, hui⟩, hP_sub i (f i) (hf' i) u hui⟩
  · intro _ _; rfl

/-- Necessity direction of Theorem 1.2 for any valid `(D, H)` on `U`:
    `indepPoly (vwcGraph D H) = universalVWCPoly W c` for the twin-class quotient graph `W`. -/
theorem indepPoly_vwcGraph_eq_universal {U : Type*} [Fintype U]
    (D : U → U → Prop) (H : SimpleGraph U)
    (hrefl : ∀ u, D u u)
    (htrans : ∀ a b c, D a b → D b c → D a c)
    (_hA : ∀ i j, D i j → ¬ H.Adj i j)
    (hB : ∀ k i j, H.Adj k i → D i j → H.Adj k j) :
    ∃ (r : ℕ) (W : SimpleGraph (Fin r)) (c : Fin r → ℕ),
      (∀ i, 1 ≤ c i) ∧ (∑ i, c i = Fintype.card U) ∧
      universalVWCPoly W c = indepPoly (vwcGraph D H) := by
  classical
  -- Equivalence relation `u ~ v ↔ D u v ∧ D v u` (twin classes)
  let eqv : Setoid U :=
    { r := fun u v => D u v ∧ D v u
      iseqv :=
        ⟨fun u => ⟨hrefl u, hrefl u⟩,
         fun h => ⟨h.2, h.1⟩,
         fun h1 h2 => ⟨htrans _ _ _ h1.1 h2.1, htrans _ _ _ h2.2 h1.2⟩⟩ }
  let Q := Quotient eqv
  have : Fintype Q := Quotient.fintype eqv
  let r := Fintype.card Q
  let qEquiv : Q ≃ Fin r := Fintype.equivFin Q
  let cls : U → Fin r := fun u => qEquiv (Quotient.mk eqv u)
  have hcls_surj : Function.Surjective cls :=
    qEquiv.surjective.comp Quotient.mk_surjective
  have hcls_eq : ∀ u v, cls u = cls v ↔ D u v ∧ D v u := by
    intro u v
    constructor
    · intro h
      have hq := qEquiv.injective h
      exact Quotient.exact hq
    · intro h
      exact congrArg qEquiv (Quotient.sound h)
  let rep : Fin r → U := fun i => Classical.choose (hcls_surj i)
  have hcls_rep : ∀ i, cls (rep i) = i := fun i => Classical.choose_spec (hcls_surj i)
  -- Induced partial order `P` and quotient graph `W = Hbar ⊔ comp(P)` on `Fin r`
  let Ple : Fin r → Fin r → Prop := fun i j => D (rep i) (rep j)
  have hPle_iff : ∀ u v, D u v ↔ Ple (cls u) (cls v) := by
    intro u v
    have hu : D u (rep (cls u)) ∧ D (rep (cls u)) u := (hcls_eq u _).mp (hcls_rep (cls u)).symm
    have hv : D v (rep (cls v)) ∧ D (rep (cls v)) v := (hcls_eq v _).mp (hcls_rep (cls v)).symm
    exact ⟨fun h => htrans _ _ _ hu.2 (htrans _ _ _ h hv.1),
           fun h => htrans _ _ _ hu.1 (htrans _ _ _ h hv.2)⟩
  have hPle_refl : ∀ i, Ple i i := fun i => hrefl (rep i)
  have hPle_trans : ∀ i j k, Ple i j → Ple j k → Ple i k :=
    fun _ _ _ h1 h2 => htrans _ _ _ h1 h2
  have hPle_antisymm : ∀ i j, Ple i j → Ple j i → i = j := by
    intro i j h1 h2
    have he := (hcls_eq (rep i) (rep j)).mpr ⟨h1, h2⟩
    rwa [hcls_rep i, hcls_rep j] at he
  have hH_respect : ∀ u v, H.Adj u v ↔ H.Adj (rep (cls u)) (rep (cls v)) := by
    intro u v
    have hu : D u (rep (cls u)) ∧ D (rep (cls u)) u := (hcls_eq u _).mp (hcls_rep (cls u)).symm
    have hv : D v (rep (cls v)) ∧ D (rep (cls v)) v := (hcls_eq v _).mp (hcls_rep (cls v)).symm
    constructor
    · intro huv
      have h1 : H.Adj u (rep (cls v)) := hB u v _ huv hv.1
      exact (hB (rep (cls v)) u _ h1.symm hu.1).symm
    · intro huv
      have h1 : H.Adj (rep (cls u)) v := hB _ _ v huv hv.2
      exact (hB v _ u h1.symm hu.2).symm
  let W : SimpleGraph (Fin r) :=
    { Adj := fun i j => i ≠ j ∧ (H.Adj (rep i) (rep j) ∨ Ple i j ∨ Ple j i)
      symm := ⟨fun _ _ h => ⟨h.1.symm, by
        rcases h.2 with hH | h1 | h2
        · exact Or.inl hH.symm
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let classSet : Fin r → Finset U := fun i => Finset.univ.filter (fun u => cls u = i)
  let c : Fin r → ℕ := fun i => (classSet i).card
  have hc_pos : ∀ i, 1 ≤ c i := by
    intro i
    have hmem : rep i ∈ classSet i := by simp [classSet, hcls_rep i]
    exact Finset.card_pos.mpr ⟨rep i, hmem⟩
  have hc_sum : ∑ i : Fin r, c i = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [c, classSet] using this.symm
  refine ⟨r, W, c, hc_pos, hc_sum, ?_⟩
  -- Define `maxClasses S = {i ∈ supp(S) : ¬ ∃ j ∈ supp(S), i ≠ j ∧ Ple i j}`
  let supp : Finset U → Finset (Fin r) := fun S => S.image cls
  let maxCls : Finset U → Finset (Fin r) :=
    fun S => (supp S).filter (fun i => ∀ j ∈ supp S, Ple i j → i = j)
  -- Key properties of `maxCls S`
  have hmax_sub : ∀ S : Finset U, maxCls S ⊆ supp S := fun S => Finset.filter_subset _ _
  have hmax_dom : ∀ (S : Finset U) (i : Fin r), i ∈ supp S → ∃ j ∈ maxCls S, Ple i j := by
    intro S i hi
    -- Take an element `j ∈ supp S` above `i` maximizing `|{k ∈ supp S | Ple k j}|`
    let above := (supp S).filter (fun j => Ple i j)
    have hab_ne : above.Nonempty := ⟨i, by simp [above, hi, hPle_refl i]⟩
    obtain ⟨j, hj_mem, hj_max⟩ :=
      Finset.exists_max_image above (fun k => ((supp S).filter (fun x => Ple x k)).card) hab_ne
    simp only [above, Finset.mem_filter] at hj_mem
    refine ⟨j, ?_, hj_mem.2⟩
    simp only [maxCls, Finset.mem_filter]
    refine ⟨hj_mem.1, fun k hk hjk => ?_⟩
    by_contra hne
    have hsub : (supp S).filter (fun x => Ple x j) ⊂ (supp S).filter (fun x => Ple x k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hPle_trans x j k hx.2 hjk⟩
      · have hk_in : k ∈ (supp S).filter (fun x => Ple x k) := by simp [hk, hPle_refl k]
        rw [← heq] at hk_in
        simp only [Finset.mem_filter] at hk_in
        exact hne (hPle_antisymm j k hjk hk_in.2)
    have hcard_lt := Finset.card_lt_card hsub
    have hk_ab : k ∈ above := by simp [above, hk, hPle_trans i j k hj_mem.2 hjk]
    have hle := hj_max k hk_ab
    omega
  -- If `S` is `H`-independent, then `maxCls S` is `W`-independent!
  have hmax_ind : ∀ S : Finset U, H.IsIndepSet (S : Set U) → W.IsIndepSet (maxCls S : Set (Fin r)) := by
    intro S hS
    rw [SimpleGraph.isIndepSet_iff]
    intro i hi j hj hij hW
    simp only [Finset.mem_coe, maxCls, supp, Finset.mem_filter, Finset.mem_image] at hi hj
    obtain ⟨⟨u, huS, rfl⟩, himax⟩ := hi
    obtain ⟨⟨v, hvS, rfl⟩, hjmax⟩ := hj
    rcases hW.2 with hH | h1 | h2
    · have huv : H.Adj u v := (hH_respect u v).mpr hH
      exact hS huS hvS (H.ne_of_adj huv) huv
    · exact hij (himax (cls v) ⟨v, hvS, rfl⟩ h1)
    · exact hij.symm (hjmax (cls u) ⟨u, huS, rfl⟩ h2)
  -- Conversely, for ANY `U_ind ∈ I(W)` and ANY `S : Finset U`, `maxCls S = U_ind → H.IsIndepSet S`!
  have hback_ind : ∀ (U_ind : Finset (Fin r)) (S : Finset U),
      W.IsIndepSet (U_ind : Set (Fin r)) → maxCls S = U_ind → H.IsIndepSet (S : Set U) := by
    intro U_ind S hU hmax
    rw [SimpleGraph.isIndepSet_iff]
    intro u huS v hvS _ huv
    have h1 := hmax_dom S (cls u) (Finset.mem_image_of_mem cls huS)
    have h2 := hmax_dom S (cls v) (Finset.mem_image_of_mem cls hvS)
    rw [hmax] at h1 h2
    obtain ⟨i₁, hi₁, hpu⟩ := h1
    obtain ⟨i₂, hi₂, hpv⟩ := h2
    have hH0 : H.Adj (rep (cls u)) (rep (cls v)) := (hH_respect u v).mp huv
    have hH1 : H.Adj (rep (cls u)) (rep i₂) := hB _ _ _ hH0 hpv
    have hH2 : H.Adj (rep i₁) (rep i₂) := (hB _ _ _ hH1.symm hpu).symm
    by_cases heq : i₁ = i₂
    · subst heq
      exact H.loopless.irrefl (rep i₁) hH2
    · exact hU hi₁ hi₂ heq ⟨heq, Or.inl hH2⟩
  -- For any `S` with `maxCls S = U_ind`, `downClosed D S = ⋃_{k ∈ P⁻[U_ind]} classSet k`
  let downP : Finset (Fin r) → Finset (Fin r) :=
    fun U_ind => Finset.univ.filter (fun k => ∃ i ∈ U_ind, Ple k i)
  have hmax_iff_blocks : ∀ (U_ind : Finset (Fin r)) (S : Finset U),
      W.IsIndepSet (U_ind : Set (Fin r)) →
      (maxCls S = U_ind ↔
        ∀ k : Fin r,
          (k ∈ U_ind → (S.filter (fun u => cls u = k)).Nonempty) ∧
          (k ∉ downP U_ind → S.filter (fun u => cls u = k) = ∅)) := by
    intro U_ind S hU
    constructor
    · rintro rfl k
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have hks : k ∈ supp S := hmax_sub S hk
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hks
        exact ⟨u, by simp [huS]⟩
      · ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro huS hcu
        subst hcu
        obtain ⟨i, hi, hpi⟩ := hmax_dom S (cls u) (Finset.mem_image_of_mem cls huS)
        exact hk (by simp only [downP, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi, hpi⟩)
    · intro hblk
      ext k
      simp only [maxCls, Finset.mem_filter]
      constructor
      · rintro ⟨hks, hkmax⟩
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hks
        have hkne : (S.filter (fun v => cls v = cls u)).Nonempty := ⟨u, by simp [huS]⟩
        have hkd : cls u ∈ downP U_ind := by
          by_contra hnot
          have hemp := (hblk (cls u)).2 hnot
          rw [hemp] at hkne
          exact Finset.not_nonempty_empty hkne
        simp only [downP, Finset.mem_filter, Finset.mem_univ, true_and] at hkd
        obtain ⟨i, hiU, hpi⟩ := hkd
        obtain ⟨v, hv⟩ := (hblk i).1 hiU
        simp only [Finset.mem_filter] at hv
        have his : i ∈ supp S := Finset.mem_image.mpr ⟨v, hv.1, hv.2⟩
        have heq := hkmax i his hpi
        exact heq ▸ hiU
      · intro hkU
        obtain ⟨u, hu⟩ := (hblk k).1 hkU
        simp only [Finset.mem_filter] at hu
        refine ⟨Finset.mem_image.mpr ⟨u, hu.1, hu.2⟩, fun j hj hkj => ?_⟩
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hj
        have hjd : cls v ∈ downP U_ind := by
          by_contra hnot
          have hemp := (hblk (cls v)).2 hnot
          have hmem : v ∈ S.filter (fun w => cls w = cls v) := by simp [hvS]
          rw [hemp] at hmem
          exact Finset.notMem_empty v hmem
        simp only [downP, Finset.mem_filter, Finset.mem_univ, true_and] at hjd
        obtain ⟨i, hiU, hvi⟩ := hjd
        have hki : Ple k i := hPle_trans k (cls v) i hkj hvi
        have hki_eq : k = i := by
          by_contra hne
          exact hU hkU hiU hne ⟨hne, Or.inr (Or.inl hki)⟩
        subst hki_eq
        exact hPle_antisymm k (cls v) hkj hvi
  have hdc_eq : ∀ (U_ind : Finset (Fin r)) (S : Finset U),
      maxCls S = U_ind → downClosed D S = Finset.univ.filter (fun u => cls u ∈ downP U_ind) := by
    intro U_ind S hmax
    ext u
    simp only [downClosed, downP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvS, huv⟩
      obtain ⟨i, hi, hvi⟩ := hmax_dom S (cls v) (Finset.mem_image_of_mem cls hvS)
      rw [hmax] at hi
      exact ⟨i, hi, hPle_trans _ _ _ ((hPle_iff u v).mp huv) hvi⟩
    · rintro ⟨i, hiU, hui⟩
      rw [← hmax] at hiU
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (hmax_sub S hiU)
      exact ⟨v, hvS, (hPle_iff u v).mpr hui⟩
  -- Group the RHS sum over `S ∈ I(H)` by `U_ind = maxCls S ∈ I(W)`
  let indW := Finset.univ.powerset.filter (fun U_ind : Finset (Fin r) => W.IsIndepSet (U_ind : Set (Fin r)))
  let indH := Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U))
  have hgroup :
      ∑ S ∈ indH, (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) =
      ∑ U_ind ∈ indW, ∑ S ∈ indH.filter (fun S => maxCls S = U_ind),
          (Polynomial.X : Polynomial ℕ) ^ S.card *
            (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun S hS => by
      simp only [indH, indW, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS ⊢
      exact hmax_ind S hS) _
  have hconvH :
      indepPoly (vwcGraph D H) =
      ∑ S ∈ indH, (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) := by
    rw [indepPoly_vwcGraph]
  have hconvW :
      universalVWCPoly W c =
      ∑ U_ind ∈ indW,
        (∏ i ∈ U_ind, nonemptyBinom (c i)) * (∏ j ∈ Finset.univ \ U_ind, (1 + Polynomial.X) ^ c j) := by
    unfold universalVWCPoly
    exact Finset.sum_congr (by ext S; simp [indW]) (fun _ _ => rfl)
  rw [hconvH, hconvW, hgroup]
  refine Finset.sum_congr rfl fun U_ind hU_mem => ?_
  have hU_ind : W.IsIndepSet (U_ind : Set (Fin r)) := (Finset.mem_filter.mp hU_mem).2
  -- Compute each fiber sum for fixed `U_ind ∈ indW` using `sum_powerset_block_factor`
  let Pblk : Fin r → Finset (Finset U) := fun k =>
    if k ∈ U_ind then (classSet k).powerset.erase ∅
    else if k ∈ downP U_ind then (classSet k).powerset
    else {∅}
  have hPblk_sub : ∀ k T, T ∈ Pblk k → ∀ u ∈ T, cls u = k := by
    intro k T hT u hu
    dsimp only [Pblk] at hT
    split_ifs at hT with h1 h2
    · have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
      exact (Finset.mem_filter.mp (hsub hu)).2
    · have hsub := Finset.mem_powerset.mp hT
      exact (Finset.mem_filter.mp (hsub hu)).2
    · rw [Finset.mem_singleton.mp hT] at hu
      exact (Finset.notMem_empty u hu).elim
  let wblk : Fin r → Finset U → Polynomial ℕ := fun k T =>
    if k ∈ downP U_ind then (Polynomial.X : Polynomial ℕ) ^ T.card
    else (1 + Polynomial.X : Polynomial ℕ) ^ c k
  have hfiber_eq :
      indH.filter (fun S => maxCls S = U_ind) =
      (Finset.univ : Finset U).powerset.filter
        (fun S => ∀ k : Fin r, S.filter (fun u => cls u = k) ∈ Pblk k) := by
    ext S
    simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, hmax⟩ k
      have hblk := (hmax_iff_blocks U_ind S hU_ind).mp hmax k
      dsimp only [Pblk]
      have hsub_cls : S.filter (fun u => cls u = k) ⊆ classSet k := by
        intro u hu; simp only [classSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
      split_ifs with h1 h2
      · exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp (hblk.1 h1),
          Finset.mem_powerset.mpr hsub_cls⟩
      · exact Finset.mem_powerset.mpr hsub_cls
      · exact Finset.mem_singleton.mpr (hblk.2 h2)
    · intro hforall
      have hblk : ∀ k : Fin r,
          (k ∈ U_ind → (S.filter (fun u => cls u = k)).Nonempty) ∧
          (k ∉ downP U_ind → S.filter (fun u => cls u = k) = ∅) := by
        intro k
        have hk := hforall k
        dsimp only [Pblk] at hk
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · rw [if_pos h1] at hk
          exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hk).1
        · have hnot1 : k ∉ U_ind := fun h1 => h2 (by
            simp only [downP, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨k, h1, hPle_refl k⟩)
          rw [if_neg hnot1, if_neg h2] at hk
          exact Finset.mem_singleton.mp hk
      have hmax : maxCls S = U_ind := (hmax_iff_blocks U_ind S hU_ind).mpr hblk
      exact ⟨hback_ind U_ind S hU_ind hmax, hmax⟩
  have hterm_eq : ∀ S ∈ indH.filter (fun S => maxCls S = U_ind),
      (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) =
      ∏ k : Fin r, wblk k (S.filter (fun u => cls u = k)) := by
    intro S hS
    have hmax : maxCls S = U_ind := (Finset.mem_filter.mp hS).2
    have hblk := (hmax_iff_blocks U_ind S hU_ind).mp hmax
    have hcard_S : S.card = ∑ k ∈ downP U_ind, (S.filter (fun u => cls u = k)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := cls) (s := S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib, ← Finset.sum_subset (Finset.subset_univ (downP U_ind))]
      intro k _ hk
      rw [(hblk k).2 hk, Finset.card_empty]
    have hcard_dc : Fintype.card U - (downClosed D S).card =
        ∑ k ∈ Finset.univ \ downP U_ind, c k := by
      rw [hdc_eq U_ind S hmax]
      have hcomp : Finset.univ \ Finset.univ.filter (fun u => cls u ∈ downP U_ind) =
          Finset.univ.filter (fun u => cls u ∈ Finset.univ \ downP U_ind) := by
        ext u; simp
      have h1 : Fintype.card U - (Finset.univ.filter (fun u => cls u ∈ downP U_ind)).card =
          (Finset.univ \ Finset.univ.filter (fun u => cls u ∈ downP U_ind)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      rw [h1, hcomp]
      have hfib := Finset.card_eq_sum_card_fiberwise (f := cls)
        (s := Finset.univ.filter (fun u => cls u ∈ Finset.univ \ downP U_ind))
        (t := Finset.univ \ downP U_ind) (fun u hu => (Finset.mem_filter.mp hu).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1; ext u; simp only [classSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hk, h⟩⟩
    rw [hcard_S, hcard_dc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    have hsplit_prod :
        ∏ k : Fin r, wblk k (S.filter (fun u => cls u = k)) =
        (∏ k ∈ downP U_ind, wblk k (S.filter (fun u => cls u = k))) *
        (∏ k ∈ Finset.univ \ downP U_ind, wblk k (S.filter (fun u => cls u = k))) := by
      have hdisj : Disjoint (downP U_ind) (Finset.univ \ downP U_ind) :=
        Finset.disjoint_sdiff
      have hunion : downP U_ind ∪ (Finset.univ \ downP U_ind) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit_prod]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [wblk, hk]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hnot : k ∉ downP U_ind := (Finset.mem_sdiff.mp hk).2
      simp [wblk, hnot]
  rw [Finset.sum_congr rfl hterm_eq, hfiber_eq,
      sum_powerset_block_factor cls Pblk hPblk_sub wblk]
  -- Evaluate each factor `∑ T ∈ Pblk k, wblk k T`
  have hfactor : ∀ k : Fin r,
      ∑ T ∈ Pblk k, wblk k T =
        if k ∈ U_ind then nonemptyBinom (c k) else (1 + Polynomial.X) ^ c k := by
    intro k
    dsimp only [Pblk, wblk]
    by_cases h1 : k ∈ U_ind
    · have h2 : k ∈ downP U_ind := by
        simp only [downP, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k, h1, hPle_refl k⟩
      rw [if_pos h1, if_pos h1]
      simp_rw [if_pos h2]
      let eC : Fin (c k) ≃ {u // u ∈ classSet k} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      rw [nonemptyBinom]
      refine Finset.sum_bij (fun T _ =>
        Finset.univ.filter (fun idx : Fin (c k) => (eC idx).1 ∈ T)) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_erase] at hT ⊢
        refine ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
        obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hT.1
        have huC : u ∈ classSet k := Finset.mem_powerset.mp hT.2 huT
        apply Finset.nonempty_iff_ne_empty.mp
        refine ⟨eC.symm ⟨u, huC⟩, ?_⟩
        simp [huT]
      · intro T₁ hT₁ T₂ hT₂ h
        have hsub1 := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁).2
        have hsub2 := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₂).2
        ext u
        by_cases huC : u ∈ classSet k
        · have hi := Finset.ext_iff.mp h (eC.symm ⟨u, huC⟩)
          simpa using hi
        · exact ⟨fun h1 => (huC (hsub1 h1)).elim, fun h2 => (huC (hsub2 h2)).elim⟩
      · intro A hA
        rw [Finset.mem_erase] at hA
        let T := A.image (fun idx => (eC idx).1)
        refine ⟨T, ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_powerset.mpr fun u hu => ?_⟩
          · obtain ⟨idx, hidx⟩ := Finset.nonempty_iff_ne_empty.mpr hA.1
            exact Finset.nonempty_iff_ne_empty.mp ⟨(eC idx).1, Finset.mem_image_of_mem _ hidx⟩
          · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hu
            exact (eC idx).2
        · ext idx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨idx', hidx', heq⟩
            have : idx' = idx := eC.injective (Subtype.ext heq)
            exact this ▸ hidx'
          · intro hidx
            exact ⟨idx, hidx, rfl⟩
      · intro T hT
        have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
        congr 1
        have himg : (Finset.univ.filter (fun idx : Fin (c k) => (eC idx).1 ∈ T)).image
            (Subtype.val ∘ eC) = T := by
          ext u
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          constructor
          · rintro ⟨idx, hidx, rfl⟩; exact hidx
          · intro huT
            exact ⟨eC.symm ⟨u, hsub huT⟩, by simpa using huT, by simp⟩
        rw [← Finset.card_image_of_injective _ (Subtype.val_injective.comp eC.injective), himg]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k ∈ downP U_ind
      · rw [if_pos h2]
        simp_rw [if_pos h2]
        rw [sum_powerset_X_pow_card]
      · rw [if_neg h2, Finset.sum_singleton, if_neg h2]
  rw [Finset.prod_congr rfl fun k _ => hfactor k]
  have hdisj : Disjoint U_ind (Finset.univ \ U_ind) := Finset.disjoint_sdiff
  have hunion : U_ind ∪ (Finset.univ \ U_ind) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsplit_all :
      ∏ k : Fin r, (if k ∈ U_ind then nonemptyBinom (c k) else (1 + Polynomial.X) ^ c k) =
      (∏ i ∈ U_ind, nonemptyBinom (c i)) * ∏ j ∈ Finset.univ \ U_ind, (1 + Polynomial.X) ^ c j := by
    conv_lhs => rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [hi]
    · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
  exact hsplit_all.symm

/-- Sufficiency direction of Theorem 1.2: every `(W, c)` with `c_i ≥ 1` and `∑ c_i = m`
    is realized by a VWC graph on `2m` vertices. -/
theorem universal_vwc_sufficiency {r m : ℕ} (W : SimpleGraph (Fin r)) (c : Fin r → ℕ)
    (_hc : ∀ i, 1 ≤ c i) (hsum : ∑ i, c i = m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsVeryWellCovered G ∧ G.indepNum = m ∧ indepPoly G = universalVWCPoly W c := by
  classical
  let U := (i : Fin r) × Fin (c i)
  let D : U → U → Prop := fun u v => u.1 = v.1
  let H : SimpleGraph U :=
    { Adj := fun u v => W.Adj u.1 v.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u => W.loopless.irrefl u.1⟩ }
  let G := vwcGraph D H
  have hrefl : ∀ u : U, D u u := fun _ => rfl
  have htrans : ∀ a b c : U, D a b → D b c → D a c := fun _ _ _ h1 h2 => h1.trans h2
  have hA : ∀ i j : U, D i j → ¬ H.Adj i j := fun i j hD hH => by
    dsimp only [D, H] at hD hH; rw [hD] at hH; exact W.loopless.irrefl j.1 hH
  have hB : ∀ k i j : U, H.Adj k i → D i j → H.Adj k j := fun k i j hH hD => by
    dsimp only [D, H] at hD hH ⊢; rwa [← hD]
  have hvwc : IsVeryWellCovered G := vwcGraph_vwc D H hrefl htrans hA hB
  have hind : G.indepNum = m := by
    rw [vwcGraph_indepNum D H hrefl htrans hA hB]
    simp [U, Fintype.card_sigma, Fintype.card_fin, hsum]
  -- Evaluate `indepPoly G` directly by grouping over `supp(S) = S.image Sigma.fst ∈ I(W)`
  have hpoly : indepPoly G = universalVWCPoly W c := by
    let indW := Finset.univ.powerset.filter (fun U_ind : Finset (Fin r) => W.IsIndepSet (U_ind : Set (Fin r)))
    let indH := Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U))
    have hcardU : Fintype.card U = ∑ i : Fin r, c i := by
      simp [U, Fintype.card_sigma, Fintype.card_fin]
    have hconvH :
        indepPoly G =
        ∑ S ∈ indH, (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) := by
      rw [indepPoly_vwcGraph]
    have hconvW :
        universalVWCPoly W c =
        ∑ U_ind ∈ indW,
          (∏ i ∈ U_ind, nonemptyBinom (c i)) * (∏ j ∈ Finset.univ \ U_ind, (1 + Polynomial.X) ^ c j) := by
      unfold universalVWCPoly
      exact Finset.sum_congr (by ext S; simp [indW]) (fun _ _ => rfl)
    rw [hconvH, hconvW]
    have hgroup :
        ∑ S ∈ indH, (Polynomial.X : Polynomial ℕ) ^ S.card *
            (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) =
        ∑ U_ind ∈ indW, ∑ S ∈ indH.filter (fun S => S.image Sigma.fst = U_ind),
            (Polynomial.X : Polynomial ℕ) ^ S.card *
              (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun S hS => by
        simp only [indH, indW, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS ⊢
        rw [SimpleGraph.isIndepSet_iff]
        intro i hi j hj hij hW
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi hj
        obtain ⟨u, hu, rfl⟩ := hi
        obtain ⟨v, hv, rfl⟩ := hj
        exact hS hu hv (fun h => hij (congrArg Sigma.fst h)) hW) _
    rw [hgroup]
    refine Finset.sum_congr rfl fun U_ind hU_mem => ?_
    have hU_ind : W.IsIndepSet (U_ind : Set (Fin r)) := (Finset.mem_filter.mp hU_mem).2
    let classSet : Fin r → Finset U := fun i => Finset.univ.filter (fun u => u.1 = i)
    let Pblk : Fin r → Finset (Finset U) := fun k =>
      if k ∈ U_ind then (classSet k).powerset.erase ∅ else {∅}
    have hPblk_sub : ∀ k T, T ∈ Pblk k → ∀ u ∈ T, u.1 = k := by
      intro k T hT u hu
      dsimp only [Pblk] at hT
      split_ifs at hT with h1
      · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2 hu)).2
      · rw [Finset.mem_singleton.mp hT] at hu; exact (Finset.notMem_empty u hu).elim
    let wblk : Fin r → Finset U → Polynomial ℕ := fun k T =>
      if k ∈ U_ind then (Polynomial.X : Polynomial ℕ) ^ T.card
      else (1 + Polynomial.X : Polynomial ℕ) ^ c k
    have hfiber_eq :
        indH.filter (fun S => S.image Sigma.fst = U_ind) =
        (Finset.univ : Finset U).powerset.filter
          (fun S => ∀ k : Fin r, S.filter (fun u => u.1 = k) ∈ Pblk k) := by
      ext S
      simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨_, himg⟩ k
        dsimp only [Pblk]
        have hsub : S.filter (fun u => u.1 = k) ⊆ classSet k := fun u hu => by
          simp only [classSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
        split_ifs with hk
        · rw [← himg] at hk
          obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨u, by simp [huS]⟩,
            Finset.mem_powerset.mpr hsub⟩
        · rw [Finset.mem_singleton]
          ext u
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro huS heq
          exact hk (himg ▸ Finset.mem_image.mpr ⟨u, huS, heq⟩)
      · intro hfor
        have himg : S.image Sigma.fst = U_ind := by
          ext k
          simp only [Finset.mem_image]
          have hk := hfor k
          dsimp only [Pblk] at hk
          constructor
          · rintro ⟨u, huS, rfl⟩
            by_contra hnot
            rw [if_neg hnot, Finset.mem_singleton] at hk
            have hmem : u ∈ S.filter (fun v => v.1 = u.1) := by simp [huS]
            rw [hk] at hmem
            exact Finset.notMem_empty u hmem
          · intro h1
            rw [if_pos h1, Finset.mem_erase] at hk
            obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hk.1
            simp only [Finset.mem_filter] at hu
            exact ⟨u, hu.1, hu.2⟩
        refine ⟨?_, himg⟩
        rw [SimpleGraph.isIndepSet_iff]
        intro u hu v hv _ hH
        have huU : u.1 ∈ U_ind := himg ▸ Finset.mem_image_of_mem Sigma.fst hu
        have hvU : v.1 ∈ U_ind := himg ▸ Finset.mem_image_of_mem Sigma.fst hv
        exact hU_ind huU hvU (W.ne_of_adj hH) hH
    have hterm_eq : ∀ S ∈ indH.filter (fun S => S.image Sigma.fst = U_ind),
        (Polynomial.X : Polynomial ℕ) ^ S.card *
            (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) =
        ∏ k : Fin r, wblk k (S.filter (fun u => u.1 = k)) := by
      intro S hS
      have himg : S.image Sigma.fst = U_ind := (Finset.mem_filter.mp hS).2
      have hcard_S : S.card = ∑ k ∈ U_ind, (S.filter (fun u => u.1 = k)).card := by
        rw [← himg]
        exact Finset.card_eq_sum_card_fiberwise (fun u hu => Finset.mem_image_of_mem Sigma.fst hu)
      have hdc : downClosed D S = Finset.univ.filter (fun u : U => u.1 ∈ U_ind) := by
        ext u
        simp only [downClosed, D, Finset.mem_filter, Finset.mem_univ, true_and, ← himg,
          Finset.mem_image]
        exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩⟩
      have hcard_dc : Fintype.card U - (downClosed D S).card =
          ∑ k ∈ Finset.univ \ U_ind, c k := by
        rw [hdc]
        have hcomp : Finset.univ \ Finset.univ.filter (fun u : U => u.1 ∈ U_ind) =
            Finset.univ.filter (fun u : U => u.1 ∈ Finset.univ \ U_ind) := by
          ext u; simp
        have h1 : Fintype.card U - (Finset.univ.filter (fun u : U => u.1 ∈ U_ind)).card =
            (Finset.univ \ Finset.univ.filter (fun u : U => u.1 ∈ U_ind)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        rw [h1, hcomp]
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Sigma.fst)
          (s := Finset.univ.filter (fun u : U => u.1 ∈ Finset.univ \ U_ind))
          (t := Finset.univ \ U_ind) (fun u hu => (Finset.mem_filter.mp hu).2)
        rw [hfib]
        refine Finset.sum_congr rfl fun k hk => ?_
        let embk : Fin (c k) ↪ U :=
          ⟨fun j => (⟨k, j⟩ : U), fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
        have hembk : ∀ j, embk j = (⟨k, j⟩ : U) := fun _ => rfl
        have hfeq : (Finset.univ.filter (fun u : U => u.1 ∈ Finset.univ \ U_ind)).filter (fun u => u.1 = k) =
            (Finset.univ : Finset (Fin (c k))).map embk := by
          ext ⟨k', j'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hembk]
          constructor
          · rintro ⟨_, rfl⟩; exact ⟨j', rfl⟩
          · rintro ⟨j, h⟩
            cases congrArg Sigma.fst h
            exact ⟨hk, rfl⟩
        rw [hfeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard_S, hcard_dc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
      have hdisj : Disjoint U_ind (Finset.univ \ U_ind) := Finset.disjoint_sdiff
      have hunion : U_ind ∪ (Finset.univ \ U_ind) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      conv_rhs => rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => by simp [wblk, hk]
      · refine Finset.prod_congr rfl fun k hk => by simp [wblk, (Finset.mem_sdiff.mp hk).2]
    rw [Finset.sum_congr rfl hterm_eq, hfiber_eq,
        sum_powerset_block_factor Sigma.fst Pblk hPblk_sub wblk]
    have hfactor : ∀ k : Fin r,
        ∑ T ∈ Pblk k, wblk k T =
          if k ∈ U_ind then nonemptyBinom (c k) else (1 + Polynomial.X) ^ c k := by
      intro k
      dsimp only [Pblk, wblk]
      by_cases hk : k ∈ U_ind
      · rw [if_pos hk, if_pos hk]
        simp_rw [if_pos hk]
        rw [nonemptyBinom]
        let emb : Fin (c k) ↪ U :=
          ⟨fun j => (⟨k, j⟩ : U), fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
        have hemb : ∀ j, emb j = (⟨k, j⟩ : U) := fun _ => rfl
        refine Finset.sum_bij (fun T _ => Finset.univ.filter (fun j : Fin (c k) => emb j ∈ T)) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_erase] at hT ⊢
          refine ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
          obtain ⟨⟨k', j'⟩, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hT.1
          have hk' : k' = k := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT.2 huT)).2
          subst hk'
          exact Finset.nonempty_iff_ne_empty.mp ⟨j', by simp [hemb, huT]⟩
        · intro T₁ hT₁ T₂ hT₂ h
          have hs1 := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁).2
          have hs2 := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₂).2
          ext ⟨k', j'⟩
          by_cases hk' : k' = k
          · subst hk'
            simpa [hemb] using Finset.ext_iff.mp h j'
          · constructor
            · intro h1; exact (hk' (Finset.mem_filter.mp (hs1 h1)).2).elim
            · intro h2; exact (hk' (Finset.mem_filter.mp (hs2 h2)).2).elim
        · intro A hA
          rw [Finset.mem_erase] at hA
          refine ⟨A.map emb, ?_, ?_⟩
          · rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_powerset.mpr fun u hu => ?_⟩
            · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hA.1
              exact Finset.nonempty_iff_ne_empty.mp ⟨emb j, Finset.mem_map_of_mem emb hj⟩
            · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu
              simp [classSet, hemb]
          · ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb]
            exact ⟨fun ⟨a, ha, h⟩ => (eq_of_heq (Sigma.mk.inj_iff.mp h).2) ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩
        · intro T hT
          have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
          congr 1
          have hmeq : (Finset.univ.filter (fun j : Fin (c k) => emb j ∈ T)).map emb = T := by
            ext ⟨k', j'⟩
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, heq⟩; exact heq ▸ hj
            · intro huT
              have hk' : k' = k := (Finset.mem_filter.mp (hs huT)).2
              subst hk'
              exact ⟨j', huT, rfl⟩
          rw [← Finset.card_map emb, hmeq]
      · rw [if_neg hk, if_neg hk, Finset.sum_singleton, if_neg hk]
    rw [Finset.prod_congr rfl fun k _ => hfactor k]
    have hdisj : Disjoint U_ind (Finset.univ \ U_ind) := Finset.disjoint_sdiff
    have hunion : U_ind ∪ (Finset.univ \ U_ind) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsplit_all :
        ∏ k : Fin r, (if k ∈ U_ind then nonemptyBinom (c k) else (1 + Polynomial.X) ^ c k) =
        (∏ i ∈ U_ind, nonemptyBinom (c i)) * ∏ j ∈ Finset.univ \ U_ind, (1 + Polynomial.X) ^ c j := by
      conv_lhs => rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
    exact hsplit_all
  exact ⟨U × Bool, inferInstance, G, hvwc, hind, hpoly⟩

/-- **Theorem 1.2 (Universal VWC Independence Polynomial Theorem)**:
    A polynomial `P ∈ ℕ[X]` is the independence polynomial of some very well-covered graph with
    `α(G) = m` (`|V(G)| = 2m`) if and only if `P = universalVWCPoly W c` for some finite simple
    graph `W` on `Fin r` and positive weights `c : Fin r → ℕ` summing to `m`. -/
theorem universal_vwc_theorem (m : ℕ) (P : Polynomial ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsVeryWellCovered G ∧ G.indepNum = m ∧ indepPoly G = P) ↔
    (∃ (r : ℕ) (W : SimpleGraph (Fin r)) (c : Fin r → ℕ),
      (∀ i, 1 ≤ c i) ∧ (∑ i, c i = m) ∧ universalVWCPoly W c = P) := by
  constructor
  · rintro ⟨V, hFV, G, hvwc, hind, rfl⟩
    obtain ⟨D, H, hrefl, htrans, hA, hB, ⟨e⟩⟩ := isVeryWellCovered_iso_vwcGraph hvwc
    obtain ⟨r, W, c, hc, hsum, hpoly⟩ := indepPoly_vwcGraph_eq_universal D H hrefl htrans hA hB
    refine ⟨r, W, c, hc, ?_, ?_⟩
    · simpa [Fintype.card_fin, hind] using hsum
    · rw [hpoly, ← indepPoly_congr e]
  · rintro ⟨r, W, c, hc, hsum, rfl⟩
    exact universal_vwc_sufficiency W c hc hsum

/-- Comparability graph of a reflexive-transitive relation `D`: adjacent iff distinct and comparable. -/
def compGraph {U : Type*} (D : U → U → Prop) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (D u v ∨ D v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Corollary 2.4**: Every acyclic (antisymmetric) VWC graph `G(D, H)` has the exact same
    independence polynomial as the corona graph `(H ⊔ compGraph D) ∘ K₁`. -/
theorem indepPoly_acyclic_vwc_eq_corona {U : Type*} [Fintype U]
    (D : U → U → Prop) (H : SimpleGraph U)
    (hrefl : ∀ u, D u u)
    (hanti : ∀ u v, D u v → D v u → u = v)
    (htrans : ∀ a b c, D a b → D b c → D a c)
    (hA : ∀ i j, D i j → ¬ H.Adj i j)
    (hB : ∀ k i j, H.Adj k i → D i j → H.Adj k j) :
    indepPoly (vwcGraph D H) = indepPoly (coronaGraph (H ⊔ compGraph D)) := by
  classical
  -- Use `universal_vwc_theorem` proof idea directly with `r = Fintype.card U` and `c ≡ 1`!
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let D' : Fin (Fintype.card U) → Fin (Fintype.card U) → Prop := fun i j => D (eU.symm i) (eU.symm j)
  let H' : SimpleGraph (Fin (Fintype.card U)) :=
    { Adj := fun i j => H.Adj (eU.symm i) (eU.symm j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i => H.loopless.irrefl (eU.symm i)⟩ }
  let W' : SimpleGraph (Fin (Fintype.card U)) := H' ⊔ compGraph D'
  -- Since `D` is antisymmetric, `vwcGraph D H` has singleton twin classes, so `indepPoly = universalVWCPoly W' 1`
  have hiso1 : vwcGraph D H ≃g vwcGraph D' H' :=
    { toEquiv := eU.prodCongr (Equiv.refl Bool)
      map_rel_iff' := by
        rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [vwcGraph, D', H'] }
  have hiso2 : coronaGraph (H ⊔ compGraph D) ≃g coronaGraph W' :=
    { toEquiv := eU.prodCongr (Equiv.refl Bool)
      map_rel_iff' := by
        rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [coronaGraph, W', H', compGraph, D'] }
  rw [indepPoly_congr hiso1, indepPoly_congr hiso2]
  -- Now prove `indepPoly (vwcGraph D' H') = indepPoly (coronaGraph W')`
  -- Both equal `universalVWCPoly W' (fun _ => 1)`!
  have huniv_cor : universalVWCPoly W' (fun _ => 1) = indepPoly (coronaGraph W') := by
    rw [universalVWCPoly, indepPoly_coronaGraph]
    refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
    simp_rw [nonemptyBinom_one, pow_one, Finset.prod_const]
    congr 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rw [← huniv_cor]
  -- Show `indepPoly (vwcGraph D' H') = universalVWCPoly W' (fun _ => 1)` directly via `indepPoly_vwcGraph_eq_universal`?
  -- Even simpler: direct fiberwise grouping by `max_{D'}(S)` on `Fin (Fintype.card U)`!
  have hanti' : ∀ i j, D' i j → D' j i → i = j := fun i j h1 h2 =>
    eU.symm.injective (hanti _ _ h1 h2)
  have hrefl' : ∀ i, D' i i := fun i => hrefl (eU.symm i)
  have htrans' : ∀ a b c, D' a b → D' b c → D' a c := fun _ _ _ h1 h2 => htrans _ _ _ h1 h2
  have hA' : ∀ i j, D' i j → ¬ H'.Adj i j := fun _ _ h1 h2 => hA _ _ h1 h2
  have hB' : ∀ k i j, H'.Adj k i → D' i j → H'.Adj k j := fun _ _ _ h1 h2 => hB _ _ _ h1 h2
  -- Directly compute `indepPoly_vwcGraph` via `max_{D'}`
  let m := Fintype.card U
  let maxD : Finset (Fin m) → Finset (Fin m) :=
    fun S => S.filter (fun i => ∀ j ∈ S, D' i j → i = j)
  have hmax_dom : ∀ (S : Finset (Fin m)) (i : Fin m), i ∈ S → ∃ j ∈ maxD S, D' i j := by
    intro S i hi
    let above := S.filter (fun j => D' i j)
    have hab : above.Nonempty := ⟨i, by simp [above, hi, hrefl' i]⟩
    obtain ⟨j, hj, hjmax⟩ :=
      Finset.exists_max_image above (fun k => (S.filter (fun x => D' x k)).card) hab
    simp only [above, Finset.mem_filter] at hj
    refine ⟨j, ?_, hj.2⟩
    simp only [maxD, Finset.mem_filter]
    refine ⟨hj.1, fun k hk hjk => ?_⟩
    by_contra hne
    have hsub : S.filter (fun x => D' x j) ⊂ S.filter (fun x => D' x k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, htrans' x j k hx.2 hjk⟩
      · have hkin : k ∈ S.filter (fun x => D' x k) := by simp [hk, hrefl' k]
        rw [← heq] at hkin
        exact hne (hanti' j k hjk (Finset.mem_filter.mp hkin).2)
    have hlt := Finset.card_lt_card hsub
    have hkab : k ∈ above := by simp [above, hk, htrans' i j k hj.2 hjk]
    have hle := hjmax k hkab
    omega
  let indW := Finset.univ.powerset.filter (fun A : Finset (Fin m) => W'.IsIndepSet (A : Set (Fin m)))
  let indH := Finset.univ.powerset.filter (fun S : Finset (Fin m) => H'.IsIndepSet (S : Set (Fin m)))
  have hconvH :
      indepPoly (vwcGraph D' H') =
      ∑ S ∈ indH, (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card (Fin m) - (downClosed D' S).card) := by
    rw [indepPoly_vwcGraph]
  have hconvW :
      universalVWCPoly W' (fun _ => 1) =
      ∑ A ∈ indW, (Polynomial.X : Polynomial ℕ) ^ A.card * (1 + Polynomial.X) ^ (m - A.card) := by
    unfold universalVWCPoly
    refine Finset.sum_congr (by ext S; simp [indW]) fun A _ => ?_
    simp_rw [nonemptyBinom_one, pow_one, Finset.prod_const]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  rw [hconvH, hconvW]
  have hmaps : ∀ S ∈ indH, maxD S ∈ indW := by
    intro S hS
    simp only [indH, indW, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS ⊢
    rw [SimpleGraph.isIndepSet_iff]
    intro i hi j hj hij hW
    simp only [Finset.mem_coe, maxD, Finset.mem_filter] at hi hj
    rcases hW with hH | ⟨_, h1 | h2⟩
    · exact hS hi.1 hj.1 hij hH
    · exact hij (hi.2 j hj.1 h1)
    · exact hij.symm (hj.2 i hi.1 h2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA_mem => ?_
  have hA_ind : W'.IsIndepSet (A : Set (Fin m)) := (Finset.mem_filter.mp hA_mem).2
  let belowA : Finset (Fin m) := (downClosed D' A) \ A
  have hbelow_sub : ∀ R : Finset (Fin m), R ⊆ belowA →
      (H'.IsIndepSet ((A ∪ R : Finset (Fin m)) : Set (Fin m)) ∧
       maxD (A ∪ R) = A ∧
       downClosed D' (A ∪ R) = downClosed D' A) := by
    intro R hR
    have hdom_AR : ∀ x ∈ A ∪ R, ∃ a ∈ A, D' x a := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxR
      · exact ⟨x, hxA, hrefl' x⟩
      · have hxD := (Finset.mem_sdiff.mp (hR hxR)).1
        simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and] at hxD
        exact hxD
    have hAR_ind : H'.IsIndepSet ((A ∪ R : Finset (Fin m)) : Set (Fin m)) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro u hu v hv _ huv
      obtain ⟨a₁, ha₁, hua₁⟩ := hdom_AR u hu
      obtain ⟨a₂, ha₂, hva₂⟩ := hdom_AR v hv
      have h1 : H'.Adj u a₂ := hB' u v a₂ huv hva₂
      have h2 : H'.Adj a₁ a₂ := (hB' a₂ u a₁ h1.symm hua₁).symm
      by_cases heq : a₁ = a₂
      · subst heq; exact H'.loopless.irrefl a₁ h2
      · exact hA_ind ha₁ ha₂ heq (Or.inl h2)
    have hAR_max : maxD (A ∪ R) = A := by
      ext i
      simp only [maxD, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hiAR, himax⟩
        obtain ⟨a, haA, hia⟩ := hdom_AR i (Finset.mem_union.mpr hiAR)
        have heq := himax a (Or.inl haA) hia
        exact heq ▸ haA
      · intro hiA
        refine ⟨Or.inl hiA, fun j hj hij => ?_⟩
        obtain ⟨a, haA, hja⟩ := hdom_AR j (Finset.mem_union.mpr hj)
        have hia : D' i a := htrans' i j a hij hja
        have heq : i = a := by
          by_contra hne
          exact hA_ind hiA haA hne (Or.inr ⟨hne, Or.inl hia⟩)
        subst heq
        exact hanti' i j hij hja
    have hAR_dc : downClosed D' (A ∪ R) = downClosed D' A := by
      ext u
      simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, hux⟩
        obtain ⟨a, haA, hxa⟩ := hdom_AR x hx
        exact ⟨a, haA, htrans' u x a hux hxa⟩
      · rintro ⟨a, haA, hua⟩
        exact ⟨a, Finset.mem_union_left R haA, hua⟩
    exact ⟨hAR_ind, hAR_max, hAR_dc⟩
  have hsum_pow :
      ∑ R ∈ belowA.powerset, (Polynomial.X : Polynomial ℕ) ^ (A.card + R.card) *
          (1 + Polynomial.X) ^ (m - (downClosed D' A).card) =
      (Polynomial.X : Polynomial ℕ) ^ A.card * (1 + Polynomial.X) ^ (m - A.card) := by
    have hfact : ∀ R ∈ belowA.powerset,
        (Polynomial.X : Polynomial ℕ) ^ (A.card + R.card) *
            (1 + Polynomial.X) ^ (m - (downClosed D' A).card) =
        ((Polynomial.X : Polynomial ℕ) ^ A.card * (1 + Polynomial.X) ^ (m - (downClosed D' A).card)) *
          (Polynomial.X : Polynomial ℕ) ^ R.card := by
      intro R _; rw [pow_add]; ring
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, sum_powerset_X_pow_card]
    have hA_sub_dc : A ⊆ downClosed D' A := fun a ha => by
      simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, hrefl' a⟩
    have hdc_le : (downClosed D' A).card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (downClosed D' A)
    have hA_le : A.card ≤ (downClosed D' A).card := Finset.card_le_card hA_sub_dc
    have hbelow_card : belowA.card = (downClosed D' A).card - A.card :=
      Finset.card_sdiff_of_subset hA_sub_dc
    have hexp : m - (downClosed D' A).card + belowA.card = m - A.card := by omega
    rw [mul_assoc, ← pow_add, hexp]
  rw [← hsum_pow]
  refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨hxS, hxnotA⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨?_, hxnotA⟩
    obtain ⟨a, ha, hxa⟩ := hmax_dom S x hxS
    rw [hS.2] at ha
    simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, ha, hxa⟩
  · intro S₁ hS₁ S₂ hS₂ h
    have hA1 : A ⊆ S₁ := (Finset.mem_filter.mp hS₁).2 ▸ Finset.filter_subset _ _
    have hA2 : A ⊆ S₂ := (Finset.mem_filter.mp hS₂).2 ▸ Finset.filter_subset _ _
    rw [← Finset.union_sdiff_of_subset hA1, ← Finset.union_sdiff_of_subset hA2, h]
  · intro R hR
    have hRsub : R ⊆ belowA := Finset.mem_powerset.mp hR
    have hprop := hbelow_sub R hRsub
    refine ⟨A ∪ R, ?_, ?_⟩
    · simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨hprop.1, hprop.2.1⟩
    · have hdisj : Disjoint A R := by
        rw [Finset.disjoint_left]
        intro x hxA hxR
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxA
      exact Finset.union_sdiff_cancel_left hdisj
  · intro S hS
    have hmax : maxD S = A := (Finset.mem_filter.mp hS).2
    have hA_sub_S : A ⊆ S := hmax ▸ Finset.filter_subset _ _
    have hRsub : S \ A ⊆ belowA := by
      intro x hx
      obtain ⟨hxS, hxnotA⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨?_, hxnotA⟩
      obtain ⟨a, ha, hxa⟩ := hmax_dom S x hxS
      rw [hmax] at ha
      simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, hxa⟩
    have hunion : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hA_sub_S
    have hdc_eq : downClosed D' S = downClosed D' A := by
      rw [← hunion]; exact (hbelow_sub (S \ A) hRsub).2.2
    have hcard_eq : S.card = A.card + (S \ A).card := by
      have := Finset.card_sdiff_add_card_eq_card hA_sub_S
      omega
    rw [hdc_eq, hcard_eq, Fintype.card_fin]

/-! ### Section 3: Lemma 4.1 (Two-Chain Ferrers Poset) and Even-`M` Pigeonhole Tie-Breaking -/

/-- Vertex index type `Fin d₁ ⊕ Fin d₂` for the two-chain Ferrers poset `P_t` (`r = d₁ + d₂`). -/
abbrev FerrersIdx (d₁ d₂ : ℕ) := Fin d₁ ⊕ Fin d₂

/-- Reflexive-transitive Ferrers partial order `P_t` on two chains `C₁ = Fin d₁`, `C₂ = Fin d₂`
    with exactly `t` incomparable pairs (`0 ≤ t ≤ d₁ * d₂`). -/
def ferrersRel (d₁ d₂ t : ℕ) : FerrersIdx d₁ d₂ → FerrersIdx d₁ d₂ → Prop
  | Sum.inl i₁, Sum.inl i₂ => i₁.val ≤ i₂.val
  | Sum.inr j₁, Sum.inr j₂ => j₁.val ≤ j₂.val
  | Sum.inl i, Sum.inr j => i.val * d₂ + (d₂ - 1 - j.val) < d₁ * d₂ - t
  | Sum.inr _, Sum.inl _ => False

theorem ferrersRel_refl (d₁ d₂ t : ℕ) (u : FerrersIdx d₁ d₂) : ferrersRel d₁ d₂ t u u := by
  rcases u with i | j <;> exact le_refl _

theorem ferrersRel_antisymm (d₁ d₂ t : ℕ) (u v : FerrersIdx d₁ d₂)
    (h1 : ferrersRel d₁ d₂ t u v) (h2 : ferrersRel d₁ d₂ t v u) : u = v := by
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · exact congrArg Sum.inl (Fin.ext (le_antisymm h1 h2))
  · exact h2.elim
  · exact h1.elim
  · exact congrArg Sum.inr (Fin.ext (le_antisymm h1 h2))

theorem ferrersRel_trans (d₁ d₂ t : ℕ) (a b c : FerrersIdx d₁ d₂)
    (h1 : ferrersRel d₁ d₂ t a b) (h2 : ferrersRel d₁ d₂ t b c) :
    ferrersRel d₁ d₂ t a c := by
  rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;> rcases c with i₃ | j₃
  · exact le_trans h1 h2
  · dsimp only [ferrersRel] at h1 h2 ⊢
    have hmul : i₁.val * d₂ ≤ i₂.val * d₂ := Nat.mul_le_mul_right d₂ h1
    omega
  · exact h2.elim
  · dsimp only [ferrersRel] at h1 h2 ⊢
    have hsub : d₂ - 1 - j₃.val ≤ d₂ - 1 - j₂.val := by omega
    omega
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · exact le_trans h1 h2

/-- Comparability graph `W_t = comp(P_t)` of the two-chain Ferrers poset. -/
def ferrersComp (d₁ d₂ t : ℕ) : SimpleGraph (FerrersIdx d₁ d₂) :=
  compGraph (ferrersRel d₁ d₂ t)

/-- Bipartite VWC graph `H_t = G(P_t, ⊥)` of the two-chain Ferrers poset. -/
def ferrersVWC (d₁ d₂ t : ℕ) : SimpleGraph (FerrersIdx d₁ d₂ × Bool) :=
  vwcGraph (ferrersRel d₁ d₂ t) ⊥

theorem ferrersVWC_vwc (d₁ d₂ t : ℕ) : IsVeryWellCovered (ferrersVWC d₁ d₂ t) :=
  vwcGraph_vwc _ ⊥ (ferrersRel_refl d₁ d₂ t) (ferrersRel_trans d₁ d₂ t)
    (fun _ _ _ h => h) (fun _ _ _ h _ => h)

theorem ferrersVWC_bipartite (d₁ d₂ t : ℕ) : (ferrersVWC d₁ d₂ t).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.2 then (1 : Fin 2) else (0 : Fin 2)) ?_⟩
  rintro ⟨_, bu⟩ ⟨_, bv⟩ hadj
  cases bu <;> cases bv <;> first | exact hadj.elim | simp

/-- Exact independence polynomial of `W_t = comp(P_t)`:
    `I(W_t; u) = 1 + (d₁ + d₂) u + t u^2` for all `0 ≤ t ≤ d₁ * d₂`. -/
theorem indepPoly_ferrersComp {d₁ d₂ t : ℕ} (ht : t ≤ d₁ * d₂) :
    indepPoly (ferrersComp d₁ d₂ t) =
      1 + Polynomial.C (d₁ + d₂) * Polynomial.X + Polynomial.C t * Polynomial.X ^ 2 := by
  classical
  have hcoeff : ∀ k, (indepPoly (ferrersComp d₁ d₂ t)).coeff k =
      (1 + Polynomial.C (d₁ + d₂) * Polynomial.X + Polynomial.C t * Polynomial.X ^ 2).coeff k := by
    intro k
    rw [coeff_indepPoly]
    match k with
    | 0 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero]
      have h0 : Finset.univ.powerset.filter (fun s : Finset (FerrersIdx d₁ d₂) =>
          (ferrersComp d₁ d₂ t).IsNIndepSet 0 s) = {∅} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_singleton, SimpleGraph.isNIndepSet_iff, Finset.card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simp [SimpleGraph.isIndepSet_iff], h⟩⟩
      rw [h0, Finset.card_singleton]
    | 1 =>
      have h12 : (1 : ℕ) ≠ 2 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte, zero_add,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, h12, add_zero]
      have h1 : Finset.univ.powerset.filter (fun s : Finset (FerrersIdx d₁ d₂) =>
          (ferrersComp d₁ d₂ t).IsNIndepSet 1 s) =
          Finset.univ.image (fun v : FerrersIdx d₁ d₂ => ({v} : Finset (FerrersIdx d₁ d₂))) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_image, Finset.mem_univ, SimpleGraph.isNIndepSet_iff, Finset.card_eq_one]
        constructor
        · rintro ⟨_, v, rfl⟩; exact ⟨v, rfl⟩
        · rintro ⟨v, rfl⟩; exact ⟨by simp [SimpleGraph.isIndepSet_iff], v, rfl⟩
      rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    | 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
        zero_add, Polynomial.coeff_C_mul_X, OfNat.ofNat_ne_one, Polynomial.coeff_C_mul_X_pow]
      -- The 2-element independent sets are in bijection with `{p : Fin d₁ × Fin d₂ | d₁*d₂ - t ≤ p.1*d₂ + (d₂-1-p.2)}`
      let incomp : Finset (Fin d₁ × Fin d₂) :=
        Finset.univ.filter (fun p : Fin d₁ × Fin d₂ => d₁ * d₂ - t ≤ p.1.val * d₂ + (d₂ - 1 - p.2.val))
      let mkPair : Fin d₁ × Fin d₂ → Finset (FerrersIdx d₁ d₂) :=
        fun p => {Sum.inl p.1, Sum.inr p.2}
      have hmk_inj : Function.Injective mkPair := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have h1 : Sum.inl i₁ ∈ mkPair (i₂, j₂) := h ▸ Finset.mem_insert_self _ _
        have h2 : Sum.inr j₁ ∈ mkPair (i₂, j₂) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [mkPair, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, or_false, false_or] at h1 h2
        exact Prod.ext h1 h2
      have h2_eq : Finset.univ.powerset.filter (fun s : Finset (FerrersIdx d₁ d₂) =>
          (ferrersComp d₁ d₂ t).IsNIndepSet 2 s) = incomp.image mkPair := by
        ext s
        simp only [incomp, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_image, Finset.mem_univ, SimpleGraph.isNIndepSet_iff]
        constructor
        · rintro ⟨hind, hcard⟩
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
          have hnadj : ¬ (ferrersComp d₁ d₂ t).Adj u v :=
            hind (Finset.mem_insert_self u {v}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
          rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
          · exfalso; apply hnadj; refine ⟨huv, ?_⟩
            dsimp only [ferrersRel]; omega
          · refine ⟨(i₁, j₂), ?_, rfl⟩
            by_contra hlt; push Not at hlt
            exact hnadj ⟨huv, Or.inl hlt⟩
          · refine ⟨(i₂, j₁), ?_, Finset.pair_comm _ _⟩
            by_contra hlt; push Not at hlt
            exact hnadj ⟨huv, Or.inr hlt⟩
          · exfalso; apply hnadj; refine ⟨huv, ?_⟩
            dsimp only [ferrersRel]; omega
        · rintro ⟨⟨i, j⟩, hge, rfl⟩
          dsimp only at hge
          refine ⟨?_, Finset.card_pair (by simp)⟩
          rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb hab
          simp only [mkPair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · rintro ⟨_, h1 | h2⟩
            · dsimp only [ferrersRel] at h1; omega
            · exact h2
          · rintro ⟨_, h1 | h2⟩
            · exact h1
            · dsimp only [ferrersRel] at h2; omega
          · exact (hab rfl).elim
      rw [h2_eq, Finset.card_image_of_injective _ hmk_inj]
      -- Biject `Fin d₁ × Fin d₂` with `Fin (d₁ * d₂)` via `(i, j) ↦ i * d₂ + (d₂ - 1 - j)`
      by_cases hd₂ : d₂ = 0
      · subst hd₂
        have ht0 : t = 0 := by omega
        subst ht0
        have : incomp = ∅ := by ext ⟨_, j⟩; exact Fin.elim0 j
        rw [this, Finset.card_empty]
      · have hd2_pos : 0 < d₂ := Nat.pos_of_ne_zero hd₂
        let code : Fin d₁ × Fin d₂ → ℕ := fun p => p.1.val * d₂ + (d₂ - 1 - p.2.val)
        have hcode_inj : Function.Injective code := by
          rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
          dsimp only [code] at h
          have hi1 : i₁.val = i₂.val := by
            have hq1 : (i₁.val * d₂ + (d₂ - 1 - j₁.val)) / d₂ = i₁.val := by
              rw [add_comm, Nat.add_mul_div_right _ _ hd2_pos, Nat.div_eq_of_lt (by omega), zero_add]
            have hq2 : (i₂.val * d₂ + (d₂ - 1 - j₂.val)) / d₂ = i₂.val := by
              rw [add_comm, Nat.add_mul_div_right _ _ hd2_pos, Nat.div_eq_of_lt (by omega), zero_add]
            rw [← hq1, ← hq2, h]
          have hj1 : j₁.val = j₂.val := by rw [hi1] at h; omega
          exact Prod.ext (Fin.ext hi1) (Fin.ext hj1)
        have himg_eq : incomp.image code = Finset.Ico (d₁ * d₂ - t) (d₁ * d₂) := by
          ext n
          simp only [Finset.mem_image, incomp, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          constructor
          · rintro ⟨⟨i, j⟩, hge, rfl⟩
            refine ⟨hge, ?_⟩
            dsimp only [code]
            have hi : i.val + 1 ≤ d₁ := i.isLt
            have hmul : (i.val + 1) * d₂ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ hi
            have : i.val * d₂ + d₂ = (i.val + 1) * d₂ := by ring
            omega
          · rintro ⟨hge, hlt⟩
            have hq_lt : n / d₂ < d₁ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            have hr_lt : n % d₂ < d₂ := Nat.mod_lt n hd2_pos
            let i : Fin d₁ := ⟨n / d₂, hq_lt⟩
            let j : Fin d₂ := ⟨d₂ - 1 - n % d₂, by omega⟩
            have hc_eq : code (i, j) = n := by
              dsimp only [code, i, j]
              have hdiv := Nat.div_add_mod n d₂
              have : d₂ - 1 - (d₂ - 1 - n % d₂) = n % d₂ := by omega
              rw [this, mul_comm (n / d₂) d₂]
              exact hdiv
            exact ⟨(i, j), by dsimp only [code] at hc_eq ⊢; omega, hc_eq⟩
        rw [← Finset.card_image_of_injective incomp hcode_inj, himg_eq, Nat.card_Ico]
        omega
    | k + 3 =>
      -- Every antichain in a 2-chain poset has size ≤ 2!
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      have hne1 : k + 3 ≠ 1 := by omega
      have hne2 : k + 3 ≠ 2 := by omega
      simp only [hne1, hne2, ↓reduceIte, add_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs
      obtain ⟨hind, hcard⟩ := (SimpleGraph.isNIndepSet_iff _ _ _).mp hs
      have h1 : (s.filter (fun u : FerrersIdx d₁ d₂ => u.isLeft)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
        · by_contra hne
          exact hind ha.1 hb.1 hne ⟨hne, by dsimp only [ferrersRel]; omega⟩
        · simp at hb
        · simp at ha
        · simp at ha
      have h2 : (s.filter (fun u : FerrersIdx d₁ d₂ => !u.isLeft)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
        · simp at ha
        · simp at ha
        · simp at hb
        · by_contra hne
          exact hind ha.1 hb.1 hne ⟨hne, by dsimp only [ferrersRel]; omega⟩
      have htot := Finset.card_filter_add_card_filter_not (s := s)
        (p := fun u : FerrersIdx d₁ d₂ => u.isLeft = true)
      have h2' : (s.filter (fun u : FerrersIdx d₁ d₂ => ¬ u.isLeft = true)).card ≤ 1 := by
        convert h2 using 2; ext u; cases u <;> simp
      omega
  exact Polynomial.ext hcoeff

/-- **Lemma 4.1 (Corona Form)**: for all `d₁, d₂ ≥ 1` and `0 ≤ t ≤ d₁ * d₂`,
    `I(comp(P_t) ∘ K₁; x) = (1 + x)^r + r x (1 + x)^{r-1} + t x^2 (1 + x)^{r-2}` (`r = d₁ + d₂`). -/
theorem indepPoly_ferrers_corona {d₁ d₂ t : ℕ} (_hd₁ : 1 ≤ d₁) (_hd₂ : 1 ≤ d₂) (ht : t ≤ d₁ * d₂) :
    indepPoly (coronaGraph (ferrersComp d₁ d₂ t)) =
      (1 + Polynomial.X) ^ (d₁ + d₂) +
      Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (d₁ + d₂ - 1) +
      Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (d₁ + d₂ - 2) := by
  classical
  rw [indepPoly_coronaGraph]
  -- Group by cardinality `k = S.card ∈ {0, 1, 2}`
  have hgroup :
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (FerrersIdx d₁ d₂) =>
          (ferrersComp d₁ d₂ t).IsIndepSet (S : Set (FerrersIdx d₁ d₂))),
        (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card (FerrersIdx d₁ d₂) - S.card) =
      ∑ k ∈ Finset.range 3,
        Polynomial.C ((indepPoly (ferrersComp d₁ d₂ t)).coeff k) *
          ((Polynomial.X : Polynomial ℕ) ^ k * (1 + Polynomial.X) ^ (d₁ + d₂ - k)) := by
    have hcard_tot : Fintype.card (FerrersIdx d₁ d₂) = d₁ + d₂ := by
      simp [Fintype.card_sum, Fintype.card_fin]
    have hmaps : ∀ S ∈ Finset.univ.powerset.filter (fun S : Finset (FerrersIdx d₁ d₂) =>
        (ferrersComp d₁ d₂ t).IsIndepSet (S : Set (FerrersIdx d₁ d₂))), S.card ∈ Finset.range 3 := by
      intro S hS
      rw [Finset.mem_range]
      by_contra hge
      have hpos : 0 < (indepPoly (ferrersComp d₁ d₂ t)).coeff S.card := by
        rw [coeff_indepPoly]
        exact Finset.card_pos.mpr ⟨S, by
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            SimpleGraph.isNIndepSet_iff] at hS ⊢
          exact ⟨hS, trivial⟩⟩
      rw [indepPoly_ferrersComp ht] at hpos
      have hdeg : (1 + Polynomial.C (d₁ + d₂) * Polynomial.X + Polynomial.C t * Polynomial.X ^ 2 :
          Polynomial ℕ).coeff S.card = 0 := by
        have hne0 : S.card ≠ 0 := by omega
        have hne1 : S.card ≠ 1 := by omega
        have hne2 : S.card ≠ 2 := by omega
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_mul_X_pow, hne0, hne1, hne2, ↓reduceIte, add_zero]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∀ S ∈ (Finset.univ.powerset.filter (fun S : Finset (FerrersIdx d₁ d₂) =>
        (ferrersComp d₁ d₂ t).IsIndepSet (S : Set (FerrersIdx d₁ d₂)))).filter (fun S => S.card = k),
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card (FerrersIdx d₁ d₂) - S.card) =
        (Polynomial.X : Polynomial ℕ) ^ k * (1 + Polynomial.X) ^ (d₁ + d₂ - k) := by
      intro S hS
      rw [(Finset.mem_filter.mp hS).2, hcard_tot]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, coeff_indepPoly]
    congr 1
    rw [show ((Finset.univ.powerset.filter (fun S : Finset (FerrersIdx d₁ d₂) =>
        (ferrersComp d₁ d₂ t).IsIndepSet (S : Set (FerrersIdx d₁ d₂)))).filter (fun S => S.card = k)).card =
        (Finset.univ.powerset.filter (fun S : Finset (FerrersIdx d₁ d₂) =>
        (ferrersComp d₁ d₂ t).IsNIndepSet k S)).card by
      congr 1; ext S
      simp [SimpleGraph.isNIndepSet_iff]]
    rfl
  rw [hgroup, indepPoly_ferrersComp ht]
  have h12 : (1 : ℕ) ≠ 2 := by omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.one_ne_zero,
    h12, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero, zero_add,
    map_one, pow_zero, pow_one, one_mul, Nat.sub_zero]
  ring

/-- **Lemma 4.1 (Bipartite VWC Form)**: `I(ferrersVWC d₁ d₂ t; x)` equals the exact same polynomial. -/
theorem indepPoly_ferrers_vwc {d₁ d₂ t : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (ht : t ≤ d₁ * d₂) :
    indepPoly (ferrersVWC d₁ d₂ t) =
      (1 + Polynomial.X) ^ (d₁ + d₂) +
      Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (d₁ + d₂ - 1) +
      Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (d₁ + d₂ - 2) := by
  have h1 := indepPoly_acyclic_vwc_eq_corona (ferrersRel d₁ d₂ t) ⊥
    (ferrersRel_refl d₁ d₂ t) (ferrersRel_antisymm d₁ d₂ t) (ferrersRel_trans d₁ d₂ t)
    (fun _ _ _ h => h) (fun _ _ _ h _ => h)
  rw [bot_sup_eq] at h1
  rw [ferrersVWC, h1]
  exact indepPoly_ferrers_corona hd₁ hd₂ ht

/-! ### Section 4: Even-`M` Pigeonhole Tie-Breaking Lemma -/

/-- For even `M`, consecutive binomial coefficients `C(M, j)` and `C(M, j - 1)` are NEVER equal
    for any `1 ≤ j ≤ M`. -/
theorem choose_ne_choose_pred_of_even {M j : ℕ} (hM : Even M) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    Nat.choose M j ≠ Nat.choose M (j - 1) := by
  intro heq
  obtain ⟨k, rfl⟩ := hM
  have hrec := Nat.choose_succ_right_eq (k + k) (j - 1)
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  rw [hsub, heq] at hrec
  have hpos : 0 < Nat.choose (k + k) (j - 1) := Nat.choose_pos (by omega)
  have hcancel : j = k + k - (j - 1) := Nat.eq_of_mul_eq_mul_left hpos hrec
  omega

/-- **Even-`M` Pigeonhole Tie-Breaking Lemma**:
    Given any polynomial `A ∈ ℕ[X]` with `A.coeff 0 = 1`, `A.coeff 1 = 2 * m'`, even `M = m' - 2 ≥ 2`,
    and `m' < Tmax`, there exists `t ≤ Tmax` such that the perturbed polynomial
    `P(t) = A + C t * X^2 * (1 + X)^M` has NO adjacent coefficient ties (`s_k(t) ≠ s_{k-1}(t)`)
    for all `1 ≤ k ≤ m'`. -/
theorem exists_tie_free_ferrers_t (A : Polynomial ℕ) {m' Tmax : ℕ}
    (h0 : A.coeff 0 = 1) (h1 : A.coeff 1 = 2 * m')
    (hm'_ge : 4 ≤ m') (heven : Even (m' - 2)) (hT : m' < Tmax) :
    ∃ t : ℕ, t ≤ Tmax ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m' →
        (A + Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)).coeff k ≠
        (A + Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)).coeff (k - 1) := by
  classical
  set M := m' - 2
  let Q : Polynomial ℕ := Polynomial.X ^ 2 * (1 + Polynomial.X) ^ M
  have hQ_coeff : ∀ k, Q.coeff k = if k < 2 then 0 else Nat.choose M (k - 2) := by
    intro k
    dsimp only [Q]
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hlt : k < 2
    · rw [if_pos hlt, if_neg (by omega)]
    · rw [if_neg hlt, if_pos (by omega), Polynomial.coeff_one_add_X_pow]; simp
  -- For each `k ∈ Icc 2 m'`, `Q.coeff k ≠ Q.coeff (k - 1)`
  have hQ_ne : ∀ k, 2 ≤ k → k ≤ m' → Q.coeff k ≠ Q.coeff (k - 1) := by
    intro k hk2 hkm
    rw [hQ_coeff k, hQ_coeff (k - 1)]
    by_cases hk_eq : k = 2
    · subst hk_eq
      simp
    · have h1 : ¬ k < 2 := by omega
      have h2 : ¬ k - 1 < 2 := by omega
      rw [if_neg h1, if_neg h2]
      have hsub : k - 1 - 2 = k - 2 - 1 := by omega
      rw [hsub]
      exact choose_ne_choose_pred_of_even heven (by omega) (by omega)
  -- For each `k ∈ Icc 2 m'`, at most ONE `t` makes `A.coeff k + t * Q.coeff k = A.coeff (k-1) + t * Q.coeff (k-1)`
  let badAt : ℕ → Finset ℕ := fun k =>
    (Finset.range (Tmax + 1)).filter (fun t =>
      A.coeff k + t * Q.coeff k = A.coeff (k - 1) + t * Q.coeff (k - 1))
  have hbad_le_one : ∀ k ∈ Finset.Icc 2 m', (badAt k).card ≤ 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    simp only [badAt, Finset.mem_filter] at ht₁ ht₂
    have hne := hQ_ne k hk.1 hk.2
    -- Pure `ℤ` cancellation of `(t₁ - t₂) * (Q.coeff k - Q.coeff (k - 1)) = 0`
    have hz : ((t₁ : ℤ) - (t₂ : ℤ)) * ((Q.coeff k : ℤ) - (Q.coeff (k - 1) : ℤ)) = 0 := by
      have e1 : (A.coeff k : ℤ) + (t₁ : ℤ) * (Q.coeff k : ℤ) =
                (A.coeff (k - 1) : ℤ) + (t₁ : ℤ) * (Q.coeff (k - 1) : ℤ) := by exact_mod_cast ht₁.2
      have e2 : (A.coeff k : ℤ) + (t₂ : ℤ) * (Q.coeff k : ℤ) =
                (A.coeff (k - 1) : ℤ) + (t₂ : ℤ) * (Q.coeff (k - 1) : ℤ) := by exact_mod_cast ht₂.2
      linarith
    have hq_ne_z : (Q.coeff k : ℤ) - (Q.coeff (k - 1) : ℤ) ≠ 0 := by
      intro h; exact hne (by omega)
    rcases mul_eq_zero.mp hz with ht_eq | hq_eq
    · omega
    · exact (hq_ne_z hq_eq).elim
  let allBad : Finset ℕ := (Finset.Icc 2 m').biUnion badAt
  have hallBad_card : allBad.card ≤ m' - 1 := by
    calc allBad.card
        ≤ ∑ k ∈ Finset.Icc 2 m', (badAt k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.Icc 2 m', 1 := Finset.sum_le_sum hbad_le_one
      _ = (Finset.Icc 2 m').card := by simp
      _ = m' - 1 := by rw [Nat.card_Icc]; omega
  have hrem_pos : 0 < ((Finset.range (Tmax + 1)) \ allBad).card := by
    have hle : allBad.card < (Finset.range (Tmax + 1)).card := by
      rw [Finset.card_range]; omega
    have hsub : allBad ⊆ Finset.range (Tmax + 1) := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨k, _, hkt⟩ := ht
      exact (Finset.mem_filter.mp hkt).1
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hrem_pos
  simp only [Finset.mem_sdiff, Finset.mem_range, allBad, Finset.mem_biUnion, badAt,
    Finset.mem_filter, not_exists, not_and] at ht
  refine ⟨t, by omega, fun k hk1 hkm => ?_⟩
  have hmul_assoc : Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ M = Polynomial.C t * Q := by
    dsimp only [Q]; ring
  rw [hmul_assoc, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul]
  by_cases hk_one : k = 1
  · subst hk_one
    rw [hQ_coeff 1, hQ_coeff 0]
    simp only [Nat.reduceLT, ↓reduceIte, mul_zero, add_zero, Nat.sub_self, h1, h0]
    omega
  · have hk_mem : k ∈ Finset.Icc 2 m' := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
    exact ht.2 k hk_mem ht.1

end Conjectures.VWC
