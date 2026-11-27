import Conjectures.GeometricLatticeHPoly.LowRankBarriers
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Defs

/-!
# Theorem C: Rank-4 Strict Log-Concavity Barriers & Basterfield–Kelly / Greene Inequality

This module proves:
1. **Basterfield–Kelly / Greene (`W_1 ≤ W_{r-1}`):** Unconditionally for every finite simple
   matroid `M` of rank `r ≥ 2`, the number of points is at most the number of hyperplanes.
   (Proved self-contained via downward induction on flat indicator vectors over `ℚ`.)
2. **Theorem C(1) (Melchior / Orientable Rank-4 Barrier):** Every rank-4 finite simple matroid
   satisfying Melchior's inequality `f_{12}(H) + 3 ≤ 3 ℓ_H` on every plane `H` (which holds for
   every orientable, in particular `ℝ`-realizable, regular, or graphic matroid) satisfies
   `c_1^2 > 2 c_0 c_2` and `c_2^2 > 2 c_1 c_3`, hence both `c_{\bar{L}}(t)` and `c_L(t)` are
   strictly log-concave.
3. **Theorem C(2) (Constant-Line-Size Rank-4 Barrier):** Unconditionally (with zero external
   hypotheses), every rank-4 finite simple matroid in which all lines have the same cardinality
   `a ≥ 2` satisfies `c_1^2 > 2 c_0 c_2` and `c_2^2 > 2 c_1 c_3`, hence both `c_{\bar{L}}(t)`
   and `c_L(t)` are strictly log-concave.
-/

open scoped BigOperators
open Polynomial

namespace GeometricLatticeHPoly

section BasterfieldKellyGreene

variable {α : Type*}

/-- Flats of a fixed rank `d`. -/
def FlatOfRank (M : Matroid α) (d : ℕ) : Type _ :=
  { F : Flat M // rk M F.1 = d }

instance instFiniteFlatOfRank (M : Matroid α) [M.Finite] (d : ℕ) : Finite (FlatOfRank M d) :=
  Subtype.finite

/-- The `d`-th Whitney number of the second kind `W_d(M)`. -/
noncomputable def whitney (M : Matroid α) (d : ℕ) : ℕ :=
  Nat.card (FlatOfRank M d)

/-- **Basterfield–Kelly (1968) / Greene (1970) Inequality (`W_1 ≤ W_{r-1}`):**
In every finite simple matroid `M` of rank `r ≥ 2`, the number of rank-1 flats (points) is at most
the number of rank-`(r - 1)` flats (hyperplanes). -/
theorem whitney_one_le_whitney_coatom (M : Matroid α) [M.Finite]
    (hsimp : IsSimple M) (hr : 2 ≤ rank M) :
    whitney M 1 ≤ whitney M (rank M - 1) := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (Flat M) := Fintype.ofFinite _
  let _ : Fintype (FlatOfRank M 1) := Fintype.ofFinite _
  let _ : Fintype (FlatOfRank M (rank M - 1)) := Fintype.ofFinite _
  -- Bijection `M.E ≃ FlatOfRank M 1`
  have hW1 : whitney M 1 = Fintype.card M.E := by
    unfold whitney
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun ⟨F, hF⟩ =>
          have hne : F.1.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, rk_empty] at hF; omega
          ⟨hne.some, F.2.subset_ground hne.some_mem⟩
        invFun := fun ⟨e, he⟩ =>
          ⟨⟨{e}, hsimp.isFlat_singleton he⟩, rk_singleton_of_isSimple hsimp he⟩
        left_inv := fun ⟨F, hF⟩ => by
          have hne : F.1.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, rk_empty] at hF; omega
          have heE : hne.some ∈ M.E := F.2.subset_ground hne.some_mem
          apply Subtype.ext; apply Flat.ext
          exact isFlat_eq_of_subset_of_rk_ge (hsimp.isFlat_singleton heE) F.2
            (Set.singleton_subset_iff.2 hne.some_mem)
            (by rw [hF, rk_singleton_of_isSimple hsimp heE])
        right_inv := fun ⟨e, he⟩ => by
          apply Subtype.ext
          have hne : ({e} : Set α).Nonempty := ⟨e, rfl⟩
          exact Set.mem_singleton_iff.1 hne.some_mem }
  -- Vector space `M.E → ℚ` and span `S` of hyperplane indicators
  let ind (X : Set α) : M.E → ℚ := fun p => if p.1 ∈ X then 1 else 0
  let S : Submodule ℚ (M.E → ℚ) :=
    Submodule.span ℚ (Set.range (fun H : FlatOfRank M (rank M - 1) => ind H.1.1))
  -- Covering flats of a flat `F` of rank `d ≤ rank M - 2`
  have hind_step : ∀ (d : ℕ) (hd : d ≤ rank M - 2) (F : Flat M) (hFd : rk M F.1 = d),
      let Cov := { G : Flat M // F.1 ⊂ G.1 ∧ rk M G.1 = d + 1 }
      let _ : Fintype Cov := Fintype.ofFinite _
      2 ≤ Fintype.card Cov ∧
      (∑ G : Cov, ind G.1.1) = ((Fintype.card Cov - 1 : ℕ) : ℚ) • ind F.1 + ind M.E := by
    intro d hd F hFd Cov _
    -- For each `p ∈ M.E \ F.1`, `cl(insert p F.1)` is the unique element of `Cov` containing `p`
    have hcl_mem : ∀ (p : α), p ∈ M.E → p ∉ F.1 →
        let G : Flat M := ⟨M.closure (insert p F.1), M.isFlat_closure _⟩
        F.1 ⊂ G.1 ∧ rk M G.1 = d + 1 := by
      intro p hpE hpF
      have hp_cl : p ∈ M.E \ M.closure F.1 := ⟨hpE, by rwa [F.2.closure]⟩
      have hrk : rk M (M.closure (insert p F.1)) = d + 1 := by
        rw [rk_closure, rk_insert_eq_add_one M hp_cl, hFd]
      refine ⟨ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩, hrk⟩
      · calc F.1 = M.closure F.1 := F.2.closure.symm
          _ ⊆ M.closure (insert p F.1) := M.closure_subset_closure (Set.subset_insert p F.1)
      · dsimp only at heq; rw [← heq] at hrk; omega
    have huniq : ∀ (p : α) (hpE : p ∈ M.E) (hpF : p ∉ F.1) (G : Cov),
        p ∈ G.1.1 ↔ G = ⟨⟨M.closure (insert p F.1), M.isFlat_closure _⟩, hcl_mem p hpE hpF⟩ := by
      intro p hpE hpF G
      constructor
      · intro hpG
        apply Subtype.ext; apply Flat.ext
        have hsub : M.closure (insert p F.1) ⊆ G.1.1 := by
          rw [← G.1.2.closure]
          exact M.closure_subset_closure (Set.insert_subset hpG G.2.1.subset)
        exact (isFlat_eq_of_subset_of_rk_ge (M.isFlat_closure _) G.1.2 hsub
          (by rw [G.2.2, (hcl_mem p hpE hpF).2])).symm
      · rintro rfl
        exact M.subset_closure _ (Set.insert_subset hpE F.2.subset_ground) (Set.mem_insert p F.1)
    constructor
    · -- Show `2 ≤ Fintype.card Cov`
      have hF_ne_E : F.1 ≠ M.E := fun heq => by rw [heq, rk_ground] at hFd; omega
      obtain ⟨p, hpE, hpF⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨F.2.subset_ground, hF_ne_E⟩)
      let G1 : Cov := ⟨⟨M.closure (insert p F.1), M.isFlat_closure _⟩, hcl_mem p hpE hpF⟩
      have hG1_ne_E : G1.1.1 ≠ M.E := fun heq => by
        have := G1.2.2; rw [heq, rk_ground] at this; omega
      obtain ⟨q, hqE, hqG1⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨G1.1.2.subset_ground, hG1_ne_E⟩)
      have hqF : q ∉ F.1 := fun h => hqG1 (G1.2.1.subset h)
      let G2 : Cov := ⟨⟨M.closure (insert q F.1), M.isFlat_closure _⟩, hcl_mem q hqE hqF⟩
      have hne : G1 ≠ G2 := by
        intro heq
        have hq_in_G2 : q ∈ G2.1.1 := (huniq q hqE hqF G2).2 rfl
        rw [← heq] at hq_in_G2
        exact hqG1 hq_in_G2
      have hsub : ({G1, G2} : Finset Cov) ⊆ Finset.univ := Finset.subset_univ _
      have hcard2 : ({G1, G2} : Finset Cov).card = 2 := Finset.card_pair hne
      calc 2 = ({G1, G2} : Finset Cov).card := hcard2.symm
        _ ≤ (Finset.univ : Finset Cov).card := Finset.card_le_card hsub
        _ = Fintype.card Cov := Finset.card_univ
    · -- Pointwise indicator identity
      funext p
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind]
      rw [if_pos p.2]
      by_cases hpF : p.1 ∈ F.1
      · rw [if_pos hpF, mul_one]
        have hall : ∀ G : Cov, (if p.1 ∈ G.1.1 then (1 : ℚ) else 0) = 1 :=
          fun G => if_pos (G.2.1.subset hpF)
        simp_rw [hall]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hpos : 1 ≤ Fintype.card Cov := by
          have hF_ne_E : F.1 ≠ M.E := fun heq => by rw [heq, rk_ground] at hFd; omega
          obtain ⟨q, hqE, hqF⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨F.2.subset_ground, hF_ne_E⟩)
          exact Fintype.card_pos_iff.2 ⟨⟨⟨M.closure (insert q F.1), M.isFlat_closure _⟩, hcl_mem q hqE hqF⟩⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
        ring
      · rw [if_neg hpF, mul_zero, zero_add]
        let Gp : Cov := ⟨⟨M.closure (insert p.1 F.1), M.isFlat_closure _⟩, hcl_mem p.1 p.2 hpF⟩
        rw [Finset.sum_eq_single Gp]
        · exact if_pos ((huniq p.1 p.2 hpF Gp).2 rfl)
        · intro G _ hGne
          have hnot : p.1 ∉ G.1.1 := fun h => hGne ((huniq p.1 p.2 hpF G).1 h)
          exact if_neg hnot
        · intro hmem; exact absurd (Finset.mem_univ Gp) hmem
  -- Downward induction on `k : ℕ`: every flat of rank `rank M - 2 - k` satisfies
  -- `∃ c < 0, ind F - c • ind M.E ∈ S`
  have hdown : ∀ (k : ℕ), k ≤ rank M - 2 →
      ∀ (F : Flat M), rk M F.1 = rank M - 2 - k →
        ∃ c : ℚ, c < 0 ∧ ind F.1 - c • ind M.E ∈ S := by
    intro k
    induction k with
    | zero =>
      intro _ F hFd
      have hstep := hind_step (rank M - 2) le_rfl F (by simpa using hFd)
      let Cov := { G : Flat M // F.1 ⊂ G.1 ∧ rk M G.1 = rank M - 2 + 1 }
      let _ : Fintype Cov := Fintype.ofFinite _
      obtain ⟨hm2, hsum⟩ := hstep
      have hm2' : 2 ≤ Fintype.card Cov := hm2
      have hsum_mem : (∑ G : Cov, ind G.1.1) ∈ S := by
        apply Submodule.sum_mem
        intro G _
        have hGrk : rk M G.1.1 = rank M - 1 := by have := G.2.2; omega
        exact Submodule.subset_span ⟨⟨G.1, hGrk⟩, rfl⟩
      rw [hsum] at hsum_mem
      set m : ℚ := ((Fintype.card Cov - 1 : ℕ) : ℚ)
      have hm_pos : 0 < m := by
        dsimp only [m]
        exact_mod_cast (show 0 < Fintype.card Cov - 1 by omega)
      refine ⟨-m⁻¹, by rw [neg_lt_zero]; exact inv_pos.2 hm_pos, ?_⟩
      have heq : ind F.1 - (-m⁻¹) • ind M.E = m⁻¹ • (m • ind F.1 + ind M.E) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul, neg_smul, sub_neg_eq_add]
      rw [heq]
      exact S.smul_mem m⁻¹ hsum_mem
    | succ n ih =>
      intro hn F hFd
      have hstep := hind_step (rank M - 2 - (n + 1)) (by omega) F hFd
      let Cov := { G : Flat M // F.1 ⊂ G.1 ∧ rk M G.1 = rank M - 2 - (n + 1) + 1 }
      let _ : Fintype Cov := Fintype.ofFinite _
      obtain ⟨hm2, hsum⟩ := hstep
      have hm2' : 2 ≤ Fintype.card Cov := hm2
      have hG_ih : ∀ G : Cov, ∃ c : ℚ, c < 0 ∧ ind G.1.1 - c • ind M.E ∈ S := fun G =>
        ih (by omega) G.1 (by have := G.2.2; omega)
      choose cG hcG_neg hcG_mem using hG_ih
      have hsum_mem : (∑ G : Cov, (ind G.1.1 - cG G • ind M.E)) ∈ S :=
        Submodule.sum_mem _ fun G _ => hcG_mem G
      rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_smul] at hsum_mem
      set m : ℚ := ((Fintype.card Cov - 1 : ℕ) : ℚ)
      have hm_pos : 0 < m := by
        dsimp only [m]
        exact_mod_cast (show 0 < Fintype.card Cov - 1 by omega)
      set sC : ℚ := ∑ G : Cov, cG G
      have hsC_nonpos : sC ≤ 0 := Finset.sum_nonpos fun G _ => (hcG_neg G).le
      set cF : ℚ := (sC - 1) / m
      have hcF_neg : cF < 0 := div_neg_of_neg_of_pos (by linarith) hm_pos
      refine ⟨cF, hcF_neg, ?_⟩
      have heq : ind F.1 - cF • ind M.E =
          m⁻¹ • (m • ind F.1 + ind M.E - sC • ind M.E) := by
        have hm_ne : m ≠ 0 := hm_pos.ne'
        funext p
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cF]
        field_simp [hm_ne]
        ring
      rw [heq]
      exact S.smul_mem m⁻¹ hsum_mem
  -- Evaluate at `F = ∅` (flat of rank `0 = rank M - 2 - (rank M - 2)`) to deduce `ind M.E ∈ S`
  have hindE_mem : ind M.E ∈ S := by
    obtain ⟨c0, hc0_neg, hc0_mem⟩ :=
      hdown (rank M - 2) le_rfl ⟨∅, hsimp.isFlat_empty⟩ (by simp)
    have hind0 : ind (∅ : Set α) = 0 := by funext p; simp [ind]
    rw [hind0, zero_sub] at hc0_mem
    have heq : ind M.E = (-c0)⁻¹ • (-(c0 • ind M.E)) := by
      funext p
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      have hne : c0 ≠ 0 := hc0_neg.ne
      field_simp [hne]
    rw [heq]
    exact S.smul_mem (-c0)⁻¹ hc0_mem
  -- Deduce `ind {p} ∈ S` for every `p : M.E`, hence `S = ⊤`
  have hsingle_mem : ∀ p : M.E, Pi.single p (1 : ℚ) ∈ S := by
    intro p
    have hpeq : Pi.single p (1 : ℚ) = ind ({p.1} : Set α) := by
      funext q
      by_cases hqp : q = p
      · subst hqp; simp [ind]
      · have hne : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
        simp [ind, Pi.single_eq_of_ne hqp, hne]
    rw [hpeq]
    by_cases hr2 : rank M = 2
    · exact Submodule.subset_span ⟨⟨⟨{p.1}, hsimp.isFlat_singleton p.2⟩, by
        rw [rk_singleton_of_isSimple hsimp p.2, hr2]⟩, rfl⟩
    · obtain ⟨c, _, hc_mem⟩ :=
        hdown (rank M - 3) (by omega) ⟨{p.1}, hsimp.isFlat_singleton p.2⟩
          (by rw [rk_singleton_of_isSimple hsimp p.2]; omega)
      have heq : ind ({p.1} : Set α) = (ind ({p.1} : Set α) - c • ind M.E) + c • ind M.E := by
        abel
      rw [heq]
      exact S.add_mem hc_mem (S.smul_mem c hindE_mem)
  have hStop : S = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ p : M.E, f p • Pi.single p (1 : ℚ) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact Submodule.sum_mem _ fun p _ => S.smul_mem (f p) (hsingle_mem p)
  -- Apply `finrank_le_of_span_eq_top`
  have hfinle := finrank_le_of_span_eq_top (R := ℚ) (M := M.E → ℚ) hStop
  rw [Module.finrank_fintype_fun_eq_card] at hfinle
  rw [hW1]
  unfold whitney
  rwa [Nat.card_eq_fintype_card]

end BasterfieldKellyGreene

/-! ### Theorem C: Strict Log-Concavity of Rank-4 Geometric Lattices -/

section Rank4Barriers

variable {α : Type*}

/-- Flags of ranks `(d1, d2)` in `M`. -/
def Flag2 (M : Matroid α) (d1 d2 : ℕ) : Type _ :=
  { p : FlatOfRank M d1 × FlatOfRank M d2 // p.1.1 < p.2.1 }

/-- Flags of ranks `(1, 2, 3)` in `M`. -/
def Flag123 (M : Matroid α) : Type _ :=
  { p : FlatOfRank M 1 × FlatOfRank M 2 × FlatOfRank M 3 // p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 }

instance (M : Matroid α) [M.Finite] (d1 d2 : ℕ) : Finite (Flag2 M d1 d2) := Subtype.finite
instance (M : Matroid α) [M.Finite] : Finite (Flag123 M) := Subtype.finite

noncomputable def flag2Count (M : Matroid α) (d1 d2 : ℕ) : ℕ := Nat.card (Flag2 M d1 d2)
noncomputable def flag123Count (M : Matroid α) : ℕ := Nat.card (Flag123 M)

/-- Number of lines (`rk = 2` flats) contained in a plane `H`. -/
noncomputable def planeLines (M : Matroid α) (H : FlatOfRank M 3) : ℕ :=
  Nat.card { L : FlatOfRank M 2 // L.1 < H.1 }

/-- Number of point-line flags `(p, L)` with `p < L < H` inside a plane `H`. -/
noncomputable def planePointLineFlags (M : Matroid α) (H : FlatOfRank M 3) : ℕ :=
  Nat.card { pL : FlatOfRank M 1 × FlatOfRank M 2 // pL.1.1 < pL.2.1 ∧ pL.2.1 < H.1 }

/-- Exact chain-count decomposition at rank `4`:
`c_1 = W_1 + W_2 + W_3`, `c_2 = f_{12} + f_{13} + f_{23}`, `c_3 = f_{123}`. -/
lemma rank4_chain_counts (M : Matroid α) [M.Finite] (hr : rank M = 4) :
    properChainCount M 1 = whitney M 1 + whitney M 2 + whitney M 3 ∧
    properChainCount M 2 = flag2Count M 1 2 + flag2Count M 1 3 + flag2Count M 2 3 ∧
    properChainCount M 3 = flag123Count M := by
  classical
  let _ : Fintype (ProperFlat M) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M 1) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M 2) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M 3) := Fintype.ofFinite _
  let _ (d : ℕ) : Fintype (FlatOfRank M d) := Fintype.ofFinite _
  let _ (d1 d2 : ℕ) : Fintype (Flag2 M d1 d2) := Fintype.ofFinite _
  let _ : Fintype (Flag123 M) := Fintype.ofFinite _
  -- Helper: any flat of rank `d ∈ {1, 2, 3}` is a `ProperFlat M`
  let ofRankProper {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (F : FlatOfRank M d) : ProperFlat M :=
    ⟨F.1.1, F.1.2,
      fun h0 => by have := F.2; rw [h0, rk_closure, rk_empty] at this; omega,
      fun hE => by have := F.2; rw [hE, rk_ground, hr] at this; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · -- c_1 = W_1 + W_2 + W_3
    unfold properChainCount whitney
    simp only [Nat.card_eq_fintype_card]
    let e : ProperChain M 1 ≃ FlatOfRank M 1 ⊕ FlatOfRank M 2 ⊕ FlatOfRank M 3 :=
      { toFun := fun c =>
          let F := c.1 0
          if h1 : rk M F.1 = 1 then Sum.inl ⟨F.toFlat, h1⟩
          else if h2 : rk M F.1 = 2 then Sum.inr (Sum.inl ⟨F.toFlat, h2⟩)
          else Sum.inr (Sum.inr ⟨F.toFlat, by change rk M F.1 = 3; have := F.rk_pos; have := F.rk_lt_rank; omega⟩)
        invFun := fun s =>
          match s with
          | Sum.inl F => ⟨fun _ => ofRankProper (by omega) (by omega) F, fun i j h => by omega⟩
          | Sum.inr (Sum.inl F) => ⟨fun _ => ofRankProper (by omega) (by omega) F, fun i j h => by omega⟩
          | Sum.inr (Sum.inr F) => ⟨fun _ => ofRankProper (by omega) (by omega) F, fun i j h => by omega⟩
        left_inv := fun c => by
          apply Subtype.ext; funext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          dsimp only
          split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with F | F | F
          · dsimp only [ofRankProper]; rw [dif_pos F.2]; rfl
          · dsimp only [ofRankProper]; rw [dif_neg (by have := F.2; omega), dif_pos F.2]; rfl
          · dsimp only [ofRankProper]; rw [dif_neg (by have := F.2; omega), dif_neg (by have := F.2; omega)]; rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, add_assoc]
  · -- c_2 = f_{12} + f_{13} + f_{23}
    unfold properChainCount flag2Count
    simp only [Nat.card_eq_fintype_card]
    let e : ProperChain M 2 ≃ Flag2 M 1 2 ⊕ Flag2 M 1 3 ⊕ Flag2 M 2 3 :=
      { toFun := fun c =>
          let F0 := c.1 0; let F1 := c.1 1
          have hlt : rk M F0.1 < rk M F1.1 :=
            rk_lt_of_isFlat_ssubset F0.2.1 F1.2.1 (c.2 (show (0 : Fin 2) < 1 by decide))
          have h0pos := F0.rk_pos; have h1lt := F1.rk_lt_rank
          if h12 : rk M F0.1 = 1 ∧ rk M F1.1 = 2 then
            Sum.inl ⟨(⟨F0.toFlat, h12.1⟩, ⟨F1.toFlat, h12.2⟩), c.2 (show (0 : Fin 2) < 1 by decide)⟩
          else if h13 : rk M F0.1 = 1 ∧ rk M F1.1 = 3 then
            Sum.inr (Sum.inl ⟨(⟨F0.toFlat, h13.1⟩, ⟨F1.toFlat, h13.2⟩), c.2 (show (0 : Fin 2) < 1 by decide)⟩)
          else
            Sum.inr (Sum.inr ⟨(⟨F0.toFlat, by change rk M F0.1 = 2; omega⟩,
              ⟨F1.toFlat, by change rk M F1.1 = 3; omega⟩), c.2 (show (0 : Fin 2) < 1 by decide)⟩)
        invFun := fun s =>
          match s with
          | Sum.inl ⟨(F, G), hFG⟩ =>
            ⟨fun i => if i = 0 then ofRankProper (by omega) (by omega) F else ofRankProper (by omega) (by omega) G,
             fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [ofRankProper]; exact hFG⟩
          | Sum.inr (Sum.inl ⟨(F, G), hFG⟩) =>
            ⟨fun i => if i = 0 then ofRankProper (by omega) (by omega) F else ofRankProper (by omega) (by omega) G,
             fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [ofRankProper]; exact hFG⟩
          | Sum.inr (Sum.inr ⟨(F, G), hFG⟩) =>
            ⟨fun i => if i = 0 then ofRankProper (by omega) (by omega) F else ofRankProper (by omega) (by omega) G,
             fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [ofRankProper]; exact hFG⟩
        left_inv := fun c => by
          apply Subtype.ext; funext i
          dsimp only
          split_ifs <;> fin_cases i <;> rfl
        right_inv := fun s => by
          rcases s with ⟨⟨F, G⟩, hFG⟩ | ⟨⟨F, G⟩, hFG⟩ | ⟨⟨F, G⟩, hFG⟩
          · dsimp only [ofRankProper]
            rw [dif_pos ⟨F.2, G.2⟩]; rfl
          · dsimp only [ofRankProper]
            rw [dif_neg (by rintro ⟨_, h2⟩; change rk M G.1.1 = 2 at h2; have := G.2; omega), dif_pos ⟨F.2, G.2⟩]; rfl
          · dsimp only [ofRankProper]
            rw [dif_neg (by rintro ⟨h1, _⟩; change rk M F.1.1 = 1 at h1; have := F.2; omega),
                dif_neg (by rintro ⟨h1, _⟩; change rk M F.1.1 = 1 at h1; have := F.2; omega)]; rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, add_assoc]
  · -- c_3 = f_{123}
    unfold properChainCount flag123Count
    simp only [Nat.card_eq_fintype_card]
    let e : ProperChain M 3 ≃ Flag123 M :=
      { toFun := fun c =>
          have h01 := rk_lt_of_isFlat_ssubset (c.1 0).2.1 (c.1 1).2.1 (c.2 (show (0 : Fin 3) < 1 by decide))
          have h12 := rk_lt_of_isFlat_ssubset (c.1 1).2.1 (c.1 2).2.1 (c.2 (show (1 : Fin 3) < 2 by decide))
          have h0p := (c.1 0).rk_pos
          have h2t := (c.1 2).rk_lt_rank
          ⟨(⟨(c.1 0).toFlat, by change rk M (c.1 0).1 = 1; omega⟩,
            ⟨(c.1 1).toFlat, by change rk M (c.1 1).1 = 2; omega⟩,
            ⟨(c.1 2).toFlat, by change rk M (c.1 2).1 = 3; omega⟩),
           c.2 (show (0 : Fin 3) < 1 by decide), c.2 (show (1 : Fin 3) < 2 by decide)⟩
        invFun := fun ⟨(F0, F1, F2), h01, h12⟩ =>
          ⟨fun i => if i = 0 then ofRankProper (by omega) (by omega) F0
                    else if i = 1 then ofRankProper (by omega) (by omega) F1
                    else ofRankProper (by omega) (by omega) F2,
           fun a b hab => by
             fin_cases a <;> fin_cases b <;> simp_all [ofRankProper]
             · exact h01
             · exact lt_trans (α := Flat M) h01 h12
             · exact h12⟩
        left_inv := fun c => by
          apply Subtype.ext; funext i; fin_cases i <;> rfl
        right_inv := fun ⟨(F0, F1, F2), _, _⟩ => rfl }
    exact Fintype.card_congr e

/-- Universal rank-4 simple-matroid flag inequalities. -/
lemma rank4_universal_bounds (M : Matroid α) [M.Finite] (hsimp : IsSimple M) (hr : rank M = 4) :
    flag2Count M 1 2 ≤ whitney M 1 * whitney M 2 ∧
    flag2Count M 1 3 ≤ whitney M 1 * whitney M 3 ∧
    flag2Count M 2 3 ≤ whitney M 2 * whitney M 3 ∧
    2 * whitney M 2 ≤ flag2Count M 1 2 ∧
    3 * whitney M 3 ≤ flag2Count M 1 3 ∧
    3 * whitney M 1 ≤ flag2Count M 1 3 ∧
    0 < flag2Count M 1 2 ∧ 0 < flag2Count M 1 3 ∧ 0 < flag2Count M 2 3 := by
  classical
  let _ (d : ℕ) : Fintype (FlatOfRank M d) := Fintype.ofFinite _
  let _ (d1 d2 : ℕ) : Fintype (Flag2 M d1 d2) := Fintype.ofFinite _
  have hle_prod : ∀ d1 d2, flag2Count M d1 d2 ≤ whitney M d1 * whitney M d2 := by
    intro d1 d2
    unfold flag2Count whitney
    simp only [Nat.card_eq_fintype_card, ← Fintype.card_prod]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  -- Every flat `F` of rank `d` contains at least `d` points (from any basis of `F`)
  have hpts_ge_rk : ∀ (d : ℕ) (hd : 2 ≤ d) (F : FlatOfRank M d),
      d ≤ Fintype.card { P : FlatOfRank M 1 // P.1 < F.1 } := by
    intro d hd F
    obtain ⟨I, hI⟩ := M.exists_isBasis F.1.1 F.1.2.subset_ground
    have hIfin : I.Finite := M.ground_finite.subset hI.indep.subset_ground
    have hIcard : hIfin.toFinset.card = d := by
      rw [← Set.ncard_eq_toFinset_card I hIfin, ← rk_eq_ncard_of_isBasis M hI, F.2]
    let φ : { x : α // x ∈ hIfin.toFinset } → { P : FlatOfRank M 1 // P.1 < F.1 } :=
      fun ⟨x, hx⟩ =>
        have hxI : x ∈ I := (hIfin.mem_toFinset).1 hx
        have hxE : x ∈ M.E := hI.indep.subset_ground hxI
        ⟨⟨⟨{x}, hsimp.isFlat_singleton hxE⟩, rk_singleton_of_isSimple hsimp hxE⟩,
         show ({x} : Set α) ⊂ F.1.1 from
           ssubset_iff_subset_ne.2 ⟨Set.singleton_subset_iff.2 (hI.subset hxI), fun heq => by
             have h1 : rk M ({x} : Set α) = 1 := rk_singleton_of_isSimple hsimp hxE
             rw [heq, F.2] at h1; omega⟩⟩
    have hφ_inj : Function.Injective φ := fun _ _ h =>
      Subtype.ext (Set.singleton_eq_singleton_iff.1 (congrArg (fun q => q.1.1.1) h))
    have := Fintype.card_le_of_injective φ hφ_inj
    rwa [Fintype.card_coe, hIcard] at this
  have h2W2 : 2 * whitney M 2 ≤ flag2Count M 1 2 := by
    unfold whitney flag2Count
    simp only [Nat.card_eq_fintype_card]
    let e : Flag2 M 1 2 ≃ Σ L : FlatOfRank M 2, { P : FlatOfRank M 1 // P.1 < L.1 } :=
      { toFun := fun ⟨(P, L), h⟩ => ⟨L, ⟨P, h⟩⟩
        invFun := fun ⟨L, ⟨P, h⟩⟩ => ⟨(P, L), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    calc 2 * Fintype.card (FlatOfRank M 2)
        = ∑ _L : FlatOfRank M 2, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ L : FlatOfRank M 2, Fintype.card { P : FlatOfRank M 1 // P.1 < L.1 } :=
          Finset.sum_le_sum fun L _ => hpts_ge_rk 2 le_rfl L
  have h3W3 : 3 * whitney M 3 ≤ flag2Count M 1 3 := by
    unfold whitney flag2Count
    simp only [Nat.card_eq_fintype_card]
    let e : Flag2 M 1 3 ≃ Σ H : FlatOfRank M 3, { P : FlatOfRank M 1 // P.1 < H.1 } :=
      { toFun := fun ⟨(P, H), h⟩ => ⟨H, ⟨P, h⟩⟩
        invFun := fun ⟨H, ⟨P, h⟩⟩ => ⟨(P, H), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    calc 3 * Fintype.card (FlatOfRank M 3)
        = ∑ _H : FlatOfRank M 3, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ H : FlatOfRank M 3, Fintype.card { P : FlatOfRank M 1 // P.1 < H.1 } :=
          Finset.sum_le_sum fun H _ => hpts_ge_rk 3 (by omega) H
  -- Every point `p` lies in at least `3` planes (extend `{p}` to a 4-element basis `{p, a, b, c}`)
  have h3W1 : 3 * whitney M 1 ≤ flag2Count M 1 3 := by
    unfold whitney flag2Count
    simp only [Nat.card_eq_fintype_card]
    let e : Flag2 M 1 3 ≃ Σ P : FlatOfRank M 1, { H : FlatOfRank M 3 // P.1 < H.1 } :=
      { toFun := fun ⟨(P, H), h⟩ => ⟨P, ⟨H, h⟩⟩
        invFun := fun ⟨P, ⟨H, h⟩⟩ => ⟨(P, H), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hplanes_ge3 : ∀ P : FlatOfRank M 1, 3 ≤ Fintype.card { H : FlatOfRank M 3 // P.1 < H.1 } := by
      intro P
      have hne : P.1.1.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have := P.2; rw [hemp, rk_empty] at this; omega
      obtain ⟨p, hpP⟩ := hne
      have hpE : p ∈ M.E := P.1.2.subset_ground hpP
      have hPeq : P.1.1 = {p} :=
        (isFlat_eq_of_subset_of_rk_ge (hsimp.isFlat_singleton hpE) P.1.2
          (Set.singleton_subset_iff.2 hpP) (by rw [P.2, rk_singleton_of_isSimple hsimp hpE])).symm
      obtain ⟨B, hB, hpB⟩ := (hsimp.indep_singleton hpE).exists_isBase_superset
      have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
      have hBcard : (hBfin.toFinset.erase p).card = 3 := by
        have hBnc : B.ncard = 4 := by rw [← rank_eq_ncard_of_isBase M hB, hr]
        have hpmem : p ∈ hBfin.toFinset := (hBfin.mem_toFinset).2 (hpB rfl)
        rw [Finset.card_erase_of_mem hpmem, ← Set.ncard_eq_toFinset_card B hBfin, hBnc]
      -- Each `x ∈ B \ {p}` determines a distinct plane `M.closure (B \ {x})` containing `p`!
      let ψ : { x : α // x ∈ hBfin.toFinset.erase p } → { H : FlatOfRank M 3 // P.1 < H.1 } :=
        fun ⟨x, hx⟩ =>
          have hxp : x ≠ p := (Finset.mem_erase.1 hx).1
          have hxB : x ∈ B := (hBfin.mem_toFinset).1 (Finset.mem_erase.1 hx).2
          have hBx_ind : M.Indep (B \ {x}) := hB.indep.subset Set.sdiff_subset
          have hBx_rk : rk M (M.closure (B \ {x})) = 3 := by
            rw [rk_closure, rk_eq_ncard_of_indep M hBx_ind, Set.ncard_sdiff_singleton_of_mem hxB,
                ← rank_eq_ncard_of_isBase M hB, hr]
          have hp_in : p ∈ M.closure (B \ {x}) :=
            M.subset_closure _ hBx_ind.subset_ground ⟨hpB rfl, hxp.symm⟩
          ⟨⟨⟨M.closure (B \ {x}), M.isFlat_closure _⟩, hBx_rk⟩,
           show P.1.1 ⊂ M.closure (B \ {x}) from
             ssubset_iff_subset_ne.2 ⟨by rw [hPeq]; exact Set.singleton_subset_iff.2 hp_in,
               fun heq => by have := P.2; rw [heq, hBx_rk] at this; omega⟩⟩
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
        have hcl : M.closure (B \ {x}) = M.closure (B \ {y}) :=
          congrArg (fun q => q.1.1.1) heq
        by_contra hxy
        have hne : x ≠ y := fun h => hxy (Subtype.ext h)
        have hxB : x ∈ B := (hBfin.mem_toFinset).1 (Finset.mem_erase.1 hx).2
        have hBx_ind : M.Indep (B \ {x}) := hB.indep.subset Set.sdiff_subset
        have hBy_ind : M.Indep (B \ {y}) := hB.indep.subset Set.sdiff_subset
        have hx_in : x ∈ M.closure (B \ {x}) := by
          rw [hcl]
          exact M.subset_closure _ hBy_ind.subset_ground ⟨hxB, hne⟩
        have hx_not : x ∉ M.closure (B \ {x}) := by
          rw [hBx_ind.notMem_closure_iff (hB.subset_ground hxB)]
          exact ⟨by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxB]; exact hB.indep, fun h => h.2 rfl⟩
        exact hx_not hx_in
      have := Fintype.card_le_of_injective ψ hψ_inj
      rwa [Fintype.card_coe, hBcard] at this
    calc 3 * Fintype.card (FlatOfRank M 1)
        = ∑ _P : FlatOfRank M 1, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ P : FlatOfRank M 1, Fintype.card { H : FlatOfRank M 3 // P.1 < H.1 } :=
          Finset.sum_le_sum fun P _ => hplanes_ge3 P
  -- Positivity of `f12, f13, f23` from existence of a 3-chain (rank 4)
  have hc3_pos : 0 < properChainCount M 3 := properChainCount_pos M (by omega)
  have h123_pos : 0 < flag123Count M := by
    rw [← (rank4_chain_counts M hr).2.2]; exact hc3_pos
  let _ : Fintype (Flag123 M) := Fintype.ofFinite _
  obtain ⟨⟨⟨P0, L0, H0⟩, hPL, hLH⟩⟩ := (Fintype.card_pos_iff (α := Flag123 M)).1 (by rwa [← Nat.card_eq_fintype_card])
  have hf12_pos : 0 < flag2Count M 1 2 := by
    unfold flag2Count; rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨(P0, L0), hPL⟩⟩
  have hf13_pos : 0 < flag2Count M 1 3 := by
    unfold flag2Count; rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨(P0, H0), lt_trans hPL hLH⟩⟩
  have hf23_pos : 0 < flag2Count M 2 3 := by
    unfold flag2Count; rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨(L0, H0), hLH⟩⟩
  exact ⟨hle_prod 1 2, hle_prod 1 3, hle_prod 2 3, h2W2, h3W3, h3W1, hf12_pos, hf13_pos, hf23_pos⟩

/-- Helper: strict log-concavity of `c_{\bar{L}}(t)` and `c_L(t) = (1 + t)^2 c_{\bar{L}}(t)` at
rank `4` from the sharp inequalities `c_1^2 > 2 c_0 c_2` and `c_2^2 > 2 c_1 c_3`. -/
lemma rank4_strictLogConcave_of_ineqs (M : Matroid α) [M.Finite] (hr : rank M = 4)
    (h1 : 2 * properChainCount M 0 * properChainCount M 2 < (properChainCount M 1) ^ 2)
    (h2 : 2 * properChainCount M 1 * properChainCount M 3 < (properChainCount M 2) ^ 2) :
    IsStrictLogConcave (properChainPoly M) ∧ IsStrictLogConcave (fullChainPoly M) := by
  have hr1 : 1 ≤ rank M := by omega
  have hc0 : properChainCount M 0 = 1 := properChainCount_zero M
  have hc1_pos : 0 < properChainCount M 1 := properChainCount_pos M (by omega)
  have hc2_pos : 0 < properChainCount M 2 := properChainCount_pos M (by omega)
  have hc3_pos : 0 < properChainCount M 3 := properChainCount_pos M (by omega)
  have hc4 : properChainCount M 4 = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr1
  have hc5 : properChainCount M 5 = 0 := properChainCount_eq_zero_of_rank_le (by omega) hr1
  have h1z : (2 : ℤ) * (properChainCount M 0 : ℤ) * (properChainCount M 2 : ℤ) <
      (properChainCount M 1 : ℤ) ^ 2 := by exact_mod_cast h1
  have h2z : (2 : ℤ) * (properChainCount M 1 : ℤ) * (properChainCount M 3 : ℤ) <
      (properChainCount M 2 : ℤ) ^ 2 := by exact_mod_cast h2
  set a1 : ℤ := (properChainCount M 1 : ℤ)
  set a2 : ℤ := (properChainCount M 2 : ℤ)
  set a3 : ℤ := (properChainCount M 3 : ℤ)
  have ha1 : 0 < a1 := by dsimp only [a1]; exact_mod_cast hc1_pos
  have ha2 : 0 < a2 := by dsimp only [a2]; exact_mod_cast hc2_pos
  have ha3 : 0 < a3 := by dsimp only [a3]; exact_mod_cast hc3_pos
  have h1a : 2 * a2 < a1 ^ 2 := by simpa [a1, a2, hc0] using h1z
  have h2a : 2 * a1 * a3 < a2 ^ 2 := by simpa [a1, a2, a3] using h2z
  constructor
  · intro k hk1 hkd
    rw [properChainPoly_natDegree M hr1, hr] at hkd
    simp only [properChainPoly_coeff M hr1]
    interval_cases k
    · simp only [hc0, Nat.cast_one]; nlinarith only [h1a, ha1, ha2]
    · nlinarith only [h2a, ha1, ha2, ha3]
  · intro k hk1 hkd
    rw [fullChainPoly_natDegree M hr1, hr] at hkd
    simp only [fullChainPoly_coeff M hr1]
    -- `c_L` coefficients: `d0 = 1, d1 = a1 + 2, d2 = a2 + 2a1 + 1, d3 = a3 + 2a2 + a1, d4 = 2a3 + a2, d5 = a3`
    interval_cases k
    · norm_num [hc0]
      change (a2 + 2 * a1 + 1) < (a1 + 2) ^ 2
      nlinarith only [h1a, ha1, ha2]
    · norm_num [hc0]
      change (a1 + 2) * (a3 + 2 * a2 + a1) < (a2 + 2 * a1 + 1) ^ 2
      nlinarith only [h1a, h2a, ha1, ha2, ha3]
    · norm_num [hc0, hc4]
      change (a2 + 2 * a1 + 1) * (2 * a3 + a2) < (a3 + 2 * a2 + a1) ^ 2
      nlinarith only [h1a, h2a, ha1, ha2, ha3]
    · norm_num [hc4, hc5]
      change (a3 + 2 * a2 + a1) * a3 < (2 * a3 + a2) ^ 2
      nlinarith only [h1a, h2a, ha1, ha2, ha3]

/-- **Theorem C (Part 1 — Orientable / Melchior Barrier):**
Every rank-4 finite simple matroid `M` satisfying Melchior's inequality
`f_{12}(H) + 3 ≤ 3 ℓ_H` on every plane `H` (in particular every rank-4 orientable,
`ℝ`-realizable, `ℚ`-representable, regular, or graphic matroid) satisfies
`c_1^2 > 2 c_0 c_2` and `c_2^2 > 2 c_1 c_3`, and both `c_{\bar{L}}(t)` and `c_L(t)` are
strictly log-concave. -/
theorem rank4_strictLogConcave_of_melchior (M : Matroid α) [M.Finite]
    (hsimp : IsSimple M) (hr : rank M = 4)
    (hMelchior : ∀ H : FlatOfRank M 3, planePointLineFlags M H + 3 ≤ 3 * planeLines M H) :
    2 * properChainCount M 0 * properChainCount M 2 < (properChainCount M 1) ^ 2 ∧
    2 * properChainCount M 1 * properChainCount M 3 < (properChainCount M 2) ^ 2 ∧
    IsStrictLogConcave (properChainPoly M) ∧ IsStrictLogConcave (fullChainPoly M) := by
  classical
  let _ (d : ℕ) : Fintype (FlatOfRank M d) := Fintype.ofFinite _
  let _ : Fintype (Flag2 M 2 3) := Fintype.ofFinite _
  let _ : Fintype (Flag123 M) := Fintype.ofFinite _
  obtain ⟨hc1, hc2, hc3⟩ := rank4_chain_counts M hr
  obtain ⟨hf12_le, hf13_le, hf23_le, h2W2, h3W3, h3W1, hx_pos, hy_pos, hz_pos⟩ :=
    rank4_universal_bounds M hsimp hr
  -- Sum Melchior's inequality over all planes `H : FlatOfRank M 3`
  have hf123_sum : flag123Count M = ∑ H : FlatOfRank M 3, planePointLineFlags M H := by
    unfold flag123Count planePointLineFlags
    simp only [Nat.card_eq_fintype_card]
    let e : Flag123 M ≃ Σ H : FlatOfRank M 3,
        { pL : FlatOfRank M 1 × FlatOfRank M 2 // pL.1.1 < pL.2.1 ∧ pL.2.1 < H.1 } :=
      { toFun := fun ⟨(P, L, H), h1, h2⟩ => ⟨H, ⟨(P, L), h1, h2⟩⟩
        invFun := fun ⟨H, ⟨(P, L), h1, h2⟩⟩ => ⟨(P, L, H), h1, h2⟩
        left_inv := fun ⟨(_, _, _), _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨(_, _), _, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hf23_sum : flag2Count M 2 3 = ∑ H : FlatOfRank M 3, planeLines M H := by
    unfold flag2Count planeLines
    simp only [Nat.card_eq_fintype_card]
    let e : Flag2 M 2 3 ≃ Σ H : FlatOfRank M 3, { L : FlatOfRank M 2 // L.1 < H.1 } :=
      { toFun := fun ⟨(L, H), h⟩ => ⟨H, ⟨L, h⟩⟩
        invFun := fun ⟨H, ⟨L, h⟩⟩ => ⟨(L, H), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hf123_le : flag123Count M + 3 * whitney M 3 ≤ 3 * flag2Count M 2 3 := by
    rw [hf123_sum, hf23_sum, Finset.mul_sum]
    have hW3 : 3 * whitney M 3 = ∑ _H : FlatOfRank M 3, 3 := by
      unfold whitney; rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [hW3, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun H _ => hMelchior H
  have hW3_pos : 0 < whitney M 3 := by
    have : 0 < flag2Count M 2 3 := hz_pos
    by_contra h0; push Not at h0
    have h0' : whitney M 3 = 0 := by omega
    rw [h0', mul_zero] at hf23_le; omega
  have hW1_pos : 0 < whitney M 1 := by
    by_contra h0; push Not at h0
    have h0' : whitney M 1 = 0 := by omega
    rw [h0', zero_mul] at hf12_le; omega
  have hW2_pos : 0 < whitney M 2 := by
    by_contra h0; push Not at h0
    have h0' : whitney M 2 = 0 := by omega
    rw [h0', mul_zero] at hf12_le; omega
  have hineq1 : 2 * properChainCount M 0 * properChainCount M 2 < (properChainCount M 1) ^ 2 := by
    rw [properChainCount_zero, hc1, hc2]
    nlinarith only [hf12_le, hf13_le, hf23_le, hW1_pos, hW2_pos, hW3_pos]
  have hineq2 : 2 * properChainCount M 1 * properChainCount M 3 < (properChainCount M 2) ^ 2 := by
    rw [hc1, hc2, hc3]
    -- `6 * c_1 ≤ 3 x + 4 y`, `c_3 < 3 z`, so `12 c_1 c_3 < 18 x z + 24 y z`,
    -- while `6 (x + y + z)^2 - (18 x z + 24 y z) = 6 (x + y - z)^2 + 6 x z > 0`!
    set w1 : ℤ := (whitney M 1 : ℤ)
    set w2 : ℤ := (whitney M 2 : ℤ)
    set w3 : ℤ := (whitney M 3 : ℤ)
    set x : ℤ := (flag2Count M 1 2 : ℤ)
    set y : ℤ := (flag2Count M 1 3 : ℤ)
    set z : ℤ := (flag2Count M 2 3 : ℤ)
    set c3 : ℤ := (flag123Count M : ℤ)
    have h6c1 : 6 * (w1 + w2 + w3) ≤ 3 * x + 4 * y := by
      dsimp only [w1, w2, w3, x, y]; exact_mod_cast (show 6 * (whitney M 1 + whitney M 2 + whitney M 3) ≤
        3 * flag2Count M 1 2 + 4 * flag2Count M 1 3 by omega)
    have hc3_lt : c3 < 3 * z := by
      dsimp only [c3, z]; exact_mod_cast (show flag123Count M < 3 * flag2Count M 2 3 by omega)
    have hx0 : 0 < x := by dsimp only [x]; exact_mod_cast hx_pos
    have hz0 : 0 < z := by dsimp only [z]; exact_mod_cast hz_pos
    have hc10 : 0 < w1 + w2 + w3 := by
      dsimp only [w1, w2, w3]; exact_mod_cast (show 0 < whitney M 1 + whitney M 2 + whitney M 3 by omega)
    have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; exact Nat.cast_nonneg _
    have hsq : 0 ≤ (x + y - z) ^ 2 := sq_nonneg _
    have hz_ineq : 2 * (w1 + w2 + w3) * c3 < (x + y + z) ^ 2 := by
      nlinarith only [h6c1, hc3_lt, hx0, hz0, hc10, hc3_nn, hsq]
    dsimp only [w1, w2, w3, x, y, z, c3] at hz_ineq
    exact_mod_cast hz_ineq
  obtain ⟨hLC1, hLC2⟩ := rank4_strictLogConcave_of_ineqs M hr hineq1 hineq2
  exact ⟨hineq1, hineq2, hLC1, hLC2⟩

/-- **Theorem C (Part 2 — Unconditional Constant-Line-Size Barrier):**
Every rank-4 finite simple matroid `M` in which every line (rank-2 flat) has the same cardinality
`a ≥ 2` unconditionally satisfies `c_1^2 > 2 c_0 c_2` and `c_2^2 > 2 c_1 c_3`, and hence both
`c_{\bar{L}}(t)` and `c_L(t)` are strictly log-concave. -/
theorem rank4_strictLogConcave_of_const_line_size (M : Matroid α) [M.Finite]
    (hsimp : IsSimple M) (hr : rank M = 4)
    {a : ℕ} (_ha : 2 ≤ a) (hconst : ∀ L : FlatOfRank M 2, L.1.1.ncard = a) :
    2 * properChainCount M 0 * properChainCount M 2 < (properChainCount M 1) ^ 2 ∧
    2 * properChainCount M 1 * properChainCount M 3 < (properChainCount M 2) ^ 2 ∧
    IsStrictLogConcave (properChainPoly M) ∧ IsStrictLogConcave (fullChainPoly M) := by
  classical
  let _ (d : ℕ) : Fintype (FlatOfRank M d) := Fintype.ofFinite _
  let _ (d1 d2 : ℕ) : Fintype (Flag2 M d1 d2) := Fintype.ofFinite _
  let _ : Fintype (Flag123 M) := Fintype.ofFinite _
  obtain ⟨hc1, hc2, hc3⟩ := rank4_chain_counts M hr
  obtain ⟨hf12_le, hf13_le, hf23_le, _, _, _, hx_pos, hy_pos, hz_pos⟩ :=
    rank4_universal_bounds M hsimp hr
  -- Bijection between `{ P : FlatOfRank M 1 // P.1 < F.1 }` and elements of `F.1` (for any flat `F` of rank `≥ 2`)
  have hpts_eq_ncard : ∀ (d : ℕ) (hd : 2 ≤ d) (F : FlatOfRank M d),
      Fintype.card { P : FlatOfRank M 1 // P.1 < F.1 } = F.1.1.ncard := by
    intro d hd F
    have hFfin : F.1.1.Finite := M.ground_finite.subset F.1.2.subset_ground
    rw [Set.ncard_eq_toFinset_card F.1.1 hFfin, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨P, hPF⟩ =>
          have hne : P.1.1.Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            have := P.2; rw [hemp, rk_empty] at this; omega
          ⟨hne.some, (hFfin.mem_toFinset).2 (hPF.le hne.some_mem)⟩
        invFun := fun ⟨x, hx⟩ =>
          have hxF : x ∈ F.1.1 := (hFfin.mem_toFinset).1 hx
          have hxE : x ∈ M.E := F.1.2.subset_ground hxF
          ⟨⟨⟨{x}, hsimp.isFlat_singleton hxE⟩, rk_singleton_of_isSimple hsimp hxE⟩,
           show ({x} : Set α) ⊂ F.1.1 from
             ssubset_iff_subset_ne.2 ⟨Set.singleton_subset_iff.2 hxF, fun heq => by
               have h1 := rk_singleton_of_isSimple hsimp hxE; rw [heq, F.2] at h1; omega⟩⟩
        left_inv := fun ⟨P, hPF⟩ => by
          have hne : P.1.1.Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            have := P.2; rw [hemp, rk_empty] at this; omega
          have hxE : hne.some ∈ M.E := P.1.2.subset_ground hne.some_mem
          apply Subtype.ext; apply Subtype.ext; apply Flat.ext
          exact isFlat_eq_of_subset_of_rk_ge (hsimp.isFlat_singleton hxE) P.1.2
            (Set.singleton_subset_iff.2 hne.some_mem)
            (by rw [P.2, rk_singleton_of_isSimple hsimp hxE])
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have hne : ({x} : Set α).Nonempty := ⟨x, rfl⟩
          exact Set.mem_singleton_iff.1 hne.some_mem }
  -- `f12 = a * W2`
  have hf12_eq : flag2Count M 1 2 = a * whitney M 2 := by
    unfold flag2Count whitney
    simp only [Nat.card_eq_fintype_card]
    let e : Flag2 M 1 2 ≃ Σ L : FlatOfRank M 2, { P : FlatOfRank M 1 // P.1 < L.1 } :=
      { toFun := fun ⟨(P, L), h⟩ => ⟨L, ⟨P, h⟩⟩
        invFun := fun ⟨L, ⟨P, h⟩⟩ => ⟨(P, L), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [hpts_eq_ncard 2 le_rfl, hconst]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- `f123 = a * f23`
  have hf123_eq : flag123Count M = a * flag2Count M 2 3 := by
    unfold flag123Count flag2Count
    simp only [Nat.card_eq_fintype_card]
    let e : Flag123 M ≃ Σ f : Flag2 M 2 3, { P : FlatOfRank M 1 // P.1 < f.1.1.1 } :=
      { toFun := fun ⟨(P, L, H), h1, h2⟩ => ⟨⟨(L, H), h2⟩, ⟨P, h1⟩⟩
        invFun := fun ⟨⟨(L, H), h2⟩, ⟨P, h1⟩⟩ => ⟨(P, L, H), h1, h2⟩
        left_inv := fun ⟨(_, _, _), _, _⟩ => rfl
        right_inv := fun ⟨⟨(_, _), _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [hpts_eq_ncard 2 le_rfl, hconst]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- Every plane contains a line (of size `a`) plus at least one external point, so `(a + 1) * W3 ≤ f13`
  have ha1_W3 : (a + 1) * whitney M 3 ≤ flag2Count M 1 3 := by
    unfold whitney flag2Count
    simp only [Nat.card_eq_fintype_card]
    let e : Flag2 M 1 3 ≃ Σ H : FlatOfRank M 3, { P : FlatOfRank M 1 // P.1 < H.1 } :=
      { toFun := fun ⟨(P, H), h⟩ => ⟨H, ⟨P, h⟩⟩
        invFun := fun ⟨H, ⟨P, h⟩⟩ => ⟨(P, H), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hH_ge : ∀ H : FlatOfRank M 3, a + 1 ≤ H.1.1.ncard := by
      intro H
      obtain ⟨I, hI⟩ := M.exists_isBasis H.1.1 H.1.2.subset_ground
      have hIfin : I.Finite := M.ground_finite.subset hI.indep.subset_ground
      have hIcard : I.ncard = 3 := by rw [← rk_eq_ncard_of_isBasis M hI, H.2]
      obtain ⟨x, hxI⟩ := Set.nonempty_of_ncard_ne_zero (by omega : I.ncard ≠ 0)
      let Lset : Set α := M.closure (I \ {x})
      have hL_ind : M.Indep (I \ {x}) := hI.indep.subset Set.sdiff_subset
      have hL_rk : rk M Lset = 2 := by
        rw [rk_closure, rk_eq_ncard_of_indep M hL_ind, Set.ncard_sdiff_singleton_of_mem hxI, hIcard]
      let L : FlatOfRank M 2 := ⟨⟨Lset, M.isFlat_closure _⟩, hL_rk⟩
      have hL_sub_H : Lset ⊆ H.1.1 := by
        rw [← H.1.2.closure]; exact M.closure_subset_closure (Set.sdiff_subset.trans hI.subset)
      have hx_not_L : x ∉ Lset := by
        rw [hL_ind.notMem_closure_iff (hI.indep.subset_ground hxI)]
        exact ⟨by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxI]; exact hI.indep, fun h => h.2 rfl⟩
      have hHfin : H.1.1.Finite := M.ground_finite.subset H.1.2.subset_ground
      have hLfin : Lset.Finite := hHfin.subset hL_sub_H
      calc a + 1 = Lset.ncard + 1 := by rw [hconst L]
        _ = (insert x Lset).ncard := (Set.ncard_insert_of_notMem hx_not_L hLfin).symm
        _ ≤ H.1.1.ncard := Set.ncard_le_ncard (Set.insert_subset (hI.subset hxI) hL_sub_H) hHfin
    calc (a + 1) * Fintype.card (FlatOfRank M 3)
        = ∑ _H : FlatOfRank M 3, (a + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ H : FlatOfRank M 3, Fintype.card { P : FlatOfRank M 1 // P.1 < H.1 } :=
          Finset.sum_le_sum fun H _ => by rw [hpts_eq_ncard 3 (by omega) H]; exact hH_ge H
  -- Unconditional Basterfield–Kelly / Greene: `W1 ≤ W3`!
  have hBK : whitney M 1 ≤ whitney M 3 := by
    have := whitney_one_le_whitney_coatom M hsimp (by omega)
    rwa [hr] at this
  have hW3_pos : 0 < whitney M 3 := by
    by_contra h0; push Not at h0
    have h0' : whitney M 3 = 0 := by omega
    rw [h0', mul_zero] at hf23_le; omega
  have hW1_pos : 0 < whitney M 1 := by
    by_contra h0; push Not at h0
    have h0' : whitney M 1 = 0 := by omega
    rw [h0', zero_mul] at hf12_le; omega
  have hW2_pos : 0 < whitney M 2 := by
    by_contra h0; push Not at h0
    have h0' : whitney M 2 = 0 := by omega
    rw [h0', mul_zero] at hf12_le; omega
  have hineq1 : 2 * properChainCount M 0 * properChainCount M 2 < (properChainCount M 1) ^ 2 := by
    rw [properChainCount_zero, hc1, hc2]
    nlinarith only [hf12_le, hf13_le, hf23_le, hW1_pos, hW2_pos, hW3_pos]
  have hineq2 : 2 * properChainCount M 1 * properChainCount M 3 < (properChainCount M 2) ^ 2 := by
    rw [hc1, hc2, hc3, hf123_eq]
    -- `a * W2 = x`, `a * W3 < (a + 1) * W3 ≤ y`, `a * W1 ≤ a * W3 < y`,
    -- so `c_1 * c_3 = (a W1 + a W2 + a W3) z < (x + 2 y) z`,
    -- and `(x + y + z)^2 - (2 x z + 4 y z) = (x + y - z)^2 + 2 x z > 0`!
    have haW3 : a * whitney M 3 < flag2Count M 1 3 := by
      have : a * whitney M 3 + whitney M 3 ≤ flag2Count M 1 3 := by
        simpa [add_mul, one_mul] using ha1_W3
      omega
    have haW1 : a * whitney M 1 < flag2Count M 1 3 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left a hBK) haW3
    have ha_sum : a * (whitney M 1 + whitney M 2 + whitney M 3) <
        flag2Count M 1 2 + 2 * flag2Count M 1 3 := by
      rw [mul_add, mul_add, ← hf12_eq]; omega
    set x : ℤ := (flag2Count M 1 2 : ℤ)
    set y : ℤ := (flag2Count M 1 3 : ℤ)
    set z : ℤ := (flag2Count M 2 3 : ℤ)
    set s : ℤ := ((a * (whitney M 1 + whitney M 2 + whitney M 3) : ℕ) : ℤ)
    have hs_lt : s < x + 2 * y := by dsimp only [s, x, y]; exact_mod_cast ha_sum
    have hx0 : 0 < x := by dsimp only [x]; exact_mod_cast hx_pos
    have hz0 : 0 < z := by dsimp only [z]; exact_mod_cast hz_pos
    have hsq : 0 ≤ (x + y - z) ^ 2 := sq_nonneg _
    have hz_ineq : 2 * s * z < (x + y + z) ^ 2 := by
      nlinarith only [hs_lt, hx0, hz0, hsq]
    have hnat : 2 * (a * (whitney M 1 + whitney M 2 + whitney M 3)) * flag2Count M 2 3 <
        (flag2Count M 1 2 + flag2Count M 1 3 + flag2Count M 2 3) ^ 2 := by
      dsimp only [x, y, z, s] at hz_ineq
      exact_mod_cast hz_ineq
    calc 2 * (whitney M 1 + whitney M 2 + whitney M 3) * (a * flag2Count M 2 3)
        = 2 * (a * (whitney M 1 + whitney M 2 + whitney M 3)) * flag2Count M 2 3 := by ring
      _ < (flag2Count M 1 2 + flag2Count M 1 3 + flag2Count M 2 3) ^ 2 := hnat
  obtain ⟨hLC1, hLC2⟩ := rank4_strictLogConcave_of_ineqs M hr hineq1 hineq2
  exact ⟨hineq1, hineq2, hLC1, hLC2⟩

end Rank4Barriers

end GeometricLatticeHPoly
