import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Core Definitions for Chain and Order-Complex `h`-Polynomials of Geometric Lattices

This module defines simple finite matroids, flat lattices, proper and full chain polynomials,
order-complex `h`-polynomials, unimodality, and log-concavity directly on Mathlib's `Matroid α`.
-/

open scoped BigOperators
open Polynomial

namespace GeometricLatticeHPoly

section MatroidBasics

variable {α : Type*}

/-- A matroid `M` is *simple* if it has no loops and no parallel elements, i.e., every subset of
the ground set `M.E` of cardinality at most `2` is independent. -/
def IsSimple (M : Matroid α) : Prop :=
  ∀ ⦃I : Set α⦄, I ⊆ M.E → I.encard ≤ 2 → M.Indep I

/-- The natural-number rank of a set `X` in a finite matroid `M`. -/
noncomputable def rk (M : Matroid α) (X : Set α) : ℕ :=
  (M.eRk X).toNat

/-- The natural-number rank of a finite matroid `M`. -/
noncomputable def rank (M : Matroid α) : ℕ :=
  M.eRank.toNat

lemma IsSimple.indep_singleton {M : Matroid α} (hM : IsSimple M) {e : α} (he : e ∈ M.E) :
    M.Indep {e} := by
  apply hM (Set.singleton_subset_iff.2 he)
  rw [Set.encard_singleton]
  exact one_le_two

lemma IsSimple.indep_pair {M : Matroid α} (hM : IsSimple M) {a b : α}
    (ha : a ∈ M.E) (hb : b ∈ M.E) : M.Indep {a, b} := by
  apply hM (Set.pair_subset ha hb)
  calc ({a, b} : Set α).encard
      ≤ ({b} : Set α).encard + 1 := Set.encard_insert_le {b} a
    _ = 1 + 1 := by rw [Set.encard_singleton]
    _ = 2 := by norm_num

lemma IsSimple.loopless {M : Matroid α} (hM : IsSimple M) : M.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e he
  exact Matroid.indep_singleton.1 (hM.indep_singleton he)

lemma IsSimple.closure_empty {M : Matroid α} (hM : IsSimple M) : M.closure ∅ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h1 := (M.empty_indep.mem_closure_iff').1 hx
  exact h1.2 (by simpa using hM.indep_singleton h1.1)

lemma IsSimple.isFlat_empty {M : Matroid α} (hM : IsSimple M) : M.IsFlat ∅ := by
  rw [Matroid.isFlat_iff_closure_eq]
  exact hM.closure_empty

lemma IsSimple.closure_singleton {M : Matroid α} (hM : IsSimple M) {e : α} (he : e ∈ M.E) :
    M.closure {e} = {e} := by
  apply Set.Subset.antisymm _ (M.subset_closure {e} (Set.singleton_subset_iff.2 he))
  intro x hx
  have h1 := ((hM.indep_singleton he).mem_closure_iff').1 hx
  exact h1.2 (hM.indep_pair h1.1 he)

lemma IsSimple.isFlat_singleton {M : Matroid α} (hM : IsSimple M) {e : α} (he : e ∈ M.E) :
    M.IsFlat {e} := by
  rw [Matroid.isFlat_iff_closure_eq]
  exact hM.closure_singleton he

lemma isSimple_iff_isFlat {M : Matroid α} :
    IsSimple M ↔ M.IsFlat ∅ ∧ ∀ e ∈ M.E, M.IsFlat {e} := by
  refine ⟨fun hM => ⟨hM.isFlat_empty, fun e he => hM.isFlat_singleton he⟩, ?_⟩
  rintro ⟨h0, h1⟩ I hIE hcard
  by_cases hI0 : I = ∅
  · subst hI0; exact M.empty_indep
  · obtain ⟨a, haI⟩ := Set.nonempty_iff_ne_empty.2 hI0
    have haE : a ∈ M.E := hIE haI
    have hcl0 : M.closure ∅ = ∅ := h0.closure
    have ha_ind : M.Indep {a} := by
      have hnot : a ∉ M.closure ∅ := by simp [hcl0]
      have := (M.empty_indep.notMem_closure_iff haE).1 hnot
      simpa using this.1
    by_cases hrest : I \ {a} = ∅
    · have hIa : I = {a} := by
        ext x; constructor
        · intro hx
          by_contra hxa
          have : x ∈ I \ {a} := ⟨hx, hxa⟩
          simp [hrest] at this
        · intro hx; rwa [Set.mem_singleton_iff.1 hx]
      rwa [hIa]
    · obtain ⟨b, hbI, hba⟩ := Set.nonempty_iff_ne_empty.2 hrest
      have hbE : b ∈ M.E := hIE hbI
      have hcl_a : M.closure {a} = {a} := (h1 a haE).closure
      have hba_ind : M.Indep (insert b {a}) := by
        have hnot : b ∉ M.closure {a} := by simp [hcl_a, hba]
        exact ((ha_ind.notMem_closure_iff hbE).1 hnot).1
      have hIab : I = insert b {a} := by
        ext x; constructor
        · intro hx
          by_contra hxab
          have hxa : x ≠ a := fun h => hxab (by simp [h])
          have hxb : x ≠ b := fun h => hxab (by simp [h])
          have hsub : ({x, b, a} : Set α) ⊆ I := by
            intro z hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have h3 : ({x, b, a} : Set α).encard = 3 := by
            rw [Set.encard_insert_of_notMem (by simp [hxa, hxb]),
                Set.encard_insert_of_notMem (by simp [hba]),
                Set.encard_singleton]
            norm_num
          have hle : (3 : ℕ∞) ≤ 2 := by
            calc (3 : ℕ∞) = ({x, b, a} : Set α).encard := h3.symm
              _ ≤ I.encard := Set.encard_le_encard hsub
              _ ≤ 2 := hcard
          exact absurd hle (by decide)
        · intro hx
          rcases hx with rfl | rfl <;> assumption
      rwa [hIab]

section FiniteRank

variable {M : Matroid α} [M.Finite]

lemma eRank_ne_top (M : Matroid α) [M.Finite] : M.eRank ≠ ⊤ :=
  (M.eRank_ne_top_iff).2 inferInstance

lemma eRk_ne_top (M : Matroid α) [M.Finite] (X : Set α) : M.eRk X ≠ ⊤ :=
  ne_top_of_le_ne_top (eRank_ne_top M) (M.eRk_le_eRank X)

lemma isRkFinite_all (M : Matroid α) [M.Finite] (X : Set α) : M.IsRkFinite X :=
  (M.eRk_ne_top_iff).1 (eRk_ne_top M X)

@[simp] lemma coe_rank_eq_eRank (M : Matroid α) [M.Finite] : (rank M : ℕ∞) = M.eRank :=
  ENat.natCast_toNat (eRank_ne_top M)

@[simp] lemma coe_rk_eq_eRk (M : Matroid α) [M.Finite] (X : Set α) : (rk M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (eRk_ne_top M X)

lemma rk_mono (M : Matroid α) [M.Finite] {X Y : Set α} (h : X ⊆ Y) : rk M X ≤ rk M Y := by
  rw [← ENat.natCast_le_natCast, coe_rk_eq_eRk, coe_rk_eq_eRk]
  exact M.eRk_mono h

lemma rk_le_rank (M : Matroid α) [M.Finite] (X : Set α) : rk M X ≤ rank M := by
  rw [← ENat.natCast_le_natCast, coe_rk_eq_eRk, coe_rank_eq_eRank]
  exact M.eRk_le_eRank X

@[simp] lemma rk_ground (M : Matroid α) [M.Finite] : rk M M.E = rank M := by
  simp [rk, rank]

@[simp] lemma rk_empty (M : Matroid α) [M.Finite] : rk M ∅ = 0 := by
  simp [rk]

@[simp] lemma rk_closure (M : Matroid α) [M.Finite] (X : Set α) : rk M (M.closure X) = rk M X := by
  simp [rk, M.eRk_closure_eq]

lemma rk_eq_ncard_of_indep (M : Matroid α) [M.Finite] {I : Set α} (hI : M.Indep I) :
    rk M I = I.ncard := by
  have hfin : I.Finite := M.ground_finite.subset hI.subset_ground
  rw [← ENat.natCast_inj, coe_rk_eq_eRk, hI.eRk_eq_encard, hfin.cast_ncard_eq]

lemma rk_eq_ncard_of_isBasis (M : Matroid α) [M.Finite] {I X : Set α} (hI : M.IsBasis I X) :
    rk M X = I.ncard := by
  have hfin : I.Finite := M.ground_finite.subset hI.indep.subset_ground
  rw [← ENat.natCast_inj, coe_rk_eq_eRk, ← hI.encard_eq_eRk, hfin.cast_ncard_eq]

lemma rank_eq_ncard_of_isBase (M : Matroid α) [M.Finite] {B : Set α} (hB : M.IsBase B) :
    rank M = B.ncard := by
  have hfin : B.Finite := M.ground_finite.subset hB.subset_ground
  rw [← ENat.natCast_inj, coe_rank_eq_eRank, ← hB.encard_eq_eRank, hfin.cast_ncard_eq]

lemma rk_insert_eq_add_one (M : Matroid α) [M.Finite] {e : α} {X : Set α}
    (he : e ∈ M.E \ M.closure X) : rk M (insert e X) = rk M X + 1 := by
  rw [← ENat.natCast_inj, Nat.cast_add, Nat.cast_one, coe_rk_eq_eRk, coe_rk_eq_eRk]
  exact M.eRk_insert_eq_add_one he

lemma rk_singleton_of_isSimple {M : Matroid α} [M.Finite] (hM : IsSimple M) {e : α}
    (he : e ∈ M.E) : rk M {e} = 1 := by
  rw [rk_eq_ncard_of_indep M (hM.indep_singleton he), Set.ncard_singleton]

lemma isFlat_eq_of_subset_of_rk_ge {F G : Set α} (hF : M.IsFlat F) (hG : M.IsFlat G)
    (hFG : F ⊆ G) (hr : rk M G ≤ rk M F) : F = G := by
  have he : M.eRk G ≤ M.eRk F := by
    rw [← coe_rk_eq_eRk, ← coe_rk_eq_eRk]; exact_mod_cast hr
  have hcl := (isRkFinite_all M F).closure_eq_closure_of_subset_of_eRk_ge_eRk hFG he
  rwa [hF.closure, hG.closure] at hcl

lemma rk_lt_of_isFlat_ssubset {F G : Set α} (hF : M.IsFlat F) (hG : M.IsFlat G)
    (hFG : F ⊂ G) : rk M F < rk M G := by
  by_contra hle
  push Not at hle
  exact hFG.ne (isFlat_eq_of_subset_of_rk_ge hF hG hFG.subset hle)

lemma isFlat_eq_loops_iff_rk_eq_zero {F : Set α} (hF : M.IsFlat F) :
    F = M.closure ∅ ↔ rk M F = 0 := by
  constructor
  · rintro rfl; simp [rk_closure]
  · intro hr
    have hsub : M.closure ∅ ⊆ F := by
      rw [← hF.closure]; exact M.closure_subset_closure (Set.empty_subset F)
    exact (isFlat_eq_of_subset_of_rk_ge (M.isFlat_closure ∅) hF hsub (by simp [hr])).symm

lemma isFlat_eq_ground_iff_rk_eq_rank {F : Set α} (hF : M.IsFlat F) :
    F = M.E ↔ rk M F = rank M := by
  constructor
  · rintro rfl; simp
  · intro hr
    exact isFlat_eq_of_subset_of_rk_ge hF M.ground_isFlat hF.subset_ground (by simp [hr])

end FiniteRank

end MatroidBasics

/-! ### Flat Lattice, Chains, Chain Polynomials, and Order-Complex `h`-Polynomial -/

section FlatLattice

variable {α : Type*}

/-- The lattice of flats `L(M)` of a matroid `M`, ordered by inclusion. -/
def Flat (M : Matroid α) : Type _ :=
  { F : Set α // M.IsFlat F }

instance (M : Matroid α) : PartialOrder (Flat M) :=
  Subtype.partialOrder _

lemma Flat.ext {M : Matroid α} {F G : Flat M} (h : F.1 = G.1) : F = G :=
  Subtype.ext h

lemma Flat.le_iff {M : Matroid α} {F G : Flat M} : F ≤ G ↔ F.1 ⊆ G.1 :=
  Iff.rfl

lemma Flat.lt_iff {M : Matroid α} {F G : Flat M} : F < G ↔ F.1 ⊂ G.1 :=
  Iff.rfl

/-- The bottom flat `\hat{0} = M.closure ∅`. -/
def Flat.bot (M : Matroid α) : Flat M :=
  ⟨M.closure ∅, M.isFlat_closure ∅⟩

/-- The top flat `\hat{1} = M.E`. -/
def Flat.top (M : Matroid α) : Flat M :=
  ⟨M.E, M.ground_isFlat⟩

lemma Flat.bot_le {M : Matroid α} (F : Flat M) : Flat.bot M ≤ F := by
  change M.closure ∅ ⊆ F.1
  rw [← F.2.closure]
  exact M.closure_subset_closure (Set.empty_subset F.1)

lemma Flat.le_top {M : Matroid α} (F : Flat M) : F ≤ Flat.top M :=
  F.2.subset_ground

/-- The proper part `\bar{L}(M) = L(M) \setminus \{\hat{0}, \hat{1}\}` of the lattice of flats. -/
def ProperFlat (M : Matroid α) : Type _ :=
  { F : Set α // M.IsFlat F ∧ F ≠ M.closure ∅ ∧ F ≠ M.E }

instance (M : Matroid α) : PartialOrder (ProperFlat M) :=
  Subtype.partialOrder _

lemma ProperFlat.ext {M : Matroid α} {F G : ProperFlat M} (h : F.1 = G.1) : F = G :=
  Subtype.ext h

lemma ProperFlat.le_iff {M : Matroid α} {F G : ProperFlat M} : F ≤ G ↔ F.1 ⊆ G.1 :=
  Iff.rfl

lemma ProperFlat.lt_iff {M : Matroid α} {F G : ProperFlat M} : F < G ↔ F.1 ⊂ G.1 :=
  Iff.rfl

def ProperFlat.toFlat {M : Matroid α} (F : ProperFlat M) : Flat M :=
  ⟨F.1, F.2.1⟩

lemma ProperFlat.rk_pos {M : Matroid α} [M.Finite] (F : ProperFlat M) :
    1 ≤ rk M F.1 := by
  by_contra h
  have h0 : rk M F.1 = 0 := by omega
  exact F.2.2.1 ((isFlat_eq_loops_iff_rk_eq_zero F.2.1).2 h0)

lemma ProperFlat.rk_lt_rank {M : Matroid α} [M.Finite] (F : ProperFlat M) :
    rk M F.1 < rank M := by
  have hle : rk M F.1 ≤ rank M := rk_le_rank M F.1
  by_contra h
  have heq : rk M F.1 = rank M := by omega
  exact F.2.2.2 ((isFlat_eq_ground_iff_rk_eq_rank F.2.1).2 heq)

instance instFiniteFlat (M : Matroid α) [M.Finite] : Finite (Flat M) := by
  have hpow : ({S : Set α | S ⊆ M.E}).Finite := M.ground_finite.powerset
  have : Finite {S : Set α // S ⊆ M.E} := hpow.to_subtype
  exact Finite.of_injective (fun F : Flat M => (⟨F.1, F.2.subset_ground⟩ : {S : Set α // S ⊆ M.E}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {S : Set α // S ⊆ M.E} => x.1) h))

instance instFiniteProperFlat (M : Matroid α) [M.Finite] : Finite (ProperFlat M) :=
  Finite.of_injective ProperFlat.toFlat (fun _ _ h => Subtype.ext (congrArg (fun x : Flat M => x.1) h))

/-- A `k`-element strictly increasing chain in the proper part `\bar{L}(M)`. -/
def ProperChain (M : Matroid α) (k : ℕ) : Type _ :=
  { c : Fin k → ProperFlat M // StrictMono c }

/-- A `k`-element strictly increasing chain in the full lattice of flats `L(M)`. -/
def FullChain (M : Matroid α) (k : ℕ) : Type _ :=
  { c : Fin k → Flat M // StrictMono c }

instance instFiniteProperChain (M : Matroid α) [M.Finite] (k : ℕ) : Finite (ProperChain M k) :=
  Subtype.finite

instance instFiniteFullChain (M : Matroid α) [M.Finite] (k : ℕ) : Finite (FullChain M k) :=
  Subtype.finite

/-- `c_k(\bar{L}(M))`, the number of `k`-element chains in the proper part `\bar{L}(M)`. -/
noncomputable def properChainCount (M : Matroid α) (k : ℕ) : ℕ :=
  Nat.card (ProperChain M k)

/-- `c_k(L(M))`, the number of `k`-element chains in the full lattice of flats `L(M)`. -/
noncomputable def fullChainCount (M : Matroid α) (k : ℕ) : ℕ :=
  Nat.card (FullChain M k)

lemma properChainCount_zero (M : Matroid α) : properChainCount M 0 = 1 := by
  unfold properChainCount
  have : Unique (ProperChain M 0) :=
    { default := ⟨Fin.elim0, fun i => i.elim0⟩
      uniq := fun ⟨c, _⟩ => Subtype.ext (funext fun i => i.elim0) }
  exact Nat.card_unique

lemma fullChainCount_zero (M : Matroid α) : fullChainCount M 0 = 1 := by
  unfold fullChainCount
  have : Unique (FullChain M 0) :=
    { default := ⟨Fin.elim0, fun i => i.elim0⟩
      uniq := fun ⟨c, _⟩ => Subtype.ext (funext fun i => i.elim0) }
  exact Nat.card_unique

lemma properChain_rk_strictMono {M : Matroid α} [M.Finite] {k : ℕ} (c : ProperChain M k) :
    StrictMono (fun i : Fin k => rk M (c.1 i).1) := fun _ _ hij =>
  rk_lt_of_isFlat_ssubset (c.1 _).2.1 (c.1 _).2.1 (c.2 hij)

lemma properChain_length_lt_rank {M : Matroid α} [M.Finite] {k : ℕ}
    (c : ProperChain M k) : k ≤ rank M - 1 := by
  by_cases hk : k = 0
  · omega
  · have hmono : ∀ (i : ℕ) (hi : i < k), i + 1 ≤ rk M (c.1 ⟨i, hi⟩).1 := by
      intro i
      induction i with
      | zero => intro hi; exact (c.1 ⟨0, hi⟩).rk_pos
      | succ n ih =>
        intro hi
        have hlt : rk M (c.1 ⟨n, by omega⟩).1 < rk M (c.1 ⟨n + 1, hi⟩).1 :=
          properChain_rk_strictMono c (show (⟨n, by omega⟩ : Fin k) < ⟨n + 1, hi⟩ from Nat.lt_succ_self n)
        have hprev := ih (by omega)
        omega
    have hlast := hmono (k - 1) (by omega)
    have htop := (c.1 ⟨k - 1, by omega⟩).rk_lt_rank
    omega

lemma properChainCount_eq_zero_of_rank_le {M : Matroid α} [M.Finite] {k : ℕ}
    (hk : rank M ≤ k) (hr : 1 ≤ rank M) : properChainCount M k = 0 := by
  unfold properChainCount
  have : IsEmpty (ProperChain M k) := ⟨fun c => by
    have := properChain_length_lt_rank c
    omega⟩
  have : Fintype (ProperChain M k) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-- The proper chain polynomial `c_{\bar{L}(M)}(t) = ∑_{k=0}^{r-1} c_k(\bar{L}) t^k ∈ ℤ[t]`. -/
noncomputable def properChainPoly (M : Matroid α) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (rank M), Polynomial.C (properChainCount M k : ℤ) * Polynomial.X ^ k

/-- The full chain polynomial `c_{L(M)}(t) = (1 + t)^2 c_{\bar{L}(M)}(t) ∈ ℤ[t]`. -/
noncomputable def fullChainPoly (M : Matroid α) : Polynomial ℤ :=
  (1 + Polynomial.X) ^ 2 * properChainPoly M

/-- The `j`-th coefficient of the order-complex `h`-polynomial of `L(M)`:
`h_j(L) = ∑_{k=0}^j (-1)^{j-k} C(r - 1 - k, j - k) c_k(\bar{L})`. -/
noncomputable def hCoeff (M : Matroid α) (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ (j - k) * (Nat.choose (rank M - 1 - k) (j - k) : ℤ) * (properChainCount M k : ℤ)

/-- The order-complex `h`-polynomial `h_L(t) = ∑_{j=0}^{r-1} h_j(L) t^j ∈ ℤ[t]`. -/
noncomputable def hPoly (M : Matroid α) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (rank M), Polynomial.C (hCoeff M j) * Polynomial.X ^ j

lemma properChainPoly_coeff (M : Matroid α) [M.Finite] (hr : 1 ≤ rank M) (k : ℕ) :
    (properChainPoly M).coeff k = (properChainCount M k : ℤ) := by
  unfold properChainPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < rank M
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
  · push Not at hk
    rw [Finset.sum_eq_zero]
    · rw [properChainCount_eq_zero_of_rank_le hk hr]; simp
    · intro b hb
      have hbk : b ≠ k := by
        have := Finset.mem_range.1 hb; omega
      simp [Ne.symm hbk]

lemma hPoly_coeff (M : Matroid α) (j : ℕ) :
    (hPoly M).coeff j = if j < rank M then hCoeff M j else 0 := by
  unfold hPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hj'; exact absurd (Finset.mem_range.2 hj) hj'
  · rw [Finset.sum_eq_zero]
    intro b hb
    have hbj : b ≠ j := by
      have := Finset.mem_range.1 hb; omega
    simp [Ne.symm hbj]

lemma fullChainPoly_coeff (M : Matroid α) [M.Finite] (hr : 1 ≤ rank M) (k : ℕ) :
    (fullChainPoly M).coeff k =
      (properChainCount M k : ℤ)
      + (if 1 ≤ k then 2 * (properChainCount M (k - 1) : ℤ) else 0)
      + (if 2 ≤ k then (properChainCount M (k - 2) : ℤ) else 0) := by
  have hexp : (1 + (Polynomial.X : Polynomial ℤ)) ^ 2 =
      1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by ring
  unfold fullChainPoly
  rw [hexp, add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add]
  have h1 : (properChainPoly M).coeff k = (properChainCount M k : ℤ) :=
    properChainPoly_coeff M hr k
  have h2 : (2 * Polynomial.X * properChainPoly M).coeff k =
      if 1 ≤ k then 2 * (properChainCount M (k - 1) : ℤ) else 0 := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, mul_assoc, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_X_mul, if_pos (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
          properChainPoly_coeff M hr m]
  have h3 : (Polynomial.X ^ 2 * properChainPoly M).coeff k =
      if 2 ≤ k then (properChainCount M (k - 2) : ℤ) else 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hk
    · rw [properChainPoly_coeff M hr (k - 2)]
    · rfl
  rw [h1, h2, h3]

lemma coeff_one_sub_X_pow (m n : ℕ) :
    ((1 - (Polynomial.X : Polynomial ℤ)) ^ m).coeff n = (-1 : ℤ) ^ n * (Nat.choose m n : ℤ) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih n]
    cases n with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_mul_X, ih k, Nat.choose_succ_succ, Nat.cast_add]
      rw [pow_succ (-1 : ℤ) k]
      ring

/-- Exact polynomial identity linking `hPoly M` to the textbook order-complex `h`-polynomial
`(1 - t)^{r-1} c_{\bar{L}}(t / (1 - t)) = ∑_{k=0}^{r-1} c_k(\bar{L}) t^k (1 - t)^{r-1-k}`. -/
theorem hPoly_eq_orderComplex_transform (M : Matroid α) [M.Finite] :
    hPoly M =
      ∑ k ∈ Finset.range (rank M),
        Polynomial.C (properChainCount M k : ℤ) * (Polynomial.X ^ k * (1 - Polynomial.X) ^ (rank M - 1 - k)) := by
  ext j
  rw [hPoly_coeff, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hj : j < rank M
  · rw [if_pos hj]
    unfold hCoeff
    have hsplit : Finset.range (rank M) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (rank M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (rank M)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ k ∈ Finset.Ico (j + 1) (rank M),
        (properChainCount M k : ℤ) *
          (if k ≤ j then ((1 - (Polynomial.X : Polynomial ℤ)) ^ (rank M - 1 - k)).coeff (j - k) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hnot : ¬ k ≤ j := by omega
      simp [hnot]
    rw [htail, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [if_pos hkj, coeff_one_sub_X_pow]
    ring
  · rw [if_neg hj]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkr : k < rank M := Finset.mem_range.1 hk
    have hkj : k ≤ j := by omega
    rw [if_pos hkj, coeff_one_sub_X_pow]
    have hgt : rank M - 1 - k < j - k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp

/-- Exact combinatorial fidelity of `fullChainPoly M`: for any finite matroid of rank `≥ 1`,
the `k`-th coefficient of `fullChainPoly M = (1 + t)^2 c_{\bar{L}}(t)` equals the exact number
of `k`-element chains in the full lattice of flats `L(M)`. -/
theorem fullChainPoly_coeff_eq_fullChainCount (M : Matroid α) [M.Finite] (hr : 1 ≤ rank M) (k : ℕ) :
    (fullChainPoly M).coeff k = (fullChainCount M k : ℤ) := by
  have hbt : Flat.bot M ≠ Flat.top M := by
    intro heq
    have h0 : rk M (Flat.bot M).1 = 0 := by simp [Flat.bot]
    have h1 : rk M (Flat.top M).1 = rank M := by simp [Flat.top]
    rw [heq] at h0
    omega
  rw [fullChainPoly_coeff M hr k]
  norm_cast
  let hasBot (c : FullChain M k) : Prop := ∃ i, c.1 i = Flat.bot M
  let hasTop (c : FullChain M k) : Prop := ∃ i, c.1 i = Flat.top M
  classical
  let _ : Fintype (FullChain M k) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M k) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M (k - 1)) := Fintype.ofFinite _
  let _ : Fintype (ProperChain M (k - 2)) := Fintype.ofFinite _
  simp only [fullChainCount, properChainCount, Nat.card_eq_fintype_card]
  let toProper (F : Flat M) (hb : F ≠ Flat.bot M) (ht : F ≠ Flat.top M) : ProperFlat M :=
    ⟨F.1, F.2, fun h => hb (Flat.ext h), fun h => ht (Flat.ext h)⟩
  have bot_at_zero : ∀ (c : FullChain M k) (i : Fin k), c.1 i = Flat.bot M → i.1 = 0 := by
    intro c i hi
    by_contra hne
    have hlt : (⟨0, by omega⟩ : Fin k) < i := Nat.pos_of_ne_zero hne
    have hlt' := c.2 hlt
    rw [hi] at hlt'
    exact not_lt_of_ge (Flat.bot_le (c.1 ⟨0, by omega⟩)) hlt'
  have top_at_last : ∀ (c : FullChain M k) (i : Fin k), c.1 i = Flat.top M → i.1 = k - 1 := by
    intro c i hi
    by_contra hne
    have hlt : i < ⟨k - 1, by omega⟩ := by
      change i.1 < k - 1; omega
    have hlt' := c.2 hlt
    rw [hi] at hlt'
    exact not_lt_of_ge (Flat.le_top (c.1 ⟨k - 1, by omega⟩)) hlt'
  let S00 := Finset.univ.filter (fun c : FullChain M k => ¬ hasBot c ∧ ¬ hasTop c)
  let S10 := Finset.univ.filter (fun c : FullChain M k => hasBot c ∧ ¬ hasTop c)
  let S01 := Finset.univ.filter (fun c : FullChain M k => ¬ hasBot c ∧ hasTop c)
  let S11 := Finset.univ.filter (fun c : FullChain M k => hasBot c ∧ hasTop c)
  have hpart : Fintype.card (FullChain M k) = S00.card + S10.card + S01.card + S11.card := by
    have h1 : S00 ∪ S10 = Finset.univ.filter (fun c : FullChain M k => ¬ hasTop c) := by
      ext c; simp [S00, S10]; tauto
    have h2 : S01 ∪ S11 = Finset.univ.filter (fun c : FullChain M k => hasTop c) := by
      ext c; simp [S01, S11]; tauto
    have hd1 : Disjoint S00 S10 := by rw [Finset.disjoint_left]; intro c hc1 hc2; simp [S00, S10] at hc1 hc2; exact hc1.1 hc2.1
    have hd2 : Disjoint S01 S11 := by rw [Finset.disjoint_left]; intro c hc1 hc2; simp [S01, S11] at hc1 hc2; exact hc1.1 hc2.1
    have hd12 : Disjoint (S00 ∪ S10) (S01 ∪ S11) := by
      rw [h1, h2, Finset.disjoint_left]; intro c hc1 hc2; simp at hc1 hc2; exact hc1 hc2
    have hunion : (S00 ∪ S10) ∪ (S01 ∪ S11) = Finset.univ := by
      rw [h1, h2]; ext c; simp; tauto
    have hcard : Fintype.card (FullChain M k) = ((S00 ∪ S10) ∪ (S01 ∪ S11)).card := by
      rw [hunion]; exact (Finset.card_univ).symm
    rw [hcard, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2]
    omega
  have hS00 : S00.card = Fintype.card (ProperChain M k) := by
    refine Finset.card_bij (fun c hc =>
      ⟨fun i => toProper (c.1 i) (fun h => (Finset.mem_filter.1 hc).2.1 ⟨i, h⟩)
                                 (fun h => (Finset.mem_filter.1 hc).2.2 ⟨i, h⟩),
       fun _ _ hij => c.2 hij⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h
      apply Subtype.ext; funext i
      exact Flat.ext (congrArg (fun p : ProperChain M k => (p.1 i).1) h)
    · intro p _
      refine ⟨⟨fun i => (p.1 i).toFlat, fun _ _ hij => p.2 hij⟩, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨fun ⟨i, hi⟩ => (p.1 i).2.2.1 (congrArg Subtype.val hi),
           fun ⟨i, hi⟩ => (p.1 i).2.2.2 (congrArg Subtype.val hi)⟩⟩
      · apply Subtype.ext; funext i; apply Subtype.ext; rfl
  have hS10 : S10.card = if 1 ≤ k then Fintype.card (ProperChain M (k - 1)) else 0 := by
    split_ifs with hk
    · refine Finset.card_bij (fun c hc =>
        ⟨fun i => toProper (c.1 ⟨i.1 + 1, by have := i.2; omega⟩)
            (fun h => by have h0 := bot_at_zero c ⟨i.1 + 1, by have := i.2; omega⟩ h; simp at h0)
            (fun h => (Finset.mem_filter.1 hc).2.2 ⟨⟨i.1 + 1, by have := i.2; omega⟩, h⟩),
         fun i j hij => c.2 (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin k) <
           ⟨j.1 + 1, by have := j.2; omega⟩ from Nat.add_lt_add_right hij 1)⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ h
        obtain ⟨i₁, hi₁⟩ := (Finset.mem_filter.1 hc₁).2.1
        obtain ⟨i₂, hi₂⟩ := (Finset.mem_filter.1 hc₂).2.1
        have h0₁ : c₁.1 ⟨0, by omega⟩ = Flat.bot M := by
          have : i₁ = ⟨0, by omega⟩ := Fin.ext (bot_at_zero c₁ i₁ hi₁); rwa [← this]
        have h0₂ : c₂.1 ⟨0, by omega⟩ = Flat.bot M := by
          have : i₂ = ⟨0, by omega⟩ := Fin.ext (bot_at_zero c₂ i₂ hi₂); rwa [← this]
        apply Subtype.ext; funext ⟨j, hj⟩
        cases j with
        | zero => rw [h0₁, h0₂]
        | succ m =>
          exact Flat.ext (congrArg (fun p : ProperChain M (k - 1) => (p.1 ⟨m, by omega⟩).1) h)
      · intro p _
        let f : Fin k → Flat M := fun ⟨j, hj⟩ =>
          if h0 : j = 0 then Flat.bot M else (p.1 ⟨j - 1, by omega⟩).toFlat
        have hf : StrictMono f := by
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          change a < b at hab
          dsimp only [f]
          by_cases ha0 : a = 0
          · rw [dif_pos ha0, dif_neg (by omega)]
            exact lt_of_le_of_ne (Flat.bot_le _) (fun heq => (p.1 ⟨b - 1, by omega⟩).2.2.1 (congrArg Subtype.val heq).symm)
          · rw [dif_neg ha0, dif_neg (by omega)]
            exact p.2 (show (⟨a - 1, by omega⟩ : Fin (k - 1)) < ⟨b - 1, by omega⟩ by change a - 1 < b - 1; omega)
        refine ⟨⟨f, hf⟩, ?_, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨⟨0, by omega⟩, by simp [f]⟩, ?_⟩⟩
          rintro ⟨⟨j, hj⟩, hjtop⟩
          dsimp only [f] at hjtop
          split_ifs at hjtop with hj0
          · exact hbt hjtop
          · exact (p.1 ⟨j - 1, by omega⟩).2.2.2 (congrArg Subtype.val hjtop)
        · apply Subtype.ext; funext ⟨j, hj⟩; apply Subtype.ext
          simp [toProper, f, ProperFlat.toFlat]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ h; obtain ⟨i, _⟩ := h.1; exact i.elim0
  have hS01 : S01.card = if 1 ≤ k then Fintype.card (ProperChain M (k - 1)) else 0 := by
    split_ifs with hk
    · refine Finset.card_bij (fun c hc =>
        ⟨fun i => toProper (c.1 ⟨i.1, by have := i.2; omega⟩)
            (fun h => (Finset.mem_filter.1 hc).2.1 ⟨⟨i.1, by have := i.2; omega⟩, h⟩)
            (fun h => by have hl := top_at_last c ⟨i.1, by have := i.2; omega⟩ h; dsimp only at hl; have := i.2; omega),
         fun i j hij => c.2 (show (⟨i.1, by have := i.2; omega⟩ : Fin k) <
           ⟨j.1, by have := j.2; omega⟩ from hij)⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ h
        obtain ⟨i₁, hi₁⟩ := (Finset.mem_filter.1 hc₁).2.2
        obtain ⟨i₂, hi₂⟩ := (Finset.mem_filter.1 hc₂).2.2
        have hl₁ : c₁.1 ⟨k - 1, by omega⟩ = Flat.top M := by
          have : i₁ = ⟨k - 1, by omega⟩ := Fin.ext (top_at_last c₁ i₁ hi₁); rwa [← this]
        have hl₂ : c₂.1 ⟨k - 1, by omega⟩ = Flat.top M := by
          have : i₂ = ⟨k - 1, by omega⟩ := Fin.ext (top_at_last c₂ i₂ hi₂); rwa [← this]
        apply Subtype.ext; funext ⟨j, hj⟩
        by_cases hlast : j = k - 1
        · subst hlast; rw [hl₁, hl₂]
        · exact Flat.ext (congrArg (fun p : ProperChain M (k - 1) => (p.1 ⟨j, by omega⟩).1) h)
      · intro p _
        let f : Fin k → Flat M := fun ⟨j, hj⟩ =>
          if hl : j = k - 1 then Flat.top M else (p.1 ⟨j, by omega⟩).toFlat
        have hf : StrictMono f := by
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          change a < b at hab
          dsimp only [f]
          by_cases hbl : b = k - 1
          · rw [dif_neg (by omega), dif_pos hbl]
            exact lt_of_le_of_ne (Flat.le_top _) (fun heq => (p.1 ⟨a, by omega⟩).2.2.2 (congrArg Subtype.val heq))
          · rw [dif_neg (by omega), dif_neg hbl]
            exact p.2 (show (⟨a, by omega⟩ : Fin (k - 1)) < ⟨b, by omega⟩ from hab)
        refine ⟨⟨f, hf⟩, ?_, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ⟨⟨k - 1, by omega⟩, by simp [f]⟩⟩⟩
          rintro ⟨⟨j, hj⟩, hjbot⟩
          dsimp only [f] at hjbot
          split_ifs at hjbot with hjl
          · exact hbt hjbot.symm
          · exact (p.1 ⟨j, by omega⟩).2.2.1 (congrArg Subtype.val hjbot)
        · apply Subtype.ext; funext ⟨j, hj⟩; apply Subtype.ext
          have hjne : j ≠ k - 1 := by omega
          simp [toProper, f, hjne, ProperFlat.toFlat]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ h; obtain ⟨i, _⟩ := h.2; exact i.elim0
  have hS11 : S11.card = if 2 ≤ k then Fintype.card (ProperChain M (k - 2)) else 0 := by
    split_ifs with hk
    · refine Finset.card_bij (fun c _ =>
        ⟨fun i => toProper (c.1 ⟨i.1 + 1, by have := i.2; omega⟩)
            (fun h => by have h0 := bot_at_zero c ⟨i.1 + 1, by have := i.2; omega⟩ h; simp at h0)
            (fun h => by have hl := top_at_last c ⟨i.1 + 1, by have := i.2; omega⟩ h; dsimp only at hl; have := i.2; omega),
         fun i j hij => c.2 (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin k) <
           ⟨j.1 + 1, by have := j.2; omega⟩ from Nat.add_lt_add_right hij 1)⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ h
        obtain ⟨i₁, hi₁⟩ := (Finset.mem_filter.1 hc₁).2.1
        obtain ⟨i₂, hi₂⟩ := (Finset.mem_filter.1 hc₂).2.1
        obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.1 hc₁).2.2
        obtain ⟨j₂, hj₂⟩ := (Finset.mem_filter.1 hc₂).2.2
        have h0₁ : c₁.1 ⟨0, by omega⟩ = Flat.bot M := by
          have : i₁ = ⟨0, by omega⟩ := Fin.ext (bot_at_zero c₁ i₁ hi₁); rwa [← this]
        have h0₂ : c₂.1 ⟨0, by omega⟩ = Flat.bot M := by
          have : i₂ = ⟨0, by omega⟩ := Fin.ext (bot_at_zero c₂ i₂ hi₂); rwa [← this]
        have hl₁ : c₁.1 ⟨k - 1, by omega⟩ = Flat.top M := by
          have : j₁ = ⟨k - 1, by omega⟩ := Fin.ext (top_at_last c₁ j₁ hj₁); rwa [← this]
        have hl₂ : c₂.1 ⟨k - 1, by omega⟩ = Flat.top M := by
          have : j₂ = ⟨k - 1, by omega⟩ := Fin.ext (top_at_last c₂ j₂ hj₂); rwa [← this]
        apply Subtype.ext; funext ⟨j, hj⟩
        by_cases h0 : j = 0
        · subst h0; rw [h0₁, h0₂]
        · by_cases hl : j = k - 1
          · subst hl; rw [hl₁, hl₂]
          · have hj1 : (⟨j - 1 + 1, by omega⟩ : Fin k) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
            have hval := congrArg (fun p : ProperChain M (k - 2) => (p.1 ⟨j - 1, by omega⟩).1) h
            dsimp only [toProper] at hval
            rw [hj1] at hval
            exact Flat.ext hval
      · intro p _
        let f : Fin k → Flat M := fun ⟨j, hj⟩ =>
          if h0 : j = 0 then Flat.bot M
          else if hl : j = k - 1 then Flat.top M
          else (p.1 ⟨j - 1, by omega⟩).toFlat
        have hf : StrictMono f := by
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          change a < b at hab
          dsimp only [f]
          by_cases ha0 : a = 0
          · rw [dif_pos ha0, dif_neg (by omega)]
            by_cases hbl : b = k - 1
            · rw [dif_pos hbl]; exact lt_of_le_of_ne (Flat.bot_le _) hbt
            · rw [dif_neg hbl]
              exact lt_of_le_of_ne (Flat.bot_le _) (fun heq => (p.1 ⟨b - 1, by omega⟩).2.2.1 (congrArg Subtype.val heq).symm)
          · rw [dif_neg ha0, dif_neg (by omega), dif_neg (by omega)]
            by_cases hbl : b = k - 1
            · rw [dif_pos hbl]
              exact lt_of_le_of_ne (Flat.le_top _) (fun heq => (p.1 ⟨a - 1, by omega⟩).2.2.2 (congrArg Subtype.val heq))
            · rw [dif_neg hbl]
              exact p.2 (show (⟨a - 1, by omega⟩ : Fin (k - 2)) < ⟨b - 1, by omega⟩ by change a - 1 < b - 1; omega)
        refine ⟨⟨f, hf⟩, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨⟨⟨0, by omega⟩, by simp [f]⟩, ⟨⟨k - 1, by omega⟩, by
              have hk0 : k - 1 ≠ 0 := by omega
              simp [f, hk0]⟩⟩⟩
        · apply Subtype.ext; funext ⟨j, hj⟩; apply Subtype.ext
          have hnel : j + 1 ≠ k - 1 := by omega
          simp [toProper, f, hnel, ProperFlat.toFlat]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi0 := bot_at_zero c i hi
      have hjl := top_at_last c j hj
      have hij : i = j := Fin.ext (by omega)
      rw [hij] at hi
      exact hbt (hi.symm.trans hj)
  rw [hpart, hS00, hS10, hS01, hS11]
  split_ifs <;> omega

end FlatLattice

/-! ### Unimodality and Log-Concavity Definitions -/

section UnimodalityLogConcavity

/-- A sequence `a 0, ..., a d` is unimodal if there exists a peak `m ≤ d` such that `a` is
weakly increasing on `[0, m]` and weakly decreasing on `[m, d]`. -/
def IsUnimodalSeq (a : ℕ → ℤ) (d : ℕ) : Prop :=
  ∃ m ≤ d, (∀ i j, i ≤ j → j ≤ m → a i ≤ a j) ∧ (∀ i j, m ≤ i → i ≤ j → j ≤ d → a j ≤ a i)

/-- A polynomial `p ∈ ℤ[t]` is unimodal if its coefficient sequence up to `p.natDegree` is unimodal. -/
def IsUnimodal (p : Polynomial ℤ) : Prop :=
  IsUnimodalSeq (fun k => p.coeff k) p.natDegree

/-- Any strict interior valley `i < j < k ≤ p.natDegree` with `a_j < a_i` and `a_j < a_k`
refutes unimodality of `p`. -/
lemma not_isUnimodal_of_valley {p : Polynomial ℤ} {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k ≤ p.natDegree)
    (h1 : p.coeff j < p.coeff i) (h2 : p.coeff j < p.coeff k) : ¬ IsUnimodal p := by
  rintro ⟨m, _, hinc, hdec⟩
  by_cases hjm : j ≤ m
  · exact not_le_of_gt h1 (hinc i j hij.le hjm)
  · exact not_le_of_gt h2 (hdec j k (by omega) hjk.le hk)

/-- A polynomial `p ∈ ℤ[t]` is log-concave if `a_{k-1} a_{k+1} ≤ a_k^2` for all `1 ≤ k < deg p`. -/
def IsLogConcave (p : Polynomial ℤ) : Prop :=
  ∀ k, 1 ≤ k → k < p.natDegree → p.coeff (k - 1) * p.coeff (k + 1) ≤ (p.coeff k) ^ 2

/-- A polynomial `p ∈ ℤ[t]` is strictly log-concave if `a_{k-1} a_{k+1} < a_k^2` for all `1 ≤ k < deg p`. -/
def IsStrictLogConcave (p : Polynomial ℤ) : Prop :=
  ∀ k, 1 ≤ k → k < p.natDegree → p.coeff (k - 1) * p.coeff (k + 1) < (p.coeff k) ^ 2

lemma IsStrictLogConcave.isLogConcave {p : Polynomial ℤ} (h : IsStrictLogConcave p) :
    IsLogConcave p := fun k hk1 hk2 => (h k hk1 hk2).le

end UnimodalityLogConcavity

end GeometricLatticeHPoly
