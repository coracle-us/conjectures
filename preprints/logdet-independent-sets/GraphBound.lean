import Spectrum

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace LogDet

open Matrix

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma minor_indep (d w : ℝ) {T : Finset V} (ht : G.IsIndepSet T) :
    minor (K G d w) T = d ^ T.card := by
  have hdiag : (K G d w).submatrix (fun i : T => i.val) (fun i : T => i.val) =
      Matrix.diagonal (fun _ => d) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp
    have hij : i.val ≠ j.val := fun e => he (Subtype.ext e)
    have hn : ¬G.Adj i.val j.val :=
      (G.isIndepSet_iff.mp ht) i.property j.property hij
    simp [K, hn, he, hij]
  rw [minor, hdiag, det_diagonal, prod_const, card_univ, Fintype.card_coe]

def Covers (T S : Finset V) : Prop :=
  T ⊆ S ∧ G.IsIndepSet T ∧ ∀ i ∈ S, i ∉ T → ∃ j ∈ T, G.Adj i j

lemma exists_covers (S : Finset V) : ∃ T, Covers G T S := by
  classical
  have hn : (S.powerset.filter (fun U : Finset V => G.IsIndepSet (U : Set V))).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp [SimpleGraph.isIndepSet_iff]
  obtain ⟨T, ht, hmax⟩ := exists_max_image _ Finset.card hn
  rw [mem_filter, mem_powerset] at ht
  refine ⟨T, ht.1, ht.2, ?_⟩
  intro i his hi
  by_contra! hno
  have hnew : G.IsIndepSet (↑(insert i T) : Set V) := by
    rw [G.isIndepSet_iff, coe_insert]
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with hai | hat <;>
      rcases Set.mem_insert_iff.mp hb with hbi | hbt
    · exact (hab (hai.trans hbi.symm)).elim
    · subst a
      exact hno b hbt
    · subst b
      exact fun hej => hno a hat hej.symm
    · exact G.isIndepSet_iff.mp ht.2 hat hbt hab
  have h := hmax (insert i T)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset his ht.1), hnew⟩)
  rw [card_insert_of_notMem hi] at h
  omega

theorem erase_adjacent {d t : ℝ} (hK : (K G d (d*t)).PosDef)
    {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) (he : G.Adj i j) :
    minor (K G d (d*t)) S ≤ minor (K G d (d*t)) (S.erase i) * (d * (1-t^2)) := by
  have hm := minor_insert_le hK (notMem_erase i S) (mem_erase.mpr ⟨he.ne.symm, hj⟩) (-t)
  rw [insert_erase hi, K_diag, K_diag, K_edge G _ _ he.symm] at hm
  convert hm using 2
  ring

theorem cover_bound {d t : ℝ} (hK : (K G d (d*t)).PosDef)
    (hc : 0 ≤ d*(1-t^2)) {T S : Finset V} (ht : Covers G T S) :
    minor (K G d (d*t)) S ≤ d ^ T.card * (d * (1-t^2)) ^ (S.card - T.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hsub : S ⊆ T
    · have he := Subset.antisymm hsub ht.1
      subst S
      simp [minor_indep G _ _ ht.2.1]
    obtain ⟨i, his, hi⟩ := not_subset.mp hsub
    obtain ⟨j, hj, ha⟩ := ht.2.2 i his hi
    have hsmall : Covers G T (S.erase i) :=
      ⟨subset_erase.mpr ⟨ht.1,hi⟩, ht.2.1,
       fun v hv h => ht.2.2 v (mem_of_mem_erase hv) h⟩
    have hc' := card_le_card hsmall.1
    have he : S.card - T.card = ((S.erase i).card - T.card) + 1 := by
      have he' := card_erase_add_one his
      omega
    rw [he, pow_succ, ← mul_assoc]
    exact le_trans (erase_adjacent G hK his (ht.1 hj) ha)
      (mul_le_mul_of_nonneg_right (ih _ (erase_ssubset his) hsmall) hc)

end LogDet
