import Reduction

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace LogDet

open Matrix

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def greedy : List V → Finset V
  | [] => ∅
  | i :: L =>
    let T := greedy L
    if ∃ j ∈ T, G.Adj i j then T else insert i T

theorem greedy_covers (L : List V) : Covers G (greedy G L) L.toFinset := by
  induction L with
  | nil => simp [greedy, Covers, SimpleGraph.isIndepSet_iff]
  | cons i L ih =>
    rw [greedy, List.toFinset_cons]
    split_ifs with h
    · refine ⟨ih.1.trans (subset_insert i _), ih.2.1, ?_⟩
      intro x hx hne
      rcases mem_insert.mp hx with rfl | hm
      · exact h
      · exact ih.2.2 x hm hne
    · push Not at h
      refine ⟨insert_subset_insert i ih.1, ?_, ?_⟩
      · rw [G.isIndepSet_iff, coe_insert]
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with hai | hat <;>
          rcases Set.mem_insert_iff.mp hb with hbi | hbt
        · exact (hab (hai.trans hbi.symm)).elim
        · subst a
          exact h b hbt
        · subst b
          exact fun hej => h a hat hej.symm
        · exact G.isIndepSet_iff.mp ih.2.1 hat hbt hab
      · intro x hx hne
        obtain ⟨hne', hne''⟩ := not_or.mp (mt mem_insert.mpr hne)
        obtain ⟨j, hj, ha⟩ := ih.2.2 x ((mem_insert.mp hx).resolve_left hne') hne''
        exact ⟨j, mem_insert_of_mem hj, ha⟩

variable [Fintype V]

theorem reduction (C : ℝ) (hC : 0 ≤ C) :
    let A := input G (scale V)
    (A.map (fun z => (z : ℝ))).PosDef ∧
    IsGreatest (Set.range (objective A))
      ((G.indepNum : ℝ) * Real.log (base (scale V))) ∧
    0 < Real.log (base (scale V)) ∧
    ∀ S : Finset V, (∀ B, objective A B ≤ C * objective A S) →
      G.IsIndepSet (greedy G S.toList) ∧
      (G.indepNum : ℝ) ≤ C * (greedy G S.toList).card := by
  have ht := standard G
  refine ⟨ht.spd, ht.log_optimum, Real.log_pos ht.gain, fun S h => ?_⟩
  have hg := greedy_covers G S.toList
  rw [toList_toFinset] at hg
  exact ht.transfer hg hC h

theorem unconstrained_value {t : ℚ} (ht : Good G t) (S : Finset V) :
    minor (matrix G t) S ≤ base t ^ (greedy G S.toList).card ∧
    (greedy G S.toList).card ≤ G.indepNum := by
  have h := greedy_covers G S.toList
  rw [toList_toFinset] at h
  exact ⟨ht.round h, h.2.1.card_le_indepNum⟩

end LogDet
