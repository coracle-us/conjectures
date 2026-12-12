import GHZ
import Layers

/-!
# A missing class and the resulting obstruction to conversion

The exclusion holds for every ambient matrix. For conversions we use an
arbitrary binary relation on matrices. In particular even the relation
allowing every input and output cannot send the given GHZ source state
to a member of the missing class.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
noncomputable section

variable {α : Type}

/-- The largest nonempty down-set of partitions. -/
def allPartitions (α : Type) : Downset (Setoid α) :=
  ⟨⊤,⟨⊤,by simp⟩⟩

theorem le_allPartitions (T : Downset (Setoid α)) : T ≤ allPartitions α :=
  (show T.val ≤ (⊤ : LowerSet (Setoid α)) from le_top)

theorem source_label (α : Type) :
    IsLabel ({allPartitions α} : Set (Downset (Setoid α))) := by
  refine ⟨⟨allPartitions α,rfl⟩,?_⟩
  intro T S h ht
  exact le_antisymm (le_allPartitions S) ((Set.mem_singleton_iff.mp ht) ▸ h)

theorem ghz_profile (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    profile (pure (qubits α)) (ghz α) = {allPartitions α} := by
  ext T
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    have hd : ∀ A ∈ generators (pure (qubits α)) T, Density A := by
      rintro A ⟨P,_,hp⟩
      exact pure_density P A hp
    obtain ⟨P,hp,hpure⟩ := rank_one_extreme hd (projector_rank (ghzVector α)) h
    have htop : (⊤ : Setoid α) ∈ T.val := ghz_requires_top hpure ▸ hp
    exact le_antisymm (le_allPartitions T) (show (⊤ : LowerSet (Setoid α)) ≤ T.val from
      LowerSet.coe_subset_coe.mp (fun _ _ => T.val.lower le_top htop))
  · rintro rfl
    exact subset_convexHull ℝ (generators (pure (qubits α)) (allPartitions α))
      ⟨⊤,by simp [allPartitions],ghzVector α,product_top _,ghz_trace α,rfl⟩

def stateClass [Fintype α] [DecidableEq α] (d : α → ℕ) (U : Set (Downset (Setoid α))) :
    Set (Operator (Word d)) := {ρ | Density ρ ∧ profile (pure d) ρ = U}

theorem ghz_in_source (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    ghz α ∈ stateClass (qubits α) {allPartitions α} := ⟨ghz_density α,ghz_profile α⟩

theorem dimension_gap : (Fintype.card (Bits (Fin 17)))^2 < (maxima threshold).ncard := by
  rw [threshold_count]
  simp only [Bits,Word,qubits,Fintype.card_pi,Fintype.card_fin,
    Finset.prod_const,Finset.card_univ]
  decide

theorem missing_physical [Fintype α] [DecidableEq α] {d : α → ℕ} {T : Downset (Setoid α)}
    (h : (∏ i, d i)^2 < (maxima T).ncard) (ρ : Operator (Word d)) :
    profile (pure d) ρ ≠ Set.Ici T := by
  apply missing_profile pure_density
  simpa only [Word,Fintype.card_pi,Fintype.card_fin] using h

theorem no_profile_seventeen (ρ : Operator (Bits (Fin 17))) :
    profile (pure (qubits (Fin 17))) ρ ≠ Set.Ici threshold :=
  missing_physical (by
    rw [threshold_count]
    simp only [qubits, Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    decide) ρ

theorem empty_class_seventeen :
    stateClass (qubits (Fin 17)) (Set.Ici threshold) = ∅ := by
  ext ρ
  exact ⟨fun h => (no_profile_seventeen ρ h.2).elim,fun h => h.elim⟩

theorem labels_strict :
    ({allPartitions (Fin 17)} : Set (Downset (Setoid (Fin 17)))) ⊂ Set.Ici threshold := by
  have hl : ({allPartitions (Fin 17)} : Set (Downset (Setoid (Fin 17)))) ⊆ Set.Ici threshold :=
    Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr (le_allPartitions _))
  exact ⟨hl,fun hh => no_profile_seventeen _ ((ghz_profile _).trans (Set.Subset.antisymm hl hh))⟩

/-- Universal nonemptiness at fixed local dimensions. -/
def Universal [Fintype α] [DecidableEq α] (d : α → ℕ) : Prop :=
  ∀ U, IsLabel U → (stateClass d U).Nonempty

theorem not_universal : ¬ Universal (qubits (Fin 17)) := by
  intro h
  have hne := h _ (principal_label threshold)
  rw [empty_class_seventeen] at hne
  exact Set.not_nonempty_empty hne

/-- Every state in a lower class has a reachable state in the upper class. -/
def StrongConversion [Fintype α] [DecidableEq α] (d : α → ℕ)
    (R : Operator (Word d) → Operator (Word d) → Prop) : Prop :=
  ∀ U V, IsLabel U → IsLabel V → U ⊆ V →
    ∀ ρ ∈ stateClass d U, ∃ σ ∈ stateClass d V, R ρ σ

theorem no_strong_conversion (R : Operator (Bits (Fin 17)) → Operator (Bits (Fin 17)) → Prop) :
    ¬ StrongConversion (qubits (Fin 17)) R := by
  intro h
  obtain ⟨σ,hσ,_⟩ := h _ _ (source_label _) (principal_label threshold)
    labels_strict.1 _ (ghz_in_source _)
  exact no_profile_seventeen σ hσ.2

end
end PartitionClasses
