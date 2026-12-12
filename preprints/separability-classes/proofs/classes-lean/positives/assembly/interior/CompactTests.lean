import CompactProducts

/-!
# Closedness of each physical test

The rank bound in the parent package places the whole convex hull
inside a finite union of images of compact simplices times compact lists
of generating states. Every such image lies in the convex hull.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {ι : Type}

abbrev Ensemble (ι : Type) (k : ℕ) := (Fin k → ℝ) × (Fin k → Operator ι)

def mixture {k : ℕ} (p : Ensemble ι k) : Operator ι := ∑ i, p.1 i • p.2 i

def lists (S : Set (Operator ι)) (k : ℕ) : Set (Operator ι) :=
  mixture '' (stdSimplex ℝ (Fin k) ×ˢ {p : Fin k → Operator ι | ∀ i, p i ∈ S})

theorem lists_compact {S : Set (Operator ι)} (hc : IsCompact S) (k : ℕ) :
    IsCompact (lists S k) := by
  refine ((isCompact_stdSimplex ℝ (Fin k)).prod
    (isCompact_pi_infinite (fun _ : Fin k => hc))).image ?_
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

theorem lists_hull (S : Set (Operator ι)) (k : ℕ) : lists S k ⊆ convexHull ℝ S := by
  rintro B ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩
  exact mem_convexHull_of_exists_fintype w p hw.1 hw.2 hp rfl

theorem compact_hull [Fintype ι] {S : Set (Operator ι)} (hc : IsCompact S)
    (hd : ∀ A ∈ S, Density A) : IsCompact (convexHull ℝ S) := by
  let n := Fintype.card ι ^ 2
  have he : convexHull ℝ S = ⋃ k : Fin (n + 1), lists S k.val := by
    apply Set.Subset.antisymm
    · intro B hb
      obtain ⟨β, inst, _, hcard, p, w, hp, hw, h1, hs⟩ := rank_ensemble hd hb
      have hk : Fintype.card β ≤ n := hcard.trans (Nat.pow_le_pow_left B.rank_le_card_width 2)
      let e := (Fintype.equivFin β).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card β, Nat.lt_succ_of_le hk⟩,
        ⟨w ∘ e, p ∘ e⟩, ⟨⟨fun i => (hw (e i)).le, ?_⟩, fun i => hp (e i)⟩, ?_⟩
      · exact (Equiv.sum_comp e w).trans h1
      · exact (Equiv.sum_comp e (fun i => w i • p i)).trans hs
    · exact Set.iUnion_subset fun k => lists_hull _ _
  rw [he]
  exact isCompact_iUnion fun k => lists_compact hc k.val

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

theorem test_compact (d : α → ℕ) (L : Ideal α) :
    IsCompact {B : Op d | L ∈ profile (pure d) B} := by
  refine compact_hull (generators_compact d L) ?_
  rintro B ⟨P, _, hp⟩
  exact pure_density P B hp

theorem rejected_open (d : α → ℕ) (U : Set (Ideal α)) :
    IsOpen {B : Op d | profile (pure d) B ⊆ U} := by
  have he : {B : Op d | profile (pure d) B ⊆ U} =
      ⋂ L : Ideal α, ⋂ (_ : L ∉ U), {B : Op d | L ∈ profile (pure d) B}ᶜ := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun hs _ hn hp => hn (hs hp), fun h L hp => by_contra fun hn => h L hn hp⟩
  rw [he]
  exact isOpen_iInter_of_finite fun L =>
    isOpen_iInter_of_finite fun _ => (test_compact d L).isClosed.isOpen_compl

end
end PartitionClasses.Labels
