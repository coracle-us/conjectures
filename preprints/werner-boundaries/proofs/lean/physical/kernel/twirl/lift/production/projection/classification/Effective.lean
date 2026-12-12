import Designs

/-! # The effective singleton count and the optimizing partition -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Classification
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}
  {L : Set (Setoid ι)} {r : ℕ} {C : ℝ}

def count (π : Setoid ι) := min (Fintype.card ι - 1) (singles π).card

def effective (L : Set (Setoid ι)) : ℕ := sInf (count '' L)

def excess (r : ℕ) (L : Set (Setoid ι)) := effective L - r

theorem minimizing (hL : L.Nonempty) : ∃ π ∈ L, count π = effective L :=
  Nat.sInf_mem (hL.image count)

theorem effective_le (hπ : π ∈ L) : effective L ≤ count π :=
  Nat.sInf_le (Set.mem_image_of_mem count hπ)

theorem effective_minimum : AtLeast (effective L) L := fun _ hπ =>
  (effective_le hπ).trans (min_le_right _ _)

theorem effective_cap (hL : L.Nonempty) : effective L ≤ Fintype.card ι - 1 := by
  obtain ⟨π,hπ⟩ := hL
  exact (effective_le hπ).trans (min_le_left _ _)

theorem effective_iff (hL : L.Nonempty) (hn : r+1 < Fintype.card ι) :
    Allowed r L ↔ excess r L = 0 := by
  rw [excess,Nat.sub_eq_zero_iff_le]
  constructor
  · rintro ⟨π,hπ,hk⟩
    exact (effective_minimum π hπ).trans hk
  intro h
  obtain ⟨π,hπ,he⟩ := minimizing hL
  unfold count at he
  exact ⟨π,hπ,by omega⟩

theorem excess_power (hL : L.Nonempty) (hn : r+1 < Fintype.card ι) (hx : 0 < excess r L) :
    AtLeast (r+excess r L) L ∧ r+excess r L < Fintype.card ι := by
  have he : r+excess r L = effective L := by unfold excess at *; omega
  rw [he]
  exact ⟨effective_minimum,by have := effective_cap hL; omega⟩

variable {c : Circuits ι r C}

omit [Nonempty β] in
theorem Design.partition_upper (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (π : Setoid ι) :
    ∃ M, Produces β {π} (gramOf w) (Pzero ι) (count π-r) M := by
  have hn := d.room
  have hr := c.order
  by_cases hs : (singles π).card ≤ r
  · rw [show count π-r = 0 by unfold count; omega]
    exact from_exact (by omega) hd (d.exact hd π hs)
  by_cases hfull : Fintype.card ι-1 ≤ (singles π).card
  · obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (s:=without q) (n:=r) (by rw [card_without]; omega)
    rw [count,min_eq_left hfull,← hc]
    exact discrete_upper π (by omega) hd d.center hT (d.independent _ hc.le)
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (s:=singles π) (n:=r) (by omega)
  obtain ⟨f,hf⟩ := ordinary π
  obtain ⟨s,hs'⟩ := card_pos.mp (show 0 < (singles π).card by omega)
  rw [count,min_eq_right (by omega : (singles π).card ≤ Fintype.card ι-1),← hc]
  exact Projection.partition_upper hf (by omega) ⟨s,hs'⟩ hd d.center hT (d.independent _ hc.le)

omit [Nonempty β] in
theorem Design.list_upper (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hL : L.Nonempty) :
    ∃ M, Produces β L (gramOf w) (Pzero ι) (excess r L) M := by
  obtain ⟨π,hπ,he⟩ := minimizing hL
  obtain ⟨M,hM⟩ := d.partition_upper hd π
  rw [he] at hM
  refine ⟨M,fun ε hε => ?_⟩
  obtain ⟨X,hX,hY,hB⟩ := hM ε hε
  exact ⟨X,tested_mono (Set.singleton_subset_iff.mpr hπ) hX,hY,hB⟩

end WBBoundary.Classification
