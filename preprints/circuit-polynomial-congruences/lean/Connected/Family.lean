import Connected.Subsets
/-! Expansion by the component that meets a singled-out type. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Ring (inverse)
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}

abbrev Pile (A : Type) := Finset (Finset A)

def area (H : Pile A) : Finset A := H.biUnion id
def present (G : Pile A) (X : Finset A) := G.filter (· ⊆ X)
def onSet (W : Pile A → R) (G : Pile A) (X : Finset A) := W (present G X)
def gain (W : Pile A → R) (G : Pile A) (t : Finset A) (c : R) (X : Finset A) :=
  (if t ⊆ X then c else 1) * onSet W (insert t G) X * inverse (onSet W G X)

structure Model (p : R) (U : Pile A) (W w : Pile A → R) : Prop where
  unit : ∀ G ⊆ U, IsUnit (W G)
  split : ∀ G ⊆ U, ∀ t ∈ U, t ∉ G →
    W (insert t G) = ∑ H ∈ G.powerset, w (insert t H) * W (G \ H)
  cost : ∀ H ⊆ U, 2 ≤ #H → p^(#(area H)-1) ∣ w H
  core : ∀ H ⊆ U, 2 ≤ #H → ∅ ∈ H → p^#(area H) ∣ w H

variable {U G H : Pile A} {t : Finset A} {W w : Pile A → R}

lemma area_subset {X : Finset A} : area H ⊆ X ↔ ∀ u ∈ H, u ⊆ X :=
  biUnion_subset_iff_forall_subset

lemma subset_area (ht : t ∈ H) : t ⊆ area H :=
  area_subset.mp Subset.rfl t ht

lemma mem_present {X : Finset A} : H ⊆ present G X ↔ H ⊆ G ∧ area H ⊆ X := by
  rw [area_subset]
  exact ⟨fun h => ⟨fun _ hu => (mem_filter.mp (h hu)).1,
      fun u hu => (mem_filter.mp (h hu)).2⟩,
    fun h _ hu => mem_filter.mpr ⟨h.1 hu,h.2 _ hu⟩⟩

lemma Model.units (h : Model p U W w) (hG : G ⊆ U) (X : Finset A) :
    IsUnit (onSet W G X) := h.unit _ ((filter_subset ..).trans hG)

lemma present_insert (G : Pile A) (t X : Finset A) :
    present (insert t G) X = if t ⊆ X then insert t (present G X) else present G X :=
  filter_insert ..

lemma present_sdiff (G H : Pile A) (X : Finset A) :
    present (G \ H) X = present G X \ H := by
  ext
  simp only [present,mem_filter,mem_sdiff]
  tauto

lemma Model.locate (h : Model p U W w) (hG : G ⊆ U) (ht : t ∈ U) (hn : t ∉ G)
    (X : Finset A) (hx : t ⊆ X) :
    onSet W (insert t G) X = ∑ H ∈ G.powerset,
      mark (area (insert t H)) (w (insert t H)) X * onSet W (G \ H) X := by
  have hs : present G X ⊆ G := filter_subset ..
  unfold onSet
  rw [present_insert,ite_eq_left hx,h.split _ (hs.trans hG) _ ht (fun e => hn (hs e))]
  simp_rw [present_sdiff]
  refine Eq.trans ?_ (sum_subset (powerset_mono.mpr hs) ?_)
  · apply sum_congr rfl
    intro H hH
    have he : area (insert t H) ⊆ X := by
      unfold area
      rw [biUnion_insert]
      exact union_subset hx (mem_present.mp (mem_powerset.mp hH)).2
    simp only [mark,ite_eq_left he]
  · intro H hH he
    have hc : ¬ area (insert t H) ⊆ X := by
      intro e
      exact he (mem_powerset.mpr (mem_present.mpr ⟨mem_powerset.mp hH,
        area_subset.mpr fun u hu => area_subset.mp e u (mem_insert_of_mem hu)⟩))
    simp [mark,hc]

def summand (W w : Pile A → R) (G : Pile A) (t : Finset A) (c : R)
    (H : Pile A) (X : Finset A) :=
  w (insert t H) * (mark (area (insert t H)) 1 X *
    (c * (onSet W (G \ H) X * inverse (onSet W G X))))

lemma Model.expand (h : Model p U W w) (hG : G ⊆ U) (ht : t ∈ U) (hn : t ∉ G)
    (c : R) (X : Finset A) :
    gain W G t c X = (1 + mark t (w {t} * c - 1) X) +
      ∑ H ∈ G.powerset.erase ∅, summand W w G t c H X := by
  have hu := h.units hG X
  by_cases hx : t ⊆ X
  · rw [gain,ite_eq_left hx,h.locate hG ht hn X hx,
      ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset G)),mul_add,add_mul,
      sdiff_empty,show insert t (∅ : Pile A) = {t} from rfl,mark,ite_eq_left (by simpa [area] using hx : area {t} ⊆ X),
      mark,ite_eq_left hx,mul_sum,sum_mul]
    congr 1
    · rw [mul_assoc c _ _,mul_assoc,Ring.mul_inverse_cancel _ hu]
      ring
    · apply sum_congr rfl
      intro H _
      simp only [summand,mark]
      split <;> ring
  · have h0 (H : Pile A) : summand W w G t c H X = 0 := by
      have hh : ¬ area (insert t H) ⊆ X := fun e => hx (area_subset.mp e _ (mem_insert_self ..))
      simp [summand,mark,hh]
    have he : onSet W (insert t G) X = onSet W G X := by simp [onSet,present_insert,hx]
    simp [gain,he,hx,Ring.mul_inverse_cancel _ hu,mark,h0]

end Connected
