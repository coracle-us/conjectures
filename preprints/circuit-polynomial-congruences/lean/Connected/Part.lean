import Rotation.Complete
/-! A directed arc carries a type. Decompose a routing by the permutation-invariant unions
of entire types. This decomposition allows parts sharing vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {I E V : Type} [DecidableEq I] {c : E → I} {G H J : Finset I} {t : I}

abbrev Edges (c : E → I) (G : Finset I) := {e : E // c e ∈ G}
def Cuts (c : E → I) (G : Finset I) (π : Perm (Edges c G)) (H : Finset I) : Prop :=
  ∀ x, c x.val ∈ H ↔ c (π x).val ∈ H
def Whole (c : E → I) (G : Finset I) (π : Perm (Edges c G)) : Prop :=
  ∀ H ⊆ G, Cuts c G π H → H = ∅ ∨ H = G
def First (c : E → I) (G : Finset I) (π : Perm (Edges c G)) (H : Finset I) : Prop :=
  Cuts c G π H ∧ ∀ J ⊆ H, Cuts c G π J → J = ∅ ∨ J = H

variable {π : Perm (Edges c G)}

omit [DecidableEq I] in
lemma Cuts.all (π : Perm (Edges c G)) : Cuts c G π G :=
  fun x => iff_of_true x.property (π x).property

lemma Cuts.inter (h : Cuts c G π H) (k : Cuts c G π J) : Cuts c G π (H ∩ J) := by
  intro x
  rw [mem_inter,mem_inter,h x,k x]

lemma Cuts.diff (h : Cuts c G π H) (k : Cuts c G π J) : Cuts c G π (H \ J) := by
  intro x
  rw [mem_sdiff,mem_sdiff,h x,k x]

lemma First.unique (h : First c G π H) (k : First c G π J) (ht : t ∈ H) (hu : t ∈ J) :
    H = J := by
  have he : H ∩ J ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,mem_inter.mpr ⟨ht,hu⟩⟩
  have h₁ := (h.2 _ inter_subset_left (h.1.inter k.1)).resolve_left he
  have h₂ := (k.2 _ inter_subset_right (h.1.inter k.1)).resolve_left he
  exact h₁.symm.trans h₂

theorem first_exists (ht : t ∈ G) (π : Perm (Edges c G)) :
    ∃ H ⊆ G, t ∈ H ∧ First c G π H := by
  classical
  let S := G.powerset.filter (fun H => t ∈ H ∧ Cuts c G π H)
  have hne : S.Nonempty := ⟨G,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ht,Cuts.all _⟩⟩
  obtain ⟨H,hH,hmin⟩ := exists_min_image S Finset.card hne
  obtain ⟨hs,hu,hc⟩ := mem_filter.mp hH
  have hh := mem_powerset.mp hs
  have hsub (J) (hj : J ⊆ H) (he : t ∈ J) (hcut : Cuts c G π J) : J = H :=
    eq_of_subset_of_card_le hj (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hj.trans hh),he,hcut⟩))
  refine ⟨H,hh,hu,hc,?_⟩
  intro J hj hd
  by_cases hx : t ∈ J
  · exact Or.inr (hsub _ hj hx hd)
  · left
    have eq := hsub _ sdiff_subset (mem_sdiff.mpr ⟨hu,hx⟩) (hc.diff hd)
    apply eq_empty_iff_forall_notMem.mpr
    intro x he
    have hm := hj he
    rw [← eq] at hm
    exact (mem_sdiff.mp hm).2 he

omit [DecidableEq I] in
lemma whole_equal (h : Whole c G π) (f : I → Prop)
    (hinv : ∀ x, f (c x.val) ↔ f (c (π x).val)) {u v : I} (hu : u ∈ G) (hv : v ∈ G)
    (ht : f u) : f v := by
  classical
  let J := G.filter f
  have hj : Cuts c G π J := by
    intro x
    simp only [J,mem_filter,x.property,(π x).property,true_and,hinv x]
  have hh : u ∈ J := mem_filter.mpr ⟨hu,ht⟩
  have eq := (h J (filter_subset ..) hj).resolve_left (nonempty_iff_ne_empty.mp ⟨_,hh⟩)
  have hv' : v ∈ J := eq ▸ hv
  exact (mem_filter.mp hv').2

end Connected
