import Schaper.Belt
/-! # The first nonzero word is a lattice word -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {u v : Record l} {i j : Row l} {x y : Label l}
def before (u : Record l) (i : Row l) (x : Label l) :=
  (rowSet u i).filter (fun z => z < x)
def cutBelt (u : Record l) (i j : Row l) (x : Label l) :=
  before u j x ∪ (rowSet u i \ before u i x)
def Ballot (u : Record l) :=
  ∀ x : Label l, ∀ i j : Row l, i < j → (before u j x).card ≤ (before u i x).card
def LeastWord (w : Ambient l) (u : Record l) :=
  w u ≠ 0 ∧ ∀ v, w v ≠ 0 → toLex u ≤ toLex v

@[simp] lemma mem_before : y ∈ before u i x ↔ u y = i ∧ y < x := by simp [before]
lemma cutBelt_iff : y ∈ cutBelt u i j x ↔ (u y = j ∧ y < x) ∨ (u y = i ∧ ¬ y < x) := by
  simp only [cutBelt,mem_union,mem_before,mem_sdiff,row_mem]; tauto

lemma cutBelt_card (hu : Legal u) (hh : (before u i x).card < (before u j x).card) :
    l.get i < (cutBelt u i j x).card := by
  have hd : Disjoint (before u j x) (rowSet u i \ before u i x) := by
    apply disjoint_left.mpr
    intro z hz hw
    simp only [mem_sdiff,row_mem,mem_before] at hz hw
    exact hw.2 ⟨hw.1,hz.2⟩
  rw [cutBelt,card_union_of_disjoint hd]
  have he := card_sdiff_add_card_eq_card (show before u i x ⊆ rowSet u i by exact filter_subset _ _)
  rw [hu i] at he
  omega

lemma cutBelt_first (hu : Legal u) (hv : Legal v) (hij : i < j)
    (hb : belt u (cutBelt u i j x) i j v) (he : toLex u ≤ toLex v) : u = v := by
  have eq : ∀ y, y < x → u y = v y := by
    by_contra! hn
    let S := univ.filter (fun z => z < x ∧ u z ≠ v z)
    have hs : S.Nonempty := by obtain ⟨z,hz,hnz⟩ := hn; exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz,hnz⟩⟩
    obtain ⟨y,hy,hm⟩ := exists_min_image S id hs
    have hh := (mem_filter.mp hy).2
    have ha : y ∈ cutBelt u i j x := by
      by_contra hf; exact hh.2 (hb.2 _ hf).symm
    have hg : u y = j := ((cutBelt_iff.mp ha).resolve_right (fun g => g.2 hh.1)).1
    have hv' := (hb.1 y ha).resolve_right (fun g => hh.2 (hg.trans g.symm))
    apply (not_lt_of_ge he)
    refine ⟨y,?_,show v y < u y by rw [hv',hg];exact hij⟩
    intro z hz
    by_contra hn'
    exact not_le_of_gt hz (hm z (mem_filter.mpr ⟨mem_univ _,hz.trans hh.1,Ne.symm hn'⟩))
  have hi : rowSet v i = rowSet u i := by
    refine eq_of_subset_of_card_le ?_ (by rw [hu,hv])
    intro y hy
    rw [row_mem] at hy ⊢
    by_cases ha : y ∈ cutBelt u i j x
    · rcases cutBelt_iff.mp ha with hh|hh
      · exact (eq y hh.2).trans hy
      · exact hh.1
    · exact (hb.2 y ha).symm.trans hy
  funext y
  by_cases ha : y ∈ cutBelt u i j x
  · rcases cutBelt_iff.mp ha with hh|hh
    · exact eq y hh.2
    · rw [hh.1,eq_comm,←row_mem,hi,row_mem]; exact hh.1
  · exact (hb.2 y ha).symm

theorem first_ballot (hd : Diagram l) {w : Ambient l} (hw : w ∈ specht l)
    (hu : LeastWord w u) : Ballot u := by
  classical
  have ht := legal_support hw hu.1
  intro x i j hij
  by_contra! hn
  have h := belt_sum u (List.pairwise_iff_get.mp hd.2 i j hij) (cutBelt_card ht hn) hw
  let A := cutBelt u i j x
  have hb : belt u A i j u := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro y hy
    rcases cutBelt_iff.mp hy with h|h
    · exact Or.inr h.1
    · exact Or.inl h.1
  rw [sum_eq_single u] at h
  · apply hu.1
    simpa [totalOn,hb,A] using h
  · intro v _ hne
    by_cases hz : w v = 0
    · simp [hz]
    have hf : ¬ belt u A i j v := fun g => hne
      (cutBelt_first ht (legal_support hw hz) hij g (hu.2 _ hz)).symm
    simp [totalOn,hf,A]
  · simp

end Schaper
end
