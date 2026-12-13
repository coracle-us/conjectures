import Connected.Deletion
import Connected.Reading
import Cumulants.Series
/-! Add all types incident to one new block. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Ring (inverse)
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}

variable {U G H : Pile A} {t : Finset A} {W w : Pile A → R}

variable [Fintype A]

lemma Model.combine (h : Model p U W w) (hG : G ⊆ U) (hH : H ⊆ U)
    (hd : Disjoint H G) (a : A) (ha : ∀ t ∈ H, a ∈ t)
    (c : Finset A → R) (hc : ∀ t ∈ H, p^(#t-1) ∣ w {t} * c t - 1) :
    Good p {a} 0 (fun X => (∏ t ∈ present H X, c t) *
      onSet W (H ∪ G) X * inverse (onSet W G X)) := by
  induction H using Finset.induction_on with
  | empty =>
    apply (Good.const 1).congr
    intro X
    simp only [present,filter_empty,prod_empty,empty_union,one_mul,Ring.mul_inverse_cancel _ (h.units hG X)]
  | @insert t H hn ih =>
    have hi := ih ((subset_insert ..).trans hH) (Disjoint.mono_left (subset_insert ..) hd)
      (fun i h => ha _ (mem_insert_of_mem h)) (fun i h => hc _ (mem_insert_of_mem h))
    have ht := mem_insert_self t H
    have hg : H ∪ G ⊆ U := union_subset ((subset_insert ..).trans hH) hG
    have hn' : t ∉ H ∪ G := by
      intro e
      rcases mem_union.mp e with hh|hh
      · exact hn hh
      · exact disjoint_left.mp hd ht hh
    have ho := h.one hg (hH ht) hn' (ha t ht) (c t) (hc t ht)
    apply (hi.mul ho).congr
    intro X
    have hh : (∏ i ∈ present (insert t H) X, c i) =
        (if t ⊆ X then c t else 1) * (∏ i ∈ present H X, c i) := by
      rw [present_insert]
      split
      · exact prod_insert (fun e => hn (mem_filter.mp e).1)
      · exact (one_mul _).symm
    rw [hh,insert_union,gain]
    linear_combination (∏ i ∈ present H X, c i) * (if t ⊆ X then c t else 1) *
      inverse (onSet W G X) * onSet W (insert t (H ∪ G)) X *
        (Ring.mul_inverse_cancel _ (h.units hg X))

def types (A : Type) [Fintype A] [DecidableEq A] : Pile A := univ.filter (fun t => #t ≤ 2)

@[simp] lemma mem_types : t ∈ types A ↔ #t ≤ 2 := by simp [types]

def incident (a : A) : Pile A := (types A).filter (fun t => a ∈ t)
def outside (a : A) : Pile A := (types A).filter (fun t => a ∉ t)

lemma rest (a : A) (X : Finset A) :
    present (outside a) X = present (types A) (X.erase a) := by
  ext t
  simp only [present,outside,mem_filter,subset_iff]
  simp only [mem_erase]
  constructor
  · rintro ⟨⟨h,e⟩,g⟩
    exact ⟨h,fun i hi => ⟨fun he => e (he ▸ hi),g hi⟩⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨h,fun ha => (e ha).1 rfl⟩,fun i hi => (e hi).2⟩

def pairFactor (c : R) (t : Finset A) := if #t = 2 then c else 1

lemma factor (c : R) (a : A) (X : Finset A) (ha : a ∈ X) :
    ∏ t ∈ present (incident a) X, pairFactor c t = c^(#X-1) := by
  unfold pairFactor
  rw [← prod_filter,prod_const]
  congr 1
  have e : (present (incident a) X).filter (fun t => #t = 2) =
      (powersetCard 2 X).filter (fun t => a ∈ t) := by
    ext t
    simp only [incident,present,mem_filter,mem_types,mem_powersetCard]
    grind
  rw [e]
  have ee : (powersetCard 2 X).filter (fun t => ¬a ∈ t) = powersetCard 2 (X.erase a) := by
    ext t
    simp only [mem_filter,mem_powersetCard,Finset.subset_iff,mem_erase]
    grind
  have he := Finset.card_filter_add_card_filter_not (s:=powersetCard 2 X) (fun t => a ∈ t)
  have hx := card_pos.mpr (show X.Nonempty from ⟨a,ha⟩)
  rw [ee,card_powersetCard,card_powersetCard,card_erase_of_mem ha] at he
  have hq : (#X).choose 2 = #X-1 + (#X-1).choose 2 := by
    have hh := Nat.choose_succ_succ (#X-1) 1
    rw [show (#X-1).succ = #X by omega,Nat.choose_one_right] at hh
    exact hh
  omega

def addBlock (W : Pile A → R) (a : A) (c : R) (X : Finset A) :=
  (∏ t ∈ present (incident a) X, pairFactor c t) *
    onSet W (types A) X * inverse (onSet W (types A) (X.erase a))

theorem Model.block (h : Model p (types A) W w) (a : A) (c : R)
    (hc : ∀ t : Finset A, #t = 2 → p ∣ w {t} * c - 1) :
    Good p {a} 0 (addBlock W a c) := by
  have hd : Disjoint (incident a) (outside a) := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
  have hi : incident a ∪ outside a = types A := filter_union_filter_not_eq ..
  have ho : outside a ⊆ types A := filter_subset ..
  have ht := h.combine ho (show incident a ⊆ types A from filter_subset ..) hd a
    (fun _ ht => (mem_filter.mp ht).2) (pairFactor c) (by
      intro t hmem
      have ht := mem_types.mp (mem_filter.mp hmem).1
      by_cases e : #t = 2
      · simpa [pairFactor,e] using hc t e
      · rw [show #t-1=0 by omega,pow_zero]
        exact one_dvd _)
  rw [hi] at ht
  apply ht.congr
  intro X
  unfold addBlock onSet
  rw [rest]

end Connected
