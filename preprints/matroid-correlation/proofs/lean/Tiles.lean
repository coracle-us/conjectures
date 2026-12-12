import Basis
/-! Identification of the two possible intermediate sets and of the complete rectangles. -/
open Finset
noncomputable section
namespace Corr
namespace Pair
variable {α : Type*} [DecidableEq α]

def other (A i j : Finset α) : Finset α := i ∪ (j \ A)

lemma inv_other {A i j : Finset α} (h1 : i ⊆ A) (h2 : A ⊆ j) :
    other (other A i j) i j = A := by
  ext x
  simp only [other,mem_union,mem_sdiff]
  grind

lemma other_cap {A i j : Finset α} (h : i ⊆ A) : (other A i j) ∩ A = i := by
  ext x
  simp only [other,mem_inter,mem_union,mem_sdiff]
  grind

lemma other_cup {A i j : Finset α} (h : i ⊆ A) (h' : A ⊆ j) :
    (other A i j) ∪ A = j := by
  ext x
  simp only [other,mem_union,mem_sdiff]
  grind

lemma two_mid {A i j X : Finset α} (hi : i ⊆ A) (hj : A ⊆ j)
    (hc : i.card+1=A.card) (hd : A.card+1=j.card)
    (hx : i ⊆ X) (hy : X ⊆ j) (hz : i.card+1=X.card)
    (hne : X ≠ A) : X = other A i j := by
  obtain ⟨y,hu,rfl⟩ := exists_eq_insert_iff.mpr ⟨hj,hd⟩
  obtain ⟨z,hz',rfl⟩ := exists_eq_insert_iff.mpr ⟨hx,hz⟩
  have ht : z ∉ A := by
    intro ha
    apply hne
    exact eq_of_subset_of_card_le (insert_subset ha hi) (by rw [card_insert_of_notMem hz',hc])
  have hz'' : z = y := by grind
  subst z
  ext u
  simp only [mem_insert,other,mem_union,mem_sdiff]
  grind

variable [Fintype α] {d : Pair α} {A i j B : Finset α}

def rows (d : Pair α) (A : Finset α) := d.I.filter fun i => i ⊆ A
def cols (d : Pair α) (A : Finset α) := d.S.filter fun j => A ⊆ j
def miss (d : Pair α) (i j : Finset α) := other ((d.C i ∩ d.D j).biUnion id) i j

lemma intermem : B ∈ d.C i ∩ d.D j ↔ B ∈ d.Q ∧ i ⊆ B ∧ B ⊆ j := by
  simp only [mem_inter,memC,memD]
  tauto

lemma other_in (ha : A ∈ d.P \ d.Q) (hi : i ∈ d.rows A) (hj : j ∈ d.cols A) :
    other A i j ∈ d.C i ∩ d.D j := by
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  obtain ⟨hp,hn⟩ := mem_sdiff.mp ha
  obtain ⟨x,hx,_,hq⟩ := exIS hi hj
  have h3 : i ⊆ insert x i := subset_insert _ _
  have h4 : insert x i ⊆ j := insert_subset hx (h1.trans h2)
  have eq := two_mid h1 h2 (ip hi hp) (ps hp hj) h3 h4 (iq hi hq) (by rintro rfl; contradiction)
  exact eq ▸ intermem.mpr ⟨hq,h3,h4⟩

lemma tile_eq (ha : A ∈ d.P \ d.Q) (hi : i ∈ d.rows A) (hj : j ∈ d.cols A) :
    d.C i ∩ d.D j = {other A i j} ∧ d.miss i j = A := by
  have hm := other_in ha hi hj
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  obtain ⟨hp,hn⟩ := mem_sdiff.mp ha
  have eq : d.C i ∩ d.D j = {other A i j} := by
    ext X
    rw [mem_singleton]
    refine ⟨fun h => ?_, by rintro rfl; exact hm⟩
    obtain ⟨hq,hx,hy⟩ := intermem.mp h
    exact two_mid h1 h2 (ip hi hp) (ps hp hj) hx hy (iq hi hq) (by rintro rfl; contradiction)
  exact ⟨eq,by simp [miss,eq,inv_other h1 h2]⟩

lemma r_add (ha : A ∈ d.P \ d.Q) (hb : B ∈ d.Q) :
    ∃ x ∈ A, x ∉ B ∧ A.erase x ∈ d.I := by
  obtain ⟨hp,hnot⟩ := mem_sdiff.mp ha
  obtain ⟨⟨he,hf⟩,h⟩ := memP.mp hp
  have hn : ¬ d.Base (insert d.f A) := fun hn => hnot (memQ.mpr ⟨⟨he,hf⟩,hn⟩)
  obtain ⟨x,hx,hx',h'⟩ := h.into (memQ.mp hb).2 (mem_insert_self _ _) (by simp [d.ne.symm,hf])
  have hne : x ≠ d.e := by
    rintro rfl
    rw [erase_insert he] at h'
    exact hn h'
  rw [erase_insert_of_ne hne.symm,insert_comm] at h'
  exact ⟨x,by grind,by grind,memI.mpr ⟨by unfold Clean; grind,h'⟩⟩

lemma r_remove (ha : A ∈ d.P \ d.Q) (hb : B ∈ d.Q) :
    ∃ y ∈ B, y ∉ A ∧ insert y A ∈ d.S := by
  obtain ⟨hp,hnot⟩ := mem_sdiff.mp ha
  obtain ⟨⟨he,hf⟩,h⟩ := memP.mp hp
  have hn : ¬ d.Base (insert d.f A) := fun hn => hnot (memQ.mpr ⟨⟨he,hf⟩,hn⟩)
  obtain ⟨y,hy,hy',h'⟩ := h.exchange (memQ.mp hb).2 (mem_insert_self _ _)
    (by simp [d.ne,(memQ.mp hb).1.1])
  rw [erase_insert he] at h'
  have hne : y ≠ d.f := fun e => hn (e ▸ h')
  exact ⟨y,by grind,by grind,memS.mpr ⟨by unfold Clean; grind,h'⟩⟩

lemma tile_across (ha : A ∈ d.P \ d.Q) (hi : i ∈ d.rows A) :
    Lists (d.cols A) (d.C i) (other A i) := by
  refine ⟨fun j hj => (mem_inter.mp (other_in ha hi hj)).1, ?_, ?_⟩
  · intro j hj k hk he
    have h := (mem_filter.mp hi).2
    rw [← other_cup h (mem_filter.mp hj).2, he, other_cup h (mem_filter.mp hk).2]
  intro B hb
  obtain ⟨hq,hb'⟩ := memC.mp hb
  obtain ⟨y,hy,hy',hs⟩ := r_remove ha hq
  obtain ⟨hi',hai⟩ := mem_filter.mp hi
  have h1 : insert y i = B :=
    eq_of_subset_of_card_le (insert_subset hy hb') (by
      rw [card_insert_of_notMem (by grind),iq hi' hq])
  refine ⟨insert y A,mem_filter.mpr ⟨hs,subset_insert _ _⟩,?_⟩
  rw [← h1]
  ext x
  simp only [other,mem_union,mem_insert,mem_sdiff]
  grind

lemma tile_along (ha : A ∈ d.P \ d.Q) (hj : j ∈ d.cols A) :
    Lists (d.rows A) (d.D j) (fun i => other A i j) := by
  refine ⟨fun i hi => (mem_inter.mp (other_in ha hi hj)).2, ?_, ?_⟩
  · intro i hi k hk he
    have h : other A i j = other A k j := he
    have ht : (other A i j) ∩ A = i := other_cap (mem_filter.mp hi).2
    rw [h,other_cap (mem_filter.mp hk).2] at ht
    exact ht.symm
  intro B hb
  obtain ⟨hq,hb'⟩ := memD.mp hb
  obtain ⟨x,hx,hx',hi⟩ := r_add ha hq
  obtain ⟨hj',haj⟩ := mem_filter.mp hj
  have h1 : insert x B = j :=
    eq_of_subset_of_card_le (insert_subset (haj hx) hb') (by
      rw [card_insert_of_notMem hx',qs hq hj'])
  refine ⟨A.erase x,mem_filter.mpr ⟨hi,erase_subset _ _⟩,?_⟩
  change other A (A.erase x) j = B
  ext y
  simp only [other,mem_union,mem_erase,mem_sdiff]
  grind

end Pair
end Corr
namespace Corr.Pair
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {i j : Finset α}

lemma classify (hi : i ∈ d.I) (hj : j ∈ d.S) :
    d.C i ∩ d.D j = ∅ ∨ (d.C i ∩ d.D j).card = 2 ∨
      ∃ A ∈ d.P \ d.Q, i ∈ d.rows A ∧ j ∈ d.cols A := by
  rcases eq_empty_or_nonempty (d.C i ∩ d.D j) with he|⟨B,hB⟩
  · exact Or.inl he
  right
  obtain ⟨hq,h1,h2⟩ := intermem.mp hB
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (show i.card < B.card from Nat.lt_of_succ_le (iq hi hq).le)
  obtain ⟨⟨he,hf⟩,h⟩ := memS.mp hj
  have hne : x ∉ insert d.e (insert d.f i) := by grind
  have hc : d.Clean (j.erase x) := by unfold Clean; grind
  have his : i ⊆ j.erase x := by grind
  obtain ⟨y,hy,hy',hyb⟩ := h.exchange (memI.mp hi).2 (h2 hx) hne
  by_cases hb : j.erase x ∈ d.Q
  · left
    have hba : j.erase x ≠ B := by grind
    have eq : d.C i ∩ d.D j = {B, j.erase x} := by
      ext X
      rw [mem_insert,mem_singleton]
      refine ⟨fun hX => or_iff_not_imp_left.mpr fun hn => ?_, ?_⟩
      · obtain ⟨hq',hxi,hxj⟩ := intermem.mp hX
        exact (two_mid h1 h2 (iq hi hq) (qs hq hj) hxi hxj (iq hi hq') hn).trans
          (two_mid h1 h2 (iq hi hq) (qs hq hj) his (erase_subset _ _) (iq hi hb) hba).symm
      rintro (rfl|rfl)
      · exact hB
      · exact intermem.mpr ⟨hb,his,erase_subset _ _⟩
    simp [eq,hba.symm]
  · right
    have ye : y=d.e := by
      have yn : y ≠ d.f := fun eq => hb (memQ.mpr ⟨hc,eq ▸ hyb⟩)
      grind
    subst y
    exact ⟨j.erase x,mem_sdiff.mpr ⟨memP.mpr ⟨hc,hyb⟩,hb⟩,
      mem_filter.mpr ⟨hi,his⟩,mem_filter.mpr ⟨hj,erase_subset _ _⟩⟩

noncomputable def chart (hq : d.Q.Nonempty) : Chart d.I d.S d.Q d.P d.C d.D where
  row := d.rows
  col := d.cols
  pt := other
  missing := d.miss
  row_sub _ _ := filter_subset _ _
  col_sub _ _ := filter_subset _ _
  row_ne A ha := by
    obtain ⟨_,h⟩ := hq
    obtain ⟨x,_,_,hi⟩ := r_add ha h
    exact ⟨A.erase x,mem_filter.mpr ⟨hi,erase_subset _ _⟩⟩
  across _ ha _ hi := tile_across ha hi
  along _ ha _ hj := tile_along ha hj
  tile _ ha _ hi _ hj := tile_eq ha hi hj
  classify _ hi _ hj := classify hi hj

end Corr.Pair
