import Tilt.Eigen
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


def inc (R : Finset I) (x : Bin I) : ℤ := if R ⊆ fiber x 1 then 1 else 0

omit [DecidableEq I] in
lemma bit_disjoint (x : Bin I) (i : I) :
    i ∈ fiber x 0 ↔ i ∉ fiber x 1 := by
  rw [mem_fiber,mem_fiber]
  generalize x i=c
  fin_cases c <;> decide

lemma inc_prod (R : Finset I) (x : Bin I) :
    ∏ i ∈ R, (if i∈fiber x 1 then (1:ℤ) else 0) = inc R x := by
  unfold inc
  by_cases h : R ⊆ fiber x 1
  · rw [ite_eq_left h]
    exact prod_eq_one (fun _ hi => ite_eq_left (h hi))
  · rw [ite_eq_right h]
    obtain ⟨i,hi,hin⟩ := not_subset.mp h
    exact prod_eq_zero hi (ite_eq_right hin)

lemma inclusion (R : Finset I) (x : Bin I) :
    (if R ⊆ fiber x 0 then (1:ℤ) else 0) =
      ∑ Q ∈ R.powerset, (-1)^#Q * inc Q x := by
  rw [←show ∏ i ∈ R, ((1:ℤ) - if i ∈ fiber x 1 then 1 else 0) =
      (if R ⊆ fiber x 0 then 1 else 0) by
    split
    next h =>
      apply prod_eq_one
      intro i hi
      rw [ite_eq_right ((bit_disjoint _ _).mp (h hi)),sub_zero]
    next h =>
      obtain ⟨i,hi,hin⟩ := not_subset.mp h
      have hh := not_not.mp (mt (bit_disjoint _ _).mpr hin)
      exact prod_eq_zero hi (by rw [ite_eq_left hh,sub_self])]
  rw [prod_sub (fun _ : I => (1:ℤ)) (fun i => if i∈fiber x 1 then 1 else 0)]
  simp only [prod_const_one,mul_one,inc_prod]

omit [DecidableEq I] in
lemma by_ones {x y : Bin I} (he : fiber x 1 = fiber y 1) : x=y := by
  funext i
  have h : x i=1 ↔ y i=1 := by rw [←mem_fiber,he,mem_fiber]
  by_cases hx : x i=1
  · rw [hx,h.mp hx]
  · rw [bit hx,bit (mt h.mpr hx)]

lemma at_size {x y : Bin I} (hx : #(fiber x 1)=r) (hy : #(fiber y 1)=r) :
    inc (fiber y 1) x = if y=x then 1 else 0 := by
  unfold inc
  have h : fiber y 1 ⊆ fiber x 1 ↔ y=x :=
    ⟨fun g => by_ones (eq_of_subset_of_card_le g (by omega)),fun e => e ▸ Subset.rfl⟩
  simp [h]

def mark (R : Finset I) (i : I) : Fin 2 := if i ∈ R then 1 else 0

lemma ones_mark (R : Finset I) : fiber (mark R) 1=R := by
  ext i; simp [mark]

lemma count_restricted (x : Bin I) {R : Finset I} (hr : R.card ≤ r) (hs : R ⊆ fiber x 0) :
    #((univ.filter (any r x)).filter (fun y => R ⊆ fiber y 1)) =
      (#(fiber x 0)-#R).choose (r-#R) := by
  rw [←card_sdiff_of_subset hs,←card_powersetCard]
  refine card_bij (fun y _ => fiber y 1 \ R) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hw,hq⟩ := mem_filter.mp hy
    have hh := (mem_filter.mp hw).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ((align_iff _ _).mp hh.2)
       (Subset.refl _),by rw [card_sdiff_of_subset hq,hh.1]⟩
  · intro y hy z hz h
    apply by_ones
    exact (sdiff_union_of_subset (mem_filter.mp hy).2).symm.trans
      (by rw [h,sdiff_union_of_subset (mem_filter.mp hz).2])
  · intro Q hQ
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hQ
    have dis : Disjoint Q R := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (sub hi)).2
    refine ⟨mark (Q∪R),?_,?_⟩
    · simp only [mem_filter,mem_univ,any,align_iff,ones_mark]
      exact ⟨⟨trivial,by rw [card_union_of_disjoint dis,hc]; omega,
        union_subset (fun _ hi => (mem_sdiff.mp (sub hi)).1) hs⟩,subset_union_right⟩
    · rw [ones_mark]
      ext i
      have he := fun hi : i ∈ Q => disjoint_left.mp dis hi
      simp only [mem_sdiff,mem_union]
      grind
end Tilt.Kneser
