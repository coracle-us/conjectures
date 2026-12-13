import Trail.Split
import Trail.Weight

/-! # The cycles not reaching a cut, weighted by an independent variable -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

def take (H : Multidigraph V E) (S : Finset E) := induced H (· ∈ S)
def rest (H : Multidigraph V E) (S : Finset E) := induced H (· ∉ S)

variable (H : Multidigraph V E) (v : V)

def avoids (S : Finset E) : Prop := ∀ e ∈ S, H.head e ≠ v

def touch (C : Finset E) : Prop := ∃ e ∈ C, H.head e = v

open Classical in
def selected (C : Finset E) : ℤ[X] := if touch H v C then 0 else X-1
open Classical in
def through (C : Finset E) : ℤ[X] := if touch H v C then X else 1

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
lemma touches {P : E → Prop} (C : Finset (Subtype P)) :
    touch H v (C.map (Function.Embedding.subtype P)) ↔
      ∃ e ∈ C, endAt (induced H P) v e := by
  simp [touch,endAt,induced]

lemma outside_product (S : Finset E) (T : Perm {e // e ∉ S}) :
    (∏ C ∈ cycleSets T, through H v (C.map (Function.Embedding.subtype _))) =
      (X : ℤ[X]) ^ hits T (endAt (rest H S) v) := by
  classical
  have hh (C : Finset {e // e ∉ S}) :
      through H v (C.map (Function.Embedding.subtype _)) =
      if ∃ e ∈ C, endAt (rest H S) v e then X else 1 := by
    simp [through,touches,rest]
  simp_rw [hh]
  rw [← prod_filter,prod_const]
  rfl

omit [Fintype E] [DecidableEq V] in
lemma inside_product (S : Finset E) (T : Perm {e // e ∈ S}) (hs : avoids H v S) :
    (∏ C ∈ cycleSets T, selected H v (C.map (Function.Embedding.subtype _))) =
      (X-1 : ℤ[X]) ^ numCycles T := by
  rw [numCycles_eq_card_cycleSets,← prod_const]
  refine prod_congr rfl fun C _ => ?_
  unfold selected
  rw [ite_eq_right]
  rintro ⟨e,he,hh⟩
  obtain ⟨x,_,rfl⟩ := mem_map.mp he
  exact hs _ x.property hh

omit [Fintype E] [DecidableEq V] in
lemma inside_vanish (S : Finset E) (T : Perm {e // e ∈ S}) (hs : ¬avoids H v S) :
    (∏ C ∈ cycleSets T, selected H v (C.map (Function.Embedding.subtype _))) = 0 := by
  unfold avoids at hs
  push Not at hs
  obtain ⟨e,he,hv⟩ := hs
  let x : {e // e ∈ S} := ⟨e,he⟩
  apply prod_eq_zero (cycleSet_mem_cycleSets T x)
  unfold selected
  rw [ite_eq_left]
  exact ⟨_,mem_map_of_mem _ (self_mem_cycleSet T x),hv⟩

open Classical in
theorem split_crossing :
    H.circuitPoly =
    ∑ S ∈ univ.filter (avoids H v),
      ((take H S).circuitPoly.comp (X-1)) * crossing (rest H S) v := by
  have h := sum_routes H (selected H v) (through H v)
  have he (C : Finset E) : selected H v C + through H v C = X := by
    unfold selected through
    split <;> simp
  simp only [he,prod_const,← numCycles_eq_card_cycleSets] at h
  rw [sum_filter]
  refine h.trans (sum_congr rfl fun S _ => ?_)
  change (∑ T ∈ (take H S).transitionSystems, _) *
    (∑ T ∈ (rest H S).transitionSystems, _) = _
  by_cases hs : avoids H v S
  · rw [ite_eq_left hs]
    congr 1
    · unfold Multidigraph.circuitPoly
      rw [Polynomial.sum_comp]
      exact sum_congr rfl fun T _ => by rw [inside_product H v _ _ hs,pow_comp,X_comp]
    · exact sum_congr rfl fun T _ => outside_product H v S T
  · rw [ite_eq_right hs]
    exact mul_eq_zero_of_left (sum_eq_zero fun T _ => inside_vanish H v S T hs) _

end Trail
