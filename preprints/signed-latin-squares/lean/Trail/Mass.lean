import Trail.CycleCut

/-! # The contribution at a cut in a balanced graph -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
variable {G : Multidigraph V E}

omit [DecidableEq E] in
lemma eulerian_of_transition {T : Perm E} (h : G.IsTransitionSystem T) : G.IsEulerian := by
  intro v
  rw [inDeg,outDeg,card_filter,card_filter]
  exact Fintype.sum_equiv T _ _ fun e => by simp only [h e]

lemma zero_of_no_flow (h : ¬ G.IsEulerian) : G.circuitPoly = 0 := by
  have ht : G.transitionSystems = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun _ he => h (eulerian_of_transition ((mem_transitionSystems G).mp he))
  simp [circuitPoly,ht]

lemma filter_pair (P : E → Prop) [DecidablePred P] (S : Finset E) :
    #(univ.filter fun e : {e // e ∈ S} => P e.val) +
    #(univ.filter fun e : {e // e ∉ S} => P e.val) = #(univ.filter P) := by
  let f : E → ℕ := fun e => if P e then 1 else 0
  have h := Equiv.sum_comp (Equiv.sumCompl (· ∈ S)) f
  rw [Fintype.sum_sum_type] at h
  rw [card_filter,card_filter,card_filter]
  exact h

lemma flow_rest (S : Finset E) (he : G.IsEulerian) (hs : (take G S).IsEulerian) :
    (rest G S).IsEulerian := by
  intro v
  have hi : (take G S).inDeg v + (rest G S).inDeg v = G.inDeg v :=
    filter_pair (fun e => G.head e = v) S
  have ho : (take G S).outDeg v + (rest G S).outDeg v = G.outDeg v :=
    filter_pair (fun e => G.tail e = v) S
  rw [hs v,he v] at hi
  exact Nat.add_left_cancel (hi.trans ho.symm)

lemma mul_crossing [Fintype V] (he : G.IsEulerian) (S : Finset E) (v : V)
    (ha : avoids G v S) {a : ℕ} (hprod : (take G S).IsEulerian →
      ∏ u, ((rest G S).inDeg u)! = (G.inDeg v)! * a) :
    (take G S).circuitPoly.comp (X-1) * crossing (rest G S) v =
      ascPochhammer ℤ (G.inDeg v) * ((take G S).circuitPoly.comp (X-1) * a) := by
  by_cases h : (take G S).IsEulerian
  · have h0 : (take G S).inDeg v = 0 := by
      rw [inDeg,card_eq_zero,filter_eq_empty_iff]
      exact fun e _ => ha e.val e.property
    have hi : (take G S).inDeg v + (rest G S).inDeg v = G.inDeg v :=
      filter_pair (fun e => G.head e = v) S
    rw [h0,zero_add] at hi
    have hz : #(rest G S).transitionSystems = ((rest G S).inDeg v)! * a := by
      rw [card_transitionSystems _ (flow_rest S he h),hprod h,hi]
    rw [crossing_eq _ _ hz,hi]
    ring
  · rw [zero_of_no_flow h,zero_comp,zero_mul,zero_mul,mul_zero]

end Trail
