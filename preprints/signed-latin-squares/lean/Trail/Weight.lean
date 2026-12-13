import Trail.Return
/-! # Sum over the choices at one vertex -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

theorem ordinary (A : Type) [Fintype A] [DecidableEq A] :
    ∑ π : Perm A, (X : ℤ[X]) ^ numCycles π = ascPochhammer ℤ (Fintype.card A) := by
  have h : ∑ π : Perm A, (X : ℤ[X]) ^ numCycles π =
      ∏ i ∈ range (Fintype.card A), (X + (i:ℤ[X])) := by
    simpa [markWeight,prod_const,numCycles_eq_card_cycleSets] using
      sum_prod_markWeight (β:=A) (fun _ => False) (X : ℤ[X])
  rw [h]
  generalize Fintype.card A = n
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,ascPochhammer_succ_right]

theorem hits_sum (T : Perm E) (B : E → Prop) [DecidablePred B] :
    ∑ σ : Perm (Subtype B), (X : ℤ[X]) ^ hits (T * Perm.ofSubtype σ) B =
      ascPochhammer ℤ (Fintype.card (Subtype B)) := by
  obtain ⟨Q,hQ⟩ := cut_return T B
  simp_rw [hQ]
  rw [← ordinary]
  exact Equiv.sum_comp (Equiv.mulLeft Q) (fun T => X ^ numCycles T)

variable (H : Multidigraph V E) (v : V)

abbrev endAt (e : E) := H.head e = v

def crossing :=
  ∑ T ∈ H.transitionSystems, (X : ℤ[X]) ^ hits T (endAt H v)

omit [Fintype E] [DecidableEq E] in
lemma on_cut (U : Perm (Subtype (endAt H v))) :
    ∀ e, H.head (Perm.ofSubtype U e) = H.head e := by
  intro e
  by_cases he : endAt H v e
  · rw [Perm.ofSubtype_apply_of_mem _ he]
    exact (U ⟨e,he⟩).property.trans he.symm
  · rw [Perm.ofSubtype_apply_of_not_mem _ he]

lemma crossing_right (U : Perm (Subtype (endAt H v))) :
    ∑ T ∈ H.transitionSystems,
      (X : ℤ[X]) ^ hits (T * Perm.ofSubtype U) (endAt H v) = crossing H v := by
  have ha (T : Perm E) (V : Perm (Subtype (endAt H v))) (ht : T ∈ H.transitionSystems) :
      T * Perm.ofSubtype V ∈ H.transitionSystems := by
    rw [mem_transitionSystems] at *
    intro e
    exact (ht _).trans (on_cut H v V e)
  refine sum_nbij' (fun T => T * Perm.ofSubtype U) (fun T => T * Perm.ofSubtype U⁻¹)
    (fun T ht => ha _ _ ht) (fun T ht => ha _ _ ht) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => rfl)

theorem crossing_mul :
    ((H.inDeg v)!:ℤ[X]) * crossing H v =
      (#H.transitionSystems:ℤ[X]) * ascPochhammer ℤ (H.inDeg v) := by
  have he : Fintype.card (Subtype (endAt H v)) = H.inDeg v := Fintype.card_subtype _
  have eq := congrArg (fun (f : Perm E → ℤ[X]) => ∑ T ∈ H.transitionSystems, f T)
    (funext (fun T => hits_sum T (endAt H v)))
  rw [sum_comm] at eq
  simpa only [crossing_right, sum_const,card_univ,Fintype.card_perm,
    he,nsmul_eq_mul] using eq

theorem crossing_eq {b : ℕ} (h : #H.transitionSystems = (H.inDeg v)! * b) :
    crossing H v = ascPochhammer ℤ (H.inDeg v) * b := by
  have k := crossing_mul H v
  rw [h,Nat.cast_mul] at k
  apply mul_left_cancel₀ (show ((H.inDeg v)!:ℤ[X]) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _)
  rw [k]
  ring

end Trail
