import AlonTarsiOrders.LadderSum
/-!
# The factorial part of BEST with isolated vertices allowed
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
lemma has_balance (G : Multidigraph V E) (h : G.numEulerianCircuits ≠ 0) : G.IsEulerian := by
  rw [numEulerianCircuits,card_ne_zero] at h
  obtain ⟨T,hT⟩ := h
  have ht := (mem_transitionSystems G).mp (mem_filter.mp hT).1
  intro v
  rw [inDeg,outDeg,card_filter,card_filter]
  exact Fintype.sum_equiv T _ _ fun e => by simp only [ht e]

lemma euler_factor (G : Multidigraph V E) :
    ∏ i : V, (G.outDeg i - 1)! ∣ G.numEulerianCircuits := by
  by_cases hc : G.numEulerianCircuits = 0
  · exact hc.symm ▸ dvd_zero _
  have hb := has_balance G hc
  let U := {i : V // 0 < G.outDeg i}
  by_cases h : ∃ v, 0 < G.outDeg v
  case neg =>
    push Not at h
    have hh (i : V) : G.outDeg i = 0 := by have := h i; omega
    simp [hh]
  obtain ⟨r,hr⟩ := h
  let H : Multidigraph U E := {
    tail := fun e => ⟨G.tail e,card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
    head := fun e => ⟨G.head e,by
      rw [← hb]
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩ }
  have hd (i : U) : H.outDeg i = G.outDeg i.val := by
    unfold outDeg
    exact congrArg card (filter_congr (fun _ _ => Subtype.ext_iff))
  have hi (i : U) : H.inDeg i = G.inDeg i.val := by
    unfold inDeg
    exact congrArg card (filter_congr (fun _ _ => Subtype.ext_iff))
  have he : H.IsEulerian := fun i => by rw [hi,hd,hb]
  have hpos (v : U) : 1 ≤ H.outDeg v := (hd v).symm ▸ v.property
  have eq : G.numEulerianCircuits = H.numEulerianCircuits := by
    apply Nat.cast_injective (R:=ℤ)
    rw [numEulerianCircuits_eq_coeff,numEulerianCircuits_eq_coeff]
    exact congrArg (fun P : ℤ[X] => P.coeff 1)
      (circuitPoly_congr (G:=H) (G':=G) Subtype.val_injective
        (Equiv.refl _) (fun _ => rfl) (fun _ => rfl))
  rw [eq,numEulerianCircuits_eq he hpos ⟨r,hr⟩]
  apply dvd_mul_of_dvd_right
  have e : ∏ i : V, (G.outDeg i - 1)! = ∏ i : U, (H.outDeg i-1)! := by
    rw [← prod_filter_of_ne (p:=fun i => 0 < G.outDeg i)]
    · rw [prod_subtype _ (fun i => by simp : ∀ i, i ∈ univ.filter (fun v => 0 < G.outDeg v) ↔ 0 < G.outDeg i)]
      exact prod_congr rfl fun i _ => by rw [hd]
    · intro i _ h
      by_contra! hl
      exact h (by simp [Nat.eq_zero_of_le_zero hl])
  exact e.dvd

end Rotation
