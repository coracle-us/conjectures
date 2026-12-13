import Terraces.Local
/-! An injection gives the factor two without computing an orbit length. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


open Rotation (Live wt liveWeight)
variable {p : ℕ} [Fact p.Prime]
variable {E V : Type} [Fintype E] [DecidableEq E]

lemma pair_bound (π : Perm E) (hn : ∀ i, π i ≠ i) : 2*Fintype.card (Rings π) ≤ Fintype.card E := by
  let e : Bool × Rings π → E := fun x => if x.1 then π (mark π x.2) else mark π x.2
  have he (x : Bool × Rings π) : own π (e x) = x.2 := by
    simp only [e]
    split
    · rw [own_next]; exact own_eq _ _ (mark_mem ..)
    · exact own_eq _ _ (mark_mem ..)
  have h : Function.Injective e := by
    rintro ⟨x,C⟩ ⟨y,D⟩ hx
    have eq : C = D := (he (x,C)).symm.trans ((congrArg _ hx).trans (he (y,D)))
    subst D
    cases x <;> cases y <;> simp [e,hn,Ne.symm (hn _)] at hx ⊢
  simpa using Fintype.card_le_of_injective e h

lemma products {K : Ideal ℤ[X]} {ι : Type} (S : Finset ι) (f : ι → ℤ[X]) (hf : ∀ i, f i ∈ K) :
    ∏ i ∈ S, f i ∈ K ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Ideal.mul_mem_mul (hf i) ih

lemma moved (hp : 3 ≤ p) (π : Perm E) (d : E → ZMod p) (hd : ∀ i, d i ≠ 0)
    (hn : ∀ i, π i ≠ i) :
    ∑ b, liftedBoard π d wt b ∈ removed p (Fintype.card E) (Fintype.card (Rings π)) := by
  let G (C : Rings π) (t : ZMod p × ZMod p) :=
    localWt wt (∑ i ∈ C.val, d i) t.2 t.1
  let L := wire π (fun _ => (1:ZMod p))
  have hl : Function.Surjective L := wire_onto _ _ (fun _ => one_ne_zero)
  have hm := wire_onto π d hd
  have h := doubled L (wire π d) hl hm (delta π) (path π d)
    (liftedBoard π d wt) G (lifted_shift π hp d wt)
  let r := Fintype.card (Rings π)
  let n := Fintype.card E
  have hn' : 2*r ≤ n := pair_bound π hn
  have eq : ∑ b, liftedBoard π d wt b = (p:ℤ[X])^(n-2*r) * ∏ C, ∑ t, G C t := by
    apply cancel_power (by omega : 0 < p) n
    rw [h,← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    rw [show Fintype.card E - Fintype.card (Rings π) + (Fintype.card E - Fintype.card (Rings π))
        = n + (n-2*r) from show n-r+(n-r) = n + (n-2*r) by omega]
  rw [eq]
  apply Ideal.mul_mem_mul (Ideal.pow_mem_pow (p_mem p) (n-2*r))
  simpa only [card_univ] using (products (K:=packet p) univ (fun C => ∑ t, G C t)
    (fun C => local_sum (∑ i ∈ C.val, d i)))

lemma live (hp : 3 ≤ p) (g : E → V × V) (hg : ∀ i, (g i).1 ≠ (g i).2)
    (d : E → ZMod p) (π : Perm (Live d)) :
    ∃ r, 2*r ≤ Fintype.card (Live d) ∧
      ∑ s, liveWeight g d π s ∈ removed p (Fintype.card (Live d)) r := by
  classical
  have hh (s : Live d → ZMod p) :
      routes (fun z : ZMod p × Live d => g z.2.val) (skew π s) ↔
      routes (fun i : Live d => g i) π := Rotation.routes_skew π s (fun i : Live d => g i)
  simp only [liveWeight,Rotation.signed,hh]
  by_cases h : routes (fun i : Live d => g i) π
  · simp only [h,ite_true]
    have hn : ∀ i, π i ≠ i := by
      intro i hi
      have eq : (g i).2 = (g (π i)).1 := h i
      rw [hi] at eq
      exact hg i eq.symm
    exact ⟨_,pair_bound _ hn,moved hp π (fun i => d i) (fun i => i.property) hn⟩
  · exact ⟨0,by simp,by simp [h]⟩

end Terraces
