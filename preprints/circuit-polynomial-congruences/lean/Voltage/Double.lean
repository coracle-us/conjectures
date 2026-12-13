import Voltage.Slopes
/-! Sum the packet factors along two independent changes of coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

open Module
variable {A : Type} [CommRing A]
variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

lemma doubled (L M : (E → ZMod p) →ₗ[ZMod p] (I → ZMod p))
    (hL : Function.Surjective L) (hM : Function.Surjective M)
    (D : (E → ZMod p) → (E → ZMod p)) (B : (E → ZMod p) → (I → ZMod p))
    (F : (E → ZMod p) → A) (G : I → ZMod p × ZMod p → A)
    (shift : ∀ b x, F (b+D x) = ∏ i, G i (B b i + M x i, L b i)) :
    (p:A)^Fintype.card E * ∑ b, F b =
      (p:A)^(Fintype.card E-Fintype.card I) *
      ((p:A)^(Fintype.card E-Fintype.card I) * ∏ i, ∑ t, G i t) := by
  let U (s t : I → ZMod p) := ∏ i, G i (t i,s i)
  have inner (b : E → ZMod p) :
      (∑ x, F (b+D x)) = (p:A)^(Fintype.card E-Fintype.card I) * ∑ t, U (L b) t := by
    simp only [shift]
    have h := fibre_power M hM (fun t => U (L b) (B b + t))
    rw [finrank_pi,finrank_pi,show (∑ y, U (L b) (B b + y)) = ∑ y, U (L b) y from
      Equiv.sum_comp (Equiv.addLeft (B b)) _] at h
    exact h
  have outer : (∑ b, ∑ t, U (L b) t) =
      (p:A)^(Fintype.card E-Fintype.card I) * ∏ i, ∑ t, G i t := by
    have h := fibre_power L hL (fun s => ∑ t, U s t)
    rw [finrank_pi,finrank_pi] at h
    refine h.trans ?_
    congr 1
    rw [Fintype.prod_sum]
    let e := Equiv.arrowProdEquivProdArrow I (fun _ => ZMod p) (fun _ => ZMod p)
    rw [sum_comm,← Fintype.sum_prod_type (fun st => U st.2 st.1)]
    exact (Equiv.sum_comp e (fun st => U st.2 st.1)).symm
  have h : ∑ b, ∑ x, F (b+D x) = (p:A)^Fintype.card E * ∑ b, F b := by
    rw [sum_comm]
    have h1 (x : E → ZMod p) : (∑ b, F (b+D x)) = ∑ b, F b :=
      Equiv.sum_comp (Equiv.addRight (D x)) F
    simp only [h1,sum_const,card_univ,Fintype.card_fun,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
  rw [← h]
  simp only [inner,← mul_sum,outer]

omit [Fact p.Prime] in
lemma cancel_power [IsAddTorsionFree A] (hp : 0 < p) {x y : A} (m : ℕ)
    (h : (p:A)^m * x = (p:A)^m * y) : x=y := by
  apply nsmul_right_injective (n:=p^m) (pow_ne_zero _ hp.ne')
  simpa only [nsmul_eq_mul,Nat.cast_pow]

lemma sum_lifted [IsAddTorsionFree A] (hp : 3 ≤ p) (blank : Bool)
    (f : ZMod p → A) (v : ℤ) (hv : rv f v)
    (π : Perm E) (d : E → ZMod p) (hd : ∀ i, d i ≠ 0) :
    Lead p (Fintype.card E) (∑ b, liftedBoard π d (w blank f) b)
      (aeval (atSum blank f) ((basic blank v)^numCycles π)) := by
  let G (C : Rings π) (t : ZMod p × ZMod p) :=
    localWt (w blank f) (∑ i ∈ C.val, d i) t.2 t.1
  let L := wire π (fun _ => (1:ZMod p))
  have hl : Function.Surjective L := wire_onto _ _ (fun _ => one_ne_zero)
  have hm := wire_onto π d hd
  have h := doubled L (wire π d) hl hm (delta π) (path π d)
    (liftedBoard π d (w blank f)) G (lifted_shift π hp d (w blank f))
  have he : Lead p (Fintype.card (Rings π)*2) (∏ C, ∑ t, G C t)
      (aeval (atSum blank f) ((basic blank v)^numCycles π)) := by
    have H := Lead.prod (s:=univ) (fun C (_ : C ∈ (univ : Finset (Rings π))) =>
      localWt_lead hp blank f v hv (∑ i ∈ C.val, d i))
    rw [prod_const,card_univ,card_rings] at H
    rw [card_rings,map_pow]
    exact H
  let r := Fintype.card (Rings π)
  let m := Fintype.card E
  have hle : r ≤ m := by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hl
  have hh := (he.shift (m-r)).shift (m-r)
  rw [← h] at hh
  change Lead p (m-r+(m-r+r*2)) _ _ at hh
  rw [show m-r+(m-r+r*2)=m+m by omega] at hh
  obtain ⟨z,hz⟩ := hh
  rw [pow_add] at hz
  exact ⟨z,cancel_power (by omega : 0 < p) m (by rw [hz,mul_assoc])⟩

end Voltage
