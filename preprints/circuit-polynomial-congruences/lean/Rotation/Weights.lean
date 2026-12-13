import Rotation.Affine
import AlonTarsiOrders.Lucas
/-!
# One and two tests for a circuit with a translation
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Polynomial Equiv AlonTarsiOrders

variable {p : ℕ}
def wt (s : ZMod p) : ℤ[X] := if s = 0 then X ^ p else X

def diffSum (p : ℕ) : ℤ[X] :=
  ∑ i ∈ range p, (X ^ p) ^ i * X ^ (p-1-i)

theorem diffSum_mem (p : ℕ) : diffSum p ∈ jet p := by
  have hc : (∑ _i ∈ range p, (X : ℤ[X]) ^ (p-1)) ∈ jet p := by
    rw [sum_const, card_range,nsmul_eq_mul]
    exact Ideal.mul_mem_right _ _ (prime_mem p)
  have hd : diffSum p - (∑ _i ∈ range p, (X : ℤ[X]) ^ (p-1)) ∈ jet p := by
    unfold diffSum
    rw [← sum_sub_distrib]
    apply Ideal.sum_mem
    intro i hi
    have hle : i ≤ p-1 := by have := mem_range.mp hi; omega
    have hdvd := sub_dvd_pow_sub_pow (X^p : ℤ[X]) X i
    obtain ⟨y,hy⟩ := hdvd
    have hmem := (jet p).mul_mem_right y (fermat_mem p)
    rw [← hy] at hmem
    have hmul := (jet p).mul_mem_right (X^(p-1-i)) hmem
    rwa [sub_mul, ← pow_add,Nat.add_sub_of_le hle] at hmul
  simpa using (jet p).add_mem hd hc

lemma diffSum_eq (p : ℕ) :
    diffSum p * (X ^ p - X) = (X ^ p)^p - X^p :=
  geom_sum₂_mul _ _ _

lemma wt_mem (s : ZMod p) : wt s - X ∈ jet p := by
  unfold wt
  split
  · exact fermat_mem p
  · simp

variable [Fact p.Prime]
variable {U : Type} [AddCommGroup U] [Module (ZMod p) U]

lemma acts_wt (l : U →ₗ[ZMod p] ZMod p) (b : ZMod p) :
    Acts p (fun x => wt (b+l x)) := by
  have h := (acts_const (U:=U) X).add (acts_test l b (fermat_mem p))
  convert h using 1
  ext u : 1
  simp only [wt]
  split <;> ring

/-- Weight of p quotient circuits indexed by the initial label. -/
def lifted (a b : ZMod p) : ℤ[X] := ∏ u : ZMod p, wt (b+a*u)

lemma lifted_zero (b : ZMod p) : lifted 0 b = wt b ^ p := by
  simp [lifted,ZMod.card]

lemma lifted_ne {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    lifted a b = X^p * X^(p-1) := by
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addLeft b)
  have h : lifted a b = ∏ u : ZMod p, wt u := Equiv.prod_comp e wt
  rw [h, ← Finset.mul_prod_erase _ wt (mem_univ 0)]
  have H : ∏ u ∈ (univ : Finset (ZMod p)).erase 0, wt u = ∏ _u ∈ (univ : Finset (ZMod p)).erase 0, (X:ℤ[X]) := by
    exact prod_congr rfl (fun i hi => by simp [wt,(mem_erase.mp hi).1])
  rw [H,prod_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  simp [wt]

/-- A cycle of bundles. If the net shift is nonzero all labels occur.
Otherwise there are p separate cycles with an affine voltage. -/
def packet (a s b : ZMod p) : ℤ[X] :=
  if s = 0 then lifted a b else wt (a * ∑ u : ZMod p, u)

lemma acts_packet (a : ZMod p) (s b : U →ₗ[ZMod p] ZMod p) :
    Acts p (fun x => packet a (s x) (b x)) := by
  by_cases ha : a = 0
  · subst a
    have h := (acts_const (U:=U) (X ^ p)).add
      ((acts_test s 0 (diffSum_mem p)).mul (acts_test b 0 (fermat_mem p)))
    convert h using 1
    ext u : 1
    simp only [packet,lifted_zero,zero_mul,zero_add,wt,ite_true]
    split_ifs <;> simp [diffSum_eq]
  · let r := a * ∑ u : ZMod p, u
    have h : (X:ℤ[X])^p * X^(p-1) - wt r ∈ jet p := by
      have h1 : (X:ℤ[X])^p * X^(p-1) - X^p ∈ jet p := by
        convert Ideal.mul_mem_right (X^(p-1)) _ (fermat_mem p) using 1
        rw [sub_mul, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      exact (show _ from by
        simpa using (jet p).add_mem h1 ((jet p).sub_mem (fermat_mem p) (wt_mem r)))
    have h2 := (acts_const (wt r)).add (acts_test s 0 h)
    convert h2 using 1
    ext u : 1
    simp only [packet,lifted_ne ha,zero_add,r]
    split <;> ring

end Rotation
