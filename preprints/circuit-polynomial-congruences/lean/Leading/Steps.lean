import Leading.Boundary
/-! The ordinary prime kernel on nonzero steps. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Step (p : ℕ) [Fact p.Prime] := {x : ZMod p // x ≠ 0}
abbrev Spin (p : ℕ) [Fact p.Prime] := Perm (Step p)
def balance (C : Finset (Step p)) := ∑ x ∈ C, x.val
def zeroes (π : Spin p) := (cycleSets π).filter (fun C => balance C = 0)
def other (π : Spin p) := (cycleSets π).filter (fun C => balance C ≠ 0)
def score (π : Spin p) := p * #(zeroes π) + #(other π)
def kernel (p : ℕ) [Fact p.Prime] : ℤ[X] := ∑ π : Spin p, X^score π

lemma step_card : Fintype.card (Step p) = p-1 := by
  unfold Step
  rw [Fintype.card_subtype_compl (fun x => x = (0:ZMod p)),ZMod.card]
  simp

lemma lucas_cycle (π : Spin p) :
    ∏ C ∈ cycleSets π, lucasWeight p ℤ (balance C) = X ^ score π := by
  rw [← prod_filter_mul_prod_filter_not _ (fun C => balance C = 0)]
  have hz : ∏ C ∈ zeroes π, lucasWeight p ℤ (balance C) = ∏ _ ∈ zeroes π, X^p := by
    apply prod_congr rfl
    intro C hC
    exact ite_eq_left (mem_filter.mp hC).2
  have ho : ∏ C ∈ other π, lucasWeight p ℤ (balance C) = ∏ _ ∈ other π, X := by
    apply prod_congr rfl
    intro C hC
    exact ite_eq_right (mem_filter.mp hC).2
  change (∏ C ∈ zeroes π, _) * (∏ C ∈ other π, _) = _
  rw [hz,ho,prod_const,prod_const,← pow_mul,← pow_add,score]

lemma remove_zero : lucasZ p = (X^p + ((p-1:ℕ):ℤ[X])) * kernel p := by
  have e := sum_skip (0:ZMod p) ((X:ℤ[X])^p) (fun π => (X:ℤ[X])^score π)
  rw [ZMod.card] at e
  unfold kernel lucasZ
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro π _
  have hs (C : Finset (ZMod p)) :
      lucasWeight p ℤ (∑ x ∈ C.erase 0, x) = lucasWeight p ℤ (∑ x ∈ C, x) := by
    by_cases h : 0 ∈ C
    · rw [← add_sum_erase C (fun x => x) h,zero_add]
    · rw [erase_eq_of_notMem h]
  rw [prod_cycleSets_skip π 0 _ hs,← lucas_cycle]
  simp only [sum_singleton,sum_map,Function.Embedding.subtype_apply,balance]
  simp [lucasWeight]

theorem kernel_reduction :
    Connected.red p (circuitPolyStar p) = Connected.red p (kernel p) := by
  have h := map_circuitPolyLoops_prime p
  have hz : (p:(ZMod p)[X]) = 0 := by rw [← C_eq_natCast,ZMod.natCast_self,_root_.map_zero]
  rw [circuitPolyLoops_eq,remove_zero,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_add,Polynomial.map_natCast,Polynomial.map_X,
    Polynomial.map_one,hz,add_zero,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_natCast,Nat.cast_sub hp.out.pos,hz,zero_sub,Nat.cast_one,← sub_eq_add_neg,
    sub_pow_char] at h
  have hn : (X:(ZMod p)[X])-1 ≠ 0 := by
    simpa using (monic_X_sub_C (1:ZMod p)).ne_zero
  rw [one_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero p hn)
  rw [sub_pow_char,one_pow]
  exact h

def opp (p : ℕ) [Fact p.Prime] : Spin p :=
  Function.Involutive.toPerm (fun x : Step p => ⟨-x.val,neg_ne_zero.mpr x.property⟩)
    (by intro x;exact Subtype.ext (neg_neg _))

lemma opp_val (x : Step p) : (opp p x).val = -x.val := rfl
lemma opp_opp (x : Step p) : opp p (opp p x) = x := Subtype.ext (neg_neg _)
lemma opp_ne (ho : 2 < p) (x : Step p) : opp p x ≠ x := by
  intro e
  have he : -x.val = x.val := congrArg Subtype.val e
  have ht : (2:ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  exact (mul_ne_zero ht x.property) (by linear_combination -he)

lemma total_zero (ho : 2 < p) (π : Spin p) : ∑ C ∈ other π, balance C = 0 := by
  have he := Equiv.sum_comp (opp p) (fun x : Step p => x.val)
  simp only [opp_val,sum_neg_distrib] at he
  have ht : (2:ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  have hsum : (∑ x : Step p, x.val) = 0 := by
    apply (mul_eq_zero.mp (show (2:ZMod p) * (∑ x : Step p, x.val) = 0 by
      rw [two_mul,← neg_eq_iff_add_eq_zero];exact he)).resolve_left ht
  have hz : ∑ C ∈ zeroes π, balance C = 0 :=
    sum_eq_zero fun _ hC => (mem_filter.mp hC).2
  have e := sum_cycleSets_sum π (fun x => x.val)
  change (∑ C ∈ cycleSets π, balance C) = _ at e
  rw [← sum_filter_add_sum_filter_not _ (fun C => balance C = 0),hsum] at e
  change (∑ C ∈ zeroes π, balance C) + (∑ C ∈ other π, balance C) = 0 at e
  rwa [hz,zero_add] at e

end Leading
