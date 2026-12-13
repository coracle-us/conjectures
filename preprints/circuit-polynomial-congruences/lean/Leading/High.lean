import Leading.Pairs
/-! Truncate an arbitrary function of the prime score at distance p from the top. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime]
variable {π : Spin p} {C : Finset (Step p)}

lemma reverse_nice (p : ℕ) [Fact p.Prime] : nice (opp p) := fun _ => Or.inr rfl

lemma reverse_fixed (ho : 2 < p) : fixed (opp p) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x h => opp_ne ho x (mem_fixed.mp h)

lemma reverse_score (ho : 2 < p) : score (opp p) = p.choose 2 := by
  have hn := reverse_nice p
  have hh := hn.min ho
  have he := hn.other_eq ho
  rw [reverse_fixed ho,card_empty] at he
  rw [score,he,add_zero,N_half ho,show #(zeroes (opp p))=(p-1)/2 by omega]

lemma broken_score (ho : 2 < p) (h : π ∈ brokenSet p) :
    score π = p*((p-1)/2 - 1) + 2 := by
  obtain ⟨hn,he⟩ := mem_broken.mp h
  have hq := hn.min ho
  have ht := (hn.other_eq ho).trans he
  rw [score,ht,show #(zeroes π)=(p-1)/2-1 by omega]

lemma deficit (ho : 2 < p) :
    p*((p-1)/2 - 1) + 2 + (p-2) = p.choose 2 := by
  rw [N_half ho,Nat.mul_sub,Nat.mul_one]
  have := Nat.mul_le_mul_left p (show 1 ≤ (p-1)/2 by omega)
  omega

lemma leader (ho : 2 < p) (h : p.choose 2 < score π + p) :
    π = opp p ∨ π ∈ brokenSet p := by
  obtain ⟨hh,he⟩ := visible ho h
  have hn := min_nice hh
  rw [hn.other_eq ho] at he
  exact he.imp (hn.unique) (fun e => mem_broken.mpr ⟨hn,e⟩)

lemma high_sum {R : Type} [CommRing R] (ho : 2 < p) (f : ℕ → R)
    (hz : ∀ i, i+p ≤ p.choose 2 → f i = 0) :
    ∑ π : Spin p, f (score π) =
      f (p.choose 2) + (((p-1)/2 : ℕ):R)*f (p*((p-1)/2 - 1) + 2) := by
  classical
  have he : opp p ∉ brokenSet p := by
    intro h
    have hf := (mem_broken.mp h).2
    rw [reverse_fixed ho,card_empty] at hf
    contradiction
  rw [← sum_subset (subset_univ (insert (opp p) (brokenSet p))) (by
    intro π _ hn
    exact hz _ (not_lt.mp fun e => hn (mem_insert.mpr (leader ho e)))),
    sum_insert he,reverse_score ho]
  rw [sum_congr rfl (fun π hπ => congrArg f (broken_score ho hπ)),sum_const,
    brokenSet_card ho,nsmul_eq_mul]

end Leading
