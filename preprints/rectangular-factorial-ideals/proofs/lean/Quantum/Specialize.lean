import Quantum.Products

/-!
# The prime quotient and the ramification correction
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}
variable {Q : R} {ρ : R →+* ZMod p}

variable {π : R →+* S}

lemma Spot.square (t : Spot ρ Q) : ρ (Q^2) = 1 := by
  rw [map_pow,t.sign];ring

lemma Spot.next_zero (t : Spot ρ Q) : ρ (next Q p) = 0 := by
  rw [next,map_num,t.square,num_one,ZMod.natCast_eq_zero_iff]

lemma Spot.parameter_unit (t : Spot ρ Q) (hp : Nat.Prime p) : IsUnit Q := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  apply t.units
  rw [t.sign]
  exact neg_ne_zero.mpr one_ne_zero

lemma Spot.minus_unit (t : Spot ρ Q) (hp : Nat.Prime p) (h : p ≠ 2) :
    IsUnit (1-Q) := by
  apply t.units
  rw [map_sub,map_one,t.sign, sub_neg_eq_add,one_add_one_eq_two]
  have hd : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le;omega)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hd

lemma Spot.diff (t : Spot ρ Q) (π : R →+* S) (hp : Nat.Prime p) (h : p ≠ 2)
    (hk : 0 < k) (hk' : k < p) :
    Associated (1 - π (Q^2)^k) (π (base Q)) := by
  have hh : Associated (1 - (Q^2)^k) (base Q) := by
    have hh1 : 1 - (Q^2)^k = qnum (Q^2) k * (1 - Q^2) :=
      (geom_sum_mul_neg (Q^2) k).symm
    rw [hh1, show 1-Q^2 = (1-Q)*base Q by unfold base;ring]
    exact (associated_unit_mul_left _ _ (t.num_unit t.square
      (Nat.not_dvd_of_pos_of_lt hk hk'))).trans
        (associated_unit_mul_left _ _ (t.minus_unit hp h))
  simpa only [map_sub,map_one,map_pow] using hh.map π

lemma root_pow (hk : π (next Q p) = 0) : π (Q^2)^p = 1 := by
  have ht : qnum (π (Q^2)) p = 0 := by rwa [next,map_num] at hk
  have hx : qnum (π (Q^2)) p * (π (Q^2) - 1) = π (Q^2)^p - 1 := geom_sum_mul _ _
  rw [ht,zero_mul,eq_comm,sub_eq_zero] at hx
  exact hx

lemma eval_tail (hk : π (next Q p) = 0) (i : ℕ) :
    π (tails Q p i) = p := by
  rw [tails, step,map_num,map_pow,pow_succ' p i,pow_mul,root_pow hk,one_pow,num_one]

lemma Spot.odd_valuation [IsDomain S] (t : Spot ρ Q) (hp : Nat.Prime p)
    (h : p ≠ 2) (hk : π (next Q p) = 0) (hl : π (base Q) ≠ 0) :
    Associated (p:S) (π (base Q) ^ (p-1)) := by
  have hζ : IsPrimitiveRoot (π (Q^2)) p := by
    refine IsPrimitiveRoot.mk_of_lt _ hp.pos (root_pow hk) ?_
    intro k hk hk' hh
    exact (t.diff π hp h hk hk').ne_zero_iff.mpr hl (by rw [hh,sub_self])
  have he : (∏ i ∈ range (p-1), (1-π (Q^2)^(i+1))) = (p:S) := by
    have hz : IsPrimitiveRoot (π (Q^2)) (p-1+1) := by
      rwa [Nat.sub_add_cancel hp.pos]
    rw [hz.prod_one_sub_pow_eq_order,← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
  have hc : (∏ _i ∈ range (p-1), π (base Q)) = π (base Q)^(p-1) := by simp
  rw [← hc,← he]
  exact Associated.prod _ _ _ fun i hi => t.diff π hp h (by omega)
    (by have := mem_range.mp hi;omega)

lemma Spot.ramification [IsDomain S] (t : Spot ρ Q) (hp : Nat.Prime p)
    (hk : π (next Q p) = 0) (hl : π (base Q) ≠ 0) (i : ℕ) :
    Associated (π (tails Q p i)) (π (base Q) ^ ram p) := by
  rw [eval_tail hk, ram]
  split
  next h =>
    subst p
    have hv := (t.parameter_unit hp).map π
    have he : π (base Q) ^ 2 = (2:S) * π Q := by
      rw [next,num_two,map_add,map_one,map_pow] at hk
      rw [base,map_add,map_one]
      linear_combination hk
    rw [he,Nat.cast_ofNat]
    exact associated_mul_unit_right _ _ hv
  next h => exact t.odd_valuation hp h hk hl

/-- Specialize modulo the nonunit [p] at the squared parameter. -/
theorem Spot.at_root (t : Spot ρ Q) (hp : Nat.Prime p)
    (hy : Prime (next Q p)) (hx : ¬next Q p ∣ base Q) :
    Point (Ideal.Quotient.mk (Ideal.span {next Q p})) (base Q) (next Q p) (tails Q p) p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let I := Ideal.span {next Q p}
  have : I.IsPrime := (Ideal.span_singleton_prime hy.ne_zero).mpr hy
  let π := Ideal.Quotient.mk I
  have hk : π (next Q p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hl : π (base Q) ≠ 0 := fun h => hx (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨hk,hy,hl,?_,t.ramification hp hk hl⟩
  have hf : ∀ a ∈ I, ρ a = 0 := by
    intro a ha
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, t.next_zero, zero_mul]
  intro hu
  have hu' := hu.map (Ideal.Quotient.lift I ρ hf)
  rw [Ideal.Quotient.lift_mk, base, map_add, map_one, t.sign, add_neg_cancel] at hu'
  exact not_isUnit_zero hu'

end Quantum
