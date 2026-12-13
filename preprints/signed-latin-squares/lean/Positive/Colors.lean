import Rotation.Derivatives

/-! Addition of an unsigned colour and lower bounds for the cost in each row. -/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

variable {n : ℕ}

lemma shift_one (E : Finset (StarArc n)) :
    (subStar n E).circuitPoly.comp (X + 1) =
      ∑ F ∈ E.powerset, (subStar n F).circuitPoly *
        C ((subStar n (E \ F)).circuitPoly.eval 1) := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun b : ℕ => -(b : ℤ)) fun b c h => by simpa using h))
  rintro _ ⟨b,rfl⟩
  have h := congrArg (eval (1:ℤ)) (circuitPoly_comp_sub E b)
  simp only [eval_comp,eval_sub,eval_X,eval_C,eval_finsetSum,eval_mul] at h
  simp only [Set.mem_ofPred_eq,eval_comp,eval_add,eval_X,eval_one,eval_finsetSum,eval_mul,
    eval_C,show -(b:ℤ)+1 = 1-b by ring]
  exact h

lemma one_factor (E : Finset (StarArc n)) :
    (∏ v, ((deg E v)! : ℤ)) ∣ (subStar n E).circuitPoly.eval 1 := by
  let G := subStar n E
  by_cases h : G.transitionSystems.Nonempty
  · obtain ⟨T,hT⟩ := h
    have ht := (mem_transitionSystems G).mp hT
    have hb : G.IsEulerian := by
      intro v
      rw [inDeg,outDeg,card_filter,card_filter]
      exact Fintype.sum_equiv T _ _ fun e => by simp only [ht e]
    change _ ∣ G.circuitPoly.eval 1
    rw [circuitPoly_eval_one_of_isEulerian G hb]
    have hb' (v) : G.inDeg v = deg E v := (hb v).trans (deg_out E v)
    simp only [hb',dvd_refl]
  · change _ ∣ G.circuitPoly.eval 1
    rw [circuitPoly_eval_one,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact dvd_zero _

lemma color (p b : ℕ) (hp : 0 < p) (E : Finset (StarArc n)) :
    (∏ v, fee p (b*(p-1)) 0 E v) ∣ (subStar n E).circuitPoly.eval (b:ℤ) := by
  induction b generalizing E with
  | zero =>
    simpa only [zero_mul,Nat.cast_zero,neg_zero,Function.iterate_zero_apply] using
      mark p 0 0 hp E
  | succ b ih =>
    rw [Nat.cast_succ,← eval_X (x:=(b:ℤ)),← eval_one (x:=(b:ℤ)),← eval_add,
        ← eval_comp,shift_one,eval_finsetSum]
    refine Finset.dvd_sum fun F hF => ?_
    rw [eval_mul,eval_C]
    apply dvd_trans _ (mul_dvd_mul (ih F) (one_factor (E \ F)))
    rw [← prod_mul_distrib]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    simp only [fee,Nat.succ_mul,zero_mul,add_zero]
    have hs := deg_sum (mem_powerset.mp hF) i
    split_ifs with h k
    · exact dvd_mul_right _ _
    · apply dvd_mul_of_dvd_right
      exact_mod_cast Nat.dvd_factorial hp (show p ≤ deg (E \ F) i by omega)
    · exact one_dvd _
    · exact one_dvd _

end Positive
