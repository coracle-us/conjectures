import Rotation.EulerFactor
/-!
# A factor from every vertex carrying too many arcs
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat
variable {n : ℕ}

def deg (E : Finset (StarArc n)) (v : Fin n) := #(E.filter fun x => x.val.1 = v)

lemma deg_out (E : Finset (StarArc n)) (v : Fin n) :
    (subStar n E).outDeg v = deg E v := by
  unfold deg outDeg
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x h
    exact mem_filter.mpr ⟨x.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨he,hv⟩ := mem_filter.mp hy
    exact ⟨⟨y,he⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

lemma deg_univ (v : Fin n) : deg univ v = n-1 := completeStar_outDeg n v

lemma deg_sum {E F : Finset (StarArc n)} (h : F ⊆ E) (v : Fin n) :
    deg (E \ F) v + deg F v = deg E v := by
  unfold deg
  rw [show (E \ F).filter (fun x => x.val.1 = v) = (E.filter (fun x => x.val.1 = v)) \
    (F.filter (fun x => x.val.1 = v)) by ext; simp only [mem_filter,mem_sdiff]; tauto]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

lemma deg_le {F : Finset (StarArc n)} {a : ℕ}
    (h : (subStar n F).circuitPoly.eval (-(a:ℤ)) ≠ 0) (v : Fin n) :
    deg F v ≤ a := by
  have he : (arcPartitions F a).Nonempty := by
    by_contra! hn
    have t := sum_arcPartitions F a
    rw [hn,sum_empty] at t
    exact (mul_ne_zero (by simp) h) t.symm
  obtain ⟨π,hπ⟩ := he
  have hk := (mem_filter.mp hπ).2
  have e : (F.filter fun x => x.val.1 = v).image (fun x => x.val.2) ⊆
      univ.image (fun i => π i v) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨he,hv⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := hk.exists he
    exact mem_image.mpr ⟨i,mem_univ _,by rw [← hv,hi]⟩
  have hc := (card_le_card e).trans card_image_le
  rw [card_image_of_injOn,card_univ,Fintype.card_fin] at hc
  · exact hc
  · exact fun _ hx _ hy hij => Subtype.ext
      (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hij)

lemma diff_eq (E : Finset (StarArc n)) :
    derivative (subStar n E).circuitPoly =
      ∑ F ∈ E.powerset, C (eulerCircuitCount (E \ F) : ℤ) * (subStar n F).circuitPoly := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun b : ℕ => -(b : ℤ)) fun b c h => by simpa using h))
  rintro _ ⟨b,rfl⟩
  simp only [Set.mem_ofPred_eq, derivative_circuitPoly_eval_neg, eval_finsetSum, eval_mul,eval_C]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def fee (p a u : ℕ) (E : Finset (StarArc n)) (v : Fin n) : ℤ :=
  if a + u * p < deg E v then p else 1

lemma mark (p a u : ℕ) (hp : 0 < p) (E : Finset (StarArc n)) :
    (∏ v, fee p a u E v) ∣ ((derivative^[u] (subStar n E).circuitPoly).eval (-(a:ℤ))) := by
  induction u generalizing E with
  | zero =>
    rw [Function.iterate_zero_apply]
    by_cases h : (subStar n E).circuitPoly.eval (-(a:ℤ)) = 0
    · rw [h]; exact dvd_zero _
    · simp [fee, Nat.not_lt.mpr (deg_le h _)]
  | succ u ih =>
    rw [Function.iterate_succ_apply,diff_eq,iterate_derivative_sum,eval_finsetSum]
    refine Finset.dvd_sum fun F hF => ?_
    rw [iterate_derivative_C_mul,eval_mul,eval_C]
    have hc : (∏ v, (((deg (E \ F) v-1)! : ℕ):ℤ)) ∣ (eulerCircuitCount (E \ F) : ℤ) := by
      have h := euler_factor (subStar n (E \ F))
      simp only [deg_out] at h
      exact_mod_cast h
    apply dvd_trans _ (mul_dvd_mul hc (ih F))
    rw [← prod_mul_distrib]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    simp only [fee,Nat.succ_mul]
    have hs := deg_sum (mem_powerset.mp hF) i
    split_ifs with h k
    · exact dvd_mul_left _ _
    · apply dvd_mul_of_dvd_left
      exact_mod_cast Nat.dvd_factorial hp (show p ≤ deg (E \ F) i-1 by omega)
    · exact one_dvd _
    · exact one_dvd _

theorem derivative_star (p n a u : ℕ) (hp : 0 < p) (h : a+u*p < n-1) :
    (p:ℤ)^n ∣ (derivative^[u] (circuitPolyStar n)).eval (-(a:ℤ)) := by
  simpa only [fee,deg_univ, h, ite_true,prod_const,card_univ,Fintype.card_fin,
    circuitPoly_subStar_univ] using mark p a u hp (univ : Finset (StarArc n))

end Rotation
