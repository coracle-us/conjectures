import KoberPair

/-! # The scalar inequality for the color witness

Fixing the product and a lower bound for T, minimize the sum on a
compact box. A replacement of two entries shows that the minimizer
has all entries equal. The zero-product case is Cauchy-Schwarz.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
namespace PartitionClasses.Kober

variable {ι : Type} [Fintype ι]

def feasible (x : ι → ℝ) (L : ℝ) :=
  Set.Icc (0:ι → ℝ) (fun _ => L) ∩ {y | G y = G x} ∩ {y | T x ≤ T y}

theorem compact_feasible (x : ι → ℝ) (L : ℝ) : IsCompact (feasible x L) := by
  have hg : Continuous (G (ι := ι)) := by unfold G; fun_prop
  have ht : Continuous (T (ι := ι)) := by unfold T S Q; fun_prop
  exact (isCompact_Icc.inter_right (isClosed_eq hg continuous_const)).inter_right
    (isClosed_le continuous_const ht)

theorem minimize (hn : 2 ≤ Fintype.card ι) {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) (hg : G x ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ G x = (a^2)^Fintype.card ι ∧ T x ≤ (Fintype.card ι:ℝ)*a^2 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,_,hk⟩ := univ.exists_max_image x univ_nonempty
  have hf : x ∈ feasible x (x k) :=
    ⟨⟨⟨hx,fun l => hk l (mem_univ _)⟩,rfl⟩,show T x ≤ T x from le_rfl⟩
  have hc : Continuous (S (ι := ι)) := by unfold S; fun_prop
  obtain ⟨y,⟨⟨⟨hy,hk'⟩,he⟩,ht⟩,hm⟩ :=
    (compact_feasible x (x k)).exists_isMinOn ⟨_,hf⟩ hc.continuousOn
  change G y = G x at he
  change T x ≤ T y at ht
  have hp (i : ι) : 0 < y i := by
    apply lt_of_le_of_ne (hy i)
    intro hz
    apply hg
    rw [← he]
    exact Finset.prod_eq_zero (mem_univ i) (by rw [← hz]; norm_num)
  obtain ⟨j,_,hj⟩ := univ.exists_max_image y univ_nonempty
  have hconst : y = fun _ => y j := by
    funext i
    apply le_antisymm (hj i (mem_univ _))
    by_contra! h
    obtain ⟨z,hz,hg',ht',hs⟩ := descent hn hp (show ∀ i, y i ≤ x k from hk')
      (fun i => hj i (mem_univ _)) h
    have hf' : z ∈ feasible x (x k) :=
      ⟨⟨⟨fun i => (hz i).1,fun i => (hz i).2⟩,hg'.trans he⟩,ht.trans ht'⟩
    exact (hm hf').not_gt hs
  refine ⟨y j,(hp j).le,?_,?_⟩
  · rw [← he,congrArg G hconst]
    simp [G]
  · exact ht.trans_eq ((congrArg T hconst).trans (T_const (y j)))

theorem scalar (hn : 2 ≤ Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i)^2 ≤ ((Fintype.card ι:ℝ)-1)*(∑ i, x i^2) +
      (Fintype.card ι:ℝ)*(∏ i, x i^2)^((Fintype.card ι:ℝ)⁻¹) := by
  change S x ^ 2 ≤ ((Fintype.card ι:ℝ)-1)*Q x +
    (Fintype.card ι:ℝ)*(G x)^((Fintype.card ι:ℝ)⁻¹)
  suffices T x ≤ (Fintype.card ι:ℝ)*(G x)^((Fintype.card ι:ℝ)⁻¹) by
    unfold T at this
    linarith
  by_cases hg : G x = 0
  · obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hg
    have hz : x i = 0 := sq_eq_zero_iff.mp hi
    exact (boundary x hz).trans (by rw [hg]; positivity)
  obtain ⟨a,_,he,ht⟩ := minimize hn hx hg
  have hpos : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  rw [he,← Real.rpow_natCast_mul (sq_nonneg a),mul_inv_cancel₀ hpos,Real.rpow_one]
  exact ht

theorem scalar_sum (hn : 2 ≤ Fintype.card ι) {x z : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) (he : ∏ i, z i = ∏ i, x i^2) :
    (∑ i, x i)^2 ≤ ((Fintype.card ι:ℝ)-1)*(∑ i, x i^2) + ∑ i, z i := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have ha := Real.geom_mean_le_arith_mean univ (fun _ => 1) z (fun _ _ => zero_le_one)
    (by simpa using hp) (fun i _ => hz i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,he] at ha
  exact (scalar hn hx).trans (add_le_add_right ((le_div_iff₀' hp).mp ha) _)

end PartitionClasses.Kober

#print axioms PartitionClasses.Kober.scalar
#print axioms PartitionClasses.Kober.scalar_sum
