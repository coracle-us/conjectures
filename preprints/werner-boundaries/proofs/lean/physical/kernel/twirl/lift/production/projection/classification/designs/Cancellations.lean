import IntegerCircuits

/-! # Lagrange cancellation on the full node set and every circuit -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

omit [Fintype ι] in
theorem denominator_ne (e : ι ≃ Fin n) (U : Finset ι) (i : ι) :
    denominator e U i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (node_injective e h).symm)

theorem denominator_factor (e : ι ≃ Fin n) (hi : i ∈ U) :
    outside e U i * denominator e U i = denominator e univ i := by
  have hs : Uᶜ ∪ U.erase i = univ.erase i := by
    ext j
    by_cases hj : j = i <;> simp [hj,hi]; tauto
  have hd : Disjoint Uᶜ (U.erase i) := Finset.disjoint_left.mpr
    fun _ h h' => mem_compl.mp h (mem_erase.mp h').2
  rw [outside,denominator,denominator,← prod_union hd,hs]

omit [Fintype ι] in
theorem core_cancel (e : ι ≃ Fin n) {k : ℕ} (hk : k+1 < U.card) :
    ∑ i ∈ U, node e i ^ k / denominator e U i = 0 := by
  have hP : (Polynomial.X ^ k : Polynomial ℂ).degree < (U.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (show k < U.card by omega)
  have he := Lagrange.coeff_eq_sum (node_injective e).injOn hP
  rw [Polynomial.coeff_X_pow,if_neg (by omega)] at he
  simpa [denominator] using he.symm

theorem weighted_cancel (e : ι ≃ Fin n) {k : ℕ} (hk : k+1 < U.card) :
    ∑ i ∈ U, outside e U i * (weight e i * node e i ^ k) = 0 := by
  calc
    _ = ((n-1).factorial:ℂ) * ∑ i ∈ U, node e i ^ k / denominator e U i := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← weight_product e i,← denominator_factor e hi]
      have hn := denominator_ne e U i
      field_simp
    _ = 0 := by rw [core_cancel e hk,mul_zero]

def longColumn (r : ℕ) (e : ι ≃ Fin n) (i : ι) : Local (Fin r) :=
  WithLp.toLp 2 (fun k => weight e i * node e i ^ k.val)

theorem long_cancel (e : ι ≃ Fin n) {U : Finset ι} (hU : r < U.card) :
    ∑ i ∈ U, outside e U i • longColumn r e i = 0 := by
  ext k
  let L : Local (Fin r) →ₗ[ℂ] ℂ := EuclideanSpace.projₗ k
  change L (∑ i ∈ U, outside e U i • longColumn r e i) = L 0
  rw [map_zero,map_sum]
  exact weighted_cancel e (k:=k.val) (Nat.lt_of_le_of_lt k.isLt hU)

theorem long_center (e : ι ≃ Fin n) (hn : r+1 < Fintype.card ι) :
    ∑ i, longColumn r e i = 0 := by
  have h := long_cancel e (U:=univ) (show r < #(@univ ι _) by rw [card_univ]; omega)
  simpa [outside] using h

end WBBoundary.Explicit
