import Potential

open Finset
namespace Corr
variable {ι : Type*}

/-- The contribution of one missing intermediate set, a complete rectangle of flags. -/
lemma rectangular {U V : Finset ι} (hU : U.Nonempty) {s t : ℝ} (hst : s*t = 1)
    {a b : ι → ι → ℝ} {u v : ι → ℝ}
    (ha : ∀ i ∈ U, ∑ j ∈ V, a i j = s)
    (hb : ∀ j ∈ V, ∑ i ∈ U, b i j = t)
    (hadd : ∀ i ∈ U, ∀ j ∈ V, a i j + b i j = u i + v j) :
    ∑ i ∈ U, ∑ j ∈ V, a i j*b i j ≤ 1 := by
  let m j := av U (fun i => a i j)
  have hm (j : ι) : ∑ i ∈ U, a i j = (U.card:ℝ)*m j :=
    (av_mul _ _ hU).symm
  have hn : (U.card:ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have ms : ∑ j ∈ V, m j = s := by
    apply mul_left_cancel₀ hn
    rw [mul_sum]
    simp_rw [← hm]
    rw [sum_comm, sum_congr rfl ha, sum_const, nsmul_eq_mul]
  let g i j := a i j - m j
  have gc (j : ι) : ∑ i ∈ U, g i j = 0 := by
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, hm, sub_self]
  have gr (i) (hi : i ∈ U) : ∑ j ∈ V, g i j = 0 := by
    simp only [g, sum_sub_distrib, ha i hi, ms, sub_self]
  have aux (i) (hi : i ∈ U) (j) (hj : j ∈ V) :
      a i j*b i j ≤ u i*g i j + ((v j-m j)*g i j + m j*b i j) := by
    have h : b i j = u i + v j - a i j := by linarith only [hadd i hi j hj]
    rw [h]
    dsimp [g]
    nlinarith only [sq_nonneg (a i j-m j)]
  apply le_trans (sum_le_sum fun i hi => sum_le_sum (aux i hi))
  simp only [sum_add_distrib]
  have hz : ∑ i ∈ U, ∑ j ∈ V, u i*g i j = 0 :=
    sum_eq_zero fun i hi => by rw [← mul_sum, gr i hi, mul_zero]
  have hz' : ∑ i ∈ U, ∑ j ∈ V, (v j-m j)*g i j = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← mul_sum, gc, mul_zero]
  rw [hz, hz', zero_add, zero_add, sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr rfl (show ∀ j ∈ V, m j * (∑ i ∈ U, b i j) = m j*t from
    fun j hj => by rw [hb j hj]), ← sum_mul, ms, hst]

end Corr
