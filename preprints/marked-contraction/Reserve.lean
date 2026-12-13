import Local

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr.Pair


variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {i j X Y Z : Finset α} {w g : α → ℝ} {l : ℝ}

def lowerSquares (d : Pair α) (w g : α → ℝ) :=
  ∑ i ∈ d.I, coin w i * d.reserve g i

def upperSquares (d : Pair α) (w g : α → ℝ) (l : ℝ) :=
  ∑ j ∈ d.S, coin w j * (d.deltaPort w g l j ^ 2 + d.surplus w g l j)

lemma Port.identity (h : d.Port w g l) :
    l * volume w d.common = d.lowerSquares w g + d.upperSquares w g l := by
  rw [← h.bottom_sum, lowerSquares, upperSquares]
  have he : (∑ j ∈ d.S, coin w j * (d.deltaPort w g l j ^ 2 + d.surplus w g l j)) =
      ∑ i ∈ d.I, coin w i * d.mixed g i := by
    rw [h.mixed_sum]
    apply sum_congr rfl
    intro j _; unfold surplus; ring
  rw [he,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [← mul_add,add_comm (d.reserve g i),h.reserve_eq hi]

lemma volume_common (d : Pair α) (w : α → ℝ) :
    volume w d.P = volume w (d.P \ d.Q) + volume w d.common := by
  have h : d.P \ d.Q = d.P \ d.common := by
    ext X; simp only [mem_sdiff,common,mem_inter]; tauto
  rw [h]; exact (sum_sdiff inter_subset_right).symm

lemma Port.gap (h : d.Port w g l) (hq : d.Q.Nonempty) :
    l * (volume w d.P - 3*l*volume w d.S/4) =
    d.lowerSquares w g + ∑ j ∈ d.S, coin w j *
      ((d.deltaPort w g l j - l/2)^2 + d.surplus w g l j) := by
  have ht : (∑ j ∈ d.S, coin w j *
      ((d.deltaPort w g l j - l/2)^2 + d.surplus w g l j)) =
      d.upperSquares w g l - l * (l * volume w d.S - volume w (d.P \ d.Q))
        + l^2/4 * volume w d.S := by
    rw [← h.delta_sum hq,upperSquares,volume,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [ht, volume_common]
  linear_combination h.identity

omit [Fintype α] in
lemma via_CS (hw : ∀ x, 0 < w x) (A : Finset (Finset α)) (f : Finset α → ℝ) :
    (∑ X ∈ A, coin w X * f X)^2 ≤ volume w A * ∑ X ∈ A, coin w X * f X ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun X => Real.sqrt (coin w X))
    (fun X => Real.sqrt (coin w X) * f X)
  have hs : ∀ X, (Real.sqrt (coin w X))^2 = coin w X :=
    fun _ => Real.sq_sqrt (coin_pos hw _).le
  simp only [← mul_assoc,← sq,mul_pow,hs] at h
  exact h

lemma Port.lower (h : d.Port w g l) {k : ℕ} (hb : d.Bounded k) :
    (l * volume w d.common)^2 ≤ volume w d.I * (k * d.lowerSquares w g) := by
  rw [← h.bottom_sum]
  apply le_trans (via_CS h.pos d.I (d.bottom g))
  apply mul_le_mul_of_nonneg_left _ (volume_nn h.pos _)
  rw [lowerSquares,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (reserve_CS hb hi g) (coin_pos h.pos _).le

lemma Port.upper (h : d.Port w g l) (hI : d.I.Nonempty) (hq : d.Q.Nonempty) :
    (l * volume w d.S - volume w (d.P \ d.Q))^2 ≤ volume w d.S * d.upperSquares w g l := by
  rw [← h.delta_sum hq]
  apply le_trans (via_CS h.pos d.S (d.deltaPort w g l))
  apply mul_le_mul_of_nonneg_left _ (volume_nn h.pos _)
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (h.surplus_nonneg hI hj)) (coin_pos h.pos _).le

end Corr.Pair
