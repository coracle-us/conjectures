import Minors

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace LogDet

open Matrix

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def K (d w : ℝ) : Matrix V V ℝ := of fun i j =>
  (if i = j then d else 0) - (if G.Adj i j then w else 0)

def Kq (d w : ℚ) : Matrix V V ℚ := of fun i j =>
  (if i = j then d else 0) - (if G.Adj i j then w else 0)

theorem rational_input (d w : ℚ) : (Kq G d w).map (fun x => (x : ℝ)) = K G d w := by
  ext i j
  simp [Kq, K, apply_ite Rat.cast]

@[simp] lemma K_diag (d w : ℝ) (i : V) : K G d w i i = d := by
  simp [K]

lemma K_edge (d w : ℝ) {i j : V} (he : G.Adj i j) : K G d w i j = -w := by
  simp [K, he, G.ne_of_adj he]

lemma K_hermitian (d w : ℝ) : (K G d w).IsHermitian := by
  ext i j
  simp [K, eq_comm (a := j) (b := i), G.adj_comm j i]

variable [Fintype V]

lemma edge_sum (x : V → ℝ) :
    (∑ i, ∑ j ∈ G.neighborFinset i, (x j)^2) = ∑ i, (G.degree i : ℝ) * (x i)^2 := by
  simp_rw [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [G.adj_comm _ i]
  rw [← sum_filter]
  simp [← G.neighborFinset_eq_filter]

theorem quadratic_lower (d w : ℝ) (x : V → ℝ) :
    ∑ i, (d - |w| * (G.degree i : ℝ)) * (x i)^2 ≤ x ⬝ᵥ ((K G d w) *ᵥ x) := by
  have hh : ∀ i, x i * ((K G d w) *ᵥ x) i =
      d * (x i)^2 - ∑ j ∈ G.neighborFinset i, w * x i * x j := by
    intro i
    simp [mulVec, dotProduct, K, sub_mul, sum_sub_distrib, ite_mul,
      G.neighborFinset_eq_filter, sum_filter, mul_sub, mul_sum, mul_ite]
    ring_nf
  have ht : (∑ i, ∑ j ∈ G.neighborFinset i, w * x i * x j)
      ≤ ∑ i, |w| * (G.degree i : ℝ) * (x i)^2 := by
    calc
      _ ≤ ∑ i, ∑ j ∈ G.neighborFinset i, (|w| * (x i)^2 / 2 + |w| * (x j)^2 / 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rcases le_total 0 w with hp | hn
        · rw [abs_of_nonneg hp]
          nlinarith [mul_nonneg hp (sq_nonneg (x i - x j))]
        · rw [abs_of_nonpos hn]
          nlinarith [mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (x i + x j))]
      _ = _ := by
        simp_rw [sum_add_distrib]
        have e : (∑ i, ∑ j ∈ G.neighborFinset i, |w| * (x j)^2 / 2)
            = ∑ i, |w| * ((G.degree i : ℝ) * (x i)^2) / 2 := by
          simp_rw [← sum_div, ← mul_sum]
          rw [edge_sum G x]
        rw [e, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
        ring_nf
  unfold dotProduct
  simp_rw [hh, sub_mul, sum_sub_distrib]
  exact sub_le_sub_left ht _

theorem K_pos (d w : ℝ) (hd : ∀ i, |w| * (G.degree i : ℝ) < d) :
    (K G d w).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (K_hermitian G d w)
  intro x hx
  rw [star_trivial]
  apply lt_of_lt_of_le _ (quadratic_lower G d w x)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    contrapose! hx
    exact funext hx
  exact sum_pos' (fun j _ => mul_nonneg (sub_nonneg.mpr (hd j).le) (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (sub_pos.mpr (hd i)) (sq_pos_of_ne_zero hi)⟩

end LogDet
