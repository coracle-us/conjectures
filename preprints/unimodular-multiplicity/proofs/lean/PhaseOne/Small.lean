import PhaseOne.Trace

/-! # Coordinate estimates at the quadratic length threshold -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def Long (m n : ℕ) : Prop := 32*m^2 ≤ n

lemma Long.cast (h : Long m n) : 32*(m:ℝ)^2 ≤ n := by
  unfold Long at h; exact_mod_cast h

lemma Long.down (h : Long (m+1) (n+1)) : Long m n := by
  unfold Long at *
  have : 32*m^2 < 32*(m+1)^2 := by nlinarith [Nat.zero_le m]
  omega

lemma Long.energy (h : Long m (n+1)) (hp : Low m p) :
    16*(‖p 0‖^2 + ‖p n‖^2 + mass n (diff p)) ≤ mass (n+1) p := by
  have hc := h.cast
  rw [Nat.cast_succ] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 from by positivity)
  linarith [mul_le_mul_of_nonneg_right hc (mass_nonneg (n+1) p),diff_bound hp n]

lemma mass_mono {i : ℕ} (h : i ≤ n) (p : ℕ → ℂ) : mass i p ≤ mass n p :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ by positivity)

lemma mass_split (i k : ℕ) (p : ℕ → ℂ) :
    mass (i+k) p = mass i p + mass k (fun j ↦ p (i+j)) := by
  unfold mass
  rw [sum_range_add]

lemma endpoint_left (hp : Low m p) (n : ℕ) :
    n * ‖p 0‖^2 ≤ (m:ℝ)^2 * mass n p := by
  refine LE.le.trans ?_ (left_bound hp n)
  unfold leftE
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j hj
  have h : (j:ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hj)
  exact mul_nonneg (by linarith) (sq_nonneg _)

lemma endpoint_right (hp : Low m p) (n : ℕ) :
    n * ‖p (n-1)‖^2 ≤ (m:ℝ)^2 * mass n p := by
  refine LE.le.trans ?_ (right_bound hp n)
  unfold rightE
  apply le_add_of_nonneg_right
  exact sum_nonneg fun j _ ↦ by positivity

lemma all_points (hp : Low m p) {j : ℕ} (hj : j < n) :
    n * ‖p j‖^2 ≤ 2*(m:ℝ)^2 * mass n p := by
  have hr := endpoint_right hp (j+1)
  rw [Nat.succ_sub_one,Nat.cast_succ] at hr
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (mass_mono hj p) (sq_nonneg _))
  have hl := endpoint_left (hp.shift j) (n-j)
  rw [Nat.cast_sub hj.le,Nat.add_zero] at hl
  have he := mass_split j (n-j) p
  rw [Nat.add_sub_of_le hj.le] at he
  have haux : mass (n-j) (fun k ↦ p (j+k)) ≤ mass n p := by
    rw [he]; exact le_add_of_nonneg_left (mass_nonneg _ _)
  have hl' := hl.trans (mul_le_mul_of_nonneg_left haux (sq_nonneg _))
  linarith [sq_nonneg ‖p j‖]

lemma point_norm (hn : Long m n) {w : Vec n} (hw : w ∈ space m n) (j : Fin n) :
    ‖w j‖ ≤ ‖w‖ / 4 := by
  obtain ⟨p,hp,rfl⟩ := hw
  rw [takeV_apply]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt)
  have he := mul_le_mul_of_nonneg_right hn.cast (mass_nonneg n p)
  rw [div_pow,takeV_sq]
  linarith [all_points hp j.isLt]

end PhaseOne
