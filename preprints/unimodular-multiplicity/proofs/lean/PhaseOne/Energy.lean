import PhaseOne.Samples

/-! # One-sided difference energies and exact summation by parts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def rightE (n : ℕ) (p : ℕ → ℂ) : ℝ :=
  n * ‖p (n-1)‖^2 + ∑ j ∈ range n, (j:ℝ) * ‖p j - p (j-1)‖^2

def leftE (n : ℕ) (p : ℕ → ℂ) : ℝ :=
  n * ‖p 0‖^2 + ∑ j ∈ range n, ((n:ℝ)-1-j) * ‖diff p j‖^2

private lemma point_id (x y : ℂ) (w : ℝ) :
    2 * (((w:ℂ) * (x-y)) * conj x).re =
      w * (‖x‖^2 - ‖y‖^2) + w * ‖x-y‖^2 := by
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

private lemma right_tel (n : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range n, g j) + (∑ j ∈ range n, (j:ℝ) * (g j - g (j-1))) =
      n * g (n-1) := by
  rw [← sum_add_distrib]
  convert sum_range_sub (fun j ↦ (j:ℝ) * g (j-1)) n using 1
  · apply sum_congr rfl
    intro j _
    simp; ring
  · simp

private lemma left_tel (n : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range n, g j) + (∑ j ∈ range n, ((n:ℝ)-1-j) * (g j - g (j+1))) =
      n * g 0 := by
  rw [← sum_add_distrib]
  convert sum_range_sub' (fun j ↦ ((n:ℝ)-j) * g j) n using 1
  · apply sum_congr rfl
    intro j _
    push_cast; ring
  · simp

lemma right_identity (n : ℕ) (p : ℕ → ℂ) :
    rightE n p = mass n p + 2 * (⟪takeV n p,takeV n (back p)⟫_ℂ).re := by
  rw [rightE,← right_tel n (fun j ↦ ‖p j‖^2),add_assoc,← sum_add_distrib,
    takeV_re,mass,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simpa [back] using (point_id (p j) (p (j-1)) j).symm

lemma left_identity (n : ℕ) (p : ℕ → ℂ) :
    leftE n p = mass n p + 2 * (⟪takeV n p,takeV n (front ((n:ℂ)-1) p)⟫_ℂ).re := by
  rw [leftE,← left_tel n (fun j ↦ ‖p j‖^2),add_assoc,← sum_add_distrib,
    takeV_re,mass,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  have h : front ((n:ℂ)-1) p j = (((n:ℝ)-1-j:ℝ):ℂ)*(p j-p (j+1)) := by
    simp [front,diff]; ring
  rw [h,point_id,diff,norm_sub_rev (p (j+1))]

lemma joint_identity (n : ℕ) (p : ℕ → ℂ) :
    leftE (n+1) p + rightE (n+1) p =
      ((n:ℝ)+1) * (‖p 0‖^2 + ‖p n‖^2 + mass n (diff p)) := by
  rw [leftE,rightE,Nat.succ_sub_one,sum_range_succ _ n,sum_range_succ' _ n]
  simp only [Nat.cast_succ,add_sub_cancel_right,sub_self,zero_mul,Nat.succ_sub_one,
    Nat.cast_zero,add_zero,mass]
  rw [show (∑ j ∈ range n, ((n:ℝ)-j) * ‖diff p j‖^2) =
      (n:ℝ) * (∑ j ∈ range n, ‖diff p j‖^2) -
      (∑ j ∈ range n, (j:ℝ) * ‖diff p j‖^2) by
        rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl
        intro j _; ring]
  simp only [diff,add_mul,one_mul,sum_add_distrib]
  ring

private lemma eval_drop {g : ℕ → ℂ}
    (ho : ∀ q, Low m q → ⟪takeV n p,takeV n q⟫_ℂ = 0)
    (hg : Low m (g - (m:ℂ) • p)) :
    (⟪takeV n p,takeV n g⟫_ℂ).re = m * mass n p := by
  have h := ho _ hg
  rw [takeV_sub,takeV_smul,inner_sub_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K,sub_eq_zero] at h
  rw [h,← takeV_sq]
  norm_cast
  simp [sq]

lemma right_top (hp : Low (m+1) p)
    (ho : ∀ q, Low m q → ⟪takeV n p,takeV n q⟫_ℂ = 0) :
    rightE n p = (2*(m:ℝ)+1) * mass n p := by
  rw [right_identity,eval_drop ho hp.back_drop]
  ring

lemma left_top (hp : Low (m+1) p)
    (ho : ∀ q, Low m q → ⟪takeV n p,takeV n q⟫_ℂ = 0) :
    leftE n p = (2*(m:ℝ)+1) * mass n p := by
  rw [left_identity,eval_drop ho (hp.front_drop _)]
  ring

end PhaseOne
