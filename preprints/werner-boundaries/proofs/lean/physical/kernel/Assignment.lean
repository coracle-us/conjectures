import Integrate

/-! # Every annihilating function is a signed assignment cost -/
noncomputable section
open Equiv Finset WBDispersion WBDispersion.Permutations
namespace WBBoundary.Kernel
variable {α : Type*} [Fintype α] [DecidableEq α] {g : Perm α → ℂ}

theorem constant_of_anchor (b : α) (h : ∀ j, j ≠ b → ∀ σ, g (σ * swap j b) = g σ)
    (σ : Perm α) : g σ = g 1 := by
  induction σ using Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j hij ih =>
    by_cases hib : i = b
    · subst i
      rw [swap_comm,h j hij.symm,ih]
    by_cases hjb : j = b
    · subst j
      rw [h i hib,ih]
    rw [← swap_mul_swap_mul_swap hjb hij.symm,← mul_assoc,← mul_assoc,swap_comm b i,
      h i hib,h j hjb,h i hib,ih]

def assignment (b : α) (g : Perm α → ℂ) : Mat α := Matrix.of (potential b g)

theorem diff_picked {b j : α} (_hj : j ≠ b) (σ : Perm α) :
    diff (picked (assignment b g)) j b σ =
      potential b g j (σ j) - potential b g j (σ b) := by
  simp only [diff,picked,assignment,Matrix.of_apply,Perm.mul_apply,← sum_sub_distrib]
  rw [sum_eq_single j]
  · rw [swap_apply_left]
  · intro k _ hk
    by_cases hb : k = b
    · subst k; simp [potential]
    rw [swap_apply_of_ne_of_ne hk hb,sub_self]
  · simp

theorem Laws.assignment (h : Laws g) (b : α) :
    ∃ c : ℂ, ∃ A : Mat α, ∀ σ, g σ = c + picked A σ := by
  let A := Kernel.assignment b g
  let u := fun σ => g σ - picked A σ
  have he (j : α) (hj : j ≠ b) (σ : Perm α) : u (σ * swap j b) = u σ := by
    have hd := (h.integrate hj σ).trans (diff_picked hj σ).symm
    change g _ - picked A _ = _
    unfold u
    change g σ - g (σ * swap j b) = picked A σ - picked A (σ * swap j b) at hd
    linear_combination -hd
  exact ⟨u 1,A,fun σ => sub_eq_iff_eq_add.mp (constant_of_anchor b he σ)⟩

theorem signed_constant {μ : Perm α → ℂ} (b : α)
    (hz : ∀ i j, restricted i j (fun σ => sgn σ * μ σ) = 0) :
    ∑ σ, sgn σ * μ σ = 0 := by
  rw [← restricted_total b]
  exact sum_eq_zero (fun j _ => hz b j)

theorem signed_cost {μ : Perm α → ℂ}
    (hz : ∀ i j, restricted i j (fun σ => sgn σ * μ σ) = 0) (A : Mat α) :
    ∑ σ, sgn σ * μ σ * picked A σ = 0 := by
  unfold picked
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← restricted_total i]
  apply sum_eq_zero
  intro j _
  have he : restricted i j (fun σ => sgn σ * μ σ * A i (σ i)) =
      restricted i j (fun σ => sgn σ * μ σ) * A i j := by
    rw [restricted,restricted,sum_mul]
    apply sum_congr rfl
    intro σ _
    by_cases hj : σ i = j <;> simp [hj]
  rw [he,hz,zero_mul]

variable {β : Type*} [Fintype β] [DecidableEq β]

theorem Kills.orthogonal {μ f : Perm α → ℂ} (h : Kills β f)
    (hd : Fintype.card α - 2 ≤ Fintype.card β) (b : α)
    (hz : ∀ i j, restricted i j (fun σ => sgn σ * μ σ) = 0) :
    ∑ σ, μ σ * f σ = 0 := by
  obtain ⟨c,A,ha⟩ := (h.laws hd).assignment b
  have he (σ : Perm α) :
      μ σ * f σ = sgn σ * μ σ * c + sgn σ * μ σ * picked A σ := by
    rw [← mul_add,← ha,signed]
    linear_combination -(μ σ*f σ) * sgn_sq σ
  simp only [he,sum_add_distrib,← sum_mul,signed_constant b hz,signed_cost hz,zero_mul,add_zero]

end WBBoundary.Kernel
