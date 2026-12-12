import TwinStabilizers

/-! # First differences on permutations -/
noncomputable section
open Equiv Finset WBDispersion WBDispersion.Permutations
namespace WBBoundary.Kernel
variable {α β : Type*} [DecidableEq α]

def diff (g : Perm α → ℂ) (j b : α) (σ : Perm α) : ℂ :=
  g σ - g (σ * swap j b)

structure Laws (g : Perm α → ℂ) : Prop where
  disjoint : ∀ i j a b, Twins i j a b → a ≠ b → ∀ σ,
    diff g j b σ = diff g j b (σ * swap i a)
  triple : ∀ i j b, Twins i j b b → ∀ σ, diff g j b σ =
    diff g j b (σ * swap i b) + diff g j b (σ * swap i j)

variable [Fintype α]
def signed (f : Perm α → ℂ) (σ : Perm α) := sgn σ * f σ

theorem diff_signed (f : Perm α → ℂ) (j b : α) (h : j ≠ b) (σ : Perm α) :
    diff (signed f) j b σ = sgn σ * (f σ + f (σ * swap j b)) := by
  rw [diff,signed,signed,sgn_mul,sgn_swap h]
  ring

variable [Fintype β] [DecidableEq β]

def Kills (β : Type*) [DecidableEq β] (f : Perm α → ℂ) : Prop :=
  ∀ w u : Word α β, (∑ σ, if move σ w = u then f σ else 0) = 0

variable {f : Perm α → ℂ} {i j a b : α}

theorem Kills.stabilizer (h : Kills β f) (hd : Fintype.card α - 2 ≤ Fintype.card β)
    (t : Twins i j a b) (σ : Perm α) :
    ∑ τ ∈ Kernel.stabilizer i j a b, f (σ*τ) = 0 := by
  obtain ⟨w,hw⟩ := t.coloring hd
  have hfix (τ : Perm α) : move (σ*τ) (move σ⁻¹ w) = w ↔
      ∀ k, label i j a b (τ k) = label i j a b k := by
    rw [← move_mul,inv_mul_cancel_left]
    rw [funext_iff]
    exact forall_congr' (fun k => hw (τ k) k)
  rw [← h (move σ⁻¹ w) w, Kernel.stabilizer,Finset.sum_filter]
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro τ
  change _ = if move (σ*τ) (move σ⁻¹ w) = w then f (σ*τ) else 0
  simp only [hfix]

theorem Kills.laws (h : Kills β f) (hd : Fintype.card α - 2 ≤ Fintype.card β) :
    Laws (signed f) := by
  constructor
  · intro i j a b t hab σ
    have he := h.stabilizer hd t σ
    rw [t.stabilizerSum,t.two_pairs hab] at he
    simp only [sum_pair t.ia,show swap i i = (1 : Perm α) from swap_self i,mul_one,← mul_assoc] at he
    rw [diff_signed _ _ _ t.jb,diff_signed _ _ _ t.jb,sgn_mul,sgn_swap t.ia]
    linear_combination sgn σ * he
  intro i j b t σ
  have he := h.stabilizer hd t σ
  rw [t.stabilizerSum,t.triple] at he
  have hn : i ∉ ({b,j} : Finset α) := by simp [t.ib,t.ij]
  simp only [sum_insert hn,sum_pair t.jb.symm,show swap i i = (1 : Perm α) from swap_self i,mul_one,← mul_assoc] at he
  rw [diff_signed _ _ _ t.jb,diff_signed _ _ _ t.jb,diff_signed _ _ _ t.jb,
    sgn_mul,sgn_mul,sgn_swap t.ib,sgn_swap t.ij]
  linear_combination sgn σ * he

end WBBoundary.Kernel
