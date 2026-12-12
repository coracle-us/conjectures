import KoberBase

/-! # Descent with fixed product and nondecreasing quadratic expression -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
namespace PartitionClasses.Kober

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}

def replace (x : ι → ℝ) (i j : ι) (r s : ℝ) : ι → ℝ :=
  fun k => if k = i then r else if k = j then s else x k

theorem replace_sum (h : i ≠ j) (x : ι → ℝ) (r s : ℝ) (f : ℝ → ℝ) :
    ∑ k, f (replace x i j r s k) = f r + f s + ∑ k ∈ rest i j, f (x k) := by
  rw [split_sum h]
  simp only [replace,if_true,if_neg h.symm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [if_neg (rest_ne hk).1,if_neg (rest_ne hk).2]

theorem replace_prod (h : i ≠ j) (x : ι → ℝ) {r s : ℝ} (he : r*s = x i*x j) :
    G (replace x i j r s) = G x := by
  unfold G
  rw [split_prod h,split_prod h (fun k => x k^2)]
  simp only [replace,if_true,if_neg h.symm,← mul_pow,he]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [if_neg (rest_ne hk).1,if_neg (rest_ne hk).2]

theorem replace_T (h : i ≠ j) (hn : 2 ≤ Fintype.card ι) (x : ι → ℝ) {r s : ℝ}
    (he : r*s = x i*x j) (hx : ∀ k, x k ≤ x j) (h₀ : x j ≤ r+s) (h₁ : r+s < x i+x j) :
    T x ≤ T (replace x i j r s) := by
  unfold T S Q
  rw [replace_sum h x r s (fun t => t),replace_sum h x r s (fun t => t^2),
    split_sum h x,split_sum h (fun k => x k^2)]
  exact compare (by exact_mod_cast hn) (rest_sum_le h x hx) he h₀ h₁

theorem descent (hn : 2 ≤ Fintype.card ι) {L : ℝ} {x : ι → ℝ}
    (hx : ∀ k, 0 < x k) (hL : ∀ k, x k ≤ L) (hj : ∀ k, x k ≤ x j) (hi : x i < x j) :
    ∃ y : ι → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ L) ∧ G y = G x ∧ T x ≤ T y ∧ S y < S x := by
  have hne : i ≠ j := fun h => hi.ne (congrArg x h)
  obtain ⟨r,s,hr,hs,hr',hs',he,h₀,h₁⟩ := pair (hx i) hi
  refine ⟨replace x i j r s,?_,replace_prod hne x he,replace_T hne hn x he hj h₀ h₁,?_⟩
  · intro k
    unfold replace
    split
    · exact ⟨((hx _).trans hr).le,hr'.le.trans (hL _)⟩
    split
    · exact ⟨((hx _).trans hs).le,hs'.le.trans (hL _)⟩
    exact ⟨(hx k).le,hL k⟩
  · unfold S
    rw [replace_sum hne x r s (fun t => t),split_sum hne x]
    exact add_lt_add_left h₁ _

end PartitionClasses.Kober
