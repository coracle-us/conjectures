import MomentRange

/-! # Vanishing below the exterior degree -/
noncomputable section
open Equiv Finset Matrix WBDispersion WBDispersion.Permutations WBBoundary.Physical
namespace WBBoundary.Kernel
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {i j : α} {u v : Word α β}

omit [Fintype β] in
theorem rep_cancel (S : Finset (Perm α)) (h : u i = u j) (hne : i ≠ j)
    (hs : ∀ σ ∈ S, σ * swap i j ∈ S) (v : Word α β) :
    ∑ σ ∈ S, sgn σ * P β σ u v = 0 := by
  let f := fun σ : Perm α => sgn σ * P β σ u v
  have hk (σ : Perm α) : f (σ * swap i j) = -f σ := by
    have he : u = move (σ * swap i j) v ↔ u = move σ v := by
      rw [move_mul,move_eq,show (swap i j)⁻¹ = swap i j by simp,← swap_fixes h,eq_comm]
    simp [f,sgn_mul,sgn_swap hne,P,he]
    split <;> simp
  have he : (∑ σ ∈ S, f σ) = ∑ σ ∈ S, f (σ * swap i j) := by
    symm
    refine Finset.sum_bij' (fun σ _ => σ * swap i j) (fun σ _ => σ * swap i j)
      hs hs ?_ ?_ (fun _ _ => rfl)
    · intro σ _; simp
    intro σ _; simp
  simp only [hk,Finset.sum_neg_distrib] at he
  change ∑ σ ∈ S, f σ = 0
  linear_combination (1/2:ℂ)*he

theorem moment_zero (hd : Fintype.card β < Fintype.card α - 1) (i j : α) :
    moment β i j = 0 := by
  ext u v
  have hn : ¬Function.Injective (fun k : Others i => u k.val) := by
    intro h
    have hh := Fintype.card_le_of_injective _ h
    rw [show Fintype.card (Others i) = Fintype.card α - 1 from
      Fintype.card_subtype_compl (fun k => k = i) |>.trans (by simp)] at hh
    exact hd.not_ge hh
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,he,hne⟩ := hn
  rw [moment,Matrix.sum_apply,Matrix.zero_apply]
  apply rep_cancel _ he (fun e => hne (Subtype.ext e))
  intro σ hσ
  rw [mem_fiber,Perm.mul_apply,swap_apply_of_ne_of_ne a.property.symm b.property.symm]
  exact mem_fiber.mp hσ

theorem Y_zero (hd : Fintype.card β < Fintype.card α - 1) (X : Operator α β) : Y X = 0 := by
  ext i j
  rw [← moment_read,moment_zero hd,mul_zero,trace_zero,Matrix.zero_apply]

theorem kernel_iff (hd : Fintype.card β = Fintype.card α - 2)
    (hn : 2 ≤ Fintype.card α) (X : Operator α γ) :
    Y X = 0 ↔ ∃ A : Operator α β, readings A = readings X := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  refine ⟨fun h => lift hd.ge q h,?_⟩
  rintro ⟨A,hA⟩
  have h : Y X = Y A := by ext i j; rw [Y,Y,hA]
  exact h.trans (Y_zero (by omega) A)

def anti (X : Operator α β) := ∑ σ, sgn σ * readings X σ

theorem anti_zero (hd : Fintype.card β < Fintype.card α) (X : Operator α β) :
    anti X = 0 := by
  have he : ∑ σ : Perm α, sgn σ • P β σ = 0 := by
    ext u v
    have hn : ¬Function.Injective u := fun h => hd.not_ge (Fintype.card_le_of_injective _ h)
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hu,hij⟩ := hn
    rw [Matrix.sum_apply,Matrix.zero_apply]
    exact rep_cancel univ hu hij (fun _ _ => mem_univ _) v
  have h := congrArg (fun A => trace (X*A)) he
  simpa [anti,readings,Matrix.mul_sum,trace_sum] using h

theorem rows_zero (hd : Fintype.card β < Fintype.card α) (X : Operator α β) (i : α) :
    ∑ j, Y X i j = 0 := (Y_rows X i).trans (anti_zero hd X)

theorem output_sum (hd : Fintype.card β < Fintype.card α) (q : α) (x : Ket α β) :
    ∑ i, output q i x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [sum_inner]
  apply sum_eq_zero
  intro i _
  rw [inner_sum]
  simp only [gram]
  exact rows_zero hd (proj x) i

end WBBoundary.Kernel
