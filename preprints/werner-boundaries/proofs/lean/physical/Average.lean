import WordVectors

/-! # The signed permutation averages with one specified slot -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def H (α : Type*) [Fintype α] : ℝ := (Fintype.card α).factorial
def smallH (α : Type*) [Fintype α] : ℝ := (Fintype.card α - 1).factorial

theorem H_pos (α : Type*) [Fintype α] : 0 < H α := by
  unfold H
  exact_mod_cast Nat.factorial_pos _

theorem smallH_pos (α : Type*) [Fintype α] : 0 < smallH α := by
  unfold smallH
  exact_mod_cast Nat.factorial_pos _

omit [DecidableEq α] in
theorem H_eq (q : α) : (Fintype.card α:ℝ)*smallH α = H α := by
  have hp := Fintype.card_pos_iff.mpr (Nonempty.intro q)
  unfold H smallH
  norm_cast
  have he := Nat.factorial_succ (Fintype.card α - 1)
  rw [Nat.sub_add_cancel hp] at he
  exact he.symm

omit [DecidableEq α] in
theorem smallH_le (q : α) : smallH α ≤ H α := by
  rw [← H_eq q]
  exact le_mul_of_one_le_left (smallH_pos α).le
    (by exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro q))

def fiber (q i : α) : Finset (Perm α) := univ.filter (fun σ => σ q = i)

theorem mem_fiber {q i : α} {σ : Perm α} : σ ∈ fiber q i ↔ σ q = i := by simp [fiber]

theorem sum_fiber (q i : α) (f : Perm α → ℂ) :
    ∑ σ ∈ fiber q i, f σ = restricted q i f := by rw [fiber, sum_filter]; rfl

theorem size_fiber (q i : α) : ((fiber q i).card : ℝ) = smallH α := by
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr (Nonempty.intro q)
  have hn' : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (Fintype.card α:ℂ) * ((fiber q i).card:ℂ) = factorial α := by
    rw [← size_factorial q i,size,← sum_fiber]; simp
  have he' : (Fintype.card α:ℂ) * (smallH α:ℂ) = factorial α := by
    have h := congrArg Complex.ofReal (H_eq q)
    simpa [factorial,H] using h
  exact Complex.ofReal_injective (by push_cast; exact mul_left_cancel₀ hn' (he.trans he'.symm))

theorem sign_norm (σ : Perm α) : ‖sgn σ‖ = 1 := by
  have ht := congrArg norm (sgn_sq σ)
  rw [norm_mul,norm_one] at ht
  nlinarith [norm_nonneg (sgn σ)]

def average (q i : α) : Ket α β →ₗ[ℂ] Ket α β :=
  ∑ σ ∈ fiber q i, sgn σ • act σ

def output (q i : α) : Ket α β →ₗ[ℂ] Ket α β :=
  ((Real.sqrt (smallH α):ℂ)⁻¹) • average q i

omit [Fintype β] [DecidableEq β] in
theorem average_apply (q i : α) (x : Ket α β) :
    average q i x = ∑ σ ∈ fiber q i, sgn σ • act σ x := by
  simp [average,LinearMap.sum_apply]

omit [Fintype β] [DecidableEq β] in
theorem output_apply (q i : α) (x : Ket α β) :
    output q i x = ((Real.sqrt (smallH α):ℂ)⁻¹) • average q i x := rfl

omit [DecidableEq β] in
theorem average_norm (q i : α) (x : Ket α β) :
    ‖average q i x‖ ≤ smallH α * ‖x‖ := by
  rw [average_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, sign_norm,act_norm,one_mul,sum_const,nsmul_eq_mul,size_fiber,le_refl]

omit [DecidableEq β] in
theorem output_norm (q i : α) (x : Ket α β) :
    ‖output q i x‖ ≤ Real.sqrt (smallH α) * ‖x‖ := by
  have hp := smallH_pos α
  rw [output_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_mul_le_iff₀ (by positivity),← mul_assoc,
    Real.mul_self_sqrt hp.le]
  exact average_norm _ _ _

omit [DecidableEq β] in
theorem energy (q : α) (x : Ket α β) :
    signal (fun i => output q i x) ≤ H α * ‖x‖ ^ 2 := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (output_norm q i x) 2)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,Real.sq_sqrt (smallH_pos _).le,
    ← mul_assoc,H_eq q]

end WBBoundary.Physical
