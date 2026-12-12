import Average

/-! # Signed permutation traces are the Gram entries -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {q i : α} {σ : Perm α}

theorem single_gram (hσ : σ ∈ fiber q i) (j : α) (x : Ket α β) :
    inner ℂ (sgn σ • act σ x) (average q j x) = Y (proj x) i j := by
  rw [average_apply,inner_sum,sum_fiber]
  have he : σ⁻¹ i = q := by rw [← mem_fiber.mp hσ]; simp
  apply Fintype.sum_equiv (Equiv.mulRight σ⁻¹)
  intro τ
  change (if τ q = j then inner ℂ (sgn σ • act σ x) (sgn τ • act τ x) else 0) =
    if (τ*σ⁻¹) i = j then sgn (τ*σ⁻¹) * readings (proj x) (τ*σ⁻¹) else 0
  rw [inner_smul_left,inner_smul_right,act_gram,Perm.mul_apply,he,sgn_mul,sgn_inv,
    sgn_conj,← mul_assoc,mul_comm (sgn σ)]

theorem average_gram (q i j : α) (x : Ket α β) :
    inner ℂ (average q i x) (average q j x) = (smallH α:ℂ) * Y (proj x) i j := by
  rw [average_apply,sum_inner]
  have hc : ((fiber q i).card:ℂ) = (smallH α:ℂ) := by exact_mod_cast size_fiber q i
  calc
    _ = ∑ _ ∈ fiber q i, Y (proj x) i j := sum_congr rfl (fun _ hσ => single_gram hσ j x)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]

theorem gram (q i j : α) (x : Ket α β) :
    inner ℂ (output q i x) (output q j x) = Y (proj x) i j := by
  have hp : (smallH α:ℂ) ≠ 0 := by exact_mod_cast (smallH_pos α).ne'
  have he : (Real.sqrt (smallH α):ℂ) * (Real.sqrt (smallH α):ℂ) = (smallH α:ℂ) :=
    by exact_mod_cast Real.mul_self_sqrt (smallH_pos α).le
  rw [output_apply,output_apply,inner_smul_left,inner_smul_right,average_gram,map_inv₀,
    Complex.conj_ofReal,← mul_assoc,← mul_inv,he,inv_mul_cancel_left₀ hp]

omit [Fintype β] [DecidableEq β] in
theorem average_act (q i : α) (σ : Perm α) (x : Ket α β) :
    average q i (act σ x) = sgn σ • average q (σ i) x := by
  rw [average_apply,average_apply,Finset.smul_sum]
  apply Finset.sum_bij' (fun τ _ => σ*τ) (fun τ _ => σ⁻¹*τ)
  · intro τ hτ
    rw [mem_fiber,Perm.mul_apply,mem_fiber.mp hτ]
  · intro τ hτ
    rw [mem_fiber,Perm.mul_apply,mem_fiber.mp hτ]; simp
  · intro τ _; simp
  · intro τ _; simp
  intro τ _
  rw [act_comp,smul_smul,sgn_mul,← mul_assoc,sgn_sq,one_mul]

omit [Fintype β] [DecidableEq β] in
theorem output_act (q i : α) (σ : Perm α) (x : Ket α β) :
    output q i (act σ x) = sgn σ • output q (σ i) x := by
  rw [output_apply,average_act,output_apply,smul_comm]

omit [Fintype β] [DecidableEq β] in
theorem output_zero {j k : α} (q : α) (x : Ket α β) (h : act (swap j k) x = x)
    (hi : i ≠ j) (hk : i ≠ k) (hjk : j ≠ k) : output q i x = 0 := by
  have he := output_act q i (swap j k) x
  rw [h,sgn_swap hjk,swap_apply_of_ne_of_ne hi hk,neg_one_smul] at he
  have hh : (2:ℂ) • output q i x = 0 := by
    rw [two_smul,← sub_neg_eq_add,← he,sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

end WBBoundary.Physical
