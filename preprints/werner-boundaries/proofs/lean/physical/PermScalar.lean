import PermWords

/-! # The signed convolution on the zero-sum component -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Equiv Matrix
namespace WBDispersion.Permutations

variable {ι δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
variable {M : Mat ι}

def scalar (ι δ : Type*) [Fintype ι] [Fintype δ] : ℂ :=
  ((Fintype.card δ:ℂ)+1) * falling ι δ

omit [DecidableEq ι] [DecidableEq δ] in
theorem scalar_ne (h : Fintype.card ι ≤ Fintype.card δ) : scalar ι δ ≠ 0 := by
  have hn : 0 < (Fintype.card δ).descFactorial (Fintype.card ι-1) :=
    Nat.descFactorial_pos.mpr (le_trans (Nat.sub_le _ _) h)
  have hd : (Fintype.card δ:ℂ)+1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (Fintype.card δ))
  exact mul_ne_zero hd (by unfold falling; exact_mod_cast hn.ne')

theorem apply_incidence (σ : Perm ι) (i : ι) (f : ι → ℂ) :
    f (σ i) = ∑ j, incidence σ i j * f j := by
  simp [incidence,ite_mul]

theorem signed_centered (i : ι) (f : ι → ℂ) (hf : ∑ j, f j = 0) :
    (∑ σ : Perm ι, sgn σ * trace (P δ σ) * f (σ i)) = scalar ι δ * f i := by
  calc
    _ = ∑ j, (∑ σ : Perm ι, sgn σ * trace (P δ σ) * incidence σ i j) * f j := by
      conv_rhs =>
        simp only [Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [apply_incidence σ i f,Finset.mul_sum]
      simp only [mul_assoc]
    _ = ∑ j, ((if i=j then scalar ι δ * f i else 0) - falling ι δ * f j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [signed_trace]
      by_cases h : i = j
      · subst j
        rw [if_pos rfl,if_pos rfl,scalar]
        ring
      · rw [if_neg h,if_neg h]
        ring
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,hf]; simp

theorem picked_scalar (h : Centered M) (τ : Perm ι) :
    (∑ σ : Perm ι, sgn σ * trace (P δ σ) * picked M (σ*τ)) =
      scalar ι δ * picked M τ := by
  unfold picked
  simp only [Perm.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact signed_centered (τ i) (M i) (h.row i)

def synthesis (δ : Type*) [DecidableEq δ] (μ : Perm ι → ℂ) : Operator ι δ :=
  ∑ σ, μ σ • (P δ σ)ᴴ

theorem read_synthesis (μ : Perm ι → ℂ) (τ : Perm ι) :
    readings (synthesis δ μ) τ = ∑ σ : Perm ι, μ (σ*τ) * trace (P δ σ) := by
  simp only [readings,synthesis,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    smul_eq_mul,P_star,P_mul]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  change μ (σ*τ)*trace (P δ σ) = μ (σ*τ)*trace (P δ (τ*(σ*τ)⁻¹))
  rw [_root_.mul_inv_rev,← mul_assoc τ,_root_.mul_inv_cancel,one_mul,P_trace_inv]

theorem synthesis_scalar (h : Centered M) (τ : Perm ι) :
    readings (synthesis δ (prescription M)) τ = scalar ι δ * prescription M τ := by
  rw [read_synthesis]
  calc
    _ = (factor ι * sgn τ) *
        (∑ σ : Perm ι, sgn σ * trace (P δ σ) * picked M (σ*τ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [prescription,sgn_mul]
      ring
    _ = _ := by rw [picked_scalar h,prescription]; ring

end WBDispersion.Permutations
