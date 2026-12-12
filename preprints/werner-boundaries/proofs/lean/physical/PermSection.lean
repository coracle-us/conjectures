import PermConditional

/-! # A closed right inverse in permutation-moment coordinates -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Equiv Matrix
open scoped ComplexConjugate
namespace WBDispersion.Permutations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Mat ι}

def sgn (σ : Perm ι) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

@[simp] theorem sgn_one : sgn (1:Perm ι) = 1 := by simp [sgn]

theorem sgn_mul (σ τ : Perm ι) : sgn (σ*τ) = sgn σ * sgn τ := by
  simp [sgn,Perm.sign_mul]

@[simp] theorem sgn_inv (σ : Perm ι) : sgn σ⁻¹ = sgn σ := by simp [sgn,Perm.sign_inv]

theorem sgn_sq (σ : Perm ι) : sgn σ * sgn σ = 1 := by
  calc
    _ = sgn σ * sgn σ⁻¹ := by rw [sgn_inv]
    _ = 1 := by rw [← sgn_mul,mul_inv_cancel,sgn_one]

@[simp] theorem sgn_conj (σ : Perm ι) : conj (sgn σ) = sgn σ := by simp [sgn]

theorem sgn_swap {i j : ι} (h : i ≠ j) : sgn (Equiv.swap i j) = -1 := by
  simp [sgn,Perm.sign_swap h]

def incidence (σ : Perm ι) : Mat ι :=
  Matrix.of fun i j => if σ i = j then 1 else 0

def Z (μ : Perm ι → ℂ) : Mat ι :=
  ∑ σ, (sgn σ * μ σ) • (incidence σ - 1)

def factor (ι : Type*) [Fintype ι] : ℂ := ((Fintype.card ι:ℂ)-1)/factorial ι

def prescription (M : Mat ι) (σ : Perm ι) : ℂ := factor ι * sgn σ * picked M σ

omit [DecidableEq ι] in
theorem picked_conj (hm : M.IsHermitian) (σ : Perm ι) :
    conj (picked M σ) = picked M σ⁻¹ := by
  unfold picked
  rw [map_sum]
  apply Fintype.sum_equiv σ
  intro i
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
  exact hm.apply _ _

theorem prescription_conj (h : M.IsHermitian) (σ : Perm ι) :
    conj (prescription M σ) = prescription M σ⁻¹ := by
  have hf : conj (factor ι) = factor ι := by simp [factor,factorial]
  rw [prescription,prescription,map_mul,map_mul,sgn_conj,hf,picked_conj h,sgn_inv]

theorem Z_apply (μ : Perm ι → ℂ) (i j : ι) :
    Z μ i j = restricted i j (fun σ => sgn σ * μ σ) -
      (∑ σ, sgn σ * μ σ) * (1 : Mat ι) i j := by
  simp only [Z,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,mul_sub,
    Finset.sum_sub_distrib,restricted,incidence,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_mul]

theorem cancel_sign (M : Mat ι) (σ : Perm ι) :
    sgn σ * prescription M σ = factor ι * picked M σ := by
  rw [prescription,← mul_assoc,mul_comm (sgn σ),mul_assoc (factor ι),sgn_sq,mul_one]

theorem Z_prescription (h : Centered M) : Z (prescription M) = M := by
  ext i j
  rw [Z_apply]
  simp only [cancel_sign]
  have he : restricted i j (fun σ => factor ι * picked M σ) = factor ι * restricted i j (picked M) := by
    simp [restricted,Finset.mul_sum,mul_ite]
  rw [he,← Finset.mul_sum,factor,div_mul_eq_mul_div,div_mul_eq_mul_div,
    restricted_picked h,total_picked h i,zero_div,zero_mul,sub_zero]
  rw [mul_div_cancel_left₀ _ (factorial_ne _)]

end WBDispersion.Permutations
