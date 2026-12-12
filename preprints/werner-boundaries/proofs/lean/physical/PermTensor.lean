import PermSection

/-! # Physical permutation operators and collective rotations

An index word specifies the choice of basis vector in each tensor
factor. The permutation convention sends the basis word x to x ∘ σ.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset Equiv
open scoped ComplexConjugate
namespace WBDispersion.Permutations

abbrev Word (ι δ : Type*) := ι → δ
abbrev Operator (ι δ : Type*) := Mat (Word ι δ)

variable {ι δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]

def move (σ : Perm ι) (x : Word ι δ) : Word ι δ := x ∘ σ

def P (δ : Type*) [DecidableEq δ] (σ : Perm ι) : Operator ι δ :=
  Matrix.of fun x y => if x = move σ y then 1 else 0

def collective (ι : Type*) [Fintype ι] (U : Mat δ) : Operator ι δ :=
  Matrix.of fun x y => ∏ i, U (x i) (y i)

def Werner (X : Operator ι δ) : Prop :=
  ∀ U : Mat δ, U * Uᴴ = 1 → collective ι U * X * (collective ι U)ᴴ = X

def readings (X : Operator ι δ) (σ : Perm ι) : ℂ := trace (X * P δ σ)

def measure (X : Operator ι δ) : Mat ι := Z (readings X)

omit [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ] in
theorem move_eq (σ : Perm ι) (x y : Word ι δ) : x = move σ y ↔ y = move σ⁻¹ x := by
  constructor
  · rintro rfl
    funext i
    exact (congrArg y (σ.apply_symm_apply i)).symm
  · rintro rfl
    funext i
    exact (congrArg x (σ.symm_apply_apply i)).symm

omit [DecidableEq ι] [Fintype δ] in
theorem P_star (σ : Perm ι) : (P δ σ)ᴴ = P δ σ⁻¹ := by
  ext x y
  simp only [P,Matrix.conjTranspose_apply,Matrix.of_apply,move_eq σ y x]
  split <;> simp

theorem P_mul (σ τ : Perm ι) : P δ σ * P δ τ = P δ (τ*σ) := by
  ext x y
  simp [P,Matrix.mul_apply,mul_ite]
  rfl

theorem P_trace (σ : Perm ι) :
    trace (P δ σ) = ∑ x : Word ι δ, if x = move σ x then (1:ℂ) else 0 := rfl

theorem P_trace_inv (σ : Perm ι) : trace (P δ σ⁻¹) = trace (P δ σ) := by
  rw [P_trace,P_trace]
  apply Finset.sum_congr rfl
  intro x _
  simp only [move_eq σ x x]

omit [DecidableEq δ] in
theorem collective_mul (U V : Mat δ) :
    collective ι U * collective ι V = collective ι (U*V) := by
  ext x y
  simp only [collective,Matrix.of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (k : δ) => U (x i) k * V k (y i))).symm

omit [DecidableEq ι] [Fintype δ] [DecidableEq δ] in
theorem collective_star (U : Mat δ) : (collective ι U)ᴴ = collective ι Uᴴ := by
  ext x y
  simp [collective]

omit [DecidableEq ι] [Fintype δ] in
theorem collective_one : collective ι (1:Mat δ) = 1 := by
  ext x y
  simp only [collective,Matrix.of_apply,Matrix.one_apply,Fintype.prod_ite_zero,
    Finset.prod_const_one,funext_iff]

theorem collective_unitary {U : Mat δ} (hu : U * Uᴴ = 1) :
    collective ι U * (collective ι U)ᴴ = 1 := by
  rw [collective_star,collective_mul,hu,collective_one]

theorem collective_commute (U : Mat δ) (σ : Perm ι) : Commute (collective ι U) (P δ σ) := by
  change collective ι U * P δ σ = P δ σ * collective ι U
  ext x y
  simp only [Matrix.mul_apply,P,Matrix.of_apply]
  conv_rhs => simp only [move_eq σ x]
  simp only [ite_mul,mul_ite,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,collective,Matrix.of_apply]
  apply Fintype.prod_equiv σ
  intro i
  change U (x i) (y (σ i)) = U (x (σ⁻¹ (σ i))) (y (σ i))
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]

theorem werner_of_commute {X : Operator ι δ} (h : ∀ U : Mat δ, Commute (collective ι U) X) :
    Werner X := by
  intro U hu
  rw [(h U).eq,Matrix.mul_assoc,collective_unitary hu,mul_one]

end WBDispersion.Permutations
