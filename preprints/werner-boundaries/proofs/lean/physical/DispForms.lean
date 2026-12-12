import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Hermitian forms and the centered matrix space -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace WBDispersion

abbrev Vec (ι : Type*) := ι → ℂ
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] {x y : Vec ι} {M N : Mat ι}

def pair (x y : Vec ι) : ℂ := star x ⬝ᵥ y

def energy (x : Vec ι) : ℝ := ∑ i, Complex.normSq (x i)

def form (M : Mat ι) (x : Vec ι) : ℝ := (pair x (M *ᵥ x)).re

structure Centered (M : Mat ι) : Prop where
  hermitian : M.IsHermitian
  ones : M *ᵥ 1 = 0

def Balanced (x : Vec ι) : Prop := ∑ i, x i = 0

theorem pair_conj (x y : Vec ι) : pair x y = conj (pair y x) := star_dotProduct x y

theorem pair_right_add (x y z : Vec ι) : pair x (y+z) = pair x y + pair x z :=
  dotProduct_add ..

theorem pair_left_add (x y z : Vec ι) : pair (x+y) z = pair x z + pair y z := by
  rw [pair,star_add,add_dotProduct]
  rfl

theorem pair_right_sub (x y z : Vec ι) : pair x (y-z) = pair x y - pair x z :=
  dotProduct_sub ..

theorem pair_left_sub (x y z : Vec ι) : pair (x-y) z = pair x z - pair y z := by
  rw [pair,star_sub,sub_dotProduct]
  rfl

theorem pair_right_smul (x y : Vec ι) (c : ℂ) : pair x (c • y) = c * pair x y :=
  dotProduct_smul ..

theorem pair_left_smul (x y : Vec ι) (c : ℂ) : pair (c • x) y = conj c * pair x y := by
  rw [pair,star_smul,smul_dotProduct]
  rfl

@[simp] theorem pair_zero (x : Vec ι) : pair x 0 = 0 := dotProduct_zero _
@[simp] theorem zero_pair (x : Vec ι) : pair 0 x = 0 := by simp [pair]

@[simp] theorem pair_one_left (x : Vec ι) : pair 1 x = ∑ i, x i := by simp [pair,one_dotProduct]

theorem Balanced.one_left (h : Balanced x) : pair 1 x = 0 := by rw [pair_one_left]; exact h

theorem Balanced.one_right (h : Balanced x) : pair x 1 = 0 := by
  rw [pair_conj,h.one_left,map_zero]

theorem pair_self (x : Vec ι) : pair x x = (energy x : ℂ) := by
  simp only [pair,dotProduct,Pi.star_apply,energy,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self,Complex.star_def]

theorem energy_nonneg (x : Vec ι) : 0 ≤ energy x :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem energy_zero_iff (x : Vec ι) : energy x = 0 ↔ x = 0 := by
  rw [← dotProduct_star_self_eq_zero (v := x)]
  change energy x = 0 ↔ pair x x = 0
  rw [pair_self,Complex.ofReal_eq_zero]

theorem energy_pos (h : x ≠ 0) : 0 < energy x :=
  lt_of_le_of_ne (energy_nonneg _) (Ne.symm (mt (energy_zero_iff _).mp h))

theorem cauchy (x y : Vec ι) : Complex.normSq (pair x y) ≤ energy x * energy y := by
  let X : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let Y : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) X Y) 2
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,mul_pow,
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at h
  simpa only [Complex.sq_norm,X,Y,WithLp.ofLp_toLp,pair,energy] using h

theorem hermitian_pair (h : M.IsHermitian) (x y : Vec ι) : pair (M *ᵥ x) y = pair x (M *ᵥ y) := by
  rw [pair,pair,star_mulVec,h.eq,dotProduct_mulVec]

theorem form_cast (h : M.IsHermitian) (x : Vec ι) : (form M x : ℂ) = pair x (M *ᵥ x) := by
  apply Complex.conj_eq_iff_re.mp
  rw [← pair_conj,hermitian_pair h]

theorem form_add (M N : Mat ι) (x : Vec ι) : form (M+N) x = form M x + form N x := by
  rw [form,add_mulVec,pair_right_add,Complex.add_re]
  rfl

theorem form_sub (M N : Mat ι) (x : Vec ι) : form (M-N) x = form M x - form N x := by
  rw [form,sub_mulVec,pair_right_sub,Complex.sub_re]
  rfl

theorem form_smul (M : Mat ι) (x : Vec ι) (c : ℝ) : form (c • M) x = c * form M x := by
  rw [form,smul_mulVec,pair,dotProduct_smul,Complex.smul_re]
  rfl

theorem form_nonneg (h : M.PosSemidef) (x : Vec ι) : 0 ≤ form M x := h.re_dotProduct_nonneg x

theorem form_zero_iff (h : M.PosSemidef) (x : Vec ι) : form M x = 0 ↔ M *ᵥ x = 0 := by
  rw [← Complex.ofReal_eq_zero,form_cast h.isHermitian,pair,h.dotProduct_mulVec_zero_iff]

theorem psd_of_form (h : M.IsHermitian) (hf : ∀ x, 0 ≤ form M x) : M.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h
  intro x
  change 0 ≤ pair x (M *ᵥ x)
  rw [← form_cast h,Complex.nonneg_iff]
  exact ⟨hf _,rfl⟩

theorem Centered.add (h : Centered M) (k : Centered N) : Centered (M+N) :=
  ⟨h.hermitian.add k.hermitian,by rw [add_mulVec,h.ones,k.ones,zero_add]⟩

theorem Centered.sub (h : Centered M) (k : Centered N) : Centered (M-N) :=
  ⟨h.hermitian.sub k.hermitian,by rw [sub_mulVec,h.ones,k.ones,sub_zero]⟩

theorem Centered.smul (h : Centered M) (c : ℝ) : Centered (c • M) :=
  ⟨h.hermitian.smul (by exact star_trivial c),by rw [smul_mulVec,h.ones,smul_zero]⟩

theorem Centered.row (h : Centered M) (i : ι) : ∑ j, M i j = 0 := by
  simpa [Matrix.mulVec,dotProduct_one] using congrFun h.ones i

theorem Centered.col (h : Centered M) (j : ι) : ∑ i, M i j = 0 := by
  have he := congrArg star (h.row j)
  simpa only [star_sum,h.hermitian.apply,star_zero] using he

theorem Centered.balanced (h : Centered M) (x : Vec ι) : Balanced (M *ᵥ x) := by
  unfold Balanced
  rw [← pair_one_left,← hermitian_pair h.hermitian,h.ones,zero_pair]

def outer (x : Vec ι) : Mat ι := Matrix.vecMulVec x (star x)

theorem outer_psd (x : Vec ι) : (outer x).PosSemidef := posSemidef_vecMulVec_self_star _

theorem outer_apply (x y : Vec ι) : outer x *ᵥ y = pair x y • x := by
  rw [outer,vecMulVec_mulVec]
  funext i
  change x i * pair x y = pair x y * x i
  exact mul_comm ..

theorem outer_form (x y : Vec ι) : form (outer x) y = Complex.normSq (pair x y) := by
  rw [form,outer_apply,pair_right_smul,pair_conj y x,Complex.mul_conj,Complex.ofReal_re]

theorem outer_centered (h : Balanced x) : Centered (outer x) :=
  ⟨(outer_psd x).isHermitian,by rw [outer_apply,h.one_right,zero_smul]⟩

end WBDispersion
