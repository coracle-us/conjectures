import Gauge
import Mathlib.Analysis.Convex.Combination

/-! # Normalized product states for one laboratory and individual qubits -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

def Density {α : Type} [Fintype α] (A : Lab α) : Prop := A.PosSemidef ∧ A.trace = 1

theorem density_factor {α : Type} [Fintype α] [Nonempty α] {A : Lab α}
    (ha : A.PosSemidef) : ∃ H : Lab α, Density H ∧ A.trace.re • H = A := by
  classical
  by_cases ht : A.trace.re = 0
  · have hz : A.trace = 0 := by
      apply Complex.ext
      · exact ht
      exact (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm
    have hk : 0 < (Fintype.card α : ℝ) := by positivity
    have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    refine ⟨(Fintype.card α : ℝ)⁻¹ • (1 : Lab α),⟨PosSemidef.one.smul
      (inv_pos.mpr hk).le,?_⟩,?_⟩
    · rw [trace_smul,Matrix.trace_one,Complex.real_smul,Complex.ofReal_inv,
        Complex.ofReal_natCast,inv_mul_cancel₀ hc]
    rw [ht,zero_smul,ha.trace_eq_zero_iff.mp hz]
  have hp := (Complex.nonneg_iff.mp ha.trace_nonneg).1
  have he : (A.trace.re:ℂ) = A.trace :=
    Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,ha.isHermitian.eq])
  refine ⟨A.trace.re⁻¹ • A,⟨ha.smul (inv_nonneg.mpr hp),?_⟩,smul_inv_smul₀ ht _⟩
  rw [trace_smul,Complex.real_smul,Complex.ofReal_inv,← he,Complex.ofReal_re,inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr ht)]

variable {β ι : Type} [Fintype β] [Fintype ι]

def productStates (β ι : Type) [Fintype β] [Fintype ι] : Set (Full β ι) :=
  {X | ∃ (A : Lab β) (D : ι → Small),
    Density A ∧ (∀ i, Density (D i)) ∧ X = A ⊗ₖ singletons D}

def SeparableState (X : Full β ι) : Prop := X ∈ convexHull ℝ (productStates β ι)

variable [DecidableEq ι] {X : Full β ι}

theorem productState_props (hx : X ∈ productStates β ι) :
    Separable X ∧ X.trace = 1 := by
  obtain ⟨A,D,ha,hd,rfl⟩ := hx
  refine ⟨Separable.product ha.1 (fun i => (hd i).1),?_⟩
  rw [trace_kronecker,ha.2,singletons_trace]
  simp only [(hd _).2,prod_const_one,one_mul]

theorem density_product [Nonempty β] {A : Lab β} {D : ι → Small}
    (ha : A.PosSemidef) (hd : ∀ i, (D i).PosSemidef) :
    ∃ R ∈ productStates β ι, (A ⊗ₖ singletons D).trace.re • R = A ⊗ₖ singletons D := by
  obtain ⟨H,hh,ha'⟩ := density_factor ha
  choose E he hd' using fun i => density_factor (hd i)
  let R := H ⊗ₖ singletons E
  let t := A.trace.re * ∏ i, (D i).trace.re
  have hr : R ∈ productStates β ι := ⟨H,E,hh,he,rfl⟩
  have ht : t • R = A ⊗ₖ singletons D := by
    unfold t R
    rw [mul_smul,← kronecker_smul,← singletons_smul,← smul_kronecker,ha']
    simp only [hd']
  refine ⟨R,hr,?_⟩
  rw [← ht,trace_smul,(productState_props hr).2,Complex.real_smul,mul_one,Complex.ofReal_re]

theorem separableState_of_trace [Nonempty β] (hx : Separable X) (ht : X.trace = 1) :
    SeparableState X := by
  obtain ⟨κ,_,A,D,ha,hd,rfl⟩ := hx
  let w := fun j => (A j ⊗ₖ singletons (D j)).trace.re
  choose R hr he using fun j => density_product (ha j) (hd j)
  have hw (j : κ) : 0 ≤ w j :=
    (Complex.nonneg_iff.mp ((ha j).kronecker (singletons_psd (hd j))).trace_nonneg).1
  have hs : ∑ j, w j = 1 := by
    unfold w
    rw [← Complex.re_sum,← trace_sum,ht,Complex.one_re]
  exact mem_convexHull_of_exists_fintype w R hw hs hr (sum_congr rfl (fun j _ => he j))

end Bell.Gauge
