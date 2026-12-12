import GaugeStrongCompact

/-! # Trace decomposition of a finite sum of product operators -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

section Local

variable {α : Type} [Fintype α] {A : Lab α}

def unitPart (A : Lab α) := A.trace.re⁻¹ • A

theorem trace_real (ha : A.PosSemidef) : (A.trace.re:ℂ) = A.trace :=
  Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,ha.isHermitian.eq])

theorem trace_positive (ha : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp ha.trace_nonneg).1

theorem trace_zero (ha : A.PosSemidef) (h : A.trace.re = 0) : A = 0 :=
  ha.trace_eq_zero_iff.mp (by rw [← trace_real ha,h,Complex.ofReal_zero])

theorem unitPart_mem (ha : A.PosSemidef) : unitPart A ∈ localSet α := by
  apply local_mem (ha.smul (inv_nonneg.mpr (trace_positive ha)))
  rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  by_cases hz : A.trace.re = 0
  · rw [hz,mul_zero]; exact zero_le_one
  rw [inv_mul_cancel₀ hz]

theorem unitPart_scale (ha : A.PosSemidef) : A.trace.re • unitPart A = A := by
  by_cases hz : A.trace.re = 0
  · rw [hz,zero_smul,trace_zero ha hz]
  rw [unitPart,smul_inv_smul₀ hz]

end Local

variable {β ι : Type} [Fintype β] [Fintype ι]
    {A : Lab β} {D : ι → Small} {X : Full β ι}

def normalizedAtom (A : Lab β) (D : ι → Small) :=
  unitPart A ⊗ₖ singletons (fun i => unitPart (D i))

theorem normalized_mem (ha : A.PosSemidef) (hd : ∀ i, (D i).PosSemidef) :
    normalizedAtom A D ∈ productSet β ι :=
  ⟨(unitPart A,fun i => unitPart (D i)),⟨unitPart_mem ha,fun i _ => unitPart_mem (hd i)⟩,rfl⟩

theorem zero_mem : (0 : Full β ι) ∈ productSet β ι := by
  have h := normalized_mem (PosSemidef.zero : (0 : Lab β).PosSemidef)
    (D := fun _ : ι => 0) (fun _ => PosSemidef.zero)
  simpa [normalizedAtom,unitPart] using h

variable [DecidableEq ι]

theorem product_weight (ha : A.PosSemidef) (hd : ∀ i, (D i).PosSemidef) :
    (A ⊗ₖ singletons D).trace.re = A.trace.re * ∏ i, (D i).trace.re := by
  have h : ((A.trace.re * ∏ i, (D i).trace.re:ℝ) : ℂ) = (A ⊗ₖ singletons D).trace := by
    simp only [trace_kronecker,singletons_trace,Complex.ofReal_mul,Complex.ofReal_prod,
      trace_real ha,trace_real (hd _)]
  exact (congrArg Complex.re h).symm.trans (Complex.ofReal_re _)

theorem normalize_recover (ha : A.PosSemidef) (hd : ∀ i, (D i).PosSemidef) :
    (A ⊗ₖ singletons D).trace.re • normalizedAtom A D = A ⊗ₖ singletons D := by
  rw [product_weight ha hd,normalizedAtom,mul_smul,← kronecker_smul,← singletons_smul,
    ← smul_kronecker,unitPart_scale ha]
  simp only [unitPart_scale (hd _)]

theorem normalize_separable (hx : Separable X) :
    ∃ Y ∈ convexHull ℝ (productSet β ι), X = X.trace.re • Y := by
  by_cases hz : X.trace.re = 0
  · exact ⟨0,subset_convexHull ℝ _ zero_mem,by rw [smul_zero,trace_zero hx.psd hz]⟩
  have hp := (trace_positive hx.psd).lt_of_ne (Ne.symm hz)
  obtain ⟨κ,_,A,D,ha,hd,he⟩ := hx
  let p := fun j => (A j ⊗ₖ singletons (D j)).trace.re / X.trace.re
  let Y := fun j => normalizedAtom (A j) (D j)
  have hn (j : κ) : 0 ≤ p j :=
    div_nonneg (trace_positive ((ha j).kronecker (singletons_psd (hd j)))) hp.le
  have ht : ∑ j, p j = 1 := by
    unfold p
    rw [← Finset.sum_div,← Complex.re_sum,← trace_sum,← he,div_self hz]
  refine ⟨∑ j, p j • Y j,mem_convexHull_of_exists_fintype p Y hn ht
    (fun j => normalized_mem (ha j) (hd j)) rfl,?_⟩
  rw [Finset.smul_sum]
  apply he.trans
  exact sum_congr rfl (fun j _ => by
    rw [smul_smul,show p j = _ from rfl,mul_div_cancel₀ _ hz]
    exact (normalize_recover (ha j) (hd j)).symm)

end Bell.Gauge
