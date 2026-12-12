import GaugeSpin

/-! # Bloch coordinates of an arbitrary positive semidefinite qubit factor

The radius is allowed to vanish. In that case a fixed unit direction works.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

def mass (D : Small) : ℝ := D.trace.re / 2

def coord (D : Small) (a : Fin 3) : ℝ := (D * sigma a).trace.re / 2

def radius (D : Small) : ℝ := Real.sqrt (∑ a, coord D a ^ 2)

def direction (D : Small) : Fin 3 → ℝ :=
  if radius D = 0 then Pi.single 0 1 else fun a => coord D a / radius D

theorem sigma_hermitian (a : Fin 3) : (sigma a).IsHermitian := by
  rw [← spin_axis]
  exact spin_hermitian _

theorem mass_nonneg {D : Small} (hd : D.PosSemidef) : 0 ≤ mass D :=
  div_nonneg (Complex.nonneg_iff.mp hd.trace_nonneg).1 (by norm_num)

theorem mass_trace {D : Small} (hd : D.PosSemidef) :
    (mass D : ℂ) = D.trace / 2 := by
  have he : (D.trace.re:ℂ) = D.trace :=
    Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,hd.isHermitian.eq])
  rw [mass,Complex.ofReal_div,he,Complex.ofReal_ofNat]

theorem coord_trace {D : Small} (hd : D.PosSemidef) (a : Fin 3) :
    (coord D a : ℂ) = (D * sigma a).trace / 2 := by
  have he : ((D * sigma a).trace.re:ℂ) = (D * sigma a).trace :=
    Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,hd.isHermitian.eq,(sigma_hermitian a).eq,trace_mul_comm])
  rw [coord,Complex.ofReal_div,he,Complex.ofReal_ofNat]

theorem radius_nonneg (D : Small) : 0 ≤ radius D := Real.sqrt_nonneg _

theorem radius_square (D : Small) : radius D ^ 2 = ∑ a, coord D a ^ 2 :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))

theorem bloch_det {D : Small} (hd : D.PosSemidef) :
    mass D ^ 2 - radius D ^ 2 = D.det.re := by
  have him (i : Fin 2) : (D i i).im = 0 := (Complex.nonneg_iff.mp
    (hd.diag_nonneg (i := i))).2.symm
  have he : D 1 0 = conj (D 0 1) := (hd.isHermitian.apply 1 0).symm
  rw [radius_square,Fin.sum_univ_three,det_fin_two]
  simp [mass,coord,trace,Matrix.mul_apply,Fin.sum_univ_two,sigma,X,Y,Z,
    Complex.mul_re,him,he]
  ring

theorem radius_le {D : Small} (hd : D.PosSemidef) : radius D ≤ mass D := by
  apply le_of_sq_le_sq _ (mass_nonneg hd)
  rw [← sub_nonneg,bloch_det hd]
  exact (Complex.nonneg_iff.mp hd.det_nonneg).1

theorem direction_unit (D : Small) : ∑ a, direction D a ^ 2 = 1 := by
  by_cases hz : radius D = 0
  · simp [direction,hz,Pi.single_apply]
  simp only [direction,if_neg hz,div_pow,← Finset.sum_div,← radius_square]
  exact div_self (pow_ne_zero 2 hz)

theorem coord_polar (D : Small) (a : Fin 3) :
    coord D a = radius D * direction D a := by
  by_cases hz : radius D = 0
  · rw [hz,zero_mul]
    have hm : coord D a ^ 2 ≤ ∑ j, coord D j ^ 2 :=
      single_le_sum (f := fun j => coord D j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    rw [← radius_square,hz,zero_pow (by decide)] at hm
    exact sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _))
  rw [direction,if_neg hz,mul_div_cancel₀ _ hz]

end Bell.Gauge
