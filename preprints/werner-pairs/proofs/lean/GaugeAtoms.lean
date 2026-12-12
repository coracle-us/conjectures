import GaugeBloch
import GaugeRead

/-! # Matching the identity and full coefficients of a product operator -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype ι] {D : ι → Small} {A : Lab β}

def base (D : ι → Small) : ℝ := ∏ i, mass (D i)
def height (D : ι → Small) : ℝ := ∏ i, radius (D i)
def axes (D : ι → Small) := fun i => direction (D i)

omit [Fintype ι] in
theorem axes_unit (D : ι → Small) : UnitBloch (axes D) := fun _ => direction_unit _

theorem height_nonneg (D : ι → Small) : 0 ≤ height D :=
  prod_nonneg (fun _ _ => radius_nonneg _)

theorem height_le (hd : ∀ i, (D i).PosSemidef) : height D ≤ base D :=
  prod_le_prod (fun _ _ => radius_nonneg _) (fun i _ => radius_le (hd i))

theorem plus_psd (ha : A.PosSemidef) (hd : ∀ i, (D i).PosSemidef) :
    (base D • A + height D • A).PosSemidef := by
  rw [← add_smul]
  have hn := height_nonneg D
  exact ha.smul (add_nonneg (hn.trans (height_le hd)) hn)

theorem minus_psd (ha : A.PosSemidef) (hd : ∀ i, (D i).PosSemidef) :
    (base D • A - height D • A).PosSemidef := by
  rw [← sub_smul]
  exact ha.smul (sub_nonneg.mpr (height_le hd))

variable [DecidableEq ι]

theorem base_trace (hd : ∀ i, (D i).PosSemidef) :
    (singletons D).trace / dim ι = (base D : ℂ) := by
  simp only [base,Complex.ofReal_prod,mass_trace (hd _),prod_div_distrib,prod_const,
    card_univ,dim,singletons_trace]

theorem height_trace (hd : ∀ i, (D i).PosSemidef) (w : ι → Fin 3) :
    (singletons D * word w).trace / dim ι = ((factor (axes D) w * height D:ℝ):ℂ) := by
  have he : (singletons D * word w).trace / dim ι =
      ((∏ i, coord (D i) (w i) : ℝ) : ℂ) := by
    simp only [word,singletons_mul,singletons_trace,Complex.ofReal_prod,coord_trace (hd _),
      prod_div_distrib,prod_const,card_univ,dim]
  rw [he]
  simp only [coord_polar,prod_mul_distrib,factor,axes,height,mul_comm]

theorem atom_one (A : Lab β) (hd : ∀ i, (D i).PosSemidef) :
    read (1 : Singles ι) (A ⊗ₖ singletons D) = base D • A := by
  rw [read_kron,Matrix.mul_one,base_trace hd]
  ext x y : 1
  simp [Complex.real_smul]

theorem atom_word (A : Lab β) (hd : ∀ i, (D i).PosSemidef) (w : ι → Fin 3) :
    read (word w) (A ⊗ₖ singletons D) = factor (axes D) w • (height D • A) := by
  rw [read_kron,height_trace hd w,smul_smul]
  ext x y : 1
  simp [Complex.real_smul]

theorem extract [Nonempty ι] [DecidableEq β] {l : ℝ} {B : (ι → Fin 3) → Lab β}
    (hs : Separable (state l B)) : Presents l B := by
  obtain ⟨κ,_,A,D,ha,hd,he⟩ := hs
  refine ⟨κ,inferInstance,fun j => base (D j) • A j,fun j => height (D j) • A j,
    fun j => axes (D j),fun _ => axes_unit _,fun j => plus_psd (ha j) (hd j),
    fun j => minus_psd (ha j) (hd j),?_,?_⟩
  · rw [← read_state_one l B,he,map_sum]
    exact sum_congr rfl (fun j _ => (atom_one _ (hd j)).symm)
  intro w
  rw [← read_state_word l B w,he,map_sum]
  exact sum_congr rfl (fun j _ => atom_word _ (hd j) _)

end Bell.Gauge
