import GaugeSpin
import GaugeCone

/-! # Conditional block operators indexed by parity -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype ι] {A C : Lab β}

def parity (s : ι → Fin 2) := ∏ i, eps (s i)

def projection (v : ι → Fin 3 → ℝ) (s : ι → Fin 2) :=
  singletons (fun i => projector (v i) (s i))

theorem parity_cases (s : ι → Fin 2) : parity s = 1 ∨ parity s = -1 := by
  have h : (parity s)^2 = 1 := by
    rw [pow_two,parity,← prod_mul_distrib]
    simp [eps_square]
  exact sq_eq_one_iff.mp h

theorem conditional_psd (hp : (A+C).PosSemidef) (hm : (A-C).PosSemidef)
    (s : ι → Fin 2) : (A + parity s • C).PosSemidef := by
  rcases parity_cases s with h|h
  · simpa only [h,one_smul] using hp
  simpa only [h,neg_one_smul,sub_eq_add_neg] using hm

variable [DecidableEq ι]

theorem projection_sum (v : ι → Fin 3 → ℝ) :
    ∑ s, projection v s = 1 := by
  have h := singletons_sum (fun i s => projector (v i) s)
  simpa only [projector_sum,singletons_one,projection] using h.symm

theorem signed_sum (v : ι → Fin 3 → ℝ) :
    ∑ s, parity s • projection v s = singletons (fun i => spin (v i)) := by
  have h := singletons_sum (fun i s => eps s • projector (v i) s)
  simpa only [projector_difference,singletons_smul,parity,projection] using h.symm

theorem conditional_sum (A C : Lab β) (v : ι → Fin 3 → ℝ) :
    ∑ s, (A + parity s • C) ⊗ₖ projection v s =
      A ⊗ₖ (1 : Singles ι) + C ⊗ₖ singletons (fun i => spin (v i)) := by
  simp only [add_kronecker,smul_kronecker,Finset.sum_add_distrib]
  rw [← kron_sum,projection_sum,← signed_sum,kron_sum]
  simp only [kronecker_smul]

theorem conditional_separable (hp : (A+C).PosSemidef) (hm : (A-C).PosSemidef)
    {v : ι → Fin 3 → ℝ} (hv : UnitBloch v) :
    Separable (A ⊗ₖ (1 : Singles ι) + C ⊗ₖ singletons (fun i => spin (v i))) :=
  ⟨ι → Fin 2,inferInstance,fun s => A + parity s • C,fun s i => projector (v i) (s i),
    conditional_psd hp hm,fun s i => projector_psd (hv i) (s i),(conditional_sum A C v).symm⟩

theorem word_separable (hp : (A+C).PosSemidef) (hm : (A-C).PosSemidef)
    (w : ι → Fin 3) : Separable (A ⊗ₖ (1 : Singles ι) + C ⊗ₖ word w) := by
  let v : ι → Fin 3 → ℝ := fun i => Pi.single (w i) 1
  have hv : UnitBloch v := by
    intro i
    simp [v,Pi.single_apply]
  simpa only [v,spin_axis,word] using conditional_separable hp hm hv

end Bell.Gauge
