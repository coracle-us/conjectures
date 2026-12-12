import GaugeData

/-! # Tensor products of singleton factors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {ι β κ : Type} [Fintype ι]

theorem singletons_apply (D : ι → Small) (p q : ι → Fin 2) :
    singletons D p q = ∏ i, D i (p i) (q i) := rfl

theorem singletons_one :
    singletons (fun _ : ι => (1 : Small)) = 1 := by
  ext p q : 1
  rw [singletons_apply,Matrix.one_apply]
  split_ifs with h
  · subst q
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

theorem singletons_smul (x : ι → ℝ) (D : ι → Small) :
    singletons (fun i => x i • D i) = (∏ i, x i) • singletons D := by
  ext p q : 1
  simp [singletons_apply,Complex.real_smul,prod_mul_distrib]

theorem singletons_adjoint (D : ι → Small) :
    (singletons D)ᴴ = singletons (fun i => (D i)ᴴ) := by
  ext p q : 1
  simp [singletons_apply,star_prod]

omit [Fintype ι] in
theorem sum_kron [Fintype κ] (A : κ → Lab β) (T : Singles ι) :
    (∑ j, A j) ⊗ₖ T = ∑ j, A j ⊗ₖ T := by
  ext p q : 1
  rcases p with ⟨p,p₀⟩
  rcases q with ⟨q,q₀⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]

omit [Fintype ι] in
theorem kron_sum [Fintype κ] (A : Lab β) (T : κ → Singles ι) :
    A ⊗ₖ (∑ j, T j) = ∑ j, A ⊗ₖ T j := by
  ext p q : 1
  rcases p with ⟨p,p₀⟩
  rcases q with ⟨q,q₀⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

variable [DecidableEq ι]

theorem singletons_mul (D E : ι → Small) :
    singletons D * singletons E = singletons (fun i => D i * E i) := by
  ext p q : 1
  simp only [singletons_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => D i (p i) j * E i j (q i))).symm

theorem singletons_trace (D : ι → Small) :
    (singletons D).trace = ∏ i, (D i).trace := by
  simp only [trace,diag_apply,singletons_apply]
  exact (Fintype.prod_sum (fun i j => D i j j)).symm

theorem singletons_sum [Fintype κ] (D : ι → κ → Small) :
    singletons (fun i => ∑ j, D i j) =
      ∑ w : ι → κ, singletons (fun i => D i (w i)) := by
  ext p q : 1
  simp only [singletons_apply,Matrix.sum_apply]
  exact Fintype.prod_sum (fun i j => D i j (p i) (q i))

theorem word_trace [Nonempty ι] (w : ι → Fin 3) : (word w).trace = 0 := by
  rw [word,singletons_trace]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  apply prod_eq_zero (mem_univ i)
  generalize w i = a
  fin_cases a <;> norm_num [trace,Fin.sum_univ_two,sigma,X,Y,Z]

theorem spin_tensor (v : ι → Fin 3 → ℝ) :
    singletons (fun i => spin (v i)) = ∑ w, factor v w • word w := by
  rw [show (fun i => spin (v i)) = (fun i => ∑ a, v i a • sigma a) from rfl,
    singletons_sum (fun i a => v i a • sigma a)]
  simp only [singletons_smul,factor,word]

open scoped MatrixOrder in
theorem psd_factor {α : Type} [Fintype α] [DecidableEq α] {A : Lab α} (h : A.PosSemidef) :
    ∃ T : Lab α, A = Tᴴ * T := by
  obtain ⟨T,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨T,he⟩

theorem singletons_psd {D : ι → Small} (hd : ∀ i, (D i).PosSemidef) :
    (singletons D).PosSemidef := by
  choose T ht using fun i => psd_factor (hd i)
  have he : (singletons T)ᴴ * singletons T = singletons D := by
    rw [singletons_adjoint,singletons_mul]
    exact congrArg singletons (funext (fun i => (ht i).symm))
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

end Bell.Gauge
