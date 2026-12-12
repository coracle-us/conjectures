import FourierTensor

/-!
# Reconstructing Hermitian matrices

The synthesis map is complex-linear. For a Hermitian output its
coefficients may be replaced by their real parts. Nonnegative real
parts therefore certify membership in every product cone.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WBBoundary.Lift.Polar
noncomputable section
open WBDispersion WBDispersion.Permutations WBBoundary.Physical
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] {β : Type} [DecidableEq β] [Fintype β]

abbrev Weights (α β : Type) := Word α β → Word α β → Phases α → ℂ

def synthesis (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] : Weights α β →ₗ[ℂ] Operator α β where
  toFun w := ∑ u, ∑ v, ∑ z, w u v z • projector (vector u v z)
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

theorem synth_apply (w : Weights α β) : synthesis α β w =
    ∑ u, ∑ v, ∑ z, w u v z • projector (vector u v z) := rfl

theorem synth_unit : synthesis α β 1 = (mass α β:ℂ) • (1 : Operator α β) := by
  ext i j
  simp only [synth_apply, Matrix.sum_apply, Pi.one_apply, one_smul, tensor_total,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split <;> simp

def raw (B : Operator α β) : Weights α β := fun u v z => B u v * character z

theorem synth_raw (B : Operator α β) : synthesis α β (raw B) = (scale α:ℂ) • B := by
  ext i j
  simp only [synth_apply, raw, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have he (u v : Word α β) :
      (∑ z, B u v * character z * projector (vector u v z) i j) =
        B u v * (if i = u ∧ j = v then (scale α:ℂ) else 0) := by
    rw [← tensor_extract]
    simp [mul_assoc, Finset.mul_sum]
  simp only [he]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · simp [mul_comm]
    · intro v hv
      simp [Ne.symm hv]
  · intro u hu
    simp [Ne.symm hu]

omit [DecidableEq α] [DecidableEq β] in
theorem projector_positive (x : Word α β → ℂ) : (projector x).PosSemidef :=
  proj_psd (WithLp.toLp 2 x : Ket α β)

theorem synth_fixed (P : Setoid α) {w : Weights α β}
    (hh : (synthesis α β w).IsHermitian) (hw : ∀ u v z, 0 ≤ (w u v z).re) :
    synthesis α β w ∈ tested β {P} := by
  have hd : synthesis α β w + (synthesis α β w)ᴴ ∈ tested β {P} := by
    simp only [synth_apply, Matrix.conjTranspose_sum, ← sum_add_distrib]
    refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
      Submodule.sum_mem _ fun z _ => ?_
    rw [conjTranspose_smul, (projector_positive _).isHermitian.eq, ← add_smul,
      Complex.star_def, Complex.add_conj]
    have he : ((2 * (w u v z).re : ℝ) : ℂ) • projector (vector u v z) =
        (2 * (w u v z).re : ℝ) • projector (vector u v z) := by
      ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he]
    exact PointedCone.smul_mem _ (mul_nonneg (by norm_num) (hw u v z))
      (PointedCone.subset_hull ⟨P,Set.mem_singleton P,_,vector_product P u v z,rfl⟩)
  rw [hh.eq, ← two_smul ℝ] at hd
  exact (PointedCone.smul_mem_iff _ (by norm_num : (0:ℝ) < 2)).mp hd

end
end WBBoundary.Lift.Polar
