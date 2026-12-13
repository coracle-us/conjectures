import CutFour.ShortExtreme
import CutFour.ShortCompact

/-! # Compact correlation and paired phase hulls -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

private theorem compact_phases (n : ℕ) :
    IsCompact {u : Fin n → ℂ | ∀ i, ‖u i‖ = 1} := by
  have he : {u : Fin n → ℂ | ∀ i, ‖u i‖ = 1} =
      Set.univ.pi (fun _ ↦ Metric.sphere (0 : ℂ) 1) := by
    ext u
    simp [Set.mem_pi]
  rw [he]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere _ _

theorem ordinaryAtoms_compact (n : ℕ) : IsCompact (ordinaryAtoms n) := by
  let f (u : Fin n → ℂ) := Matrix.vecMulVec u (star u)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    simp only [f, Matrix.vecMulVec_apply, Pi.star_apply]
    fun_prop
  have he : ordinaryAtoms n = f '' {u : Fin n → ℂ | ∀ i, ‖u i‖ = 1} := by
    ext M
    exact ⟨fun ⟨u,hu,h⟩ ↦ ⟨u,hu,h.symm⟩, fun ⟨u,hu,h⟩ ↦ ⟨u,hu,h.symm⟩⟩
  rw [he]
  exact (compact_phases n).image hf

theorem atoms_compact (n : ℕ) : IsCompact (atoms n) := by
  let f (p : ℂ × (Fin n → ℂ)) := Matrix.vecMulVec (phase p.1 p.2) (star (phase p.1 p.2))
  have hf : Continuous f := by
    apply continuous_matrix
    rintro ⟨i,u⟩ ⟨j,v⟩
    cases i <;> cases j <;> simp [f, Matrix.vecMulVec_apply, phase] <;> fun_prop
  have hs : IsCompact {s : ℂ | ‖s‖ = 1} := by
    simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
  have he : atoms n = f '' ({s : ℂ | ‖s‖ = 1} ×ˢ {u : Fin n → ℂ | ∀ i, ‖u i‖ = 1}) := by
    ext M
    exact ⟨fun ⟨s,u,h₁,h₂,h⟩ ↦ ⟨(s,u),⟨h₁,h₂⟩,h.symm⟩,
      fun ⟨⟨s,u⟩,⟨h₁,h₂⟩,h⟩ ↦ ⟨s,u,h₁,h₂,h.symm⟩⟩
  rw [he]
  exact (hs.prod (compact_phases n)).image hf

theorem paired_compact (n : ℕ) :
    IsCompact {M : Matrix (I n) (I n) ℂ | M.PosSemidef ∧ Paired M} := by
  have h₁ : IsClosed {M : Gram (I n) | ∀ i j, M (false,i) (false,j) = M (true,i) (true,j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
  have h₂ : IsClosed {M : Gram (I n) | ∀ i j, M (false,i) (true,i) = M (false,j) (true,j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
  have h := (correlation_compact (I n)).inter_right (h₁.inter h₂)
  convert h using 1
  ext M
  simp only [Paired, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

theorem paired_convex (n : ℕ) :
    Convex ℝ {M : Matrix (I n) (I n) ℂ | M.PosSemidef ∧ Paired M} := by
  intro X hX Y hY a b ha hb hab
  have h := convex_elliptope (I n) ⟨hX.1,hX.2.1⟩ ⟨hY.1,hY.2.1⟩ ha hb hab
  refine ⟨h.1, h.2, ?_, ?_⟩
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, hX.2.2.1 i j, hY.2.2.1 i j]
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, hX.2.2.2 i j, hY.2.2.2 i j]

end
end CutShort
