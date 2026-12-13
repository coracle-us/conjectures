import CutFour.DisksCriterion

/-! # The cases of a zero pivot

The two incident off-diagonals must vanish. Any common pair allowed by the
other triple can then be augmented by a zero row and column.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

private theorem zero_row {a b c : ℝ} {u v z : ℂ} (hc : c = 0)
    (hu : 0 ≤ a*c - ‖u‖ ^ 2) (hv : 0 ≤ c*b - ‖v‖ ^ 2) (hp : (two a b z).PosSemidef) :
    (triple a b c u v z).PosSemidef := by
  subst c
  have he : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  have hf : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  subst u v
  let P : Matrix (Fin 2) (Fin 3) ℂ := !![1,0,0;0,1,0]
  have hm : triple a b 0 0 0 z = Pᴴ * two a b z * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P,triple,two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  rw [hm]
  exact hp.conjTranspose_mul_mul_same _

private theorem one_triple {a b c : ℝ} {u v : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hu : 0 ≤ a*c - ‖u‖ ^ 2) (hv : 0 ≤ c*b - ‖v‖ ^ 2) :
    ∃ z, (triple a b c u v z).PosSemidef ∧ (two a b z).PosSemidef := by
  have hz : ∃ z, (triple a b c u v z).PosSemidef := by
    rcases hc.eq_or_lt with h | h
    · exact ⟨0,zero_row h.symm hu hv ((two_iff a b 0).mpr
        ⟨ha,hb,by simpa using mul_nonneg ha hb⟩)⟩
    · exact ⟨u*v/c,(disk h hu hv _).mpr (by rw [sub_self,norm_zero]; positivity)⟩
  obtain ⟨z,hz⟩ := hz
  have hm : two a b z = (triple a b c u v z).submatrix ![0,1] ![0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨z,hz,hm.symm ▸ hz.submatrix ![0,1]⟩

theorem degenerate {C : Out} (hp : C.PosSemidef) (hc : ∀ i, C i i = 1)
    (hd : B C = 0 ∨ D₀ C = 0) : ∃ D, Completes C D := by
  obtain ⟨ha,he,hb,hd₀⟩ := diagonal_nonneg hp hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := minors_nonneg hp hc
  rw [exists_cycle hp.isHermitian]
  rcases hd with h | h
  · obtain ⟨z,hz,hp⟩ := one_triple ha he hd₀ h₃ h₄
    exact ⟨z,(cycle_iff _ z).mpr ⟨zero_row h h₁ h₂ hp,hz⟩⟩
  · obtain ⟨z,hz,hp⟩ := one_triple ha he hb h₁ h₂
    exact ⟨z,(cycle_iff _ z).mpr ⟨hz,zero_row h h₃ h₄ hp⟩⟩

end
end CutDisks
