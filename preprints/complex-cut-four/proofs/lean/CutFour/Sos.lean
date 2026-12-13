import CutFour.Witness

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour


theorem trace_squares (W : Big) (v : J → ℂ) :
    (Wᴴ * W * atom v).trace.re = ∑ i, ‖(W *ᵥ v) i‖ ^ 2 := by
  have h : (Wᴴ * W * atom v).trace = star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
    rw [atom, Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm,
      ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  rw [h,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The minimum of every four-variable Hermitian objective admits a
six-monomial Hermitian sum of squares certificate with a sparse Gram matrix. -/
theorem minimum_sos (f : Out →ₗ[ℝ] ℝ) :
    ∃ A ∈ ordinaryAtoms 4, ∃ W : Big, Sparse (Wᴴ * W) ∧
      ∀ (s : ℂ) (u : N → ℂ), ‖s‖ = 1 → (∀ i, ‖u i‖ = 1) →
        f (atom (phase s u ∘ pick)) - f A = ∑ i, ‖(W *ᵥ phase s u) i‖ ^ 2 := by
  have he : Set.Nonempty feasible :=
    ⟨atom (phase 1 (fun _ => 1)),atom_psd _,atom_paired (norm_one) (fun _ => norm_one)⟩
  obtain ⟨X,hX,hmin⟩ := (paired_compact 3).exists_isMinOn he
    (f := f.comp project) (LinearMap.continuous_of_finiteDimensional _).continuousOn
  have h : Least f X := fun _ ha hb => hmin ⟨ha,hb⟩
  obtain ⟨A,hA,ha⟩ := optimal_atom f hX.1 hX.2 h
  obtain ⟨Z,hz,hs,_,ho⟩ := dual f hX.1 hX.2 h
  obtain ⟨W,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.nonneg
  refine ⟨A,hA,W,hs,?_⟩
  intro s u ha' hu
  have ht := atom_paired ha' hu
  specialize ho _ (shape_of (atom_psd _) ht)
  rw [mass_one ht,mul_one,Matrix.star_eq_conjTranspose,trace_squares] at ho
  rw [ha]
  exact ho

/-- Nonnegativity on all phase vectors is equivalent to a nonnegative
constant plus squared moduli of linear forms on the common six labels. -/
theorem nonnegative_iff_sos (f : Out →ₗ[ℝ] ℝ) :
    (∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) → 0 ≤ f (atom x)) ↔
    ∃ a : ℝ, 0 ≤ a ∧ ∃ W : Big, Sparse (Wᴴ * W) ∧
      ∀ (s : ℂ) (u : N → ℂ), ‖s‖ = 1 → (∀ i, ‖u i‖ = 1) →
        f (atom (phase s u ∘ pick)) = a + ∑ i, ‖(W *ᵥ phase s u) i‖ ^ 2 := by
  constructor
  · intro h
    obtain ⟨_,⟨x,hx,rfl⟩,W,hs,he⟩ := minimum_sos f
    refine ⟨_,h x hx,W,hs,?_⟩
    intro s u hs' hu
    rw [← he s u hs' hu]
    exact (add_sub_cancel _ _).symm
  · rintro ⟨a,ha,W,_,he⟩ x hx
    obtain ⟨s,u,hs,hu,rfl⟩ := completes hx
    rw [he s u hs hu]
    exact add_nonneg ha (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end CutFour
