import Obstruction

/-!
# Density matrices and the top test

The spectral resolution by unitary columns gives a positive ensemble
at the one-block partition. Conversely every admissible mixture is a
density matrix. Consequently the profile of every density matrix is a
well-formed label.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem unitary_trace (U : unitary (Operator ι)) (j : ι) :
    (projector (fun i => U.val i j)).trace = 1 := by
  rw [projector,trace_vecMulVec,dotProduct]
  have h := congrArg (fun M : Operator ι => M j j) (Unitary.coe_star_mul_self U)
  change (star U.val * U.val) j j = (1 : Operator ι) j j at h
  rw [star_eq_conjTranspose,mul_apply,one_apply_eq] at h
  simpa only [conjTranspose_apply,Pi.star_apply,mul_comm] using h

theorem spectral_sum (U : unitary (Operator ι)) (w : ι → ℝ) :
    ∑ j, w j • projector (fun i => U.val i j) =
      U.val * diagonal (RCLike.ofReal ∘ w) * star U.val := by
  ext i k
  rw [Matrix.sum_apply,mul_apply]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Matrix.smul_apply,Complex.real_smul,projector_entry,mul_diagonal,
    star_eq_conjTranspose,conjTranspose_apply,RCLike.ofReal_eq_complex_ofReal]
  simp only [Function.comp_apply,mul_left_comm,mul_assoc]

variable [Fintype α] [DecidableEq α] {d : α → ℕ} {ρ : Operator (Word d)}

theorem Density.passes_top [Nonempty α] (h : Density ρ) :
    allPartitions α ∈ profile (pure d) ρ := by
  let hρ := h.1.isHermitian
  let U := hρ.eigenvectorUnitary
  refine mem_convexHull_of_exists_fintype hρ.eigenvalues
    (fun j => projector (fun i => U.val i j)) h.1.eigenvalues_nonneg ?_ ?_ ?_
  · apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_one,Complex.ofReal_sum]
    erw [← hρ.trace_eq_sum_eigenvalues]
    exact h.2
  · intro j
    exact ⟨⊤,by simp [allPartitions],_,product_top _,unitary_trace U j,rfl⟩
  · rw [spectral_sum]
    exact (hρ.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

theorem Density.isLabel [Nonempty α] (h : Density ρ) : IsLabel (profile (pure d) ρ) :=
  ⟨⟨_,h.passes_top⟩,upper_profile _ _⟩

theorem density_of_test {T : Downset (Setoid α)}
    (ht : T ∈ profile (pure d) ρ) : Density ρ := by
  have hd : ∀ A ∈ generators (pure d) T, Density A := by
    rintro A ⟨P,_,hP⟩
    exact pure_density P A hP
  obtain ⟨β,inst,_,_,p,w,hp,hw,h1,hs⟩ := rank_ensemble hd ht
  rw [← hs]
  refine ⟨posSemidef_sum _ (fun j _ => (hd _ (hp j)).1.smul (hw j).le),?_⟩
  simp only [trace_sum, trace_smul, fun i => (hd _ (hp i)).2,
    Complex.real_smul,mul_one,← Complex.ofReal_sum,h1,Complex.ofReal_one]

end
end PartitionClasses
