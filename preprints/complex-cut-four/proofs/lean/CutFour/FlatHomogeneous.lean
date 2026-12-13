import CutFour.Flat

/-! # Homogeneous four-variable coordinates

Append the slack exponent to the three inhomogeneous coordinates. This transports
both the forced translated block and the matching rank-four witness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open scoped Matrix ComplexOrder
noncomputable section

abbrev H (m : ℕ) := {p : Fin 4 → ℕ // ∑ i, p i = m}

variable {m : ℕ}

def homogenize (p : Q m) : H m :=
  ⟨Fin.snoc (α := fun _ : Fin 4 ↦ ℕ) p.val (m - ∑ j, p.val j), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact Nat.add_sub_of_le p.property⟩

def dehomogenize (p : H m) : Q m :=
  ⟨fun i ↦ p.val i.castSucc, by
    have h := p.property
    rw [Fin.sum_univ_castSucc] at h
    exact (Nat.le_add_right _ _).trans_eq h⟩

theorem dehomogenize_homogenize (p : Q m) : dehomogenize (homogenize p) = p := by
  apply Subtype.ext
  funext i
  exact Fin.snoc_castSucc (α := fun _ : Fin 4 ↦ ℕ) _ _ i

theorem homogenize_dehomogenize (p : H m) : homogenize (dehomogenize p) = p := by
  have h := p.property
  rw [Fin.sum_univ_castSucc] at h
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [homogenize, dehomogenize, Fin.snoc_last]
    omega
  | cast j => exact Fin.snoc_castSucc (α := fun _ : Fin 4 ↦ ℕ) _ _ j

def homogeneousEquiv (m : ℕ) : Q m ≃ H m :=
  ⟨homogenize, dehomogenize, dehomogenize_homogenize, homogenize_dehomogenize⟩

scoped instance homogeneousFintype (m : ℕ) : Fintype (H m) :=
  Fintype.ofEquiv (Q m) (homogeneousEquiv m)

def homFirst (hm : 2 ≤ m) : Fin 4 → H m := homogenize ∘ first hm

def HomDifference (M : Matrix (H m) (H m) ℂ) : Prop :=
  ∀ p q r s : H m, (∀ i, (p.val i : ℤ) - q.val i = (r.val i : ℤ) - s.val i) →
    M p q = M r s

private theorem to_homogeneous (p q r s : Q m)
    (h : ∀ i, (p.val i : ℤ) - q.val i = (r.val i : ℤ) - s.val i) (j : Fin 4) :
    ((homogenize p).val j : ℤ) - (homogenize q).val j =
      ((homogenize r).val j : ℤ) - (homogenize s).val j := by
  induction j using Fin.lastCases with
  | last =>
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ h i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
    simp only [homogenize, Fin.snoc_last, Int.natCast_sub p.property,
      Int.natCast_sub q.property, Int.natCast_sub r.property, Int.natCast_sub s.property,
      Nat.cast_sum]
    omega
  | cast i =>
    simp only [homogenize, Fin.snoc_castSucc]
    exact h i

theorem homogeneous_rank_ge (hm : 2 ≤ m) {M : Matrix (H m) (H m) ℂ} (hp : M.PosSemidef)
    (hd : HomDifference M) (hx : M.submatrix (homFirst hm) (homFirst hm) = X) :
    4 ≤ M.rank := by
  have hd' : Difference (M.submatrix homogenize homogenize) :=
    fun p q r s h ↦ hd _ _ _ _ (to_homogeneous p q r s h)
  exact (extension_rank_ge hm (hp.submatrix homogenize) hd' hx).trans
    (M.rank_submatrix_le _ _)

theorem least_homogeneous_rank (hm : 2 ≤ m) :
    IsLeast {r : ℕ | ∃ M : Matrix (H m) (H m) ℂ, M.PosSemidef ∧ HomDifference M ∧
      M.submatrix (homFirst hm) (homFirst hm) = X ∧ M.rank = r} 4 := by
  constructor
  · let M := (moments m).submatrix dehomogenize dehomogenize
    refine ⟨M, (moments_psd m).submatrix _, ?_, ?_, ?_⟩
    · intro p q r s h
      exact moments_difference m _ _ _ _ (fun i ↦ h i.castSucc)
    · rw [← moments_first hm]
      ext i j
      simp only [M, Matrix.submatrix_apply, homFirst, Function.comp_apply,
        dehomogenize_homogenize]
    · exact (Matrix.rank_reindex (homogeneousEquiv m) (homogeneousEquiv m)
        (moments m)).trans (moments_rank hm)
  · rintro r ⟨M,hp,hd,hx,rfl⟩
    exact homogeneous_rank_ge hm hp hd hx

end
end CutFlat
