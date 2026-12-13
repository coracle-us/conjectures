import CutFour.FlatModel
import Mathlib.Tactic.LinearCombination

/-! # Two saturated quadratic forms force the six-row completion

The labels are x, y, z, 1, y/x, z/x. Two successive kernel relations recover
the whole off-diagonal block. In particular x, z, 1, z/x are orthonormal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open CutShort (I Paired)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

private theorem kernel_three {J : Type} [Fintype J] [DecidableEq J]
    {T : Matrix J J ℂ} (hp : T.PosSemidef) (i j k : J) (a b c : ℂ)
    (h : star a * (T i i * a + T i j * b + T i k * c) +
      star b * (T j i * a + T j j * b + T j k * c) +
      star c * (T k i * a + T k j * b + T k k * c) = 0) :
    ∀ p, T p i * a + T p j * b + T p k * c = 0 := by
  let w : J → ℂ := Pi.single i a + Pi.single j b + Pi.single k c
  have hw (p) : (T *ᵥ w) p = T p i * a + T p j * b + T p k * c := by
    simp only [w, Matrix.mulVec, dotProduct_add, dotProduct_single]
  have hs : star w = Pi.single i (star a) + Pi.single j (star b) + Pi.single k (star c) := by
    funext p
    simp [w, Pi.single_apply]
    split_ifs <;> simp
  have hz : star w ⬝ᵥ T *ᵥ w = 0 := by
    rw [hs, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct,
      single_dotProduct, hw, hw, hw]
    exact h
  intro p
  rw [← hw, (hp.dotProduct_mulVec_zero_iff w).mp hz]
  rfl

def Lifts (T : Matrix (I 3) (I 3) ℂ) : Prop :=
  T.PosSemidef ∧ Paired T ∧ T.submatrix pick pick = X

private def A : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 4/5, 0; 4/5, 1, 0; 0, 0, 1]

private def b : Fin 3 → ℂ := ![0, 3/5, 0]

def cross : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -3/5, 0; 3/5, 0, 0; 0, 0, 0]

variable {T : Matrix (I 3) (I 3) ℂ}

private theorem entry (h : Lifts T) (i j : Fin 4) : T (pick i) (pick j) = X i j :=
  congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) h.2.2

private theorem top (h : Lifts T) (i j : Fin 3) : T (false,i) (false,j) = A i j := by
  rw [← pick_castSucc, ← pick_castSucc, entry h]
  fin_cases i <;> fin_cases j <;> rfl

private theorem bot (h : Lifts T) (i j : Fin 3) : T (true,i) (true,j) = A i j := by
  rw [← h.2.1.2.1, top h]

private theorem col (h : Lifts T) (i : Fin 3) : T (false,i) (true,0) = b i := by
  rw [← pick_castSucc, show (true,(0 : Fin 3)) = pick 3 from rfl, entry h]
  fin_cases i <;> rfl

private theorem row (h : Lifts T) (i : Fin 3) : T (true,0) (false,i) = b i := by
  rw [← pick_castSucc, show (true,(0 : Fin 3)) = pick 3 from rfl, entry h]
  fin_cases i <;> rfl

private theorem diag (h : Lifts T) (i : Fin 3) : T (false,i) (true,i) = 0 := by
  rw [h.2.1.2.2 i 0, col h]
  rfl

private theorem diag' (h : Lifts T) (i : Fin 3) : T (true,i) (false,i) = 0 := by
  rw [← h.1.isHermitian.apply, diag h, star_zero]

private theorem first_kernel (h : Lifts T) (p : I 3) :
    T p (false,0) * (-4) + T p (false,1) * 5 + T p (true,0) * (-3) = 0 := by
  apply kernel_three h.1
  norm_num [top h, bot h, row h, col h, A, b, Complex.star_def, Complex.conj_ofNat]

private theorem ux (h : Lifts T) : T (true,1) (false,0) = -3/5 := by
  have q := first_kernel h (true,1)
  rw [diag' h, bot h] at q
  rw [show A 1 0 = 4/5 from rfl] at q
  linear_combination (-1/4 : ℂ) * q

private theorem xu (h : Lifts T) : T (false,0) (true,1) = -3/5 := by
  rw [← h.1.isHermitian.apply, ux h]
  norm_num [Complex.star_def, Complex.conj_ofNat]

private theorem second_kernel (h : Lifts T) (p : I 3) :
    T p (false,0) * 3 + T p (true,0) * (-4) + T p (true,1) * 5 = 0 := by
  apply kernel_three h.1
  norm_num [top h, bot h, row h, col h, ux h, xu h, A, b, Complex.star_def,
    Complex.conj_ofNat]

private theorem vx (h : Lifts T) : T (true,2) (false,0) = 0 := by
  have q := second_kernel h (true,2)
  rw [bot h, bot h] at q
  change _ * 3 + 0 * (-4) + 0 * 5 = 0 at q
  linear_combination (1/3 : ℂ) * q

private theorem vy (h : Lifts T) : T (true,2) (false,1) = 0 := by
  have q := first_kernel h (true,2)
  rw [vx h, bot h] at q
  change 0 * (-4) + _ * 5 + 0 * (-3) = 0 at q
  linear_combination (1/5 : ℂ) * q

private theorem zu (h : Lifts T) : T (false,2) (true,1) = 0 := by
  have q := second_kernel h (false,2)
  rw [top h, col h] at q
  change 0 * 3 + 0 * (-4) + _ * 5 = 0 at q
  linear_combination (1/5 : ℂ) * q

theorem forced_cross (h : Lifts T) (i j : Fin 3) : T (false,i) (true,j) = cross i j := by
  fin_cases i <;> fin_cases j
  · exact diag h 0
  · exact xu h
  · exact (h.1.isHermitian.apply _ _).symm.trans ((congrArg star (vx h)).trans (star_zero ℂ))
  · exact col h 1
  · exact diag h 1
  · exact (h.1.isHermitian.apply _ _).symm.trans ((congrArg star (vy h)).trans (star_zero ℂ))
  · exact col h 2
  · exact zu h
  · exact diag h 2

private theorem forced_cross' (h : Lifts T) (i j : Fin 3) :
    T (true,i) (false,j) = star (cross j i) := by
  rw [← h.1.isHermitian.apply, forced_cross h]

theorem unique {S : Matrix (I 3) (I 3) ℂ} (h : Lifts T) (g : Lifts S) : T = S := by
  ext ⟨a,i⟩ ⟨c,j⟩
  cases a <;> cases c <;>
    simp only [top h, top g, bot h, bot g, forced_cross h, forced_cross g,
      forced_cross' h, forced_cross' g]

def free : Fin 4 → I 3 := ![(false,0), (false,2), (true,0), (true,2)]

theorem identity_block (h : Lifts T) : T.submatrix free free = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [free, top h, bot h, forced_cross h, forced_cross' h,
      cross, A, Matrix.cons_val]

theorem lift_rank_ge (hp : T.PosSemidef) (ht : Paired T) (hx : T.submatrix pick pick = X) :
    4 ≤ T.rank := rank_of_identity T free (identity_block ⟨hp,ht,hx⟩)

end
end CutFlat
