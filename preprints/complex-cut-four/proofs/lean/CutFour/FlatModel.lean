import CutFour.ShortSets
import Mathlib.Tactic.FinCases

/-! # A rank-three phase correlation on four coordinates

The coordinate order is x, y, z, 1. The four atoms have x = ±i, z = ±1 independently
and y = (3 + 4x) / 5. The compression of a paired lift uses the same order.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open CutShort (I ordinaryAtoms)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

def pick : Fin 4 → I 3 := ![(false,0), (false,1), (false,2), (true,0)]

theorem pick_castSucc (i : Fin 3) : pick i.castSucc = (false,i) := by
  fin_cases i <;> rfl

def X : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 4/5, 0, 0; 4/5, 1, 0, 3/5; 0, 0, 1, 0; 0, 3/5, 0, 1]

private def F : Matrix (Fin 4) (Fin 3) ℂ :=
  !![1, 0, 0; 4/5, 0, 3/5; 0, 1, 0; 0, 0, 1]

set_option maxHeartbeats 800000 in
private theorem factor : X = F * Fᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [X, F, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofNat]

theorem X_psd : X.PosSemidef := by
  rw [factor]
  exact Matrix.posSemidef_self_mul_conjTranspose F

theorem X_diag (i : Fin 4) : X i i = 1 := by
  fin_cases i <;> rfl

theorem rank_of_identity {J : Type} [Fintype J] {n : ℕ} (T : Matrix J J ℂ)
    (f : Fin n → J) (h : T.submatrix f f = 1) : n ≤ T.rank := by
  have hr := T.rank_submatrix_le f f
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

theorem X_rank : X.rank = 3 := by
  apply le_antisymm
  · rw [factor, Matrix.rank_self_mul_conjTranspose]
    exact F.rank_le_width
  · apply rank_of_identity X ![0,2,3]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

def atom (k : Fin 4) : Fin 4 → ℂ :=
  let x := ![Complex.I, Complex.I, -Complex.I, -Complex.I] k
  let z : ℂ := ![1,-1,1,-1] k
  ![x, (3 + 4 * x) / 5, z, 1]

def Represents {K : Type} [Fintype K] (w : K → ℝ) (v : K → Fin 4 → ℂ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧ (∀ k i, ‖v k i‖ = 1) ∧
    (∑ k, w k • Matrix.vecMulVec (v k) (star (v k))) = X

private theorem norm_formula (x : ℂ) (h : (x.re * x.re + x.im * x.im) = 1) : ‖x‖ = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg x]

set_option maxHeartbeats 800000 in
theorem atom_unit (k i : Fin 4) : ‖atom k i‖ = 1 := by
  apply norm_formula
  fin_cases k <;> fin_cases i <;> norm_num [atom]

set_option maxHeartbeats 800000 in
theorem average : (∑ k, (1/4 : ℝ) • Matrix.vecMulVec (atom k) (star (atom k))) = X := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.real_smul, Fin.sum_univ_succ, atom, Matrix.cons_val_zero, Matrix.cons_val_succ]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [X, Complex.conj_ofNat]

theorem four_atoms : Represents (fun _ : Fin 4 ↦ 1/4) atom := by
  exact ⟨by intro k; norm_num, by norm_num, atom_unit, average⟩

theorem X_hull : X ∈ convexHull ℝ (ordinaryAtoms 4) := by
  exact mem_convexHull_of_exists_fintype (fun _ : Fin 4 ↦ (1/4 : ℝ))
    (fun k ↦ Matrix.vecMulVec (atom k) (star (atom k))) four_atoms.1 four_atoms.2.1
    (fun k ↦ ⟨atom k, atom_unit k, rfl⟩) average

end
end CutFlat
