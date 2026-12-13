import CutFour.ExampleModel

/-! Four independent coordinate rows reduce a supported feasible lift to four complex parameters. -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

def coord : Fin 4 → I 3 := ![(false,0),(false,1),(true,0),(true,1)]

def B : Matrix (Fin 4) (I 3) ℂ := Matrix.of fun i ↦ Pi.single (coord i) 1

theorem A_coord (i j : Fin 4) : A (coord i) j = (1 : Four) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [A, H, coord, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Complex.real_smul]

theorem BA : B * A = 1 := by
  ext i j : 1
  change Pi.single (coord i) (1 : ℂ) ⬝ᵥ A.col j = _
  rw [single_dotProduct, one_mul, Matrix.col_apply, A_coord]

theorem coord_entry (X : Four) (i j : Fin 4) :
    (A * X * Aᴴ) (coord i) (coord j) = X i j := by
  simp [Matrix.mul_apply, A_coord, Matrix.one_apply]

def form (x y z w : ℂ) : Four :=
  !![1,x,y,z; conj x,1,w,y; conj y,conj w,1,x; conj z,conj y,conj x,1]

theorem form_zero : form 0 0 0 0 = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [form, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The four ordinary diagonals and the two repeated off-diagonal
entries determine the displayed Hermitian form. -/
theorem supported_form (X : Four) (hh : X.IsHermitian) (hp : Paired (A * X * Aᴴ)) :
    X = form (X 0 1) (X 0 2) (X 0 3) (X 1 2) := by
  have hd (i : Fin 4) : X i i = 1 := (coord_entry X i i).symm.trans (hp.1 (coord i))
  have hx : X 2 3 = X 0 1 := (coord_entry X 2 3).symm.trans
    ((hp.2.1 0 1).symm.trans (coord_entry X 0 1))
  have hy : X 1 3 = X 0 2 := (coord_entry X 1 3).symm.trans
    ((hp.2.2 1 0).trans (coord_entry X 0 2))
  have hs (i j : Fin 4) : X i j = conj (X j i) := (hh.apply i j).symm
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [form, Matrix.cons_val_two, Matrix.cons_val_three, hx, hy, hd] <;>
    rw [hs] <;> simp only [hx, hy]

end
end CutExample
