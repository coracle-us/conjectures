import Multiplier.Cone

/-! Parallel products of bipartite maps in Alice-Bob order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped Kronecker ComplexOrder

abbrev Joint (A B C D : Type) := Matrix (C × D) (A × B) ℂ

variable {A B C D E G K L R S T U : Type}

def par (X : Joint A B C D) (Y : Joint K L R S) :
    Joint (A × K) (B × L) (C × R) (D × S) :=
  (X ⊗ₖ Y).submatrix (Equiv.prodProdProdComm C R D S) (Equiv.prodProdProdComm A K B L)

theorem par_apply (X : Joint A B C D) (Y : Joint K L R S)
    (i : C) (j : D) (k : R) (l : S) (x : A) (y : B) (z : K) (w : L) :
    par X Y ((i,k),(j,l)) ((x,z),(y,w)) = X (i,j) (x,y) * Y (k,l) (z,w) := rfl

theorem par_adjoint (X : Joint A B C D) (Y : Joint K L R S) :
    (par X Y)ᴴ = par Xᴴ Yᴴ := by
  rw [par,conjTranspose_submatrix,conjTranspose_kronecker,par]

theorem par_mul [Fintype C] [Fintype D] [Fintype R] [Fintype S]
    (X : Joint C D E G) (U' : Joint A B C D) (Y : Joint R S T U) (V : Joint K L R S) :
    par X Y * par U' V = par (X * U') (Y * V) := by
  rw [par,par,par,submatrix_mul_equiv,mul_kronecker_mul]

theorem par_one [DecidableEq A] [DecidableEq B] [DecidableEq K] [DecidableEq L] :
    par (1 : Op A B) (1 : Op K L) = 1 := by
  rw [par,one_kronecker_one,submatrix_one_equiv]

theorem par_add_left (X X' : Op A B) (Y : Op K L) :
    par (X+X') Y = par X Y + par X' Y := by
  rw [par,add_kronecker,submatrix_add]
  rfl

theorem par_add_right (X : Op A B) (Y Y' : Op K L) :
    par X (Y+Y') = par X Y + par X Y' := by
  rw [par,kronecker_add,submatrix_add]
  rfl

theorem par_scale_left (c : ℝ) (X : Op A B) (Y : Op K L) :
    par (c • X) Y = c • par X Y := by
  rw [par,smul_kronecker,submatrix_smul]
  rfl

theorem par_scale_right (c : ℝ) (X : Op A B) (Y : Op K L) :
    par X (c • Y) = c • par X Y := by
  rw [par,kronecker_smul,submatrix_smul]
  rfl

theorem par_pure (M : Ket A B) (N : Ket K L) :
    par (pureOp M) (pureOp N) = pureOp (M ⊗ₖ N) := by
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩
  simp only [par_apply,pure_apply,kroneckerMap_apply,star_mul']
  ring

theorem par_local (C' : Ket C A) (D' : Ket D B) (R' : Ket R K) (S' : Ket S L) :
    par (C' ⊗ₖ D') (R' ⊗ₖ S') = (C' ⊗ₖ R') ⊗ₖ (D' ⊗ₖ S') := by
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩
  simp only [par_apply,kroneckerMap_apply]
  ring

theorem par_pt (X : Op A B) (Y : Op K L) : pt (par X Y) = par (pt X) (pt Y) := rfl

variable [Fintype A] [Fintype B] [Fintype K] [Fintype L]
variable {r s : ℕ} {X : Op A B} {Y : Op K L}

theorem par_trace (X : Op A B) (Y : Op K L) : (par X Y).trace = X.trace * Y.trace := by
  rw [←trace_kronecker]
  exact (Equiv.prodProdProdComm A K B L).sum_comp (X ⊗ₖ Y).diag

theorem par_positive (hx : X.PosSemidef) (hy : Y.PosSemidef) : (par X Y).PosSemidef :=
  (hx.kronecker hy).submatrix _

theorem State.par (hx : State X) (hy : State Y) : State (par X Y) :=
  ⟨par_positive hx.1 hy.1,by rw [par_trace,hx.2,hy.2,one_mul]⟩

theorem PPT.par (hx : PPT X) (hy : PPT Y) : PPT (par X Y) :=
  ⟨hx.1.par hy.1,par_positive hx.2 hy.2⟩

theorem Bound.par (hx : Bound r X) (hy : Bound s Y) : Bound (r*s) (par X Y) := by
  induction hx with
  | ket M hr =>
    induction hy with
    | ket N hs =>
      rw [par_pure]
      exact .ket _ (by rw [rank_kronecker]; exact Nat.mul_le_mul hr hs)
    | add _ _ u v => rw [par_add_right]; exact .add u v
    | scale hc _ u => rw [par_scale_right]; exact .scale hc u
  | add _ _ u v => rw [par_add_left]; exact .add u v
  | scale hc _ u => rw [par_scale_left]; exact .scale hc u

theorem PPT.pt (hx : PPT X) : PPT (pt X) := ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩

end Multiplier
