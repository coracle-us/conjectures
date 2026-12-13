import Schmidt.Covariance
import Schmidt.Commutant

/-!
# Pair operators in party order

The row and column indices group the sites within each party. The box
operation reorders the Kronecker product of the two pair operators.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped Kronecker

variable {I J : Type}

def join (x : I × I) (y : J × J) : (I × J) × (I × J) := ((x.1,y.1),(x.2,y.2))

def box (A : Op I) (B : Op J) : Op (I × J) :=
  (A ⊗ₖ B).submatrix (Equiv.prodProdProdComm I J I J) (Equiv.prodProdProdComm I J I J)

theorem box_apply (A : Op I) (B : Op J) (x z : I × I) (y w : J × J) :
    box A B (join x y) (join z w) = A x z * B y w := rfl

theorem box_entry (A : Op I) (B : Op J) (i k u s : I) (j l v t : J) :
    box A B ((i,j),(k,l)) ((u,v),(s,t)) = A (i,k) (u,s) * B (j,l) (v,t) := rfl

theorem join_ext {X Y : Op (I × J)}
    (h : ∀ x z : I × I, ∀ y w : J × J, X (join x y) (join z w) = Y (join x y) (join z w)) :
    X = Y := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨u,v⟩,⟨s,t⟩⟩
  exact h (i,k) (u,s) (j,l) (v,t)

theorem pt_box (A : Op I) (B : Op J) : pt (box A B) = box (pt A) (pt B) := rfl

theorem box_one [DecidableEq I] [DecidableEq J] :
    box (1 : Op I) (1 : Op J) = 1 := by
  rw [box,one_kronecker_one,submatrix_one_equiv]

theorem box_adjoint (A : Op I) (B : Op J) : (box A B)ᴴ = box Aᴴ Bᴴ := by
  rw [box,conjTranspose_submatrix,conjTranspose_kronecker,box]

theorem box_left_add (A A' : Op I) (B : Op J) :
    box (A+A') B = box A B + box A' B := by
  rw [box,add_kronecker,submatrix_add]
  rfl

theorem box_right_add (A : Op I) (B B' : Op J) :
    box A (B+B') = box A B + box A B' := by
  rw [box,kronecker_add,submatrix_add]
  rfl

theorem box_left_scale (c : ℂ) (A : Op I) (B : Op J) :
    box (c • A) B = c • box A B := by
  rw [box,smul_kronecker,submatrix_smul]
  rfl

theorem box_right_scale (c : ℂ) (A : Op I) (B : Op J) :
    box A (c • B) = c • box A B := by
  rw [box,kronecker_smul,submatrix_smul]
  rfl

theorem localW_box (U : Sq I) (V : Sq J) :
    localW U V = box (U ⊗ₖ U) (V ⊗ₖ V) := by
  apply join_ext
  intro x z y w
  rw [box_apply]
  simp only [localW,join,kroneckerMap_apply]
  ring

variable [Fintype I] [Fintype J]

theorem sum_join (f : (I × J) × (I × J) → ℂ) :
    ∑ x, f x = ∑ x : I × I, ∑ y : J × J, f (join x y) := by
  have h := (Equiv.prodProdProdComm I I J J).sum_comp f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

theorem box_trace (A : Op I) (B : Op J) : (box A B).trace = A.trace * B.trace := by
  unfold Matrix.trace
  rw [sum_join]
  simp only [diag_apply,box_apply,sum_mul,mul_sum]
  exact sum_comm

theorem box_mul (A A' : Op I) (B B' : Op J) :
    box A B * box A' B' = box (A*A') (B*B') := by
  rw [box,box,box,submatrix_mul_equiv,mul_kronecker_mul]

variable [DecidableEq I] [DecidableEq J]

theorem PairInv.box {A : Op I} {B : Op J} (h : PairInv A) (g : PairInv B) :
    Werner (Schmidt.box A B) := by
  intro U V hu hv
  rw [localW_box,box_mul,box_mul,h U hu,g V hv]

def swapA (I J : Type) [DecidableEq I] [DecidableEq J] : Op (I × J) :=
  box (flipOp I) (1 : Op J)

def swapB (I J : Type) [DecidableEq I] [DecidableEq J] : Op (I × J) :=
  box (1 : Op I) (flipOp J)

def swapAB (I J : Type) [DecidableEq I] [DecidableEq J] : Op (I × J) :=
  box (flipOp I) (flipOp J)

end Schmidt
