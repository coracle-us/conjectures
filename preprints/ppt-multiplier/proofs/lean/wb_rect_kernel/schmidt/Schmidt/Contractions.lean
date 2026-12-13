import Schmidt.Line
import Rect.Frame

/-!
# Contraction by unnormalized maximally entangled vectors

For vectorized kets the two contraction maps return the projectors
of the actual matrix partial traces. On the line they have one-
dimensional support, or vanish at p = 0.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J]

def capValue (X : Op I) : ℂ := ∑ i, ∑ k, X (i,i) (k,k)

theorem cap_swap [DecidableEq I] (X : Op I) :
    capValue X = (flipOp I * pt X).trace := by
  rw [capValue,Matrix.trace,Fintype.sum_prod_type,flipOp]
  simp only [diag_apply,perm_left,Equiv.prodComm_apply]
  exact sum_comm

theorem cap_pure (M : Sq I) : capValue (pureOp M) = (Complex.normSq M.trace : ℂ) := by
  simp only [capValue,pure_apply,←mul_sum,←sum_mul,map_sum,
    Complex.normSq_eq_conj_mul_self,
    Matrix.trace,diag_apply,Complex.star_def]
  rw [mul_comm]

def reduceA : Op (I × J) →ₗ[ℝ] Op I where
  toFun X := of fun x z => ∑ j, ∑ l, X (join x (j,j)) (join z (l,l))
  map_add' X Y := by ext; simp [sum_add_distrib]
  map_smul' c X := by ext; simp [smul_sum]

def reduceB : Op (I × J) →ₗ[ℝ] Op J where
  toFun X := of fun y w => ∑ i, ∑ k, X (join (i,i) y) (join (k,k) w)
  map_add' X Y := by ext; simp [sum_add_distrib]
  map_smul' c X := by ext; simp [smul_sum]

omit [Fintype I] in
theorem reduceA_apply (X : Op (I × J)) (x z : I × I) :
    reduceA X x z = ∑ j, ∑ l, X (join x (j,j)) (join z (l,l)) := rfl

omit [Fintype J] in
theorem reduceB_apply (X : Op (I × J)) (y w : J × J) :
    reduceB X y w = ∑ i, ∑ k, X (join (i,i) y) (join (k,k) w) := rfl

omit [Fintype I] in
theorem reduceA_box (A : Op I) (B : Op J) : reduceA (box A B) = capValue B • A := by
  ext x z
  simp only [reduceA_apply,box_apply,Matrix.smul_apply,smul_eq_mul,capValue]
  rw [mul_comm _ (A x z),mul_sum]
  simp only [mul_sum]

omit [Fintype J] in
theorem reduceB_box (A : Op I) (B : Op J) : reduceB (box A B) = capValue A • B := by
  ext y w
  simp only [reduceB_apply,box_apply,Matrix.smul_apply,smul_eq_mul,capValue,sum_mul]

variable {a b : ℕ}

theorem reduceA_pure (M : Rect.Bip a b) :
    reduceA (pureOp M) = pureOp (Rect.firstMarginal M) := by
  ext ⟨i,k⟩ ⟨u,s⟩
  simp only [reduceA_apply,join,pure_apply,Rect.firstMarginal,of_apply,star_sum]
  rw [sum_mul]
  simp only [mul_sum]

theorem reduceB_pure (M : Rect.Bip a b) :
    reduceB (pureOp M) = pureOp (Rect.secondMarginal M) := by
  ext ⟨j,l⟩ ⟨v,t⟩
  simp only [reduceB_apply,join,pure_apply,Rect.secondMarginal,of_apply,star_sum]
  rw [sum_mul]
  simp only [mul_sum]

theorem reduceA_line (hb : 2 ≤ b) (p : ℝ) :
    reduceA (line a b p) = ((p:ℂ)*b*(a:ℂ)⁻¹) • pureOp (1 : Sq (Fin a)) := by
  rw [line,map_add,map_smul,map_smul,reduceA_box,reduceA_box,cap_swap,cap_swap,
    Q_swap hb,P_swap hb,Complex.ofReal_zero,Complex.ofReal_natCast,zero_smul,smul_zero,
    zero_add,P,smul_smul,←smul_assoc,Complex.real_smul,mul_assoc]

theorem reduceB_line (ha : 2 ≤ a) (p : ℝ) :
    reduceB (line a b p) = ((p:ℂ)*a*(b:ℂ)⁻¹) • pureOp (1 : Sq (Fin b)) := by
  rw [line,map_add,map_smul,map_smul,reduceB_box,reduceB_box,cap_swap,cap_swap,
    Q_swap ha,P_swap ha,Complex.ofReal_zero,Complex.ofReal_natCast,zero_smul,smul_zero,
    zero_add,P,smul_smul,←smul_assoc,Complex.real_smul,mul_assoc]

end Schmidt
