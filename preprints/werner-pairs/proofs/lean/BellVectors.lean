import BellArc

/-! # Products of arbitrary Pauli directions and their coordinate expansions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

abbrev Vec := Fin 3 → ℝ

def direction (v : Vec) : Coord := Fin.cases 0 v

def spin (v : Vec) : Small := ∑ a, (v a:ℂ) • sigma a

theorem direction_U (v : Vec) : U (direction v) = Complex.I • spin v := by
  simp [U,direction,spin]

theorem direction_unit {v : Vec} (h : ∑ a, (v a)^2 = 1) : UnitCoord (direction v) := by
  rw [UnitCoord,normSq,Fin.sum_univ_succ]
  simpa [direction] using h

theorem direction_sum (v : Vec) :
    U (direction v) = ∑ a : Fin 3, v a • U (basis a.succ) := by
  rw [direction_U,spin,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [U_succ]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  ring

variable {n : ℕ}

def arcCoord (v : Fin n → Vec) : Coord :=
  (List.ofFn (fun i => direction (v i))).foldr QProduct (basis 0)

def monomial (v : Fin n → Vec) (w : Word n) : ℝ := ∏ i, v i (w i)

theorem arcCoord_step (v : Fin (n+1) → Vec) :
    arcCoord v = QProduct (direction (v 0)) (arcCoord (Fin.tail v)) := by
  rw [arcCoord,List.ofFn_succ,List.foldr_cons]
  rfl

theorem arcCoord_product (v : Fin n → Vec) :
    U (arcCoord v) = (List.ofFn (fun i => Complex.I • spin (v i))).prod := by
  induction n with
  | zero => simp [arcCoord,U_zero]
  | succ n ih =>
    rw [arcCoord_step,← U_mul,direction_U,List.ofFn_succ,List.prod_cons,ih]
    rfl

theorem arcCoord_unit {v : Fin n → Vec} (h : ∀ i, ∑ a, (v i a)^2 = 1) :
    UnitCoord (arcCoord v) := by
  induction n with
  | zero => simpa [arcCoord] using basis_unit 0
  | succ n ih =>
    rw [arcCoord_step]
    exact unit_QProduct (direction_unit (h 0)) (ih (fun i => h i.succ))

theorem monomial_cons (v : Fin (n+1) → Vec) (a : Fin 3) (w : Word n) :
    monomial v (Fin.cons a w) = v 0 a * monomial (Fin.tail v) w := by
  rw [monomial,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

theorem wordCoord_cons (a : Fin 3) (w : Word n) :
    wordCoord (Fin.cons a w : Word (n+1)) = QProduct (basis a.succ) (wordCoord w) := by
  rw [word_step,Fin.cons_zero,Fin.tail_cons]

theorem arcCoord_eval (v : Fin n → Vec) :
    U (arcCoord v) = ∑ w : Word n, monomial v w • U (wordCoord w) := by
  induction n with
  | zero => simp [arcCoord,wordCoord,monomial]
  | succ n ih =>
    rw [arcCoord_step,← U_mul,direction_sum,ih,sum_cons,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [monomial_cons,wordCoord_cons,← U_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

end Bell

#print axioms Bell.direction_U
#print axioms Bell.direction_unit
#print axioms Bell.direction_sum
#print axioms Bell.arcCoord_step
#print axioms Bell.arcCoord_product
#print axioms Bell.arcCoord_unit
#print axioms Bell.monomial_cons
#print axioms Bell.wordCoord_cons
#print axioms Bell.arcCoord_eval
