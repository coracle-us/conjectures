import BellLetter

/-! # Finite axis words as signed basis quaternions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

abbrev Word (n : ℕ) := Fin n → Fin 3

def index : {n : ℕ} → Word n → Fin 4
  | 0, _ => 0
  | _+1, w => step (w 0) (index (Fin.tail w))

def wordSign : {n : ℕ} → Word n → ℝ
  | 0, _ => 1
  | _+1, w => letterSign (w 0) (index (Fin.tail w)) * wordSign (Fin.tail w)

def wordCoord {n : ℕ} (w : Word n) : Coord :=
  (List.ofFn (fun i => basis (w i).succ)).foldr QProduct (basis 0)

theorem index_cons {n : ℕ} (a : Fin 3) (w : Word n) :
    index (Fin.cons a w : Word (n+1)) = step a (index w) := by
  rw [index,Fin.cons_zero,Fin.tail_cons]

theorem word_units {n : ℕ} (w : Word n) : wordSign w = 1 ∨ wordSign w = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [wordSign]
    rcases letter_units (w 0) (index (Fin.tail w)) with h|h <;>
      rcases ih (Fin.tail w) with he|he <;> simp [h,he]

theorem word_step {n : ℕ} (w : Word (n+1)) :
    wordCoord w = QProduct (basis (w 0).succ) (wordCoord (Fin.tail w)) := by
  rw [wordCoord,List.ofFn_succ,List.foldr_cons]
  rfl

theorem word_coord {n : ℕ} (w : Word n) : wordCoord w = wordSign w • basis (index w) := by
  induction n with
  | zero => simp [wordCoord,wordSign,index]
  | succ n ih => rw [word_step,ih,QProduct_step,wordSign,index]

theorem word_unit {n : ℕ} (w : Word n) : UnitCoord (wordCoord w) := by
  induction n with
  | zero => simpa [wordCoord] using basis_unit 0
  | succ n ih =>
    rw [word_step]
    exact unit_QProduct (basis_unit _) (ih _)

theorem word_product {n : ℕ} (w : Word n) :
    (List.ofFn (fun i => Complex.I • sigma (w i))).prod = U (wordCoord w) := by
  induction n with
  | zero => simp [wordCoord,U_zero]
  | succ n ih =>
    rw [word_step,← U_mul,U_succ,List.ofFn_succ,List.prod_cons,← ih (Fin.tail w)]
    rfl

theorem signed_product {n : ℕ} (w : Word n) :
    (List.ofFn (fun i => Complex.I • sigma (w i))).prod =
      (wordSign w:ℂ) • U (basis (index w)) := by
  rw [word_product,word_coord,U_scale]

theorem word_certified {g h : ℕ} (v : Word g) (w : Word h) {z : ℝ} (hz : 0 < z) :
    candidate (index v) (index w) z (B (wordCoord v) (wordCoord w))
      (delta (wordCoord v) (wordCoord w)) = A (index v) (index w) z ∧
    Certified (B (wordCoord v) (wordCoord w)) (C (wordCoord v) (wordCoord w))
      (A (index v) (index w) z) (pValue (index v) (index w) z)
      (qValue (index v) (index w) z) (payout (index v) (index w)) := by
  rw [word_coord v,word_coord w]
  exact signed _ _ (word_units v) (word_units w) hz

end Bell

#print axioms Bell.index_cons
#print axioms Bell.word_units
#print axioms Bell.word_step
#print axioms Bell.word_coord
#print axioms Bell.word_unit
#print axioms Bell.word_product
#print axioms Bell.signed_product
#print axioms Bell.word_certified
