import BellPhase

/-! # All-singleton Pauli coefficients and their uniform multilinear bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {n : ℕ}

def pauliProduct (w : Word n) : Small := (List.ofFn (fun i => sigma (w i))).prod

def s (w : Word n) : ℝ := epsilon n * wordCoord w 0

theorem U_word (w : Word n) : U (wordCoord w) = Complex.I^n • pauliProduct w := by
  rw [← word_product,pauliProduct,phase_product (fun i => sigma (w i))]

theorem s_trace (w : Word n) : (s w:ℂ) = (pauliProduct w).trace / (2*eta n) := by
  rw [← phase_div,← smul_eq_mul (Complex.I^n),← trace_smul,← U_word,U_trace,s,Complex.ofReal_mul]
  ring

theorem s_support (w : Word n) :
    s w = if index w = 0 then epsilon n * wordSign w else 0 := by
  rw [s,word_coord]
  by_cases h : index w = 0
  · simp [basis,h]
  · simp [basis,h,Ne.symm h]

theorem s_sq (w : Word n) : (s w)^2 = if index w = 0 then 1 else 0 := by
  rw [s_support]
  rcases epsilon_sign n with he|he <;> rcases word_units w with hw|hw <;>
    simp [he,hw,ite_pow]

theorem s_abs (w : Word n) : |s w| = if index w = 0 then 1 else 0 := by
  rw [s_support]
  split
  · rcases epsilon_sign n with he|he <;> rcases word_units w with hw|hw <;> simp [he,hw]
  · exact abs_zero

theorem s_sum_sq (n : ℕ) : ∑ w : Word n, (s w)^2 = (N n:ℝ) := by
  simp only [s_sq,sum_boole,index_count,ite_true]

theorem s_sum_abs (n : ℕ) : ∑ w : Word n, |s w| = (N n:ℝ) := by
  simp only [s_abs,sum_boole,index_count,ite_true]

theorem scalar_eval (v : Fin n → Vec) :
    (∑ w : Word n, monomial v w * wordCoord w 0) = arcCoord v 0 := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [← U_trace,arcCoord_eval,trace_sum,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [trace_smul,U_trace,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem s_eval (v : Fin n → Vec) :
    (∑ w : Word n, (∏ i, v i (w i)) * s w) = epsilon n * arcCoord v 0 := by
  rw [← scalar_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [monomial,s]
  ring

theorem s_eval_trace (v : Fin n → Vec) :
    ((∑ w : Word n, (∏ i, v i (w i)) * s w : ℝ):ℂ) =
      (List.ofFn (fun i => spin (v i))).prod.trace / (2*eta n) := by
  have he : U (arcCoord v) = Complex.I^n • (List.ofFn (fun i => spin (v i))).prod := by
    rw [arcCoord_product,phase_product (fun i => spin (v i))]
  rw [s_eval,← phase_div,← smul_eq_mul (Complex.I^n),← trace_smul,← he,U_trace,Complex.ofReal_mul]
  ring

theorem coord_bound {u : Coord} (hu : UnitCoord u) (i : Fin 4) : |u i| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mp
  rw [← show normSq u = 1 from hu,normSq]
  exact Finset.single_le_sum (f:=fun j => (u j)^2) (fun j _ => sq_nonneg _) (mem_univ i)

theorem s_bound (v : Fin n → Vec) (hv : ∀ i, ∑ a, (v i a)^2 = 1) :
    |∑ w : Word n, (∏ i, v i (w i)) * s w| ≤ 1 := by
  rw [s_eval,abs_mul]
  have he : |epsilon n| = 1 := by rcases epsilon_sign n with h|h <;> simp [h]
  rw [he,one_mul]
  exact coord_bound (arcCoord_unit hv) _

end Bell

#print axioms Bell.U_word
#print axioms Bell.s_trace
#print axioms Bell.s_support
#print axioms Bell.s_sq
#print axioms Bell.s_abs
#print axioms Bell.s_sum_sq
#print axioms Bell.s_sum_abs
#print axioms Bell.scalar_eval
#print axioms Bell.s_eval
#print axioms Bell.s_eval_trace
#print axioms Bell.coord_bound
#print axioms Bell.s_bound
