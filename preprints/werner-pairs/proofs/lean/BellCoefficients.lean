import BellSingleton

/-! # Recovering the cyclic Pauli coefficients at the joint laboratory -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {g h : ℕ}

def pairWord (a : Fin 3) (v : Word g) (b : Fin 3) (w : Word h) : Word (g+1+(h+1)) :=
  Fin.append (Fin.cons a v : Word (g+1)) (Fin.cons b w : Word (h+1))

theorem pauli_append (v : Word g) (w : Word h) :
    pauliProduct (Fin.append v w) = pauliProduct v * pauliProduct w := by
  have he {n : ℕ} (u : Word n) : pauliProduct u = ((List.ofFn u).map sigma).prod := by
    rw [List.map_ofFn]
    rfl
  rw [he,List.ofFn_fin_append,List.map_append,List.prod_append,← he,← he]

theorem pauli_cons (a : Fin 3) (v : Word g) :
    pauliProduct (Fin.cons a v : Word (g+1)) = sigma a * pauliProduct v := by
  rw [pauliProduct,List.ofFn_succ,List.prod_cons,Fin.cons_zero,pauliProduct]
  simp only [Fin.cons_succ]

theorem pauli_pair (a : Fin 3) (v : Word g) (b : Fin 3) (w : Word h) :
    pauliProduct (pairWord a v b w) = sigma a * pauliProduct v * sigma b * pauliProduct w := by
  rw [pairWord,pauli_append,pauli_cons,pauli_cons,← Matrix.mul_assoc]

def pairCoeff (a : Fin 3) (v : Word g) (b : Fin 3) (w : Word h) : ℂ :=
  (sigma a * pauliProduct v * sigma b * pauliProduct w).trace / (2*eta (g+h+2))

theorem pairCoeff_s (a : Fin 3) (v : Word g) (b : Fin 3) (w : Word h) :
    pairCoeff a v b w = (s (pairWord a v b w):ℂ) := by
  rw [pairCoeff,s_trace,pauli_pair,show g+1+(h+1) = g+h+2 by omega]

theorem pairCoeff_phase (a : Fin 3) (v : Word g) (b : Fin 3) (w : Word h) :
    (epsilon (g+h):ℂ) * coeff (wordCoord v) (wordCoord w) a b = pairCoeff a v b w := by
  rw [pairCoeff,eta_add_two,← phase_div,coeff,U_word,U_word]
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,pow_add]
  ring

theorem arcBlock_formula (v : Word g) (w : Word h) :
    arcBlock (epsilon (g+h)) v w =
      ∑ a, ∑ b, pairCoeff a v b w • (sigma a ⊗ₖ sigma b) := by
  simp only [arcBlock,B,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← pairCoeff_phase,← smul_assoc]
  simp only [Complex.real_smul]

theorem arcBlock_s (v : Word g) (w : Word h) :
    arcBlock (epsilon (g+h)) v w =
      ∑ a, ∑ b, (s (pairWord a v b w):ℂ) • (sigma a ⊗ₖ sigma b) := by
  simp only [arcBlock_formula,pairCoeff_s]

end Bell

#print axioms Bell.pauli_append
#print axioms Bell.pauli_cons
#print axioms Bell.pauli_pair
#print axioms Bell.pairCoeff_s
#print axioms Bell.pairCoeff_phase
#print axioms Bell.arcBlock_formula
#print axioms Bell.arcBlock_s
