import GaugeTensor

/-! # Partial Pauli readings of physical operators -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

def dim (ι : Type) [Fintype ι] : ℂ := 2 ^ Fintype.card ι

theorem dim_ne (ι : Type) [Fintype ι] : dim ι ≠ 0 :=
  pow_ne_zero _ (by norm_num)

theorem sigma_pair (a b : Fin 3) :
    (sigma a * sigma b).trace = if a=b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [trace,Matrix.mul_apply,Fin.sum_univ_two,sigma,X,Y,Z,Complex.I_mul_I]

variable {β ι : Type} [Fintype ι] [DecidableEq ι]

theorem word_pair (w u : ι → Fin 3) :
    (word w * word u).trace = if w=u then dim ι else 0 := by
  rw [word,word,singletons_mul,singletons_trace]
  simp only [sigma_pair]
  split_ifs with he
  · subst u
    simp [dim]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem trace_one : (1 : Singles ι).trace = dim ι := by
  rw [Matrix.trace_one,dim]
  simp

/-- Take one matrix entry in the first laboratory, keeping all the qubits. -/
def slice (X : Full β ι) (x y : β) : Singles ι :=
  Matrix.of fun p q => X (x,p) (y,q)

def read (K : Singles ι) : Full β ι →ₗ[ℂ] Lab β where
  toFun X := Matrix.of (fun x y => (slice X x y * K).trace / dim ι)
  map_add' X Y := by
    ext x y : 1
    simp only [Matrix.add_apply,Matrix.of_apply]
    rw [show slice (X+Y) x y = slice X x y + slice Y x y from rfl,
      Matrix.add_mul,trace_add,add_div]
  map_smul' z X := by
    ext x y : 1
    simp only [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,RingHom.id_apply]
    rw [show slice (z • X) x y = z • slice X x y from rfl,
      Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]

theorem read_kron (A : Lab β) (D K : Singles ι) :
    read K (A ⊗ₖ D) = ((D*K).trace / dim ι) • A := by
  ext x y : 1
  change (slice (A ⊗ₖ D) x y * K).trace / dim ι = _
  rw [show slice (A ⊗ₖ D) x y = A x y • D from rfl,
    Matrix.smul_mul,trace_smul,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem read_identity [DecidableEq β] (K : Singles ι) (l : ℝ) :
    read K (l • (1 : Full β ι)) = (K.trace / dim ι) • (l • (1 : Lab β)) := by
  rw [← one_kronecker_one (α := ℂ) (m := β) (n := ι → Fin 2),
    ← smul_kronecker,read_kron,Matrix.one_mul]

theorem read_word (B : (ι → Fin 3) → Lab β) (w : ι → Fin 3) :
    read (word w) (body B) = B w := by
  simp [body,map_sum,read_kron,word_pair,ite_div,ite_smul,dim_ne]

variable [Nonempty ι] [DecidableEq β]

theorem read_state_word (l : ℝ) (B : (ι → Fin 3) → Lab β) (w : ι → Fin 3) :
    read (word w) (state l B) = B w := by
  rw [state,map_add,read_word,read_identity,word_trace,zero_div,zero_smul,zero_add]

theorem read_state_one (l : ℝ) (B : (ι → Fin 3) → Lab β) :
    read (1 : Singles ι) (state l B) = l • (1 : Lab β) := by
  rw [state,map_add,read_identity,trace_one,div_self (dim_ne _),one_smul]
  simp [body,map_sum,read_kron,word_trace]

end Bell.Gauge
