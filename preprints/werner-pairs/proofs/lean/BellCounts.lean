import BellWords
import BellTotal

/-! # The quaternion word distribution and its recurrence -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

def counts : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (3*(counts n).2,(counts n).1 + 2*(counts n).2)

def N (n : ℕ) : ℕ := (counts n).1
def M (n : ℕ) : ℕ := (counts n).2

theorem N_zero : N 0 = 1 := rfl
theorem M_zero : M 0 = 0 := rfl
theorem N_succ (n : ℕ) : N (n+1) = 3*M n := rfl
theorem M_succ (n : ℕ) : M (n+1) = N n + 2*M n := rfl

variable {E : Type} [AddCommMonoid E]

theorem sum_cons {n : ℕ} (f : Word (n+1) → E) :
    ∑ w, f w = ∑ a, ∑ w : Word n, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem step_sum (f : Fin 4 → E) :
    (∑ a : Fin 3, ∑ b : Fin 3, f (step a b.succ)) =
      (3:ℕ) • f 0 + (2:ℕ) • ∑ a : Fin 3, f a.succ := by
  simp only [Fin.sum_univ_three]
  change f 0 + f 3 + f 2 + (f 3 + f 0 + f 1) + (f 2 + f 1 + f 0) =
    (3:ℕ) • f 0 + (2:ℕ) • (f 1 + f 2 + f 3)
  abel

theorem distribution (n : ℕ) (f : Fin 4 → E) :
    ∑ w : Word n, f (index w) = N n • f 0 + M n • ∑ a : Fin 3, f a.succ := by
  induction n generalizing f with
  | zero =>
    rw [Fintype.sum_unique,N_zero,M_zero,one_smul,zero_smul,add_zero,index]
  | succ n ih =>
    rw [sum_cons]
    have he (a : Fin 3) :
        ∑ w : Word n, f (index (Fin.cons a w : Word (n+1))) =
        N n • f a.succ + M n • ∑ b : Fin 3, f (step a b.succ) := by
      simp only [index_cons]
      exact ih (fun j => f (step a j))
    simp only [he,sum_add_distrib,sum_nsmul,step_sum,N_succ,M_succ,smul_add,smul_smul,add_smul]
    rw [mul_comm (M n) 3,mul_comm (M n) 2]
    exact add_left_comm _ _ _

theorem index_count (n : ℕ) (i : Fin 4) :
    (univ.filter (fun w : Word n => index w = i)).card = if i=0 then N n else M n := by
  have he := distribution n (fun j => if j=i then (1:ℕ) else 0)
  rw [sum_boole,Nat.cast_id] at he
  rw [he]
  cases i using Fin.cases with
  | zero => simp
  | succ b => simp [(Fin.succ_ne_zero b).symm]

theorem word_distribution [Module ℝ E] (n : ℕ) (f : Fin 4 → E) :
    ∑ w : Word n, f (index w) = ∑ i, weight (N n) (M n) i • f i := by
  rw [distribution,Fin.sum_univ_succ (fun i => weight (N n) (M n) i • f i),weight_zero]
  simp only [weight_succ,Nat.cast_smul_eq_nsmul,sum_nsmul]

theorem pair_distribution [Module ℝ E] (g h : ℕ) (f : Fin 4 → Fin 4 → E) :
    (∑ v : Word g, ∑ w : Word h, f (index v) (index w)) =
      ∑ i, ∑ j, (weight (N g) (M g) i * weight (N h) (M h) j) • f i j := by
  rw [word_distribution g (fun i => ∑ w : Word h, f i (index w))]
  simp only [word_distribution h,Finset.smul_sum,smul_smul]

end Bell

#print axioms Bell.N_zero
#print axioms Bell.M_zero
#print axioms Bell.N_succ
#print axioms Bell.M_succ
#print axioms Bell.sum_cons
#print axioms Bell.step_sum
#print axioms Bell.distribution
#print axioms Bell.index_count
#print axioms Bell.word_distribution
#print axioms Bell.pair_distribution
