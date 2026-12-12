import BellCounts

/-! # Convolution of arc counts and the three balance coefficients -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem count_add (g h : ℕ) :
    N (g+h) = N g*N h + 3*M g*M h ∧
    M (g+h) = N g*M h + M g*N h + 2*M g*M h := by
  induction h with
  | zero => simp [N_zero,M_zero]
  | succ h ih =>
    rw [← Nat.add_assoc,N_succ (g+h),M_succ (g+h),ih.1,ih.2,N_succ,M_succ]
    constructor <;> ring

theorem N_add (g h : ℕ) : N (g+h) = N g*N h + 3*M g*M h := (count_add g h).1

theorem M_add (g h : ℕ) : M (g+h) = N g*M h + M g*N h + 2*M g*M h := (count_add g h).2

theorem N_total (n : ℕ) : N n + 3*M n = 3^n := by
  induction n with
  | zero => simp [N_zero,M_zero]
  | succ n ih =>
    rw [N_succ,M_succ,pow_succ,← ih]
    ring

theorem N_pair (m : ℕ) : N (m+2) = 3*N m + 2*(3*M m) := by
  rw [N_succ,M_succ]
  ring

def arcB (g h : ℕ) : ℝ := 3*(M g:ℝ)*M h
def arcV (g h : ℕ) : ℝ := 3^(g+h) - (N (g+h):ℝ)
def arcA (g h : ℕ) : ℝ := 3*(N (g+h):ℝ) - 2*arcB g h
def arcD (g h : ℕ) : ℝ := (N (g+h):ℝ) + 10*arcB g h/3
def arcC (g h : ℕ) : ℝ := arcV g h - 2*arcB g h

theorem arcV_eq (g h : ℕ) : arcV g h = 3*(M (g+h):ℝ) := by
  have he : (N (g+h):ℝ) + 3*M (g+h) = 3^(g+h) := by exact_mod_cast N_total (g+h)
  rw [arcV,← he,add_sub_cancel_left]

theorem arcA_eq (g h : ℕ) : arcA g h = 3*(N g:ℝ)*N h + 3*(M g:ℝ)*M h := by
  rw [arcA,arcB,N_add]
  push_cast
  ring

theorem arcD_eq (g h : ℕ) : arcD g h = (N g:ℝ)*N h + 13*(M g:ℝ)*M h := by
  rw [arcD,arcB,N_add]
  push_cast
  ring

theorem arcC_eq (g h : ℕ) : arcC g h = 3*((N g:ℝ)*M h + (M g:ℝ)*N h) := by
  rw [arcC,arcB,arcV_eq,M_add]
  push_cast
  ring

theorem word_total (g h : ℕ) (z : ℝ) :
    (∑ v : Word g, ∑ w : Word h, A (index v) (index w) z) =
      R (arcA g h + 2*arcC g h*z) (arcD g h + 2*arcC g h/(3*z)) := by
  rw [pair_distribution g h (fun i j => A i j z),total,arcA_eq,arcC_eq,arcD_eq]

theorem word_total_dual (g h : ℕ) (x y : ℝ) :
    (∑ v : Word g, ∑ w : Word h, payout (index v) (index w) x y) =
      arcA g h*x^2 + 4*arcC g h*x*y + 3*arcD g h*y^2 := by
  rw [pair_distribution g h (fun i j => payout i j x y),arcA_eq,arcC_eq,arcD_eq]
  exact total_dual _ _ _ _ _ _

end Bell

#print axioms Bell.count_add
#print axioms Bell.N_add
#print axioms Bell.M_add
#print axioms Bell.N_total
#print axioms Bell.N_pair
#print axioms Bell.arcV_eq
#print axioms Bell.arcA_eq
#print axioms Bell.arcD_eq
#print axioms Bell.arcC_eq
#print axioms Bell.word_total
#print axioms Bell.word_total_dual
