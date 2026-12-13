import PhaseOne.Solve
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div

/-! # Multiplicity at 1 for polynomials with unimodular coefficients -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

open Polynomial

def build (w : Vec n) : ℂ[X] := ∑ j : Fin n, C (w j) * X^j.val

lemma build_coeff (w : Vec n) (j : Fin n) : (build w).coeff j.val = w j := by
  rw [build,finsetSum_coeff,sum_eq_single j]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, if_neg (fun he ↦ hk (Fin.ext he.symm))]
  · simp

lemma build_bound (w : Vec n) : (build w).natDegree ≤ n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.isLt)

lemma build_dvd (w : Vec n)
    (hw : ∀ k < m, ∑ j : Fin n, w j*(j.val.choose k : ℂ) = 0) :
    (X-1)^m ∣ build w := by
  have ha : X^m ∣ taylor (1:ℂ) (build w) := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [build,map_sum,finsetSum_coeff]
    simp only [taylor_mul,taylor_C,taylor_X_pow,coeff_C_mul,coeff_X_add_C_pow,
      one_pow,one_mul]
    exact hw k hk
  obtain ⟨g,hg⟩ := ha
  refine ⟨taylor (-1) g,?_⟩
  have he := congrArg (taylor (-1:ℂ)) hg
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,map_neg,
    map_one,sub_eq_add_neg] using he

/-- For every degree d satisfying 32 m² ≤ d+1, there is a degree-d polynomial
all of whose coefficients are on the complex unit circle, within 1/3 of the
corresponding quarter turns, and whose zero at 1 has multiplicity at least m. -/
theorem multiplicity_at_one (m d : ℕ) (h : 32*m^2 ≤ d+1) :
    ∃ F : ℂ[X], F ≠ 0 ∧ F.natDegree = d ∧
      (∀ j ≤ d, ‖F.coeff j‖ = 1 ∧ ‖F.coeff j - Complex.I^j‖ ≤ 1/3) ∧
      (X-1)^m ∣ F ∧ m ≤ F.rootMultiplicity 1 := by
  obtain ⟨w,hw,hc,he⟩ := binomial_solution (show Long m (d+1) from h)
  have hd : (build w).coeff d ≠ 0 := by
    intro hz
    have hu := hw (Fin.last d)
    rw [← build_coeff] at hu
    simp [hz] at hu
  have h0 : build w ≠ 0 := by
    intro hz; exact hd (by rw [hz]; simp)
  have hm := build_dvd w he
  refine ⟨build w,h0,natDegree_eq_of_le_of_coeff_ne_zero (build_bound w) hd,?_,hm,?_⟩
  · intro j hj
    let i : Fin (d+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have ht : (build w).coeff j = w i := build_coeff w i
    rw [ht]
    exact ⟨hw i,hc i⟩
  · rw [le_rootMultiplicity_iff h0,map_one]
    exact hm

end PhaseOne
