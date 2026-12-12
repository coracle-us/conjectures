import WordOrbits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Continuation of the tensor commutation identities along affine lines

The entries in either product are univariate complex polynomials.
Infinitely many parameter values suffice. A rational parametrization
provides an explicit infinite set of unit phases.
-/

set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial
namespace WBBoundary.Collective

def phase (t : ℝ) : ℂ := ((t:ℂ) + Complex.I) / ((t:ℂ) - Complex.I)

theorem phase_nonzero (t : ℝ) : (t:ℂ) + Complex.I ≠ 0 ∧ (t:ℂ) - Complex.I ≠ 0 := by
  constructor <;> intro h <;> have he := congrArg Complex.im h <;> norm_num at he

theorem phase_unitary (t : ℝ) : star (phase t) * phase t = 1 := by
  obtain ⟨hp,hm⟩ := phase_nonzero t
  simp only [phase,Complex.star_def,map_div₀,map_add,map_sub,Complex.conj_ofReal,
    Complex.conj_I,sub_neg_eq_add,← sub_eq_add_neg]
  rw [div_mul_div_comm,mul_comm,div_self]
  exact mul_ne_zero hp hm

theorem phase_injective : Function.Injective phase := by
  intro t u h
  have he := (div_eq_div_iff (phase_nonzero t).2 (phase_nonzero u).2).mp h
  have hz : ((t:ℂ)-(u:ℂ))*Complex.I = 0 := by
    linear_combination (-1/2:ℂ)*he
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right Complex.I_ne_zero))

theorem unit_phases_infinite : Set.Infinite {z : ℂ | star z * z = 1} := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective phase_injective)
  rintro _ ⟨t,rfl⟩
  exact phase_unitary t

open WBDispersion WBDispersion.Permutations

variable {ι α : Type} [Fintype ι]

def entryPolynomial (A B : Square α) (u v : Word ι α) : ℂ[X] :=
  ∏ i, (C (A (u i) (v i)) + X * C (B (u i) (v i)))

theorem eval_entry (A B : Square α) (u v : Word ι α) (z : ℂ) :
    (entryPolynomial A B u v).eval z = powerOp (A + z • B) u v := by
  simp only [entryPolynomial,eval_prod,eval_add,eval_mul,eval_C,eval_X,
    powerOp,collective,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

variable [Fintype α] [DecidableEq ι]

theorem power_mul (A B : Square α) :
    powerOp (ι:=ι) A * powerOp (ι:=ι) B = powerOp (ι:=ι) (A * B) := collective_mul A B

def commutesPower (T : Operator ι α) (A : Square α) : Prop :=
  T * powerOp A = powerOp A * T

theorem continue_commuting (T : Operator ι α) (A B : Square α)
    {s : Set ℂ} (hs : s.Infinite) (h : ∀ z ∈ s, commutesPower T (A + z • B)) (z : ℂ) :
    commutesPower T (A + z • B) := by
  apply Matrix.ext
  intro u v
  let P : ℂ[X] := ∑ w, C (T u w) * entryPolynomial A B w v
  let Q : ℂ[X] := ∑ w, entryPolynomial A B u w * C (T w v)
  have hp (a : ℂ) : P.eval a = (T * powerOp (ι:=ι) (A + a • B)) u v := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_entry, Matrix.mul_apply]
  have hq (a : ℂ) : Q.eval a = (powerOp (ι:=ι) (A + a • B) * T) u v := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_entry, Matrix.mul_apply]
  have he : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ hs
    intro a ha
    change P.eval a = Q.eval a
    rw [hp,hq]
    exact congrFun (congrFun (h a ha) u) v
  rw [← hp,← hq,he]

theorem commuting_product {T : Operator ι α} {A B : Square α}
    (ha : commutesPower T A) (hb : commutesPower T B) : commutesPower T (A*B) := by
  unfold commutesPower at *
  rw [← power_mul,← Matrix.mul_assoc,ha,Matrix.mul_assoc,hb,Matrix.mul_assoc]

variable [DecidableEq α]

theorem commuting_unitary {T : Operator ι α} (h : Werner T) {U : Square α}
    (hu : Uᴴ * U = 1) : commutesPower T U := by
  have hu' : (powerOp (ι:=ι) U)ᴴ * powerOp U = 1 := by
    rw [powerOp, collective_star, collective_mul,hu,collective_one]
  have he : powerOp U * T * (powerOp U)ᴴ = T := h U (mul_eq_one_comm.mp hu)
  calc
    T * powerOp U = (powerOp U * T * (powerOp U)ᴴ) * powerOp U :=
      congrArg (fun A => A * powerOp U) he.symm
    _ = powerOp U * T := by rw [Matrix.mul_assoc,hu',Matrix.mul_one]

theorem diagonal_unitary (d : α → ℂ) (h : ∀ i, star (d i) * d i = 1) :
    (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
  have he : (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [conjTranspose_apply,Matrix.diagonal_apply_ne _ (Ne.symm hij),
        Matrix.diagonal_apply_ne _ hij,star_zero]
  rw [he,Matrix.diagonal_mul_diagonal]
  simp only [Pi.star_apply,h,Matrix.diagonal_one]

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem diagonal_update (d : α → ℂ) (i : α) (z : ℂ) :
    Matrix.diagonal (Function.update d i 0) + z • Matrix.diagonal (Pi.single i (1:ℂ)) =
      Matrix.diagonal (Function.update d i z) := by
  rw [← Matrix.diagonal_smul,Matrix.diagonal_add]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp
  · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]

theorem commuting_diagonal {T : Operator ι α} (h : Werner T) (d : α → ℂ) :
    commutesPower T (Matrix.diagonal d) := by
  have aux (s : Finset α) (f : α → ℂ) (hf : ∀ i ∉ s, star (f i) * f i = 1) :
      commutesPower T (Matrix.diagonal f) := by
    induction s using Finset.induction_on generalizing f with
    | empty =>
      exact commuting_unitary h (diagonal_unitary _ (fun i => hf _ (notMem_empty i)))
    | @insert i s hi ih =>
      have hline (z : ℂ) (hz : star z * z = 1) : commutesPower T
          (Matrix.diagonal (Function.update f i 0) + z • Matrix.diagonal (Pi.single i 1)) := by
        rw [diagonal_update]
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k
          simpa only [Function.update_self] using hz
        · rw [Function.update_of_ne hki]
          exact hf k (by simp [hki,hk])
      have he := continue_commuting T _ _ unit_phases_infinite hline (f i)
      rwa [diagonal_update,Function.update_eq_self] at he
  exact aux univ d (by simp)

end WBBoundary.Collective
