import Rotation.Triangle
/-!
# A universal coefficient identity through the first possible digit
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Polynomial Finset AlonTarsiOrders
open scoped Nat

variable {p a m r : ℕ} [hp : Fact p.Prime]

lemma interpolate (ha : a ≤ p) (hm : 1 ≤ m)
    (hn : r ≤ a*p+m) (ho : r ≤ order p a m) (hl : r ≤ a+tri a+1) :
    reduce p r (input p a m) =
     reduce p r (C ((input p a m).coeff (tri a)) * shape ℤ a) := by
  by_cases hr : r = 0
  · subst r
    ext i
    change (_ : ZMod 1) = _
    exact Subsingleton.elim _ _
  let _ : Fact (1 < p^r) := ⟨one_lt_pow₀ hp.out.one_lt hr⟩
  have h := shape_eq (interp_dvd ha hm hn)
    (fun i hi => reduced_coeff.mpr (high ho (by omega : r ≤ a+i)))
  simpa [shape,reduce,Polynomial.map_prod,coeff_map] using h

variable [NeZero (a*p+m)]

omit [Fact p.Prime] in
lemma input_eval :
    (input p a m).eval (-(a:ℤ)) =
      (((a*p+m-1)!:ℕ):ℤ) * unipotentSignedCount (a*p+m) := by
  rw [input,zoom_eval,
    show (p:ℤ)*(-a)+(1-m) = 1-((a*p+m:ℕ):ℤ) by push_cast;ring,
    circuitPolyStar_eval_one_sub,diagSignedCount_eq]

def moment (p a m : ℕ) : ℤ :=
  (taylor (1-(m:ℤ)) (circuitPolyStar (a*p+m))).coeff (tri a)

def factor (a : ℕ) : ℤ := ∏ j ∈ range a, ((j:ℤ)-a)^(a-j)

lemma eval_shape (a : ℕ) : (shape ℤ a).eval (-(a:ℤ)) = factor a := by
  unfold shape factor
  rw [eval_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [eval_pow,eval_sub,eval_X,eval_C,neg_sub_neg]

theorem leading (ha : a ≤ p) (hm : 1 ≤ m)
    (hn : r ≤ a*p+m) (ho : r ≤ order p a m) (hl : r ≤ a+tri a+1) :
    (((a*p+m-1)!:ℕ):ℤ) * unipotentSignedCount (a*p+m) ≡
       (p:ℤ)^(tri a) * moment p a m * factor a [ZMOD (p:ℤ)^r] := by
  have e := collapsed_coeff p r (interpolate ha hm hn ho hl) (-(a:ℤ))
  rw [input_eval, eval_mul,eval_C,eval_shape,input,zoom_coeff] at e
  exact e

theorem factorial_dvd (ha : a ≤ p) (hm : 1 ≤ m)
    (hn : r ≤ a*p+m) (ho : r ≤ order p a m) (hl : r ≤ a+tri a) :
    (p:ℤ)^r ∣ (((a*p+m-1)!:ℕ):ℤ) * unipotentSignedCount (a*p+m) := by
  have e := leading ha hm hn ho (by omega)
  have d := high ho hl
  rw [input,zoom_coeff] at d
  exact Int.modEq_zero_iff_dvd.mp (e.trans (Int.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left d _)))

omit [NeZero (a*p+m)] in
theorem moment_dvd (ho : a+tri a ≤ order p a m) :
    (p:ℤ)^a ∣ moment p a m := by
  have d := high ho le_rfl
  rw [input,zoom_coeff,pow_add,mul_comm ((p:ℤ)^a)] at d
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero : (p:ℤ) ≠ 0))).mp d

end Rotation
