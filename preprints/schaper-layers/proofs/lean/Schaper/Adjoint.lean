import Schaper.Density
/-! # Integral constant-coefficient differential operators -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Poly" => MvPolynomial ι ℤ

def sh (x : ι → ℤ) : Poly →ₐ[ℤ] Poly := aeval fun i => X i + C (x i)

lemma sh_deriv (x : ι → ℤ) (P : Poly) (i : ι) :
    pderiv i (sh x P) = sh x (pderiv i P) := by
  rw [sh,chain_rule]
  simp only [map_add,pderiv_C,add_zero,pderiv_X,Pi.single_apply,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma exists_op (Q P : Poly) : ∃ F : Poly,
    (∀ x : ι → ℤ, eval x F = fis Q (sh x P)) ∧ (∀ A : Poly, fis A F = fis (A*Q) P) := by
  induction Q using MvPolynomial.induction_on generalizing P with
  | C a =>
    refine ⟨C a * P,?_,?_⟩
    · intro x
      have h : constantCoeff (sh x P) = eval x P := by
        rw [←eval_zero,sh,ev_subst]
        simp only [map_add,eval_X,eval_C,Pi.zero_apply,zero_add]
      rw [map_mul,eval_C,←h,constantCoeff_eq]
      rw [show (C a : Poly) = monomial 0 a from rfl, fis_monomial]
      simp [mfact]
    · intro A; rw [mul_comm A, fis_C_mul_left,fis_C_mul_right]
  | add Q R ih ih' =>
    obtain ⟨F,h,g⟩ := ih P
    obtain ⟨F',h',g'⟩ := ih' P
    exact ⟨F+F',fun x => by rw [map_add,h,h',fis_add_left],
      fun A => by rw [fis_add_right,g,g',mul_add,fis_add_left]⟩
  | mul_X Q i ih =>
    obtain ⟨F,h,g⟩ := ih (pderiv i P)
    exact ⟨F,fun x => by rw [h,mul_comm Q,fis_X_mul,sh_deriv],
      fun A => by rw [g,←mul_assoc,mul_comm _ (X i),fis_X_mul]⟩

def op (Q P : Poly) := (exists_op Q P).choose

lemma ev_op (x : ι → ℤ) (Q P : Poly) :
    eval x (op Q P) = fis Q (sh x P) := (exists_op Q P).choose_spec.1 x
lemma adj_op (A Q P : Poly) : fis A (op Q P) = fis (A*Q) P :=
  (exists_op Q P).choose_spec.2 A
lemma op_C_mul (a : ℤ) (Q P : Poly) : op (C a * Q) P = C a * op Q P := by
  apply MvPolynomial.funext; intro x
  rw [map_mul,ev_op,ev_op,fis_C_mul_left,eval_C]
lemma op_mul (A Q P : Poly) : op (A*Q) P = op A (op Q P) := by
  ext M
  have g : fis (monomial M 1) (op (A*Q) P) = fis (monomial M 1) (op A (op Q P)) := by
    rw [adj_op,adj_op,adj_op,mul_assoc]
  rw [fis_monomial,fis_monomial,mul_one] at g
  exact mul_left_cancel₀ (by exact_mod_cast (mfact_pos M).ne') g
lemma op_X (w : ι) (P : Poly) : op (X w) P = pderiv w P := by
  ext M
  have g := adj_op (monomial M 1) (X w) P
  rw [mul_comm _ (X w),fis_X_mul,fis_monomial,fis_monomial,mul_one] at g
  exact mul_left_cancel₀ (by exact_mod_cast (mfact_pos M).ne') g
lemma op_add (A B P : Poly) : op (A+B) P = op A P + op B P := by
  apply MvPolynomial.funext; intro x; rw [map_add,ev_op,ev_op,ev_op,fis_add_left]
lemma op_neg (A P : Poly) : op (-A) P = - op A P := by
  simpa using op_C_mul (-1) A P
lemma op_sum {α : Type} (s : Finset α) (f : α → Poly) (P : Poly) :
    op (∑ x ∈ s, f x) P = ∑ x ∈ s, op (f x) P := by
  apply MvPolynomial.funext; intro x; rw [map_sum,ev_op,fis_sum_left]; simp_rw [ev_op]
lemma op_D (P : Poly) (W : ι → ℤ) :
    op (∑ i, C (W i) * X i) P = ∑ i, C (W i) * pderiv i P := by
  rw [op_sum]; simp_rw [op_C_mul,op_X]

variable {n : ℕ}
def action (L U : Square n) :=
  lsubst fun i j : Cell n => L i.1 j.1 * U j.2 i.2

lemma act_ev (L U A : Square n) (P : ZPoly n) :
    atM A (action L U P) = atM (L * A * U) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [action,lsubst,atM]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add]
  | mul_X _ i ha =>
    rw [map_mul,map_mul,ha,map_mul,action,lsubst_X,atM,atM,map_sum,eval_X]
    simp only [map_mul,eval_C,eval_X,Fintype.sum_prod_type,Matrix.mul_apply, sum_mul]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring

lemma action_fis (L U : Square n) (P Q : ZPoly n) :
    fis (action L.transpose U.transpose Q) P = fis Q (action L U P) := by
  rw [action,fis_lsubst];rfl

def translate (A : Square n) := sh (fun i : Cell n => A i.1 i.2)
lemma translated (A B : Square n) (P : ZPoly n) :
    atM B (translate A P) = atM (B+A) P := by
  rw [atM,translate,sh,ev_subst]
  simp only [map_add,eval_X,eval_C];rfl

lemma check_all (P Q : ZPoly n) (h : ∀ A : Square n, atM A P = atM A Q) : P = Q := by
  apply MvPolynomial.funext
  intro x
  simpa [atM] using h (Matrix.of fun i j => x (i,j))
end Schaper
end
