import Rect.Routes
/-!
# Testing integer identities on triangular products
The substitution (I+L)(I+U)-I has identity Jacobian at zero if L owns
the diagonal. Its kernel is stable under all partials, hence zero.
-/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Poly" => MvPolynomial ι ℤ

omit [Fintype ι] [DecidableEq ι] in
lemma ev_subst (x : ι → ℤ) (f : ι → Poly) (P : Poly) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha => simp only [map_mul,aeval_X,eval_X,ha]

lemma chain_rule (f : ι → Poly) (P : Poly) (i : ι) :
    pderiv i (aeval f P) = ∑ j, pderiv i (f j) * aeval f (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb,mul_add,sum_add_distrib]
  | mul_X a j ha =>
    simp only [map_mul,aeval_X,pderiv_mul,map_add,ha,pderiv_X,Pi.single_apply,
      apply_ite (aeval f),map_one,map_zero,mul_add,sum_add_distrib, sum_mul]
    simp only [←mul_assoc, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring

lemma faithful (f : ι → Poly) (hf : ∀ i, eval 0 (f i) = 0)
    (hj : ∀ i j, eval 0 (pderiv i (f j)) = if i = j then 1 else 0)
    (P : Poly) (hp : aeval f P = 0) : P = 0 := by
  let J := Matrix.of fun i j => pderiv i (f j)
  have hJ : J.det ≠ 0 := by
    have g : (eval 0).mapMatrix J = 1 := by
      ext i j
      change eval 0 (pderiv i (f j)) = _
      rw [hj,Matrix.one_apply]
    intro he
    have u := RingHom.map_det (eval 0) J
    rw [he,map_zero,g,Matrix.det_one] at u
    exact zero_ne_one u
  have dom : ∀ Q : Poly, aeval f Q = 0 → ∀ i, aeval f (pderiv i Q) = 0 := by
    intro Q hQ
    have h : J.mulVec (fun j => aeval f (pderiv j Q)) = 0 := by
      ext1 i
      change ∑ j, pderiv i (f j) * aeval f (pderiv j Q) = 0
      rw [←chain_rule,hQ,map_zero]
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hJ h) i
  have hz : ∀ A Q : Poly, aeval f Q = 0 → fis A Q = 0 := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C a =>
      intro Q hQ
      have hx := ev_subst 0 f Q
      simp only [hQ,map_zero,hf,show (fun _ : ι => (0 : ℤ)) = 0 from rfl] at hx
      rw [eval_zero] at hx
      rw [show (C a : Poly) = monomial 0 a from rfl,fis_monomial,
        ←constantCoeff_eq,hx.symm,mul_zero]
    | add _ _ ha hb => intro Q hQ; rw [fis_add_left,ha Q hQ,hb Q hQ,add_zero]
    | mul_X _ i ha => intro Q hQ; rw [mul_comm,fis_X_mul,ha _ (dom Q hQ i)]
  ext M
  have t := hz (monomial M 1) P hp
  have nh : (mfact M : ℤ) ≠ 0 := by exact_mod_cast (mfact_pos M).ne'
  rw [fis_monomial,mul_one] at t
  simp only [AddMonoidAlgebra.coeff_zero]
  exact (mul_eq_zero.mp t).resolve_left nh

variable {m : ℕ}
abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℤ
def Lower (A : Square m) := ∀ i j, i < j → A i j = 0
def Upper (A : Square m) := ∀ i j, j < i → A i j = 0
def atM (A : Square m) := eval (fun u : Cell m => A u.1 u.2)

def quad (w : Cell m) : ZPoly m :=
  ∑ l, (if l ≤ w.1 then X (w.1,l) else 0) * (if l < w.2 then X (l,w.2) else 0)

lemma eval_quad (w : Cell m) : eval 0 (quad w) = 0 := by
  rw [quad,map_sum]
  exact sum_eq_zero fun i _ => by split_ifs <;> simp

lemma eval_dquad (i w : Cell m) : eval 0 (pderiv i (quad w)) = 0 := by
  rw [quad,map_sum,map_sum]
  exact sum_eq_zero fun l _ => by split_ifs <;> simp


theorem test_triangular (P : ZPoly m)
    (h : ∀ L U : Square m, Lower L → Upper U → atM (L * U) P = 0) : P = 0 := by
  let oneM : Square m := 1
  let shift (a : Square m) (w : Cell m) : ZPoly m := X w + C (a w.1 w.2)
  have hp : aeval (shift oneM) P = 0 := by
    apply faithful (fun w => X w + quad w)
    · intro w; rw [map_add,eval_quad,eval_X]; rfl
    · intro i j
      rw [map_add,map_add,eval_dquad,add_zero,pderiv_X,Pi.single_apply]
      by_cases e : i = j
      · subst j; simp
      · simp [e,Ne.symm e]
    apply MvPolynomial.funext
    intro x
    let A : Square m := Matrix.of fun i j => if j ≤ i then x (i,j) else 0
    let B : Square m := Matrix.of fun i j => if i < j then x (i,j) else 0
    have hA : Lower (1+A) := fun i j hij => by
      simp [A,hij.ne,not_le_of_gt hij]
    have hB : Upper (1+B) := fun i j hji => by
      simp [B,hji.ne',not_lt_of_ge hji.le]
    rw [map_zero,ev_subst,ev_subst,←h _ _ hA hB,atM]
    congr 2
    funext ⟨i,j⟩
    rw [add_mul,one_mul,mul_add,mul_one]
    simp only [shift,map_add,eval_C,eval_X,oneM,quad,map_sum,map_mul,
      Matrix.add_apply,
      Matrix.mul_apply, A,B, Matrix.of_apply, apply_ite (eval x),map_zero]
    rcases lt_or_ge i j with q|q
    · simp [not_le_of_gt q,q]; ring
    · simp [not_lt_of_ge q,q]; ring
  apply MvPolynomial.funext
  intro x
  have he := ev_subst (fun w => x w - oneM w.1 w.2) (shift oneM) P
  rw [hp] at he
  simpa [shift] using he.symm

end Schaper
end
