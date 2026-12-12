import Schaper.AtOne
/-! # Capelli identities in flag coordinates -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n : ℕ} {P : ZPoly n} {w : Fin n → ℤ}
lemma at_op (P Q : ZPoly n) : atM 1 (op Q P) = probe P Q := ev_op _ _ _
lemma atC (A : Square n) (c : ℤ) : atM A (C c) = c := eval_C _
lemma atX (A : Square n) (i j : Fin n) : atM A (X (i,j)) = A i j := eval_X _

lemma at_gen (A : Square n) : (atM A).mapMatrix (gen n) = A := by
  ext; exact atX _ _ _

lemma head_full (n : ℕ) : headD n n = (gen n).det := by
  rw [headD,dite_eq_left (le_refl n),cut]
  rfl

lemma at_full (A : Square n) : atM A (headD n n) = A.det := by
  rw [head_full,RingHom.map_det, at_gen]

lemma at_tri (A : Square n) : atM A.transpose (headD n n) = A.det := by
  rw [at_full,Matrix.det_transpose]

lemma full_action (L U : Square n) :
    action L.transpose U.transpose (headD n n) = C (L * U).det * headD n n := by
  apply check_all
  intro A
  rw [act_ev,at_full,map_mul,atC,at_full,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,Matrix.det_transpose]
  ring

theorem full_formula (hp : Semi P w) :
    headD n n * op (headD n n) P = C (eigen w id) * P := by
  apply sub_eq_zero.mp
  apply test_triangular
  intro L U hl hu
  have h := transfer hp L U hl hu (headD n n)
  have he : probe P (headD n n) = eigen w id := by
    rw [headD,dite_eq_left (le_refl n)]
    exact probe_diag hp (@id (Fin n)) strictMono_id
  rw [full_action,op_C_mul,map_mul,atC,at_op,he] at h
  rw [map_sub,map_mul,map_mul,at_full,atC,h,mul_comm,sub_self]

def co (i j : Fin n) : ZPoly n := (gen n).adjugate j i
lemma at_co (A : Square n) (i j : Fin n) : atM A (co i j) = A.adjugate j i := by
  unfold co
  change (atM A).mapMatrix (gen n).adjugate j i = _
  rw [RingHom.map_adjugate, at_gen]

lemma co_eq (i j : Fin (n+1)) :
    co i j = C ((-1 : ℤ)^(i.val+j.val)) * cut i.succAbove j.succAbove := by
  rw [co,Matrix.adjugate_fin_succ_eq_det_submatrix,map_pow,map_neg,map_one]; rfl

lemma co_one {P : ZPoly (n+1)} {w : Fin (n+1) → ℤ} (hp : Semi P w)
    (i j : Fin (n+1)) : atM 1 (op (co i j) P) =
    if i=j then eigen w i.succAbove else 0 := by
  rw [co_eq,op_C_mul,map_mul,atC,at_op]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,probe_diag hp _ (Fin.strictMono_succAbove i),←two_mul,
      pow_mul]; norm_num
  · rw [ite_eq_right h,probe_off hp _ _ (Fin.strictMono_succAbove i)
      (Fin.strictMono_succAbove j) (fun e => h (Fin.succAbove_left_injective e)),mul_zero]

open scoped Matrix
lemma co_action (L U : Square n) (i j : Fin n) :
    C (L*U).det * co i j =
    ∑ u, ∑ v, C (L i u * U v j) * action Lᵀ Uᵀ (co u v) := by
  apply check_all
  intro A
  have h : Uᵀ * (Lᵀ * A * Uᵀ).adjugate * Lᵀ = (L*U).det • A.adjugate := by
    rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,←Matrix.mul_assoc Uᵀ,
      Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
      Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.det_transpose,Matrix.det_transpose,smul_smul,mul_comm U.det,Matrix.det_mul]
  have ht := congrArg (fun W : Square n => W j i) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,sum_mul] at ht
  rw [map_mul,atC,at_co,←ht]
  simp only [map_sum,map_mul,atC,act_ev,at_co]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

def along (L U : Square n) (i j : Fin n) (z : Fin n → ℤ) :=
  ∑ u, (L i u * U u j) * z u

theorem co_formula {P : ZPoly (n+1)} {w : Fin (n+1) → ℤ}
    (hp : Semi P w) (L U : Square (n+1)) (hl : Lower L) (hu : Upper U)
    (i j : Fin (n+1)) :
    (L*U).det * atM (L*U) (op (co i j) P) =
    atM (L*U) P * along L U i j (fun l => eigen w l.succAbove) := by
  have h := congrArg (fun t => atM (L*U) (op t P)) (co_action L U i j)
  simp only [op_C_mul,op_sum] at h
  simp only [map_mul,atC,map_sum,transfer hp L U hl hu,co_one hp] at h
  rw [h,along,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
  ring

def raise (i j : Fin n) (P : ZPoly n) :=
  ∑ s, ∑ t, X (i,t) * X (s,j) * pderiv (s,t) P

lemma lin_action (L U : Square n) (i j : Fin n) :
    (∑ s, ∑ t, C ((L*U) i t * (L*U) s j) * X (s,t) : ZPoly n) =
    ∑ u, ∑ v, C (L i u * U v j) * action Lᵀ Uᵀ (X (v,u)) := by
  apply check_all
  intro A
  simp only [map_sum,map_mul,atC,act_ev,atX,Matrix.mul_apply,Matrix.transpose_apply,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  conv_lhs =>
    arg 2; ext s
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs =>
    arg 2; ext s
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

lemma along_weight (hp : Semi P w) (L U : Square n) (hl : Lower L) (hu : Upper U)
    (i j : Fin n) :
    atM (L*U) (raise i j P) = atM (L*U) P * along L U i j w := by
  have h := congrArg (fun t => atM (L*U) (op t P)) (lin_action L U i j)
  simp only [op_C_mul,op_sum,op_X] at h
  simp only [map_mul,atC,map_sum,transfer hp L U hl hu,at_op,probe_var hp] at h
  simp only [raise,map_sum,map_mul,atX]
  rw [h,along,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_ite,mul_zero,Fintype.sum_ite_eq']
  ring

lemma full_ne (n : ℕ) : headD n n ≠ 0 := by
  intro e
  have h := (semi_head (le_refl n)).unit
  rw [e,map_zero] at h
  exact zero_ne_one h

lemma full_lower (Q : ZPoly n) (hp : Semi (headD n n * Q) w) :
    op (headD n n) (headD n n * Q) = C (eigen w id) * Q := by
  exact mul_left_cancel₀ (full_ne n) ((full_formula hp).trans (mul_left_comm _ _ _))
end Schaper
end
