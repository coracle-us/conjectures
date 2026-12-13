import Insertion.Chain
import Ladder.Subst
/-! Left and right substitutions intertwine the moment, including singular matrices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open Ladder (changeM changeM_C coord)
open AlonTarsiConstants (lsubst_X)

def cross (m : ℕ) : (Cell m × Cell m) ≃ (Cell m × Cell m) where
  toFun z := ((z.1.1,z.2.2),(z.2.1,z.1.2))
  invFun z := ((z.1.1,z.2.2),(z.2.1,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def mixed (U V : Mat m R) (v : Cell m) (P : RingX m R) :=
  ∑ x, C (coord U V v x) * join R x P

lemma mixed_X (U V : Mat m R) (v w : Cell m) :
    mixed U V v (changeM U V (X w)) = changeM U V (join R v (X w)) := by
  rw [join_X,map_mul]
  simp only [changeM,lsubst_X,mixed,map_sum,join_mul,join_C,mul_zero,add_zero,
    join_X,mul_sum,sum_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (cross m)
  intro z
  simp only [cross,Equiv.coe_fn_mk,coord,map_mul]
  ring

lemma mixed_mul (U V : Mat m R) (v : Cell m) (P Q : RingX m R) :
    mixed U V v (P*Q)=P*mixed U V v Q+Q*mixed U V v P := by
  simp only [mixed,join_mul,mul_add,mul_sum,sum_add_distrib,mul_left_comm P,mul_left_comm Q]

lemma mixed_change (U V : Mat m R) (v : Cell m) (P : RingX m R) :
    mixed U V v (changeM U V P) = changeM U V (join R v P) := by
  induction P using MvPolynomial.induction_on with
  | C x => simp [mixed]
  | add P Q h1 h2 =>
    simp only [mixed,map_add,mul_add,sum_add_distrib] at *
    rw [h1,h2]
  | mul_X P w ih =>
    rw [map_mul,mixed_mul,ih,mixed_X,join_mul,map_add,map_mul,map_mul]

lemma changed_X (T : R) (U V : Mat m R) (v : Cell m) (P : RingX m R) :
    applyOp T (changeM U V (X v)) (changeM U V P) = changeM U V (push T v P) := by
  rw [push_apply,map_add,← mixed_change,map_mul,map_mul,changeM_C]
  simp only [changeM,lsubst_X,map_sum,LinearMap.sum_apply,map_mul (applyOp T),
    Module.End.mul_apply,op_C,op_X,push_apply,mul_add,sum_add_distrib,mul_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

theorem change_moment (T : R) (U V : Mat m R) (P : RingX m R) :
    moment T (changeM U V P) = changeM U V (moment T P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [moment]
  | add P Q h1 h2 =>
    simp only [moment,map_add,LinearMap.add_apply] at *
    rw [h1,h2]
  | mul_X P w ih =>
    rw [mul_comm,moment_X,map_mul,moment,map_mul (applyOp T),Module.End.mul_apply,
      ← moment,ih,changed_X]

end Insertion
