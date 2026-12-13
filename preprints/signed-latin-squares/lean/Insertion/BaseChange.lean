import Insertion.Frobenius
import Insertion.Circuit
/-! Base change and the contribution of one packet to integral content. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial

lemma map_join (a : R →+* S) (v : Cell m) (f : RingX m R) :
    MvPolynomial.map a (join R v f) = join S v (MvPolynomial.map a f) := by
  induction f using MvPolynomial.induction_on with
  | C x => rw [join_C,map_C,join_C,map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f w ih => simp only [join_mul,join_X,map_add,map_mul,map_X,ih]

lemma map_push (a : R →+* S) (T : R) (v : Cell m) (f : RingX m R) :
    MvPolynomial.map a (push T v f) = push (a T) v (MvPolynomial.map a f) := by
  simp only [push_apply,map_add,map_join,map_mul,map_C,map_X]

lemma map_op (a : R →+* S) (T : R) (P f : RingX m R) :
    MvPolynomial.map a (applyOp T P f) =
      applyOp (a T) (MvPolynomial.map a P) (MvPolynomial.map a f) := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C x => rw [op_C,map_mul,map_C,op_C]
  | add P Q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | mul_X P w ih =>
    rw [map_mul (applyOp T),Module.End.mul_apply,op_X,ih,map_push,map_mul,
      map_X,map_mul (applyOp (a T)),op_X,Module.End.mul_apply]

lemma map_moment (a : R →+* S) (T : R) (P : RingX m R) :
    MvPolynomial.map a (moment T P) = moment (a T) (MvPolynomial.map a P) := by
  rw [moment,moment,map_op,map_one]

def weigh (T : R) (P : RingX m R) := eval (identityAt m R) (moment T P)
lemma weigh_add (T : R) (P Q : RingX m R) :
    weigh T (P+Q) = weigh T P+weigh T Q := by
  simp only [weigh,moment,map_add,LinearMap.add_apply]
lemma weigh_mul (T b : R) (P : RingX m R) :
    weigh T (C b * P) = b * weigh T P := by
  rw [weigh,moment,map_mul (applyOp T),Module.End.mul_apply,op_C,map_mul,eval_C]
  rfl

lemma map_weigh (a : R →+* S) (T : R) (P : RingX m R) :
    a (weigh T P) = weigh (a T) (MvPolynomial.map a P) := by
  rw [weigh,weigh,← map_moment]
  generalize moment T P = f
  induction f using MvPolynomial.induction_on with
  | C x => rw [eval_C,map_C,eval_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f w ih => simp only [map_mul,ih,eval_X,map_X,identityAt,apply_ite a,map_one,map_zero]

end Insertion
