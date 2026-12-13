import Insertion.Raising
/-! The pth power of an insertion operator commutes with every variable.
We use only the binomial identity for commuting left and right multiplications. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)

section General
variable {A : Type} [Ring A] [Algebra R A]

def adj (R : Type) [CommRing R] [Algebra R A] (U : A) : Module.End R A :=
  LinearMap.mulLeft R U - LinearMap.mulRight R U

lemma adj_apply (R : Type) [CommRing R] [Algebra R A] (U W : A) :
    adj R U W = U*W-W*U := rfl

lemma left_pow (R : Type) [CommRing R] [Algebra R A] (U W : A) (n : ℕ) :
    ((LinearMap.mulLeft R U : Module.End R A)^n) W = U^n*W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,LinearMap.mulLeft_apply,pow_succ',mul_assoc]

lemma right_pow (R : Type) [CommRing R] [Algebra R A] (U W : A) (n : ℕ) :
    ((LinearMap.mulRight R U : Module.End R A)^n) W = W*U^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,LinearMap.mulRight_apply,pow_succ,mul_assoc]

lemma adj_frob (R : Type) [CommRing R] [Algebra R A] (p : ℕ) [Fact p.Prime]
    [CharP (Module.End R A) p] (U W : A) :
    (adj R U ^ p) W = U^p*W-W*U^p := by
  have h : Commute (LinearMap.mulLeft R U : Module.End R A) (LinearMap.mulRight R U) := by
    apply LinearMap.ext
    intro x
    exact (mul_assoc U x U).symm
  rw [adj,sub_pow_char_of_commute p h,LinearMap.sub_apply,left_pow,right_pow]

end General

lemma ad_step (T : R) (v : Cell m) (P : RingX m R) :
    adj R (push T v) (LinearMap.mulLeft R P) =
      LinearMap.mulLeft R (join R v P) := by
  rw [adj_apply]
  apply LinearMap.ext
  intro f
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.mulLeft_apply,
    push_apply,join_mul]
  ring

lemma ad_induct (T : R) (v : Cell m) (P : RingX m R) (n : ℕ) :
    (adj R (push T v)^n) (LinearMap.mulLeft R P) =
      LinearMap.mulLeft R ((join R v)^[n] P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,ad_step,Function.iterate_succ_apply']

end Insertion
