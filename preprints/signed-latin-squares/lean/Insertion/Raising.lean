import Ladder.Affine
/-! Inserting an edge as a singleton or into an existing circuit. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)

/-- Joining an existing transition. -/
def join (R : Type) [CommRing R] (v : Cell m) :
    Derivation R (RingX m R) (RingX m R) :=
  mkDerivation R (fun a => X (a.1,v.2)*X (v.1,a.2))

lemma join_C (v : Cell m) (a : R) : join R v (C a) = 0 :=
  (join R v).map_algebraMap a

lemma join_X (v a : Cell m) : join R v (X a) = X (a.1,v.2)*X (v.1,a.2) :=
  mkDerivation_X R _ _

lemma join_mul (v : Cell m) (P Q : RingX m R) :
    join R v (P*Q) = P*join R v Q+Q*join R v P := (join R v).leibniz _ _

lemma commute_join (v w : Cell m) (P : RingX m R) :
    join R v (join R w P) = join R w (join R v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [join_C,join_C,map_zero,map_zero]
  | add P Q ih ih' => rw [map_add,map_add,map_add,map_add,ih,ih']
  | mul_X P n ih =>
    simp only [join_mul,map_add,join_X,ih]
    ring

/-- Add a new singleton with parameter T. -/
def push (T : R) (v : Cell m) : Module.End R (RingX m R) :=
  (join R v).toLinearMap + LinearMap.mulLeft R (C T * X v)

lemma push_apply (T : R) (v : Cell m) (P : RingX m R) :
    push T v P = join R v P + C T * X v * P := rfl

lemma commute_push (T : R) (v w : Cell m) : Commute (push T v) (push T w) := by
  change push T v * push T w = push T w * push T v
  apply LinearMap.ext
  intro P
  simp only [Module.End.mul_apply,push_apply,map_add,join_mul,join_C,join_X,
    commute_join v w]
  ring

abbrev band (T : R) (m : ℕ) := Algebra.adjoin R (Set.range (push (m:=m) T))

lemma pairwise_push (T : R) (m : ℕ) : (Set.range (push (m:=m) T)).Pairwise Commute := by
  rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ _
  exact commute_push T v w

def basis (T : R) (v : Cell m) : band T m :=
  ⟨push T v,Algebra.subset_adjoin (Set.mem_range_self v)⟩

open scoped IsMulCommutative

def applyOp (T : R) : RingX m R →ₐ[R] Module.End R (RingX m R) :=
  let _ := Algebra.isMulCommutative_adjoin R (pairwise_push T m)
  (band T m).val.comp (aeval (basis T))

lemma op_X (T : R) (v : Cell m) : applyOp T (X v) = push T v := by
  let _ := Algebra.isMulCommutative_adjoin R (pairwise_push T m)
  unfold applyOp
  rw [AlgHom.comp_apply,aeval_X]
  rfl

lemma op_C (T a : R) (P : RingX m R) : applyOp T (C a) P = C a * P := by
  rw [show (C a:RingX m R) = algebraMap R _ a from rfl,(applyOp T).commutes]
  exact smul_eq_C_mul _ _

def moment (T : R) (P : RingX m R) : RingX m R := applyOp T P 1

lemma moment_X (T : R) (v : Cell m) (P : RingX m R) :
    moment T (X v * P) = push T v (moment T P) := by
  rw [moment,map_mul,op_X]
  rfl

end Insertion
