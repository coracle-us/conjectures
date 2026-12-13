import Passage.Coordinates
/-! Every polynomial used in the spanning argument stays in the same degree. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Passage
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
open Insertion (weigh model)
open Flags (Grid)
open Socle (value area)
open Ladder (Ex)
open Ladder (changeM)
open AlonTarsiConstants (lsubst_X)
variable {d : ℕ}

lemma value_degree (A : Grid m) :
    IsHomogeneous (value (Ladder.vars m R) A) (area A) := by
  apply IsHomogeneous.prod
  intro i _
  apply IsHomogeneous.prod
  intro j _
  simpa only [one_mul,Ladder.vars,Matrix.of_apply] using! (isHomogeneous_X R (i,j)).pow (A i j)

lemma changed_variable (U V : Mat m R) (w : Cell m) :
    IsHomogeneous (changeM U V (X w)) 1 := by
  rw [changeM,lsubst_X]
  apply IsHomogeneous.sum
  intro e _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

lemma lead_degree (U V : Mat m R) (i : Fin m) :
    IsHomogeneous (changeM U V (Insertion.lead R i)) (i.val+1) := by
  rw [show Insertion.lead R i=Insertion.box R (Fin.castLE i.isLt) (Fin.castLE i.isLt)
      from rfl,Insertion.box_sum,map_sum]
  apply IsHomogeneous.sum
  intro σ _
  rw [map_mul,Ladder.changeM_C,map_prod]
  have h := IsHomogeneous.prod univ
    (fun j => changeM U V (X (Fin.castLE i.isLt (σ j),Fin.castLE i.isLt j)))
    (fun _ => 1) (fun _ _ => changed_variable ..)
  simpa using (isHomogeneous_C _ (Insertion.sgn R σ)).mul h

lemma stack_degree (p d : ℕ) (U V : Mat m R) :
    IsHomogeneous (changeM U V (Insertion.stack R m p (Ladder.width d m)))
      (Ladder.size (Ladder.load m (p-1) d)) := by
  rw [Insertion.stack,map_prod,Ladder.size]
  refine IsHomogeneous.prod _ _ _ fun i _ => ?_
  rw [map_pow]
  exact (lead_degree U V i).pow _

lemma model_degree (A B : Grid m) (hd : d+p*area A=m*(m-1))
    (hB : area B + Ladder.size (Ladder.load m (p-1) d)=d) (U V : Mat m R) :
    IsHomogeneous (model p d A B U V) (m*(m-1)) := by
  have h := ((value_degree (R:=R) A).pow p).mul
    ((stack_degree p d U V).mul (value_degree B))
  rw [mul_comm (area A),add_comm (Ladder.size _),hB,add_comm,hd] at h
  exact h

lemma board_degree (m : ℕ) (R : Type) [CommRing R] :
    IsHomogeneous (Insertion.board m R) (m*(m-1)) := by
  have h := IsHomogeneous.prod univ (fun i => X (Insertion.arcs m i) : _ → RingX m R)
    (fun _ => 1) (fun _ _ => isHomogeneous_X R _)
  simpa only [Insertion.board,sum_const,card_univ,smul_eq_mul,mul_one,Rotation.arc_card,Fintype.card_fin] using h

end Passage
