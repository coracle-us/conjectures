import Insertion.Packets
import Insertion.Change
/-! One selected flag and an arbitrary integral parameter family. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
open Socle (area value)
open Ladder (changeM)
open Flags (Grid)

def model (p d : ℕ) (A B : Grid m) (U V : Mat m R) : RingX m R :=
  value (Ladder.vars m R) A ^ p *
    (changeM U V (stack R m p (Ladder.width d m)) * value (Ladder.vars m R) B)

lemma model_map (a : R →+* S) (p d : ℕ) (A B : Grid m) (U V : Mat m R) :
    MvPolynomial.map a (model p d A B U V) = model p d A B (U.map a) (V.map a) := by
  have hv (D : Grid m) : MvPolynomial.map a (value (Ladder.vars m R) D) =
      value (Ladder.vars m S) D := by
    simp only [value,Ladder.vars,Matrix.of_apply,map_prod,map_pow,map_X]
  have hh (i : Fin m) : MvPolynomial.map a (lead R i) = lead S i := by
    rw [show lead R i = box R (Fin.castLE i.isLt) (Fin.castLE i.isLt) from rfl,
      show lead S i = box S (Fin.castLE i.isLt) (Fin.castLE i.isLt) from rfl,box_sum,box_sum]
    simp only [map_sum,map_prod,map_mul,map_X,sgn,map_intCast]
  simp only [model,map_mul,map_pow,hv,Ladder.change_map,stack,map_prod,hh]

lemma op_price (a : ℤ[X] →+* R) (T : ℤ[X]) (hp : 2 ≤ p)
    {h : ℕ} (hh : h ≤ m*(p-1)) (U V : Mat m R) (P : RingX m R) :
    C (a (Retain.price p h T)) ∣ moment (a T) (changeM U V (stack R m p h)*P) := by
  rw [mul_comm,moment,map_mul (applyOp _),Module.End.mul_apply,← moment,
    change_moment,stack_eigen a T hp hh,map_mul,Ladder.changeM_C,op_factor]
  exact dvd_mul_right _ _

lemma combine_price (T b : R) (P Q : RingX m R) (hs : Sends p T k P)
    (hh : C b ∣ moment T Q) :
    (p:R)^k*b ∣ weigh T (P*Q) := by
  obtain ⟨f,hf⟩ := hh
  rw [weigh,moment,map_mul (applyOp _),Module.End.mul_apply,← moment,hf,op_factor,
    map_mul,eval_C,mul_comm ((p:R)^k)]
  obtain ⟨g,hg⟩ := hs f
  rw [hg,map_mul,map_pow,map_natCast]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_right _ _)

variable {d : ℕ}

lemma model_price (a : ℤ[X] →+* R) [IsDomain S] [Fact p.Prime] [CharP S p]
    {b : R →+* S} (hb : Detect p b)
    (hm : 0 < m) (hp : 5 ≤ p) (A B : Grid m) (hd : d+p*area A=m*(m-1)) (U V : Mat m R) :
    ∃ c ∈ Summit.precision p m, a c ∣
        weigh (a (Retain.centre p (m-1))) (model p d A B U V) := by
  have ht : b (a (Retain.centre p (m-1))) = -((m-1:ℕ):S) := by
    rw [Retain.centre,map_sub,map_mul,map_natCast,map_natCast,map_sub,map_mul,
      map_natCast,map_natCast,CharP.cast_eq_zero S p,zero_mul,zero_sub]
  have hw := (Retain.width_shift (p:=p) (by omega) hm hd).1
  have hwm := (Nat.le_add_left _ _).trans hw.symm.le
  have hl : Ladder.width d m ≤ m*(p-1) :=
    le_trans (by omega : Ladder.width d m ≤ m) (Nat.le_mul_of_pos_right m (by omega))
  refine ⟨_,Retain.reach hp hm hd,?_⟩
  rw [map_mul,map_pow,map_natCast,model]
  exact combine_price _ _ _ _ (packets hb ht A) (op_price a _ (by omega) hl U V _)

end Insertion
