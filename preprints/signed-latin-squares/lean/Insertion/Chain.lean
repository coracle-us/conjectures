import Insertion.Minor
import Retain.Budget
/-! An integral eigenvalue formula for every nested flag used here. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
variable {h : ℕ}

def lead (R : Type) [CommRing R] (i : Fin m) : RingX m R :=
  Ladder.head (Ladder.vars m R) i
def stack (R : Type) [CommRing R] (m p h : ℕ) : RingX m R :=
  ∏ i : Fin m, lead R i ^ min (p-1) (h-i.val*(p-1))

lemma lead_eigen (T : R) (i : Fin m) :
    moment T (lead R i) = C (falling T (i.val+1)) * lead R i := by
  have h := box_eigen T (Fin.castLE i.isLt) (Fin.castLE i.isLt)
  rw [Fintype.card_fin] at h
  exact h

lemma pass_lead (R : Type) [CommRing R] {i j : Fin m} (hij : i ≤ j) :
    Pass (lead R j) (lead R i) := by
  apply Pass.minor (Fin.castLE i.isLt) (Fin.castLE i.isLt)
  intro u v
  have e := Nat.succ_le_succ (Fin.val_fin_le.mpr hij)
  exact join_column _ (Fin.castLE j.isLt) (Fin.castLE j.isLt) (Fin.castLE e v) rfl

lemma pass_stack (R : Type) [CommRing R] (hp : 2 ≤ p) (j : Fin m) (he : j.val=h/(p-1)) :
    Pass (lead R j) (stack R m p h) := by
  apply Pass.prod
  intro i _
  by_cases hi : i ≤ j
  · exact (pass_lead R hi).pow _
  · have hj : h < i.val * (p-1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
    rw [Nat.sub_eq_zero_of_le hj.le,_root_.min_zero,pow_zero]
    exact Pass.one _

lemma cap (hp : 2 ≤ p) (i j : Fin m) (he : j.val=h/(p-1)) :
    min (p-1) (h+1-i.val*(p-1)) = min (p-1) (h-i.val*(p-1)) + if i=j then 1 else 0 := by
  have h1 := Nat.div_mul_le_self h (p-1)
  have h2 := Nat.lt_div_mul_add (a:=h) (show 0 < p-1 by omega)
  split_ifs with hij
  · subst i
    rw [he]
    omega
  rcases lt_or_gt_of_ne hij with hi|hi
  · have h3 := Nat.mul_le_mul_right (p-1) (show i.val+1 ≤ h/(p-1) by omega)
    rw [Nat.succ_mul] at h3
    omega
  · have h3 : h < i.val*(p-1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
    omega

lemma stack_succ (R : Type) [CommRing R] (hp : 2 ≤ p) (j : Fin m) (he : j.val=h/(p-1)) :
    stack R m p (h+1) = stack R m p h * lead R j := by
  simp only [stack,cap hp _ j he,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single j]
  · simp
  · intro i _ hij
    rw [ite_eq_right hij,pow_zero]
  · simp

theorem stack_eigen (a : ℤ[X] →+* R) (T : ℤ[X]) (hp : 2 ≤ p) (hh : h ≤ m*(p-1)) :
    moment (a T) (stack R m p h) =
      C (a (Retain.price p h T)) * stack R m p h := by
  induction h generalizing T with
  | zero => simp [moment,Retain.price,stack]
  | succ h ih =>
    let j : Fin m := ⟨h/(p-1),(Nat.div_lt_iff_lt_mul (by omega)).mpr hh⟩
    have ht := pass_stack (p:=p) (h:=h) R hp j rfl (a T) 1
    rw [mul_one,← moment] at ht
    have hs := ih (T+1) (by omega)
    rw [map_add,map_one] at hs
    have hu : a (∏ i ∈ range (h/(p-1)+1), (T-i)) = falling (a T) (j.val+1) := by
      simp only [falling,map_prod,map_sub,map_natCast,j]
    rw [stack_succ R hp j (h:=h) rfl,moment,map_mul (applyOp (a T)),Module.End.mul_apply,
      ← moment,lead_eigen,← smul_eq_C_mul,map_smul,smul_eq_C_mul,ht,hs,
      Retain.price_succ,map_mul,hu,map_mul]
    ring

end Insertion
