import Cube.Expand
/-! Apply the additive result to multiplicative sequences over truncated rings. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
open Leading
variable {R S : Type} [CommRing R] [CommRing S] {φ : ℤ[X] →+* R}
variable {x a b : R} {l : List ℕ}

abbrev GroupOf (R : Type) [CommRing R] := Additive Rˣ
def val (a : GroupOf R) : R := a.toMul.val

lemma val_inj : Function.Injective (val (R:=R)) := by
  intro a b h
  exact Additive.toMul.injective (Units.ext h)

lemma valU (a : GroupOf R) : IsUnit (val a) := a.toMul.isUnit
lemma val_zero : val (0:GroupOf R) = 1 := rfl
lemma val_plus (a b : GroupOf R) : val (a+b) = val a * val b := rfl
lemma val_minus (a b : GroupOf R) : val (a-b) = val a * Ring.inverse (val b) := by
  rw [val,val,val,Ring.inverse_unit]
  rfl

lemma val_times (n : ℕ) (a : GroupOf R) : val (n • a) = val a ^ n := by
  induction n with
  | zero => rw [zero_smul,val_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,val_plus,ih,pow_succ]

def reduce (ψ : R →+* S) : GroupOf R →+ GroupOf S :=
  MonoidHom.toAdditive (Units.map ψ.toMonoidHom)

lemma val_reduce (ψ : R →+* S) (a : GroupOf R) : val (reduce ψ a) = ψ (val a) := rfl

def seq (hx : IsNilpotent (φ X)) (n : ℕ) : GroupOf R :=
  Additive.ofMul ((profile hx).unit n).unit

lemma val_seq (hx : IsNilpotent (φ X)) (n : ℕ) :
    val (seq hx n) = φ (P n) := rfl

lemma val_power (f : ℕ → GroupOf R) (k n : ℕ) :
    val (act (X^k) f n) = H (val ∘ f) k n := by
  induction k generalizing n with
  | zero => rw [pow_zero,act_one];rfl
  | succ k ih =>
    rw [act_power,act_X,val_minus,ih,ih,H,Cumulants.mDiff]

lemma val_iter (hx : IsNilpotent (φ X)) (k n : ℕ) :
    val (act (X^k) (seq hx) n) = H (φ ∘ P) k n := val_power _ _ _

lemma seq_stop (hx : IsNilpotent (φ X)) {r : ℕ} (hr : φ X^r=0) (hj : r+2 ≤ j) :
    act (X^j) (seq hx) = 0 := by
  funext n
  apply val_inj
  rw [val_iter,Pi.zero_apply,val_zero,(profile hx).truncate hr hj]

lemma reduce_seq (hx : IsNilpotent (φ X)) (ψ : R →+* S)
    (hy : IsNilpotent ((ψ.comp φ) X)) :
    reduce ψ ∘ seq hx = seq hy := by
  funext n
  apply val_inj
  rfl

lemma act_first (hx : IsNilpotent (φ X)) (k p n : ℕ) :
    val (act (X^k*A p) (seq hx) n) = H (Cumulants.mDiff p (φ ∘ P)) k n := by
  rw [act_mul,val_power]
  have he : val ∘ act (A p) (seq hx) = Cumulants.mDiff p (φ ∘ P) := by
    funext n
    rw [Function.comp_apply,act_A,val_minus,val_seq,val_seq]
    rfl
  rw [he]

lemma act_last (hx : IsNilpotent (φ X)) (k p n : ℕ) :
    val (act (X^k*C (p:ℤ)) (seq hx) n) = (H (φ ∘ P) k n)^p := by
  rw [mul_comm,act_mul,act_C,natCast_zsmul,Pi.smul_apply,val_times,val_iter]

lemma combine (u v : GroupOf R) (k : ℕ) (h : val u^(k+1) = a * val v^k) :
    val ((k+1) • u - k • v)=a := by
  rw [val_minus,val_times,val_times,h,Ring.mul_inverse_cancel_right _ _ ((valU _).pow _)]

end Cube
