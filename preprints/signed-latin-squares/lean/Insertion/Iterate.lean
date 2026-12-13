import Insertion.Ad
/-! The two small powers needed for nilpotence. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)

lemma join_pow (v : Cell m) (k : ℕ) :
    join R v (X v ^ k) = k * (X v : RingX m R)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ k,join_mul,join_X,ih,Nat.cast_succ]
    simp only [Prod.mk.eta]
    ring

lemma join_nat (v : Cell m) (k : ℕ) : join R v k = 0 := by
  simpa only [map_natCast] using join_C (R:=R) v (k:R)

lemma iterated (v w : Cell m) (k : ℕ) :
    (join R v)^[k+1] (X w) =
      ((k+1)! : RingX m R)*X (w.1,v.2)*X (v.1,w.2)*X v^k := by
  induction k with
  | zero => simp [join_X]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [join_mul,join_X,join_pow,join_nat,Prod.mk.eta,
      Nat.factorial_succ (k+1),Nat.cast_mul,Nat.cast_succ]
    ring

lemma iterated_one (T : R) (v : Cell m) (k : ℕ) :
    (push T v^k) 1 = C (∏ i ∈ range k, (T+i))*X v^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,push_apply,join_mul,join_C,join_pow,
      prod_range_succ,map_mul,map_add,map_natCast]
    ring


lemma kill_cell (p : ℕ) [hp : Fact p.Prime] [CharP R p] (v w : Cell m) :
    (join R v)^[p] (X w) = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  rw [Nat.succ_eq_add_one] at hk
  have hc : ((k+1)!:RingX m R)=0 := by
    rw [← hk,CharP.cast_eq_zero_iff _ p]
    exact Nat.dvd_factorial hp.out.pos le_rfl
  rw [hk,iterated,hc,zero_mul,zero_mul,zero_mul]

lemma kill_one (p : ℕ) [hp : Fact p.Prime] [CharP R p] (v : Cell m) (r : ℕ) :
    (push (-(r:R)) v^p) 1 = 0 := by
  have hr : ((r%p:ℕ):R)=(r:R) := by
    have h := congrArg (fun x : ℕ => (x:R)) (Nat.div_add_mod r p)
    simpa only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero R p,zero_mul,zero_add] using h
  rw [iterated_one,prod_eq_zero (mem_range.mpr (Nat.mod_lt r hp.out.pos)),map_zero,zero_mul]
  rw [hr,neg_add_cancel]

end Insertion
