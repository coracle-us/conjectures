import Quantum.Matrix

/-!
# Quantum integers in a local ring of residue parameter −1
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}
variable {Q : R} {ρ : R →+* ZMod p}

def qnum (Q : R) (a : ℕ) := ∑ i ∈ range a, Q^i

lemma map_num (f : R →+* S) (Q : R) (a : ℕ) :
    f (qnum Q a) = qnum (f Q) a := by simp [qnum]

lemma num_one (a : ℕ) : qnum (1:R) a = a := by simp [qnum]

lemma num_two (Q : R) : qnum Q 2 = 1+Q := by
  simp [qnum, sum_range_succ]

lemma num_add (Q : R) (a b : ℕ) :
    qnum Q (a+b) = qnum Q a + Q^a * qnum Q b := by
  simp [qnum,sum_range_add,mul_sum,pow_add]

lemma num_mul (Q : R) (a b : ℕ) :
    qnum Q (a*b) = qnum Q a * qnum (Q^a) b := by
  induction b with
  | zero => simp [qnum]
  | succ b ih =>
    rw [Nat.mul_succ,num_add,ih,pow_mul]
    unfold qnum
    rw [sum_range_succ, mul_add, mul_comm ((Q^a)^b)]

lemma num_odd (hb : ¬2 ∣ b) : qnum (-1:R) b = 1 := by
  have h : b = 2*(b/2)+1 := by omega
  rw [h,num_add,num_mul,num_two,pow_mul]
  simp [qnum]

structure Spot (ρ : R →+* ZMod p) (Q : R) : Prop where
  sign : ρ Q = -1
  units : ∀ a, ρ a ≠ 0 → IsUnit a

lemma Spot.num_unit (t : Spot ρ Q) (h : ρ x = 1) (ha : ¬p ∣ a) :
    IsUnit (qnum x a) := by
  apply t.units
  rw [map_num,h,num_one,Ne,ZMod.natCast_eq_zero_iff]
  exact ha

def step (Q : R) (p i : ℕ) := qnum (Q^(p^i)) p

def flag (a e : ℕ) := if e ∣ a then 1 else (0:ℕ)

lemma flag_mul (h : 0 < a) : flag (a*b) (a*k) = flag b k := by
  simp only [flag, Nat.mul_dvd_mul_iff_left h]

lemma Spot.prime_factors (t : Spot ρ Q) (hp : 2 ≤ p)
    (h : ρ x = 1) (ha : 0 < a) (hb : a < p^(n+1)) :
    Associated (qnum x a)
      (∏ i ∈ range n, step x p i ^ flag a (p^(i+1))) := by
  induction n generalizing a x with
  | zero =>
    rw [prod_range_zero, associated_one_iff_isUnit]
    exact t.num_unit h (fun hd => by
      have := Nat.le_of_dvd ha hd
      rw [zero_add,pow_one] at hb
      omega)
  | succ n ih =>
    by_cases hd : p ∣ a
    · obtain ⟨b,rfl⟩ := hd
      have hb1 : b < p^(n+1) := by
        rw [pow_succ' p (n+1)] at hb
        exact Nat.lt_of_mul_lt_mul_left hb
      have hb2 : 0 < b := Nat.pos_of_ne_zero (by intro hh; simp [hh] at ha)
      rw [num_mul, prod_range_succ', step, pow_zero, pow_one, zero_add, pow_one,
        flag, ite_eq_left (dvd_mul_right p b), pow_one, mul_comm (∏ _ ∈ _,_)]
      refine Associated.mul_left _ ((ih (x:=x^p) (by simp [h]) hb2 hb1).trans
        (Associated.of_eq ?_))
      apply prod_congr rfl
      intro i _
      rw [step,step,pow_succ' p (i+1),flag_mul (by omega : 0 < p),pow_succ' p i,pow_mul]
    · have he : (∏ i ∈ range (n+1), step x p i ^ flag a (p^(i+1))) = 1 := by
        apply prod_eq_one
        intro i _
        have hh : ¬p^(i+1) ∣ a := fun u => hd (dvd_trans (dvd_pow_self _ (by omega)) u)
        rw [flag, ite_eq_right hh, pow_zero]
      rw [he, associated_one_iff_isUnit]
      exact t.num_unit h hd

def base (Q : R) := 1+Q
def next (Q : R) (p : ℕ) := qnum (Q^2) p
def tails (Q : R) (p i : ℕ) := step (Q^2) p (i+1)

def powers (x y : R) (c : ℕ → R) (p n : ℕ) (u : ℕ → ℕ) :=
  x ^ u 2 * y ^ u (2*p) * higher c p n u

lemma Spot.factors (t : Spot ρ Q) (hp : Nat.Prime p)
    (ha : 0 < a) (hb : a < idx p (n+2)) :
    Associated (qnum Q a)
      (powers (base Q) (next Q p) (tails Q p) p n (flag a)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases he : 2 ∣ a
  · obtain ⟨b,rfl⟩ := he
    have hb1 : b < p^(n+1+1) := Nat.lt_of_mul_lt_mul_left hb
    have hd : ρ (Q^2) = 1 := by rw [map_pow, t.sign];ring
    rw [num_mul, num_two]
    refine (Associated.mul_left _ (t.prime_factors hp.two_le hd
      (by omega : 0 < b) hb1)).trans (Associated.of_eq ?_)
    rw [powers, prod_range_succ', higher, base, show flag (2*b) 2 = 1 from ite_eq_left (dvd_mul_right 2 b),pow_one,
      mul_comm (∏ _ ∈ _,_), ← mul_assoc, step,pow_zero,pow_one,pow_one,
      flag_mul (by decide : 0 < 2),next]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [tails, idx,flag_mul (by decide : 0 < 2)]
  · have hf : ∀ t, flag a (2*t) = 0 := fun t =>
      ite_eq_right fun hh => he (dvd_trans (dvd_mul_right 2 t) hh)
    have hx : flag a 2 = 0 := ite_eq_right he
    simp only [powers,higher,idx,hx,hf,pow_zero,prod_const_one,mul_one]
    rw [associated_one_iff_isUnit]
    apply t.units
    rw [map_num,t.sign,num_odd he]
    exact one_ne_zero

end Quantum
