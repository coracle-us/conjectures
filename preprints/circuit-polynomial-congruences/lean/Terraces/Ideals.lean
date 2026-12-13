import Voltage.Flow
import Voltage.Double
/-! Ideals indexed by the number of possible remaining independent gradients. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


def prime (p : ℕ) : Ideal ℤ[X] := Ideal.span {(p:ℤ[X])}
def packet (p : ℕ) : Ideal ℤ[X] := prime p * jet p ⊔ jet p ^ p
def term (p r s : ℕ) : Ideal ℤ[X] := prime p ^ r * jet p ^ s

def lost (a r : ℕ) := a.choose 2 - (r+1).choose 2
def threshold (p a m r : ℕ) := r^2 + p * lost a r + a*m
def steps (p a m : ℕ) : Ideal ℤ[X] := ⨆ r : ℕ, ⨆ _ : r < a, term p r (threshold p a m r)
def level (p a m r : ℕ) := min (r^2) (r*(p-m)) + p * lost a r + a*m
def stairs (p a m : ℕ) : Ideal ℤ[X] := ⨆ r : ℕ, ⨆ _ : r < a, term p r (level p a m r)
def target (p a m : ℕ) : Ideal ℤ[X] := prime p ^ a ⊔ stairs p a m
def removed (p h r : ℕ) : Ideal ℤ[X] := prime p ^ (h-2*r) * packet p ^ r

variable {p a m r s u v h b : ℕ}

lemma p_mem (p : ℕ) : (p:ℤ[X]) ∈ prime p := Ideal.mem_span_singleton.mpr (dvd_refl _)

lemma prime_le (p : ℕ) : prime p ≤ jet p :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Rotation.prime_mem p))

lemma lp (p i : ℕ) : prime p ^ i ≤ jet p ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact Ideal.mul_mono ih (prime_le p)

lemma term_le (hr : r ≤ u) (hs : r+s ≤ u+v) :
    term p u v ≤ term p r s := by
  unfold term
  calc
    _ = prime p ^ r * (prime p ^ (u-r) * jet p ^ v) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    _ ≤ prime p ^ r * (jet p ^ (u-r) * jet p ^ v) :=
      Ideal.mul_mono le_rfl (Ideal.mul_mono (lp _ _) le_rfl)
    _ ≤ _ := by
      rw [← pow_add]
      exact Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right (by omega))

lemma term_mul : term p r s * term p u v = term p (r+u) (s+v) := by
  simp only [term, pow_add]
  ac_rfl

lemma steps_le (hr : r < a) : term p r (threshold p a m r) ≤ steps p a m :=
  le_iSup_of_le r (le_iSup_of_le hr le_rfl)

lemma twice (a : ℕ) : 2*a.choose 2 = a*(a-1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ a 1, Nat.choose_one_right, mul_add, ih,
      Nat.succ_sub_one]
    cases a with
    | zero => rfl
    | succ a => rw [Nat.succ_sub_one]; ring

lemma cost (p a m r : ℕ) (hp : 2 ≤ p) (hr : r < a) :
    r+threshold p a m r = a*(a-1)+a*m+(p-2)*lost a r := by
  have hh : 2*lost a r + (r+1)*r = a*(a-1) := by
    have hr' : (r+1).choose 2 ≤ a.choose 2 := Nat.choose_le_choose _ hr
    have H := twice (r+1)
    rw [Nat.add_sub_cancel] at H
    unfold lost
    have := twice a
    omega
  have H : p*lost a r = (p-2)*lost a r + 2*lost a r := by
    rw [← add_mul, Nat.sub_add_cancel hp]
  unfold threshold
  rw [H,← hh]
  ring

lemma term_steps (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hv : a*(a-1)+a*m+(p-2)*b ≤ u+v)
    (hb : a*(a-1) ≤ 2*b + (u+1)*u) :
    term p u v ≤ steps p a m := by
  by_cases hu : u < a
  · refine (term_le le_rfl ?_).trans (steps_le hu)
    rw [cost _ _ _ _ hp hu]
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (p-2) ?_) _) hv
    have H := twice (u+1)
    rw [Nat.add_sub_cancel] at H
    have := twice a
    unfold lost
    omega
  · have h1 : a-1 < a := by omega
    refine (term_le (by omega) ?_).trans (steps_le h1)
    rw [cost _ _ _ _ hp h1, lost,Nat.sub_add_cancel ha,Nat.sub_self,mul_zero]
    omega

end Terraces
