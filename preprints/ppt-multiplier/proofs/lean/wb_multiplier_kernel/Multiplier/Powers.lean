import Multiplier.Resource

/-! Each step appends one bipartite factor, with parties kept together. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped Kronecker ComplexOrder

def Levels (A K : Type) (n : ℕ) : Type := Nat.rec A (fun _ T => T × K) n

variable {A B K L : Type}

instance levelsFintype [Fintype A] [Fintype K] (n : ℕ) : Fintype (Levels A K n) :=
  Nat.rec (motive:=fun t => Fintype (Levels A K t)) (inferInstanceAs (Fintype A))
    (fun t ih => by
      letI : Fintype (Levels A K t) := ih
      exact inferInstanceAs (Fintype (Levels A K t × K))) n

instance levelsDecEq [DecidableEq A] [DecidableEq K] (n : ℕ) : DecidableEq (Levels A K n) :=
  Nat.rec (motive:=fun t => DecidableEq (Levels A K t)) (inferInstanceAs (DecidableEq A))
    (fun t ih => by
      letI : DecidableEq (Levels A K t) := ih
      exact inferInstanceAs (DecidableEq (Levels A K t × K))) n

/-- A partner followed by n identical copies. -/
def copies (X : Op A B) (Y : Op K L) (n : ℕ) : Op (Levels A K n) (Levels B L n) :=
  Nat.rec (motive:=fun t => Op (Levels A K t) (Levels B L t)) X (fun _ Z => par Z Y) n

theorem copies_pt (X : Op A B) (Y : Op K L) (n : ℕ) :
    pt (copies X Y n) = copies (pt X) (pt Y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pt (par (copies X Y n) Y) = par (copies (pt X) (pt Y) n) (pt Y)
    rw [par_pt,ih]

variable [Fintype A] [Fintype B] [Fintype K] [Fintype L]
variable {X W : Op A B} {Y : Op K L} {a s r l : ℕ} {p : ℝ}

theorem State.copies (hx : State X) (hy : State Y) (n : ℕ) : State (copies X Y n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ih.par hy

theorem PPT.copies (hx : PPT X) (hy : PPT Y) (n : ℕ) : PPT (copies X Y n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ih.par hy

theorem Bound.copies (hx : Bound r X) (hy : Bound s Y) (n : ℕ) :
    Bound (r*s^n) (copies X Y n) := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact hx
  | succ n ih => rw [pow_succ,←Nat.mul_assoc]; exact ih.par hy

theorem Converts.copies_exact (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (hy : Bound s Y) (hx : Exact r X) (n : ℕ) :
    Exact (r*s^n) (copies X Y n) := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact hx
  | succ n ih =>
    rw [pow_succ,←Nat.mul_assoc]
    exact hc.exact ha hs hy ih

theorem Converts.copies_bp (ha : 0 < a) (hs : 0 < s) (hc : Converts a (a*s) Y)
    (hy : Bound s Y) (hl : a ∣ l) (n : ℕ) :
    BP l (copies W Y n) ↔ BP (l*s^n) W := by
  induction n generalizing l with
  | zero => rw [pow_zero,mul_one]; rfl
  | succ n ih =>
    change BP l (par (copies W Y n) Y) ↔ _
    rw [hc.bp_iff ha hs hy hl,ih (dvd_mul_of_dvd_left hl s),pow_succ',Nat.mul_assoc]

theorem universal_multiplier (h : Admissible a s p) (hx : X.PosSemidef) (n : ℕ) :
    number (copies X (tau a s p) n) = s^n * number X := by
  rw [Nat.mul_comm (s^n) (number X)]
  exact ((tau_converts h.a_ge h.s_pos h.pos).copies_exact h.a_pos h.s_pos
    (tau_costs h).2.1.1 (exact_number hx) n).eq

theorem tensor_test (h : Admissible a s p) (hl : a ∣ l) (W : Op A B) (n : ℕ) :
    BP l (copies W (tau a s p) n) ↔ BP (l*s^n) W :=
  (tau_converts h.a_ge h.s_pos h.pos).copies_bp h.a_pos h.s_pos (tau_costs h).2.1.1 hl n

theorem multiplier_and_test (h : Admissible a s p) (hx : State X)
    (W : Op A B) (hl : a ∣ l) (n : ℕ) :
    PPT (tau a s p) ∧ number (tau a s p) = s ∧ number (pt (tau a s p)) = 2 ∧
    State (copies X (tau a s p) n) ∧ number (copies X (tau a s p) n) = s^n * number X ∧
    (BP l (copies W (tau a s p) n) ↔ BP (l*s^n) W) := by
  obtain ⟨hp,hs,ht⟩ := tau_costs h
  exact ⟨hp,hs.eq,ht.eq,hx.copies hp.1 n,universal_multiplier h hx.1 n,tensor_test h hl W n⟩

end Multiplier
