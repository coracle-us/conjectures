import Onset.Bridge
import Onset.Statement
set_option autoImplicit false
noncomputable section
namespace Onset
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
variable {p r m n k a b d s t z : ℕ}


lemma mono (p : ℕ) [Fact p.Prime] : Monotone (W p) :=
  fun _ _ h => Nat.add_le_add (Nat.div_le_div_right h)
    (fac_mono p (Nat.div_le_div_right h))

lemma lower_cost (p i : ℕ) [Fact p.Prime] :
    padicValNat p (i !) + risingVal p (i+1) (i/(p-1)) = W p i := by
  rw [stable_increment,W,add_comm]

lemma origin (p r : ℕ) [Fact p.Prime] : stable p r ≤ loss p r 0 := by
  unfold stable loss
  apply sum_le_sum
  intro i _
  rw [Nat.sub_zero,←lower_cost p i]
  exact Nat.le_add_left _ _

lemma loss_succ (p s m : ℕ) :
    loss p (s+1) m = loss p s m + (W p s - m) := sum_range_succ _ _

lemma finish (p : ℕ) [Fact p.Prime] (h : W p s ≤ m) :
    loss p (s+1) m = 0 := by
  apply sum_eq_zero
  intro i hi
  exact Nat.sub_eq_zero_of_le ((mono p (Nat.le_of_lt_succ (mem_range.mp hi))).trans h)

lemma increase (p r m w : ℕ) (h : ∀ i < w, W p i ≤ m) :
    loss p r m ≤ loss p r (m+1) + (r-w) := by
  induction r with
  | zero => simp [loss]
  | succ r ih =>
    rw [loss_succ,loss_succ p r (m+1)]
    rcases lt_or_ge r w with he|he
    · have := h r he
      omega
    omega

lemma first_cross (h : m < W p s) :
    ∃ w ≤ s, m < W p w ∧ ∀ i < w, W p i ≤ m := by
  classical
  have hh : ∃ w, m < W p w := ⟨s,h⟩
  exact ⟨Nat.find hh,Nat.find_min' hh h,Nat.find_spec hh,
    fun _ hi => le_of_not_gt (Nat.find_min hh hi)⟩

lemma w_factor (p i : ℕ) [Fact p.Prime] :
    W p i = padicValNat p (p*(i/(p-1)))! := by
  rw [padicValNat_factorial_mul,W,add_comm]

lemma room [Fact p.Prime] (w : ℕ) :
    p*(w/(p-1)) ≤ w + w/(p-1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hl := Nat.div_mul_le_self w (p-1)
  rw [Nat.mul_sub,Nat.mul_one] at hl
  rw [mul_comm]
  omega

lemma costs [Fact p.Prime] {w : ℕ} (h : w ≤ s) :
    W p w ≤ padicValNat p (s !) ∨ ∃ k : ℕ,
      k*(p-1) + p*(s-w) < s+1 ∧
      W p w ≤ padicValNat p (s !) + risingVal p (s+1) (k+1) := by
  have hr := room (p:=p) w
  rw [w_factor]
  rcases le_total (w/(p-1)) (s-w) with he|he
  · exact Or.inl (fac_mono _ (by omega))
  refine Or.inr ⟨w/(p-1)-(s-w),?_,?_⟩
  · have hh := Nat.div_mul_le_self w (p-1)
    have hp := (Fact.out : p.Prime).one_lt
    have hb := Nat.mul_le_mul_right (p-1) he
    rw [Nat.sub_mul,mul_comm p]
    rw [Nat.mul_sub (s-w) p 1,mul_one] at hb ⊢
    omega
  rw [rising_factorial]
  exact fac_mono _ (by omega)

end Onset
