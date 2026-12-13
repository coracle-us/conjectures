import Quantum.Boundary

/-!
# Bounding the hook contribution at the primitive 2p root
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}

def idx (p i : ℕ) := 2 * p^i
def ram (p : ℕ) := if p=2 then 2 else p-1

def cap (r m p n : ℕ) := ram p *
  ∑ i ∈ range n, (hooks r m (idx p (i+2)) - initial m r (idx p (i+2)))

lemma sub_hooks (m r e : ℕ) : initial m r e ≤ hooks r m e := by
  unfold initial hooks
  exact sum_le_sum fun j _ => Nat.sub_le_sub_left (Nat.div_le_self ..) _

lemma floor_sum (m : ℕ) (hp : 0 < p) : ∑ j ∈ range p, (m+j)/p = m := by
  induction m with
  | zero =>
    exact sum_eq_zero fun i hi => Nat.div_eq_of_lt (by simpa using (mem_range.mp hi))
  | succ m ih =>
    have hr := sum_range_succ' (fun j => (m+j)/p) p
    rw [sum_range_succ, ih, Nat.add_div_right _ hp] at hr
    have he : ∑ j ∈ range p, (m.succ+j)/p = ∑ j ∈ range p, (m+(j+1))/p :=
      sum_congr rfl fun j _ => by rw [show m.succ+j=m+(j+1) by omega]
    rw [he]
    simp only [add_zero] at hr
    omega

lemma legendre_bound (hp : 2 ≤ p) (n t : ℕ) :
    (p-1) * (∑ i ∈ range n, t / p^(i+1)) ≤ t-1 := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have he : ∑ i ∈ range n, t / p^(i+1+1) =
        ∑ i ∈ range n, t/p / p^(i+1) := by
      apply sum_congr rfl
      intro i _
      rw [Nat.div_div_eq_div_mul, pow_succ' p (i+1)]
    rw [sum_range_succ', he, pow_one, mul_add]
    have ht := ih (t / p)
    by_cases ht' : t/p = 0
    · rw [ht'] at ht ⊢
      omega
    have hp1 : 1 ≤ t/p := Nat.pos_of_ne_zero ht'
    have hx : t/p ≤ p*(t/p) := Nat.le_mul_of_pos_left _ (by omega)
    have hh := Nat.mul_div_le t p
    rw [Nat.sub_mul p 1 (t/p), one_mul]
    omega

lemma cap_basic (h : p ≠ 2) (hp : 2 ≤ p) (m r n : ℕ) :
    cap r m p n ≤ ∑ j ∈ range r, ((m+j)/(2*p)-1) := by
  unfold cap ram
  rw [ite_eq_right h]
  refine le_trans (b := (p-1) * ∑ i ∈ range n, ∑ j ∈ range r, ((m+j) / idx p (i+2))) ?_ ?_
  · apply Nat.mul_le_mul_left
    refine sum_le_sum fun i _ => le_trans (Nat.sub_le _ _) ?_
    exact sum_le_sum fun j _ => Nat.sub_le _ _
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  convert legendre_bound hp n ((m+j)/(2*p)) using 2
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, idx, mul_assoc, ← pow_succ' p (i+1)]

lemma cap_odd (h : p ≠ 2) (hp : 2 ≤ p) (hi : r < 2*p) (m n : ℕ) :
    cap r m p n ≤ m-r := by
  refine le_trans (cap_basic h hp m r n) ?_
  by_cases hm : 2*p ≤ m
  · have hs : (∑ j ∈ range r, ((m+j)/(2*p)-1)) + r =
        ∑ j ∈ range r, ((m+j)/(2*p)) := by
      conv_lhs => rhs; rw [show r = ∑ _ ∈ range r, (1:ℕ) by simp]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => Nat.sub_add_cancel ?_
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have ht : ∑ j ∈ range r, ((m+j)/(2*p)) ≤ m := by
      conv_rhs => rw [← floor_sum m (by omega : 0 < 2*p)]
      exact sum_le_sum_of_subset (range_mono hi.le)
    omega
  · rw [sum_eq_zero]
    · omega
    intro j hj
    have ht := mem_range.mp hj
    have : (m+j)/(2*p) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
end Quantum
