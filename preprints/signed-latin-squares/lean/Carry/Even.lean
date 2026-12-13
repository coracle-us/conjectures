import Carry.Neighbor
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

def layer (p t n : ℕ) := ∑ i ∈ range n, T p (i/t)
def even (t n i : ℕ) := n/t + if i<n%t then 1 else 0

lemma layer_p (p n : ℕ) [Fact p.Prime] : layer p p n = F p n :=
  sum_congr rfl fun i _ => (ft p i).symm

lemma layer_add (p q : ℕ) (ht : 0 < t) (hs : s ≤ t) :
    layer p t (q*t+s) = layer p t (q*t) + s*T p q := by
  rw [layer,layer,sum_range_add]
  congr 1
  have he (i : ℕ) (hi : i ∈ range s) : T p ((q*t+i)/t) = T p q := by
    rw [add_comm,Nat.add_mul_div_right _ _ ht,
      Nat.div_eq_of_lt ((mem_range.mp hi).trans_le hs),zero_add]
  rw [sum_congr rfl he,sum_const,card_range,smul_eq_mul]

lemma layer_blocks (p q : ℕ) (ht : 0 < t) :
    layer p t (q*t) = t * J p q := by
  induction q with
  | zero => simp [layer,J]
  | succ q ih =>
    rw [Nat.succ_mul,layer_add _ _ ht le_rfl,ih,J,J,sum_range_succ,mul_add]

lemma layer_value (p n : ℕ) (ht : 0 < t) :
    layer p t n = t * J p (n/t) + n%t * T p (n/t) := by
  conv => lhs; arg 3; rw [←Nat.div_add_mod n t,mul_comm]
  rw [layer_add _ _ ht (Nat.mod_lt _ ht).le,layer_blocks _ _ ht]

lemma convex (p n k : ℕ) [Fact p.Prime] :
    J p k + n*T p k ≤ J p n + k*T p k := by
  rcases le_total n k with h|h
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    have hl := sum_le_sum (s:=range b) (f:=fun i => T p (n+i))
      (g:=fun _ => T p (n+b)) (by
        intro i hi
        apply T_mono
        have := mem_range.mp hi
        omega)
    rw [sum_const,card_range,smul_eq_mul] at hl
    rw [J,J,sum_range_add,add_mul]
    omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have hl := sum_le_sum (s:=range b) (f:=fun _ => T p k)
    (g:=fun i => T p (k+i)) fun _ _ => T_mono _ (Nat.le_add_right _ _)
  rw [sum_const,card_range,smul_eq_mul] at hl
  rw [J,J,sum_range_add,add_mul]
  omega

lemma layer_le (p : ℕ) [Fact p.Prime] (ht : 0 < t) (g : ℕ → ℕ)
    (he : ∑ i ∈ range t, g i = n) :
    layer p t n ≤ ∑ i ∈ range t, J p (g i) := by
  have hl := sum_le_sum (s:=range t) fun i _ => convex p (g i) (n/t)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,
      ←sum_mul,he,sum_const,card_range,smul_eq_mul,←mul_assoc] at hl
  have hq : n*T p (n/t) = t*(n/t)*T p (n/t) + n%t*T p (n/t) := by
    rw [←add_mul,Nat.div_add_mod]
  rw [hq] at hl
  rw [layer_value _ _ ht]
  omega

lemma filter_small (hs : s ≤ t) : (range t).filter (· < s) = range s := by
  ext i
  simp only [mem_filter,mem_range]
  omega

lemma even_sum (n : ℕ) (ht : 0 < t) : ∑ i ∈ range t, even t n i = n := by
  rw [show even t n = fun i => n/t + if i<n%t then 1 else 0 from rfl,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_boole,
    filter_small (Nat.mod_lt _ ht).le,card_range,Nat.cast_id,Nat.div_add_mod]

lemma even_J (p n : ℕ) (ht : 0 < t) : ∑ i ∈ range t, J p (even t n i) = layer p t n := by
  have he (i : ℕ) (_ : i ∈ range t) :
      J p (even t n i) = J p (n/t) + (if i<n%t then T p (n/t) else 0) := by
    unfold even
    split
    · exact sum_range_succ _ _
    simp
  rw [sum_congr rfl he,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    ←sum_filter,filter_small (Nat.mod_lt _ ht).le,sum_const,card_range,
    smul_eq_mul,layer_value p n ht]

end Carry
