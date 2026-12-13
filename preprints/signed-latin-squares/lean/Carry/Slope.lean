import Carry.Extend
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

lemma price_left (p m n x : ℕ) :
    price p m (n+1) x = price p m n x + T p (n/(p-1)) := by
  rw [price,price,V,V,sum_range_succ]
  omega

lemma price_right (p m n x : ℕ) :
    price p m n (x+1) + opt p m x =
      price p m n x + m + x + opt p m (x+1) := by
  rw [price,price,mul_add,mul_one,Nat.choose_succ_succ,Nat.choose_one_right,
    show Nat.succ 1=2 from rfl]
  omega

omit [Fact p.Prime] in
lemma nonempty_left (hm : 0 < m) (he : opt p m (n+x) = price p m n x)
    (hr : 0 < n+x) : 0 < n := by
  by_contra! hl
  have := Nat.eq_zero_of_le_zero hl
  subst n
  rw [zero_add,price] at he
  have := Nat.mul_pos hm (by omega : 0 < x)
  omega

lemma split_quotients (p n x : ℕ) [Fact p.Prime] :
    n/(p-1) ≤ (n+x)/p ∨ x ≤ (n+x)/p := by
  by_contra! h
  have h1 := (Nat.le_div_iff_mul_le (pt p)).mp h.1
  have h3 := (Nat.div_lt_iff_lt_mul (pp p)).mp (Nat.lt_succ_self ((n+x)/p))
  rw [Nat.mul_sub,Nat.mul_one] at h1
  omega

omit [Fact p.Prime] in
lemma split_prev (p n x : ℕ) [Fact p.Prime] (he : n+x=r+1) :
    r/p*(p-1) < n ∨ r/p < x := by
  have h := Nat.div_mul_le_self r p
  have hx := Nat.div_le_self r p
  rw [Nat.mul_sub,Nat.mul_one]
  omega

lemma slopes (p : ℕ) [Fact p.Prime] (hm : 0 < m) (r : ℕ) :
    opt p m r + f p r ≤ opt p m (r+1) ∧
    opt p m (r+1) ≤ opt p m r + f p (r+m) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    constructor
    · obtain ⟨n,x,he,hq⟩ := opt_min p m (r+1)
      rcases split_prev p n x he with hn|hx
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hw := T_mono p ((Nat.le_div_iff_mul_le (pt p)).mpr (show r/p*(p-1) ≤ a by omega))
        have hl := opt_add p m a x
        rw [show a+x=r by omega] at hl
        rw [ft,hq,price_left]
        exact Nat.add_le_add hl hw
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hx) : x ≠ 0)
      rw [Nat.succ_eq_add_one] at hq
      have hn := nonempty_left hm (n:=n) (x:=a+1) (p:=p)
        (by rwa [he]) (by omega)
      have hi := (ih a (by omega)).1
      have hb := T_mono p (show r/p ≤ a by omega)
      rw [T,T] at hb
      have hl := opt_add p m n a
      rw [show n+a=r by omega] at hl
      have hp := price_right p m n a
      rw [ft]
      unfold T
      omega
    obtain ⟨n,x,he,hq⟩ := opt_min p m r
    have hh := split_quotients p n (x+m)
    rw [←add_assoc,he] at hh
    rcases hh with hn|hx
    · have hl := opt_add p m (n+1) x
      rw [show n+1+x=r+1 by omega,price_left,←hq] at hl
      rw [ft]
      exact hl.trans (Nat.add_le_add_left (T_mono p hn) _)
    have hr : 0 < r := by
      have hh := Nat.div_lt_self (by omega : 0 < r+m) (Fact.out : p.Prime).one_lt
      omega
    have hn := nonempty_left hm (p:=p) (n:=n) (x:=x) (by rwa [he]) (by omega)
    have hi := (ih x (by omega)).2
    have hl := opt_add p m n (x+1)
    rw [show n+(x+1)=r+1 by omega] at hl
    have hp := price_right p m n x
    have hb := T_mono p hx
    rw [ft]
    unfold T at hb ⊢
    omega

end Carry
