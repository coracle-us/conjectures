import Carry.Zed
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

def window (p m r : ℕ) := ∀ i < r/p, T p (i/(p-1)) ≤ m
def trial (p m r x : ℕ) := V p (r-x) + m*x + x.choose 2 + V p x

lemma opt_le_V (p m r : ℕ) [Fact p.Prime] : opt p m r ≤ V p r := by
  simpa [price,opt_zero] using opt_add p m r 0

lemma opt_plateau (h : ∀ i < r, T p (i/(p-1)) ≤ m) : opt p m r = V p r := by
  apply le_antisymm (opt_le_V ..)
  obtain ⟨n,x,he,hq⟩ := opt_min p m r
  have hl := sum_le_sum (s:=range x) (f:=fun j => T p ((n+j)/(p-1)))
    (g:=fun _ => m) (by intro j hj;have := mem_range.mp hj; exact h _ (by omega))
  rw [sum_const,card_range,smul_eq_mul,mul_comm] at hl
  rw [hq,price,←he,V,V,sum_range_add]
  omega

lemma opt_wide (hm : 0 < m) (hw : window p m r) :
    ∃ x ≤ r/p, opt p m r = trial p m r x := by
  obtain ⟨h,x,_,hx,he⟩ := branch_opt p hm r
  have hl : x ≤ r/p := by
    rw [Nat.le_div_iff_mul_le (pp p),mul_comm]
    omega
  have hh := opt_plateau (p:=p) (m:=m) (r:=x) fun i hi => hw i (hi.trans_le hl)
  have hh' : h+x*(p-1)=r-x := by rw [←add_back] at hx;omega
  exact ⟨x,hl,by rw [he,price,trial,hh',hh]⟩

lemma opt_trial (p m : ℕ) [Fact p.Prime] (hx : x ≤ r) :
    opt p m r ≤ trial p m r x := by
  have he := opt_add p m (r-x) x
  rw [Nat.sub_add_cancel hx] at he
  exact he.trans (Nat.add_le_add_left (opt_le_V p m x) _)

theorem wide : Wide := by
  intro p r m hp hm hw z
  have : Fact p.Prime := ⟨hp⟩
  change (∀ M : Ladder.Board m, (p:ℤ)^z ∣ Ladder.divided r M) ↔
    ∀ x ≤ r/p, z+F p r ≤ trial p m r x
  rw [exact_opt hm]
  constructor
  · exact fun h x hx => h.trans (opt_trial p m (hx.trans (Nat.div_le_self ..)))
  intro he
  obtain ⟨x,hx,ho⟩ := opt_wide (p:=p) (r:=r) hm hw
  rw [ho]
  exact he x hx

lemma trial_change (p m : ℕ) (hx : x < r) :
    trial p m r (x+1) + T p ((r-(x+1))/(p-1)) =
      trial p m r x + m + x + T p (x/(p-1)) := by
  have hd : V p (r-x) = V p (r-(x+1)) + T p ((r-(x+1))/(p-1)) := by
    conv => lhs; arg 2; rw [show r-x=r-(x+1)+1 by omega]
    exact sum_range_succ _ _
  have hu : V p (x+1) = V p x + T p (x/(p-1)) := sum_range_succ _ _
  rw [trial,trial,hd,hu,Nat.choose_succ_succ,Nat.choose_one_right,
    show Nat.succ 1=2 from rfl,mul_add,mul_one]
  omega

lemma trial_min (hx : x ≤ r) (ha : x = 0 ∨ m+(x-1)+T p ((x-1)/(p-1)) ≤ T p ((r-x)/(p-1)))
    (hb : T p ((r-(x+1))/(p-1)) ≤ m+x+T p (x/(p-1))) (hy : y ≤ r) :
    trial p m r x ≤ trial p m r y := by
  rcases le_total x y with h|h
  · induction y, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hc := trial_change p m (by omega : i < r)
      have hd := T_mono p (Nat.div_le_div_right (c:=p-1)
        (by omega : r-(i+1) ≤ r-(x+1)))
      have hu := T_mono p (Nat.div_le_div_right (c:=p-1) hi)
      have := ih (by omega)
      omega
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih =>
    have hc := trial_change p m (by omega : i < r)
    have hd := T_mono p (Nat.div_le_div_right (c:=p-1)
      (by omega : r-x ≤ r-(i+1)))
    have hu := T_mono p (Nat.div_le_div_right (c:=p-1) (by omega : i ≤ x-1))
    have := ih (by omega)
    omega
end Carry
