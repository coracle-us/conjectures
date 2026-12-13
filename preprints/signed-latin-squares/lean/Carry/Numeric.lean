import Carry.Wide
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

lemma certified (hm : 0 < m) (hx : x ≤ r) (hw : window p m r)
    (ha : x = 0 ∨ m+(x-1)+T p ((x-1)/(p-1)) ≤ T p ((r-x)/(p-1)))
    (hb : T p ((r-(x+1))/(p-1)) ≤ m+x+T p (x/(p-1)))
    (hc : trial p m r x = z + F p r) : sharp p r m z := by
  obtain ⟨y,hy,he⟩ := opt_wide hm hw
  have hi := trial_min hx ha hb (hy.trans (Nat.div_le_self ..))
  have hl := opt_trial p m hx
  refine ⟨(exact_opt hm).mpr (by omega),?_⟩
  by_contra! hh
  have := (exact_opt (z:=z+1) (p:=p) (r:=r) hm).mp hh
  omega

def fast (p : ℕ) : ℕ → ℕ → ℕ
 | 0, _ => 0
 | a+1, i => i/p + fast p a (i/p)

def stack (g : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => stack g i + g i

def Wfast (p h i : ℕ) := i/(p-1) + fast p h (i/(p-1))

lemma fast_ok (hi : i < p^h) : fast p h i = f p i := by
  induction h generalizing i with
  | zero =>
    rw [pow_zero] at hi
    simp [show i=0 by omega,fast,f]
  | succ h ih =>
    rw [fast,ft,T,ih]
    rwa [Nat.div_lt_iff_lt_mul (pp p),←pow_succ]

lemma Wfast_ok (hi : i < p^h) : Wfast p h i = T p (i/(p-1)) := by
  rw [Wfast,fast_ok (lt_of_le_of_lt (Nat.div_le_self ..) hi)]
  rfl

lemma stack_ok {g l : ℕ → ℕ} (he : ∀ i < r, g i = l i) :
    stack g r = ∑ i ∈ range r, l i := by
  induction r with
  | zero => simp [stack]
  | succ r ih =>
    rw [stack,sum_range_succ,he _ (Nat.lt_succ_self _),ih fun i hi => he i (by omega)]

lemma fast_F (hr : r < p^h) : stack (fast p h) r = F p r :=
  stack_ok fun _ hi => fast_ok (hi.trans hr)

lemma fast_V (hr : r < p^h) : stack (Wfast p h) r = V p r :=
  stack_ok fun _ hi => Wfast_ok (hi.trans hr)

lemma compute (hm : 0 < m) (hx : x ≤ r) (hr : r < p^h)
    (hw : Wfast p h (r/p-1) ≤ m)
    (ha : x = 0 ∨ m+(x-1)+Wfast p h (x-1) ≤ Wfast p h (r-x))
    (hb : Wfast p h (r-(x+1)) ≤ m+x+Wfast p h x)
    (hc : stack (Wfast p h) (r-x) + m*x + x*(x-1)/2 + stack (Wfast p h) x =
      z + stack (fast p h) r) : sharp p r m z := by
  have hl : r/p ≤ r := Nat.div_le_self ..
  rw [Wfast_ok (by omega : r/p-1 < p^h)] at hw
  rw [Wfast_ok (by omega : x-1 < p^h), Wfast_ok (by omega : r-x < p^h)] at ha
  rw [Wfast_ok (by omega : r-(x+1) < p^h),Wfast_ok (by omega : x < p^h)] at hb
  rw [fast_V (by omega : r-x < p^h),fast_V (by omega : x < p^h),fast_F hr,
    ←Nat.choose_two_right] at hc
  refine certified hm hx ?_ ha hb hc
  exact fun i hi => (T_mono _ (Nat.div_le_div_right (by omega))).trans hw

end Carry
