import Cube.Factor
/-! The unknown layer multiplicities disappear after differencing. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
open Leading
variable {R S : Type} [CommRing R] [CommRing S] {φ : ℤ[X] →+* R}
variable {x a b : R} {l : List ℕ}

variable {t c y w : R} {e : ℕ → R}

variable {f g : ℕ → R}

def diff (g : ℕ → R) : ℕ → ℕ → R
  | 0, n => g n
  | j+1, n => diff g j (n+1)-diff g j n

lemma diff_zero (h : ∀ i, t^3*g i=0) (k n : ℕ) : t^3*diff g k n=0 := by
  induction k generalizing n with
  | zero => exact h _
  | succ k ih => rw [diff,mul_sub,ih,ih,sub_self]

lemma advance (ha : t^3*a=0) (hb : t^3*b=0) (u : R) :
    1+t*u+t^2*b=(1+t^2*(b-a))*(1+t*u+t^2*a) := by
  linear_combination (u+t*a)*ha - (u+t*a)*hb

lemma H_diff (hf : ∀ i, IsUnit (f i)) (hg : ∀ i, t^3*g i=0) (u : R)
    (h : ∀ i, H f j i = 1+t*u+t^2*g i) (k n : ℕ) :
    H f (j+(k+1)) n=1+t^2*diff g (k+1) n := by
  induction k generalizing n with
  | zero =>
    apply H_later hf
    rw [h,h,diff,diff]
    exact advance (hg _) (hg _) _
  | succ k ih =>
    rw [← Nat.add_assoc]
    apply H_later hf
    rw [ih,ih,show diff g (k+1+1) n=diff g (k+1) (n+1)-diff g (k+1) n by rw [diff]]
    simpa only [mul_zero,add_zero] using advance (diff_zero hg (k+1) n)
      (diff_zero hg (k+1) (n+1)) 0

lemma L_two (x b c : R) (e : ℕ → R) (n : ℕ) :
    diff (L x b c e) 2 n=x^3*(2*(e 2-b*c)*x+6*e 3*(1+((n:R)+1)*x)) := by
  simp only [diff,L,Q,phi,Nat.cast_add,Nat.cast_one]
  ring

lemma L_three (x b c : R) (e : ℕ → R) (n : ℕ) :
    diff (L x b c e) 3 n=x^4*(6*e 3) := by
  rw [diff,L_two,L_two,Nat.cast_add,Nat.cast_one]
  ring

lemma L_four (x b c : R) (e : ℕ → R) (n : ℕ) :
    diff (L x b c e) 4 n=0 := by
  rw [diff,L_three,L_three,sub_self]

lemma residual_H (ht : IsNilpotent t) (hz : t^3*x=0)
    (hk : k=2 ∨ k=3 ∨ k=4) (hx : t^2*x^(k+1)=0) (b c : R) (e : ℕ → R) (n : ℕ) :
    H (residual t x b c e) k n=1 := by
  have hf (i) : IsUnit (residual t x b c e i) := by
    apply unit_near ht
    exact ⟨c*x^2+t*L x b c e i,by unfold residual;ring⟩
  have he (i) : H (residual t x b c e) 0 i = 1+t*(c*x^2)+t^2*L x b c e i := by
    rw [H,residual]
    ring
  have h := H_diff hf (L_zero hz b c e) (c*x^2) he
  rcases hk with rfl|rfl|rfl <;> norm_num at hx
  · simpa only [Nat.zero_add,Nat.reduceAdd,L_two,← mul_assoc,hx,zero_mul,add_zero] using h 1 n
  · simpa only [Nat.zero_add,Nat.reduceAdd,L_three,← mul_assoc,hx,zero_mul,add_zero] using h 2 n
  · simpa only [Nat.zero_add,Nat.reduceAdd,L_four,mul_zero,add_zero] using h 3 n

lemma block_unit (ht : IsNilpotent t) (x : R) (n : ℕ) : IsUnit (block t x n) := by
  apply unit_near ht
  rw [block,add_sub_cancel_left]
  exact dvd_mul_right _ _

variable [hp : Fact p.Prime]

lemma eliminate (hc : (p:R)=0) (ho : 2 < p) (hv : IsNilpotent (φ X))
    (hz : (φ X^(p-2))^3*φ X=0)
    (hk : k=2 ∨ k=3 ∨ k=4) (hx : (φ X^(p-2))^2*φ X^(k+1)=0) (n : ℕ) :
    H (Cumulants.mDiff p (φ ∘ P)) k n = H (block (φ X^(p-2)) (φ X)) k n ^ ((p-1)/2) := by
  obtain ⟨c,e,he⟩ := factor_shift hc ho hz
  have ht : IsNilpotent (φ X^(p-2)) := by
    obtain ⟨j,hj⟩ := hv
    refine ⟨j,?_⟩
    rw [← pow_mul,mul_comm,pow_mul,hj,zero_pow (by omega)]
  have hu := block_unit ht (φ X)
  rw [drop_ratio hc hv (by omega),he,H_mul (f:=fun n => block (φ X^(p-2)) (φ X) n ^ ((p-1)/2))
    (fun i => (hu i).pow _),H_pow hu,residual_H ht hz hk hx,mul_one]

end Cube
