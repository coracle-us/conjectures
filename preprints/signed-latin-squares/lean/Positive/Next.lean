import Positive.Monic
import Positive.Derivatives
/-!
# A new interpolation point after the last signed colour
-/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

variable {p a m k r u : ℕ} [hp : Fact p.Prime]

lemma next_vanish (ha : a ≤ p) (hm : m ≤ p) (hu : u < a+m-p) :
    (p:ℤ)^(a*p+m) ∣ (taylor 1 (input p a m)).coeff u := by
  rw [input,zoom_shift,zoom_coeff,show (p:ℤ)*1+(1-m) = ((p+1-m:ℕ):ℤ) by
    rw [Nat.cast_sub (by omega : m ≤ p+1)];push_cast;ring]
  apply dvd_mul_of_dvd_right
  apply positive_vanish (by omega : u < p)
  have h := Nat.mul_lt_mul_of_pos_right (show u+p < a+m by omega) hp.out.pos
  have h' : (p+1-m)*(p-1)+1+p*m = p*p+m := by
    have hp' := hp.out.pos
    zify [show m ≤ p+1 by omega,show 1 ≤ p by omega]
    ring
  rw [add_mul,add_mul] at h
  rw [mul_comm m p] at h
  omega

lemma next_root (ha : a ≤ p) (hm : m ≤ p) (hk : k ≤ a+m-p) (hr : r ≤ a*p+m) :
    (X-C (1:ZMod (p^r)))^k ∣ reduce p r (input p a m) := by
  rw [X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
  intro u hu
  have h := (reduced_coeff (p:=p) (r:=r) (j:=u)
    (f:=taylor 1 (input p a m))).mpr
    (dvd_trans (pow_dvd_pow (p:ℤ) hr) (next_vanish ha hm (hu.trans_le hk)))
  simpa [reduce,taylor_apply,Polynomial.map_comp] using h

def full (a k : ℕ) := shape ℤ a * (X-C 1)^k
def loss (a k : ℕ) : ℤ := (eval 1 (shape ℤ a)) ^ k

lemma full_monic (a k : ℕ) : (full a k).Monic :=
  (shape_monic ℤ a).mul ((monic_X_sub_C _).pow k)

lemma full_degree (a k : ℕ) : (full a k).natDegree = tri a+k := by
  rw [full,natDegree_mul (shape_monic ℤ a).ne_zero ((monic_X_sub_C _).pow k).ne_zero,
    shape_degree,(monic_X_sub_C _).natDegree_pow,natDegree_X_sub_C,mul_one]

lemma full_eval (a k : ℕ) : (full a k).eval (-(a:ℤ)) = factor a * (-(a:ℤ)-1)^k := by
  rw [full,eval_mul,eval_shape,eval_pow,eval_sub,eval_X,eval_C]

lemma full_dvd (ha : a ≤ p) (hl : 1 ≤ m) (hm : m ≤ p) (hk : k ≤ a+m-p)
    (hr : r ≤ a*p+m) :
    reduce p r (full a k) ∣ reduce p r (C (loss a k) * input p a m) := by
  have h := add_node (interp_dvd ha hl hr) (next_root ha hm hk hr)
  have he : (↑((shape ℤ a).eval 1) : ZMod (p^r)) =
      (shape (ZMod (p^r)) a).eval 1 := by
    simp [shape,eval_prod]
  simp only [reduce,full,loss,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,map_one,map_pow,
    Int.coe_castRingHom,he]
  simpa [reduce,shape,Polynomial.map_prod] using h

end Positive
