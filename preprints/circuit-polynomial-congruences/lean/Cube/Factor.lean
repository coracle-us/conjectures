import Cube.Rest
/-! Removing the complete equality class multiplicatively. -/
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

def L (x b c : R) (e : ℕ → R) (n : ℕ) :=
  c*(b-1)*(n:R)*x^4 - b*c*x^2*phi x n + Q x (1+(n:R)*x) e

def residual (t x b c : R) (e : ℕ → R) (n : ℕ) :=
  1+c*t*x^2+t^2*L x b c e n

lemma L_zero (h : t^3*x=0) (b c : R) (e : ℕ → R) (n : ℕ) :
    t^3*L x b c e n=0 := by
  unfold L Q
  generalize (1+(n:R)*x) = y
  linear_combination (c*(b-1)*(n:R)*x^3 - b*c*x*phi x n +
    e 0*x^3+e 1*x^2*y+e 2*x*y^2+e 3*y^3)*h

lemma affine (h : t^2*y=0) (w : R) (n : ℕ) :
    (1+t*w)^n*y=y+(n:R)*t*w*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,Nat.cast_succ]
    linear_combination (n:R)*w^2*h

lemma frozen (h : t^3*y=0) (w : R) (n : ℕ) :
    (1+t*w)^n*(t^2*y)=t^2*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih]
    linear_combination w*h

lemma factor_exact (h : t^3*x=0) (c : R) (e : ℕ → R) (k n : ℕ) (hk : 0 < k) :
    block t x n^k + c*(t*x^2)*(1+(n:R)*(t*x^2))^(k-1) +
      t^2*(1+(n:R)*(t*x^2))^(k-2)*Q x (1+(n:R)*x) e =
      block t x n^k*residual t x (k:R) c e n := by
  have ht : t^2*(t*x^2)=0 := by linear_combination x*h
  have ha := affine ht (phi x n) k
  have hb := affine ht ((n:R)*x^2) (k-1)
  rw [Nat.cast_sub hk,Nat.cast_one] at hb
  have hz := frozen (L_zero h (k:R) c e n) (phi x n) k
  have hy : t^3*Q x (1+(n:R)*x) e=0 := by
    unfold Q
    generalize (1+(n:R)*x) = y
    linear_combination (e 0*x^3+e 1*x^2*y+e 2*x*y^2+e 3*y^3)*h
  have hv := frozen hy ((n:R)*x^2) (k-2)
  rw [show (n:R)*(t*x^2)=t*((n:R)*x^2) by ring]
  unfold block residual
  unfold L at hz ⊢
  linear_combination c*hb + hv - c*ha - hz

variable [hp : Fact p.Prime]

lemma factor_shift (hc : (p:R)=0) (ho : 2 < p) (hx : (φ X^(p-2))^3*φ X=0) :
    ∃ (c : R) (e : ℕ → R), shifted p φ = fun n =>
      block (φ X^(p-2)) (φ X) n ^ ((p-1)/2) *
        residual (φ X^(p-2)) (φ X) (((p-1)/2:ℕ):R) c e n := by
  refine ⟨#(layer p 1),fun a => count p a,?_⟩
  funext n
  rw [split_shift hc ho hx,show φ X^p=φ X^(p-2)*φ X^2 by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  exact factor_exact hx _ _ _ _ (by omega)

end Cube
