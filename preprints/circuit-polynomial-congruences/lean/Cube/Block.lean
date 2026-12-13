import Cube.Vanish
/-! Explicit differences of the single-pair factor. -/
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

def U (x : R) (n : ℕ) :=
  -6*x^2-(12*(n:R)+16)*x^3-(6*(n:R)^2+18*n+12)*x^4

lemma U_zero (h : t^3*x=0) (n : ℕ) : t^3*U x n=0 := by
  unfold U
  linear_combination (-6*x-(12*(n:R)+16)*x^2-(6*(n:R)^2+18*n+12)*x^3)*h

lemma phi_add (x : R) (n : ℕ) : phi x (n+2)+phi x n-2*phi x (n+1)=2*x^2 := by
  unfold phi
  push_cast
  ring

lemma phi_mul (x : R) (n : ℕ) :
    phi x (n+2)*phi x n-phi x (n+1)^2-4*x^2*phi x (n+1)=U x n := by
  unfold phi U
  push_cast
  ring

lemma H2_raw (ht : IsNilpotent t) (h : t^3*x=0) (n : ℕ) :
    H (block t x) 2 n=1+t*(2*x^2)+t^2*U x n := by
  apply H_pair (block_unit ht x)
  unfold block
  linear_combination t*phi_add x n+t^2*phi_mul x n-
    2*x*phi x (n+1)^2*h-(2*phi x (n+1)+t*phi x (n+1)^2)*U_zero h n

lemma U_one (x : R) (n : ℕ) :
    diff (U x) 1 n= -12*x^3-(12*(n:R)+24)*x^4 := by
  rw [diff,diff,diff]
  unfold U
  push_cast
  ring

lemma U_two (x : R) (n : ℕ) : diff (U x) 2 n= -12*x^4 := by
  rw [diff,U_one,U_one,Nat.cast_add,Nat.cast_one]
  ring

lemma block_two (ht : IsNilpotent t) (h : t^3*x=0) (hx : t^2*x^3=0) (n : ℕ) :
    H (block t x) 2 n=1+2*(t*x^2)-6*(t^2*x^2) := by
  rw [H2_raw ht h,U]
  linear_combination (-(12*(n:R)+16)-(6*(n:R)^2+18*n+12)*x)*hx

lemma block_three (ht : IsNilpotent t) (h : t^3*x=0) (hx : t^2*x^4=0) (n : ℕ) :
    H (block t x) 3 n=1-12*(t^2*x^3) := by
  have he : H (block t x) 3 n=1+t^2*diff (U x) 1 n :=
    H_diff (block_unit ht x) (U_zero h) (2*x^2) (H2_raw ht h) 0 n
  rw [he,U_one]
  linear_combination -(12*(n:R)+24)*hx

lemma block_four (ht : IsNilpotent t) (h : t^3*x=0) (n : ℕ) :
    H (block t x) 4 n=1-12*(t^2*x^4) := by
  have he : H (block t x) 4 n=1+t^2*diff (U x) 2 n :=
    H_diff (block_unit ht x) (U_zero h) (2*x^2) (H2_raw ht h) 1 n
  rw [he,U_two]
  ring

end Cube

