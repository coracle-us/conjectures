import Cube.Frobenius
import Cube.Rules
/-! The ordinary third-order digit and small kernels. -/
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

open AlonTarsiOrders
variable [hp : Fact p.Prime]

def shifted (p : ℕ) (φ : ℤ[X] →+* R) (m : ℕ) :=
  φ (reflect (p.choose 2) ((circuitPolyStar p).comp (X+(m:ℤ[X]))))

lemma drop_ratio (hc : (p:R)=0) (hx : IsNilpotent (φ X)) (hk : 2 ≤ k) (n : ℕ) :
    H (Cumulants.mDiff p (φ ∘ P)) k n = H (shifted p φ) k n := by
  apply H_geom_drop (a:=1-φ X^(p-1)) _ (fun i => ratio hc hx i) hk
  apply unit_near hx
  rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
  exact dvd_pow_self _ (by have := hp.out.two_le; omega)

lemma digit2 (ha : ∀ {S : Type} [CommRing S] (ψ : ℤ[X] →+* S), (p:S)=0 →
    ψ X^(p+1)=0 → ∀ n, H (shifted p ψ) 2 n = 1-ψ X^p) : Digit p 2 p (-11) := by
  intro R _ φ hc hr
  have hp₂ := hp.out.two_le
  have hs : φ X^(2*p)=0 := pow_eq_zero_of_le (by omega) hr
  refine ⟨1-φ X^p,1+4*φ X^p,fun n => (drop_ratio hc ⟨_,hr⟩ (by decide) n).trans
    (ha φ hc hr n),H3_fp hc hs,?_⟩
  norm_num
  rw [mul_comm 2 p,pow_mul] at hs
  linear_combination (75+175*φ X^p)*hs

lemma line_unit (hx : IsNilpotent x) (n : ℕ) : IsUnit (1+(n:R)*x) := by
  apply unit_near hx
  rw [add_sub_cancel_left]
  exact dvd_mul_left _ _

lemma line (hr : x^4=0) (m n : ℕ) :
    H (fun i => 1+((i+m:ℕ):R)*x) 2 n=1-x^2+2*((n:R)+m+1)*x^3 := by
  apply H_pair (fun i => line_unit ⟨_,hr⟩ (i+m))
  push_cast
  linear_combination (-3*((n:R)+m+1)^2 - 2*((n:R)+m+1)^3*x)*hr

lemma binary : Digit 2 2 2 (-11) := by
  apply digit2
  intro R _ φ _ hr n
  have he : shifted 2 φ = fun i => 1+((i+0:ℕ):R)*φ X := by
    funext i
    rw [shifted,small_j (by decide),pow_comp,X_comp,reflect_shift i le_rfl]
    simp
  rw [he,line (pow_eq_zero_of_le (by decide) hr),hr,mul_zero,add_zero]

lemma ternary : Digit 3 2 3 (-11) := by
  apply digit2
  intro R _ φ hc hr n
  norm_num at hc hr
  have he : shifted 3 φ = fun i => (1+((i+0:ℕ):R)*φ X)^2*(1+((i+1:ℕ):R)*φ X) := by
    funext i
    rw [shifted,show Nat.choose 3 2 = 3 by decide,third_translate hc]
    push_cast
    ring
  have hu (i : ℕ) := line_unit (x:=φ X) ⟨_,hr⟩ (i+0)
  rw [he,H_mul (f:=fun i => (1+((i+0:ℕ):R)*φ X)^2) (fun i => (hu i).pow _),
     H_pow hu,line hr,line hr]
  push_cast
  generalize (n:R) = v
  generalize φ X = x at *
  linear_combination (-x^2+(2*v+3)*x^3)*hc +
    (3-(12*v+16)*x+(12*v^2+32*v+19)*x^2+(6*v+8)*x^3-
     (12*v^2+32*v+20)*x^4+8*(v+1)^2*(v+2)*x^5)*hr

end Cube
