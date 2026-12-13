import Insertion.Moments
import Retain.Budget
/-! The circuit polynomial without a signed normalization. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)

open Rotation (Arc valid term)
open scoped Polynomial

def arcs (m : ℕ) (a : Arc (Fin m)) : Cell m := (a.val.2,a.val.1)
def identityAt (m : ℕ) (R : Type) [CommRing R] (i : Cell m) : R := if i.1=i.2 then 1 else 0
def board (m : ℕ) (R : Type) [CommRing R] : RingX m R :=
  ∏ a, X (arcs m a)

lemma eval_wire (T : ℤ[X]) (σ : Perm (Arc (Fin m))) :
    eval (identityAt m ℤ[X]) (score T (arcs m) σ) = (term σ).comp T := by
  classical
  rw [score,map_mul,eval_C,map_prod,term]
  split_ifs with h
  · have ht (i : Arc (Fin m)) : eval (identityAt m ℤ[X]) (X (wire (arcs m) σ i)) = 1 := by
      rw [eval_X,identityAt]
      exact ite_eq_left (h i)
    simp only [ht,prod_const_one,mul_one,Polynomial.pow_comp,Polynomial.X_comp]
  · unfold valid Rotation.routes at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i),mul_zero,Polynomial.zero_comp]
    rw [eval_X,identityAt]
    exact ite_eq_right hi

lemma evaluated (T : ℤ[X]) :
    eval (identityAt m ℤ[X]) (moment T (board m ℤ[X])) = (AlonTarsiOrders.circuitPolyStar m).comp T := by
  rw [board,expand,map_sum,← Rotation.poly_fin,Rotation.poly,Polynomial.sum_comp]
  exact sum_congr rfl fun _ _ => eval_wire .. 

theorem at_order (p m : ℕ) (hm : 0 < m) :
    eval (identityAt m ℤ[X]) (moment (Retain.centre p (m-1)) (board m ℤ[X])) =
      Summit.liftAt p m := by
  rw [evaluated,Summit.liftAt,Rotation.zoom_apply]
  congr 1
  rw [Retain.centre,Nat.cast_sub hm,map_sub,Polynomial.C_eq_natCast,map_one]
  simp only [Nat.cast_one,Polynomial.C_eq_natCast]
  ring

end Insertion
