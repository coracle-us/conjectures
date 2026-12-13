import Cube.Return
import Connected.Result
/-! Transfer the divisibility of all coefficients from the progression theorem. -/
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

open AlonTarsiOrders CubeSheet
variable {d r i q : ℕ} {z : ℤ}

open Cumulants

def labels (p : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | u::l => labels p l ++ [(u,padicValNat p u)]

lemma labels_length (p : ℕ) (l : List ℕ) : (labels p l).length=l.length := by
  induction l <;> simp_all [labels]

lemma labels_ok (p : ℕ) (l : List ℕ) : admissible p (labels p l) := by
  induction l with
  | nil => simp [admissible,labels]
  | cons u l ih =>
    intro x hx
    rw [labels,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact ih x hx
    · exact pow_padicValNat_dvd

lemma cost_append (l : List (ℕ × ℕ)) (x : ℕ × ℕ) : cost (l++[x])=cost l+1+x.2 := by
  induction l with
  | nil => simp [cost]
  | cons a l ih => simp only [List.cons_append,cost,ih]; omega

lemma labels_cost [hp : Fact p.Prime] (h : l.prod ≠ 0) :
    cost (labels p l)=l.length+padicValNat p l.prod := by
  induction l with
  | nil => simp [cost,labels]
  | cons u l ih =>
    rw [List.prod_cons,mul_ne_zero_iff] at h
    rw [labels,cost_append,ih h.2,List.prod_cons,padicValNat.mul h.1 h.2,List.length_cons]
    dsimp only
    omega

lemma products_append (P : ℕ → R × R) (l : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    products P (l++[x])=push (products P l) x.1 := by
  induction l generalizing P with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,products,ih,products]

lemma labels_grid (p m : ℕ) (l : List ℕ) (b : ℕ) :
    parity (fun i => circuitPolyStar (p*i+m)) (labels p l) b =
      grid p circuitPolyStar l (p*b+m) := by
  induction l generalizing b with
  | nil => rfl
  | cons u l ih =>
    unfold parity at *
    rw [labels,products_append,push,ih,ih,grid,mul_add,add_right_comm]

lemma whole [hp : Fact p.Prime] (hl : 3 ≤ l.length) (hm : l.prod ≠ 0) (m : ℕ) :
    (p:ℤ[X])^(padicValNat p (qv p (l.length-1) l)) ∣ Y p m l := by
  have he := Connected.cube p m (labels p l) (by rwa [labels_length]) (labels_ok p l)
  dsimp only at he
  rw [labels_grid,Nat.mul_zero,zero_add,labels_cost hm] at he
  rw [Y,qv_ord hm,show l.length-1+padicValNat p l.prod=l.length+padicValNat p l.prod-1 by omega]
  exact he

end Cube

