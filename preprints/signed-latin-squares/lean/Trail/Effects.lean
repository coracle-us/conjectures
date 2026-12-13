import Trail.Determinant
/-! # Two equal ordinary rows gain a factor at any other root -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} {a : Table V}


def twins (p : ℕ) (a : Table V) : Prop :=
  ∃ i j r : V, i ≠ j ∧ i ≠ r ∧ j ≠ r ∧ row a.2 i = p ∧ row a.2 j = p ∧
    0 < row a.2 r ∧ ∀ x, (i,x) ∈ a.2 ↔ (j,x) ∈ a.2

lemma twin_dvd (hp : 0 < p) (ha : good a) (ht : twins p a) :
    (p:ℤ)*(∏ i, bill a i) ∣ mass a := by
  obtain ⟨i,j,r,hij,hi,hj,ei,ej,hr,he⟩ := ht
  have h : (p:ℤ) ∣ (pad ℤ a.2).adjugate r r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,cast_adj,Matrix.adjugate_apply]
    apply Matrix.det_zero_of_row_eq hij
    rw [Matrix.updateRow_ne hi,Matrix.updateRow_ne hj]
    funext x
    simp [pad,mat,ei,ej,hp.ne',he]
  rw [mass_eq ha hr]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h _) dvd_rfl

lemma twin_three (hc : Fintype.card V = 2*p+1) (hp : 0 < p) (ha : good a)
    (ht : twins p a) (hn : ¬plain p a) : (p:ℤ)^3 ∣ err p a := by
  rw [irregular hn,pow_succ',sq]
  unfold plain at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact mul_dvd_mul dvd_rfl ((mul_dvd_mul dvd_rfl
    ((bill_bad hc hp hi).trans (dvd_prod_of_mem _ (mem_univ i)))).trans (twin_dvd hp ha ht))

lemma idle_bill (hc : Fintype.card V = 2*p+1) (hp : 0 < p)
    {v : V} (h : occ a.1 v = 0) (e : row a.2 v = 0) : (p:ℤ)^2 ∣ bill a v := by
  rw [bill,hc,h,e,show 0+0=0 by decide,Nat.sub_zero,sq]
  apply dvd_mul_of_dvd_right
  rw [← Nat.cast_mul,Int.natCast_dvd_natCast]
  apply dvd_trans _ (Nat.factorial_dvd_factorial (Nat.le_succ (2*p)))
  nth_rw 1 [show 2*p=(2*p-1)+1 by omega]
  rw [Nat.factorial_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*p)]
  exact mul_dvd_mul (dvd_mul_left _ _) (Nat.dvd_factorial hp (by omega))

lemma twin_four (hc : Fintype.card V = 2*p+1) (hp : 0 < p) (ha : good a)
    (ht : twins p a) {v : V} (h : occ a.1 v = 0) (e : row a.2 v = 0) :
    (p:ℤ)^4 ∣ err p a := by
  have hn : ¬plain p a := fun hc => absurd (h.symm.trans (hc v).1) (by decide)
  rw [irregular hn,pow_succ',pow_succ' _ 2]
  exact mul_dvd_mul dvd_rfl ((mul_dvd_mul dvd_rfl
    ((idle_bill hc hp h e).trans (dvd_prod_of_mem _ (mem_univ v)))).trans (twin_dvd hp ha ht))

end Trail
