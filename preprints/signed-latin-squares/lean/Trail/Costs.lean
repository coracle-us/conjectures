import Trail.Trees
import Trail.Transport

/-! # The ordinary rows and the factorial losses at all other rows -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} {a : Table V}

def plain (p : ℕ) (a : Table V) := ∀ v, normal p a v
def bill (a : Table V) (i : V) : ℤ :=
  ((row a.2 i - 1)!:ℤ) * (Fintype.card V - (occ a.1 i + row a.2 i))!
def unit (a : Table V) : ℤ := (-1)^#(side a.1) * pairSign a.1

open Classical in
def target (p : ℕ) (a : Table V) : ℤ :=
  if plain p a then pairSign a.1 * (mat ℤ a.2).det else 0

def err (p : ℕ) (a : Table V) : ℤ := (p:ℤ)*mass a - target p a
open Classical in
def deviations (p : ℕ) (a : Table V) := univ.filter fun i => ¬normal p a i

@[simp] theorem norm_move {W : Type} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (a : Table V) (i : V) : normal p (move e a) (e i) ↔ normal p a i := by
  simp [normal]

@[simp] theorem plain_move {W : Type} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (a : Table V) : plain p (move e a) ↔ plain p a := by
  unfold plain
  rw [← e.forall_congr_right]
  simp

@[simp] theorem err_move {W : Type} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (a : Table V) : err p (move e a) = err p a := by
  have h : (mat ℤ (move e a).2).submatrix e e = mat ℤ a.2 := by
    ext i j
    simp [mat]
  have hd : (mat ℤ (move e a).2).det = (mat ℤ a.2).det := by
    rw [← Matrix.det_submatrix_equiv_self e,h]
  unfold err target
  rw [mass_move,sign_move,hd]
  by_cases h : plain p a
  · rw [ite_eq_left h,ite_eq_left ((plain_move e a).mpr h)]
  · rw [ite_eq_right h,ite_eq_right ((plain_move e a).not.mpr h)]

lemma mass_eq (ha : good a) {v : V} (hv : 0 < row a.2 v) :
    mass a = unit a * (pad ℤ a.2).adjugate v v * ∏ i, bill a i := by
  have hn (i) : (i,i) ∉ a.2 := fun h => (ha.2.1 i i h).1 rfl
  unfold mass bill unit
  rw [walk_count ℤ _ ha.2.2 hn hv,prod_mul_distrib]
  ring

lemma bills_dvd (a : Table V) : (∏ i, bill a i) ∣ mass a := by
  have h : (∏ i, ((row a.2 i-1)!:ℤ)) ∣ ((net a.2).numEulerianCircuits:ℤ) := by
    simpa only [net_out,Nat.cast_prod] using
      (Int.natCast_dvd_natCast.mpr (Rotation.euler_factor (net a.2)))
  unfold bill mass
  rw [prod_mul_distrib]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h _) dvd_rfl

omit [Fintype V] in
lemma occ_le (P : Pair V) (i : V) : occ P i ≤ 2 := by
  simpa only [occ,card_univ,Fintype.card_fin] using
    (card_filter_le univ (fun k => P k i ≠ i))

omit [Fintype V] in
lemma occ_all (P : Pair V) (i : V) : occ P i = 2 ↔ ∀ k, P k i ≠ i := by
  unfold occ
  simpa using (card_filter_eq_iff (s:=(univ : Finset (Fin 2))) (p:=fun k => P k i ≠ i))

omit [Fintype V] in
lemma occ_zero (P : Pair V) (i : V) : occ P i = 0 ↔ ∀ k, P k i = i := by
  simp [occ,card_eq_zero,filter_eq_empty_iff]

lemma bill_bad (hc : Fintype.card V = 2*p+1) (hp : 0 < p) {i : V}
    (h : ¬normal p a i) : (p:ℤ) ∣ bill a i := by
  have := occ_le a.1 i
  unfold normal at h
  unfold bill
  by_cases h1 : p ≤ row a.2 i-1
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp h1)) _
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp (by omega))) _

open Classical
lemma deviations_dvd (hc : Fintype.card V = 2*p+1) (hp : 0 < p) (a : Table V) :
    (p:ℤ)^#(deviations p a) ∣ mass a := by
  calc
    (p:ℤ)^#(deviations p a) = ∏ _ ∈ deviations p a, (p:ℤ) := (prod_const _).symm
    _ ∣ ∏ i ∈ deviations p a, bill a i :=
      prod_dvd_prod_of_dvd _ _ fun _ h => bill_bad hc hp (mem_filter.mp h).2
    _ ∣ ∏ i, bill a i := prod_dvd_prod_of_subset _ _ _ (subset_univ _)
    _ ∣ mass a := bills_dvd a

lemma irregular (h : ¬plain p a) : err p a = (p:ℤ)*mass a := by
  simp [err,target,h]

lemma away (hc : Fintype.card V = 2*p+1) (hp : 0 < p) (r : ℕ) (hr : 0 < r)
    (h : r ≤ #(deviations p a)) : (p:ℤ)^(r+1) ∣ err p a := by
  have hn : ¬plain p a := by
    obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_le h)
    exact fun he => (mem_filter.mp hi).2 (he i)
  rw [irregular hn,pow_succ']
  exact mul_dvd_mul dvd_rfl ((pow_dvd_pow _ h).trans (deviations_dvd hc hp a))

end Trail
