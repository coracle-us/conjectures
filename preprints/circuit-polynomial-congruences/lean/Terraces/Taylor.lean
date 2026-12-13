import Terraces.Assembly
/-! Reading off each threshold in every residue class. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)

variable {p q m r s i : ℕ}

lemma lost_step (h : r+1 < q) : lost q r = lost q (r+1) + (r+1) := by
  have hc : (r+1+1).choose 2 ≤ q.choose 2 := Nat.choose_le_choose _ h
  have hh : (r+1+1).choose 2 = (r+1) + (r+1).choose 2 := by
    rw [Nat.choose_succ_succ (r+1) 1,Nat.choose_one_right]
  unfold lost
  omega

lemma decrease (hp : 2 ≤ p) (h : r+1 < q) :
    r+1+level p q m (r+1) ≤ r+level p q m r := by
  have h₁ := Nat.mul_le_mul_right (r+1) hp
  have h₂ : min ((r+1)^2) ((r+1)*(p-m)) ≤ min (r^2) (r*(p-m)) + (2*r+1) := by
    by_cases hc : r ≤ p-m
    · rw [min_eq_left (by rw [sq];exact Nat.mul_le_mul_left _ hc : r^2 ≤ r*(p-m))]
      exact (min_le_left _ _).trans (by nlinarith)
    · have hd : r*(p-m) ≤ r^2 := by rw [sq];exact Nat.mul_le_mul_left _ (by omega)
      rw [min_eq_right hd]
      refine (min_le_right _ _).trans ?_
      rw [add_mul,one_mul]
      omega
  unfold level
  rw [lost_step h,mul_add p]
  omega

lemma monotone (hp : 2 ≤ p) (hs : s < q) (hr : r ≤ s) :
    s+level p q m s ≤ r+level p q m r := by
  induction s, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (decrease hp hs).trans (ih (by omega))

lemma split (hp : 2 ≤ p) (hs : s < q) :
    target p q m ≤ prime p ^ (s+1) ⊔ jet p ^ (s+level p q m s) := by
  unfold target stairs
  refine sup_le ((Ideal.pow_le_pow_right (by omega)).trans le_sup_left) ?_
  apply iSup_le; intro r
  apply iSup_le; intro hr
  by_cases h : r ≤ s
  · refine le_trans ?_ le_sup_right
    have hh := monotone (m:=m) hp hs h
    unfold term
    refine (Ideal.mul_mono (lp p r) le_rfl).trans ?_
    rw [← pow_add]
    exact Ideal.pow_le_pow_right hh
  · exact (Ideal.mul_le_left.trans (Ideal.pow_le_pow_right (by omega))).trans le_sup_left

lemma taylor_bound (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a m : ℕ) (hm : m < p)
    (z : ℤ) (hs : s < a) (hi : i < level p a m s) :
    (p:ℤ)^(s+1) ∣ (taylor z (circuitPolyStar (a*p+m))).coeff i := by
  have h := split (by omega : 2 ≤ p) hs (all_orders hp a m hm)
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
  rw [prime,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨v,rfl⟩ := hx
  rw [← he,_root_.map_add,coeff_add]
  apply dvd_add
  · rw [taylor_mul,taylor_pow,← C_eq_natCast,taylor_C,← _root_.map_pow,coeff_C_mul]
    exact dvd_mul_right ..
  · have hh := (pow_dvd_pow (p:ℤ) (by omega : i+(s+1) ≤ s+level p a m s)).trans
      (Rotation.zoom_mem_coeff z hy i)
    rw [pow_add,Rotation.zoom_coeff] at hh
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Fact.out : p.Prime).ne_zero))).mp hh

end Terraces
