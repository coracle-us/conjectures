import Rotation.Zoom
import Rotation.Derivatives
/-!
# High multiplicities at a progression of negative integers
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Polynomial AlonTarsiOrders
open scoped Nat
variable {p a m n j u r : ℕ} [hp : Fact p.Prime]

def shape (R : Type) [CommRing R] (a : ℕ) : R[X] :=
  ∏ j ∈ range a, (X - C (-(j:R))) ^ (a-j)

abbrev reduce (p r : ℕ) (f : ℤ[X]) : (ZMod (p^r))[X] :=
  f.map (Int.castRingHom (ZMod (p^r)))

lemma vanish (hu : u < p) (h : j+u*p < n-1) :
    (p:ℤ)^n ∣ (taylor (-(j:ℤ)) (circuitPolyStar n)).coeff u := by
  rw [taylor_coeff]
  have hd := derivative_star p n j u hp.out.pos h
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply,eval_smul,nsmul_eq_mul] at hd
  exact (hp.out.coprime_factorial_of_lt hu).isCoprime.pow_left.dvd_of_dvd_mul_left hd

def input (p a m : ℕ) : ℤ[X] :=
  zoom p (1-(m:ℤ)) (circuitPolyStar (a*p+m))

lemma shift_vanish (ha : a ≤ p) (hm : 1 ≤ m) (hu : u < a-j) :
    (p:ℤ)^(a*p+m) ∣ (taylor (-(j:ℤ)) (input p a m)).coeff u := by
  rw [input,zoom_shift,zoom_coeff,show (p:ℤ)*(-j)+(1-m) = -((m-1+j*p:ℕ):ℤ) by
    rw [Nat.cast_add,Nat.cast_sub hm]; push_cast; ring]
  exact dvd_mul_of_dvd_right (vanish (by omega) (by
    have := Nat.mul_le_mul_right p (show j+u+1 ≤ a by omega)
    rw [add_mul,add_mul,one_mul] at this
    have := hp.out.pos
    omega)) _

omit hp in
lemma reduced_coeff {f : ℤ[X]} :
    (reduce p r f).coeff j = 0 ↔ (p:ℤ)^r ∣ f.coeff j := by
  rw [reduce,coeff_map]
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff j) (p^r)

lemma at_node (ha : a ≤ p) (hm : 1 ≤ m) (hr : r ≤ a*p+m) (j : ℕ) :
    (X-C (-(j:ZMod (p^r))))^(a-j) ∣ reduce p r (input p a m) := by
  rw [X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
  intro u hu
  have h := (reduced_coeff (p:=p) (r:=r) (j:=u)
    (f:=taylor (-(j:ℤ)) (input p a m))).mpr
    (dvd_trans (pow_dvd_pow (p:ℤ) hr) (shift_vanish ha hm hu))
  simpa [reduce,taylor_apply,Polynomial.map_comp] using h

lemma unit_diff {i j : ℕ} (hi : i < p) (hj : j < p) (h : i ≠ j) (r : ℕ) :
    IsUnit (-(i:ZMod (p^r)) - (-j)) := by
  have hu (x y : ℕ) (hl : x < y) (hy : y < p) :
      IsUnit ((y:ZMod (p^r))-x) := by
    rw [← Nat.cast_sub hl.le,ZMod.isUnit_iff_coprime]
    exact ((hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : y-x < p))).symm).pow_right _
  rw [neg_sub_neg]
  rcases lt_or_gt_of_ne h with h|h
  · exact hu _ _ h hj
  · simpa using (hu _ _ h hi).neg

theorem interp_dvd (ha : a ≤ p) (hm : 1 ≤ m) (hr : r ≤ a*p+m) :
    shape (ZMod (p^r)) a ∣ reduce p r (input p a m) := by
  apply Finset.prod_dvd_of_coprime _ (fun j _ => at_node ha hm hr j)
  intro i hi j hj hij
  exact (isCoprime_X_sub_C_of_isUnit_sub
    (unit_diff ((mem_range.mp hi).trans_le ha) ((mem_range.mp hj).trans_le ha) hij r)).pow

end Rotation
