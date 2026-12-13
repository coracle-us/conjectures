import Rotation.Multiplicity
/-!
# The triangular index and the leading possible coefficient
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Polynomial AlonTarsiOrders

def tri (a : ℕ) := (a+1)*a/2

lemma tri_sum (a : ℕ) : ∑ j ∈ range a, (a-j) = tri a := by
  have h := sum_range_reflect (fun x => x) (a+1)
  rw [sum_range_id, sum_range_succ] at h
  simpa [tri] using h

variable {R : Type} [CommRing R] [Nontrivial R]
lemma shape_monic (R : Type) [CommRing R] (a : ℕ) : (shape R a).Monic := by
  exact monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

lemma shape_degree (R : Type) [CommRing R] [Nontrivial R] (a : ℕ) :
    (shape R a).natDegree = tri a := by
  unfold shape
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
  simpa only [(monic_X_sub_C _).natDegree_pow,natDegree_X_sub_C,mul_one] using tri_sum a

lemma shape_zero {a : ℕ} {H : R[X]} (hd : shape R a ∣ H)
    (higher : ∀ i, tri a ≤ i → H.coeff i = 0) : H = 0 := by
  by_contra h
  have hle := (shape_monic R a).natDegree_le_of_dvd h hd
  rw [shape_degree] at hle
  exact (leadingCoeff_ne_zero.mpr h) (higher _ hle)

lemma shape_eq {a : ℕ} {H : R[X]} (hd : shape R a ∣ H)
    (higher : ∀ i, tri a < i → H.coeff i = 0) :
    H = C (H.coeff (tri a)) * shape R a := by
  apply sub_eq_zero.mp
  refine shape_zero (dvd_sub hd (dvd_mul_left _ _)) fun i hi => ?_
  rw [coeff_sub,coeff_C_mul]
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [← shape_degree R a,(shape_monic _ _).coeff_natDegree,mul_one,sub_self]
  · rw [higher i h,coeff_eq_zero_of_natDegree_lt (p:=shape R a) (n:=i) (by rw [shape_degree];exact h),mul_zero,sub_zero]

variable {p a m r i : ℕ} [Fact p.Prime]

lemma high (hm : r ≤ order p a m) (hi : r ≤ a+i) :
    (p:ℤ)^r ∣ (input p a m).coeff i := by
  obtain ⟨R,hR⟩ := circuit_jet p a m
  have hz := zoom_mem_coeff (1-(m:ℤ)) hR i
  rw [map_sub,map_mul,map_pow,map_natCast,coeff_sub,← C_eq_natCast,
    ← map_pow,coeff_C_mul,zoom_coeff p (1-m) R,← mul_assoc,← pow_add] at hz
  rw [input]
  have hd := dvd_trans (pow_dvd_pow (p:ℤ) hm) hz
  have he : (p:ℤ)^r ∣ (p:ℤ)^(a+i) * (taylor (1-m:ℤ) R).coeff i :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  exact (dvd_sub_left he).mp hd

omit [Fact p.Prime] in
lemma collapsed_coeff (p r : ℕ) {F G : ℤ[X]} (h : reduce p r F = reduce p r G) (z : ℤ) :
    F.eval z ≡ G.eval z [ZMOD (p:ℤ)^r] := by
  have h' := congrArg (eval (z:ZMod (p^r))) h
  have he (P : ℤ[X]) : eval (z:ZMod (p^r)) (reduce p r P) =
      (↑(P.eval z) : ZMod (p^r)) := by
    exact eval_map_apply (p:=P) (Int.castRingHom (ZMod (p^r))) z
  rw [he,he] at h'
  rw [Int.modEq_iff_dvd, ← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub,h',sub_self]

end Rotation
