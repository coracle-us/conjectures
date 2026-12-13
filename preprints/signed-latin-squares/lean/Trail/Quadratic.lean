import Rotation.TwoPlus
import Trail.Expand
/-! # Replacing the third Taylor coefficient by a first derivative -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

def quad (p : ℕ) := (taylor (-1:ℤ) (circuitPolyStar (2*p+2))).coeff 2
def primeTerm (p : ℕ) := (derivative (ladderPoly (2*p+2))).eval (-1)

lemma shape_coeff_two : (Rotation.shape ℤ 2).coeff 2 = 1 := by
  have h : Rotation.shape ℤ 2 = X^2 + X^3 := by
    norm_num [Rotation.shape,Finset.prod_range_succ]
    ring
  simp [h,coeff_X_pow]

lemma quadratic (hp : 5 ≤ p) :
    quad p ≡ (p:ℤ)*Rotation.moment p 2 2 [ZMOD (p:ℤ)^4] := by
  have ho : 6 ≤ Rotation.order p 2 2 := by norm_num [Rotation.order];omega
  have hi := Rotation.interpolate (show 2 ≤ p by omega) (show 1 ≤ 2 by decide)
    (by omega) ho (by decide)
  have h : (p:ℤ)^6 ∣ ((Rotation.input p 2 2).coeff 2) -
      (Rotation.input p 2 2).coeff (Rotation.tri 2) := by
    have hh : Rotation.reduce p 6
        (Rotation.input p 2 2 - C ((Rotation.input p 2 2).coeff (Rotation.tri 2)) *
          Rotation.shape ℤ 2) = 0 := by
      exact (Polynomial.map_sub _).trans (sub_eq_zero.mpr hi)
    have hd := Rotation.reduced_coeff.mp (show _ from congrArg (fun f => f.coeff 2) hh |>.trans
      (coeff_zero _))
    rwa [coeff_sub,coeff_C_mul,shape_coeff_two,mul_one] at hd
  have hm : (Rotation.input p 2 2).coeff (Rotation.tri 2) =
      (p:ℤ)^3 * Rotation.moment p 2 2 := by rw [Rotation.input,Rotation.zoom_coeff];rfl
  have hq : (Rotation.input p 2 2).coeff 2 = (p:ℤ)^2 * quad p := by
    rw [Rotation.input,Rotation.zoom_coeff,show 1-((2:ℕ):ℤ) = -1 by norm_num];rfl
  rw [hm,hq,show 6=2+4 by decide,pow_add,pow_succ _ 2,mul_assoc,← mul_sub] at h
  have hn : (p:ℤ) ≠ 0 := by omega
  exact (Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp h)).symm

lemma quad_AT (hp : 5 ≤ p) :
    unipotentSignedCount (2*p+2) ≡ -2 * quad p [ZMOD (p:ℤ)^4] := by
  obtain ⟨hd,h⟩ := Rotation.cubic hp
  apply h.trans
  rw [mul_assoc,pow_succ' _ 2,mul_assoc,Int.mul_ediv_cancel' hd]
  exact (quadratic hp).symm.mul_left _

lemma oneblock (hp : 5 ≤ p) : ∃ u : ℕ,
    (((2*p-1)!:ℕ):ℤ) = (p:ℤ) * (u:ℤ) ∧ p.Coprime u ∧ (p:ℤ) ∣ ((u:ℤ)-1) := by
  obtain ⟨u,e,v⟩ := Rotation.split_factorial p 1 (p-1)
  have hv : (u:ZMod p) = 1 := by
    rw [v,Rotation.unit]
    push_cast
    rw [ZMod.wilsons_lemma]
    simp
  have hu : p.Coprime u := (Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mpr (by
    rw [← ZMod.natCast_eq_zero_iff,hv];exact one_ne_zero)
  rw [show 1*p+(p-1)=2*p-1 by omega,pow_one] at e
  refine ⟨u,by rw [e,Nat.cast_mul],hu,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [hv]

end Trail
