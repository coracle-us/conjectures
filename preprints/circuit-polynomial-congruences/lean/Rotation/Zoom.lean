import Rotation.Jet

/-!
# Zooming in on a residue modulo p
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Polynomial Finset

def zoom (p : ℕ) (c : ℤ) : ℤ[X] →+* ℤ[X] := compRingHom (C (p:ℤ) * X + C c)

lemma zoom_apply (p : ℕ) (c : ℤ) (f : ℤ[X]) :
    zoom p c f = f.comp (C (p:ℤ) * X + C c) := rfl

lemma coeff_scale (r : ℤ) (f : ℤ[X]) (k : ℕ) :
    (f.comp (C r * X)).coeff k = r^k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,mul_add]
  | monomial n a =>
    rw [monomial_comp,mul_pow,← mul_assoc,← map_pow,← map_mul,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    split
    · subst n; ring
    · simp

lemma zoom_coeff (p : ℕ) (c : ℤ) (f : ℤ[X]) (k : ℕ) :
    (zoom p c f).coeff k = (p:ℤ)^k * (taylor c f).coeff k := by
  rw [← coeff_scale,zoom_apply,taylor_apply,comp_assoc,add_comp,X_comp,C_comp]

lemma zoom_eval (p : ℕ) (c : ℤ) (f : ℤ[X]) (z : ℤ) :
    (zoom p c f).eval z = f.eval (p*z+c) := by simp [zoom_apply,eval_comp]

lemma zoom_shift (p : ℕ) (c : ℤ) (f : ℤ[X]) (z : ℤ) :
    taylor z (zoom p c f) = zoom p (p*z+c) f := by
  rw [zoom_apply,taylor_apply,comp_assoc,zoom_apply,add_comp,mul_comp,C_comp,X_comp,
    C_comp,map_add,map_mul,mul_add,add_assoc]

variable {p : ℕ} [Fact p.Prime]

lemma shift_mem (c : ℤ) :
    Ideal.map (zoom p c) (jet p) ≤ Ideal.span {(p:ℤ[X])} := by
  rw [Ideal.map_le_iff_le_comap,jet,Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rw [SetLike.mem_coe,Ideal.mem_comap,Ideal.mem_span_singleton]
  rcases hx with rfl|rfl
  · rw [map_natCast]
  · rw [zoom_apply,sub_comp,pow_comp,X_comp]
    let u := C (p:ℤ) * X + C c
    have h : (p:ℤ[X]) ∣ u - C c := by simp [u]
    have hc : (p:ℤ) ∣ c^p - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card,sub_self]
    have hb : (p:ℤ[X]) ∣ (C c)^p - C c := by
      simpa only [map_natCast,map_sub,map_pow] using map_dvd (C : ℤ →+* ℤ[X]) hc
    have ht := dvd_sub (dvd_add (h.trans (sub_dvd_pow_sub_pow _ _ p)) hb) h
    rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at ht
    exact ht

lemma zoom_mem (c : ℤ) {f : ℤ[X]} {m : ℕ} (h : f ∈ jet p ^ m) :
    (p:ℤ[X])^m ∣ zoom p c f := by
  have hl : Ideal.map (zoom p c) (jet p ^ m) ≤ Ideal.span {(p:ℤ[X])^m} := by
    rw [Ideal.map_pow,← Ideal.span_singleton_pow]
    exact pow_le_pow_left' (shift_mem c) _
  exact Ideal.mem_span_singleton.mp ((Ideal.map_le_iff_le_comap.mp hl) h)

lemma zoom_mem_coeff (c : ℤ) {f : ℤ[X]} {m : ℕ} (h : f ∈ jet p ^ m) (k : ℕ) :
    (p:ℤ)^m ∣ (zoom p c f).coeff k := by
  apply (C_dvd_iff_dvd_coeff _ _).mp _ k
  rw [map_pow,map_natCast]
  exact zoom_mem c h

end Rotation
