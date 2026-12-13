import Voltage.Lead
/-! Affine tests without division in the coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

open Module
variable {A : Type} [CommRing A]
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
  [Module (ZMod p) U] [Module (ZMod p) V] [Fintype U] [Fintype V]

lemma equal_fibres (L : U →ₗ[ZMod p] V) (h : Function.Surjective L) (f : V → A) :
    ∑ x, f (L x) = (p:A)^finrank (ZMod p) L.ker * ∑ y, f y := by
  classical
  rw [← Fintype.sum_fiberwise L (fun x => f (L x)),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨x,rfl⟩ := h y
  let e : L.ker ≃ {i // L i = L x} :=
    { toFun := fun z => ⟨x + z.val,by rw [map_add,LinearMap.mem_ker.mp z.property,add_zero]⟩
      invFun := fun z => ⟨z.val-x,by rw [LinearMap.mem_ker,map_sub,z.property,sub_self]⟩
      left_inv := by intro z; ext; dsimp; abel
      right_inv := by intro z; ext; dsimp; abel }
  rw [← Equiv.sum_comp e]
  have he (t : L.ker) : L (e t).val = L x := (e t).property
  simp only [he,sum_const,card_univ,nsmul_eq_mul,
    Module.card_eq_pow_finrank (K:=ZMod p) (V:=L.ker),ZMod.card,Nat.cast_pow]

omit [Fintype V] in
lemma fibre_dvd (L : U →ₗ[ZMod p] V) (f : V → A) :
    (p:A)^finrank (ZMod p) L.ker ∣ ∑ x, f (L x) := by
  classical
  let E : U →ₗ[ZMod p] L.range := L.rangeRestrict
  have hs : Function.Surjective E := by
    rintro ⟨v,u,rfl⟩
    exact ⟨u,rfl⟩
  have h := equal_fibres E hs (fun y => f y.val)
  have he : E.ker = L.ker := by ext; simp [E]
  rw [he] at h
  exact ⟨_,h⟩

lemma fibre_power (L : U →ₗ[ZMod p] V) (h : Function.Surjective L) (f : V → A) :
    ∑ x, f (L x) = (p:A)^(finrank (ZMod p) U - finrank (ZMod p) V) * ∑ y, f y := by
  have dk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at dk
  rw [equal_fibres L h f,← dk, Nat.add_sub_cancel_left]

open Classical in
lemma affine_values {I : Type} [Fintype I] (L : U →ₗ[ZMod p] (I → ZMod p))
    (b : I → ZMod p) (f : ZMod p → A) :
    Lead p (finrank (ZMod p) U)
      ((p:A)^(Fintype.card I)* ∑ x, ∏ i, f (b i + L x i))
      (if Function.Surjective L then (∑ z, f z)^(Fintype.card I) else 0) := by
  classical
  let F (z : I → ZMod p) := ∏ i, f (b i + z i)
  change Lead p _ ((p:A)^(Fintype.card I) * ∑ x, F (L x)) _
  split_ifs with h
  · rw [fibre_power L h, ← mul_assoc, ← pow_add]
    have hle := LinearMap.finrank_le_finrank_of_surjective h
    rw [finrank_pi] at hle
    have hh : ∑ y, F y = (∑ z, f z)^(Fintype.card I) := by
      dsimp only [F]
      rw [← Fintype.prod_sum (fun (i : I) (y : ZMod p) => f (b i + y))]
      have hr (i : I) : ∑ y, f (b i + y) = ∑ y, f y := Equiv.sum_comp (Equiv.addLeft (b i)) f
      simp only [hr,prod_const,card_univ]
    rw [finrank_pi,Nat.add_sub_of_le hle,hh]
    exact Lead.exact' .. 
  · apply Lead.of_dvd
    have hr := Submodule.finrank_lt (s:=L.range)
      (mt LinearMap.range_eq_top.mp h)
    rw [finrank_pi] at hr
    have d := L.finrank_range_add_finrank_ker
    have hd := mul_dvd_mul (dvd_refl ((p:A)^(Fintype.card I))) (fibre_dvd L F)
    rw [← pow_add] at hd
    exact dvd_trans (pow_dvd_pow _ (by omega)) hd

end Voltage
