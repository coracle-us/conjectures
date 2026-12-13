import Socle.Position
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

variable {x y : Fin m → ℕ} {c : Fin m} {W : Grid m}
variable {J : Ideal R} {w : R}
variable [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] in
lemma source_zero (ha : Extreme.{u} p k h s (pair W a b x y)) (hab : a < b)
    (P : Plan x y c p)
    (hJ : J ^ (h+1) = ⊥) (hw : w ∈ J ^ s) (hY : kills k Y)
    (hm : ∀ i j, Y i j ^ p ∈ J) :
    w * value Y W * factors (Y a) (Y b) P.d P.g P.f (-1) = 0 := by
  rw [expand_factors,mul_sum]
  apply sum_eq_zero
  intro v hv
  have hv' := choice_iff.mp hv
  have hn := first_lt (u:=bin P.d P.f v) (v:=P.g+v) ha hab
    (P.balance_before hv') (P.sum_before hv')
  have hz : w * value Y (pair W a b (bin P.d P.f v) (P.g+v)) = 0 :=
    Classical.byContradiction fun hh => hn ⟨R,_,inferInstance,J,w,Y,hJ,hw,hY,hm,hh⟩
  rw [value_pair,←mul_assoc] at hz
  rw [mul_left_comm,hz,mul_zero]

open Polynomial
lemma target_zero (ha : Extreme.{u} p k h s (pair W a b x y)) (hab : a < b)
    (P : Plan x y c p)
    (wa : ∀ j, W a j = 0) (wb : ∀ j, W b j = 0)
    (hJ : J ^ (h+1) = ⊥) (hw : w ∈ J ^ s) (hY : kills k Y)
    (hm : ∀ i j, Y i j ^ p ∈ J) :
    ∑ z ∈ choices P.d,
      C (factor 1 P.d z * (w * value Y (pair W a b (bin P.f P.d z) (P.g+z)))) *
        X ^ (∑ j, (P.g+z) j) = 0 := by
  have hj : J.map C ^ (h+1) = ⊥ := by rw [←Ideal.map_pow,hJ,Ideal.map_bot]
  have hw' : C w ∈ J.map C ^ s := by rw [←Ideal.map_pow]; exact Ideal.mem_map_of_mem C hw
  have h0 := source_zero ha hab P hj hw' (hY.shear a b) (shear_mem hm hab.ne)
  rw [subst_factors _ _ _ hab.ne,rest_map _ _ _ W wa wb,expand_subst,mul_sum] at h0
  refine Eq.trans ?_ h0
  apply sum_congr rfl
  intro z _
  rw [value_pair]
  simp only [map_mul]
  ring

lemma impossible (ha : Extreme.{u} p k h s (pair W a b x y)) (hab : a < b)
    (P : Plan x y c p)
    (wa : ∀ j, W a j = 0) (wb : ∀ j, W b j = 0) : False := by
  obtain ⟨S,ringS,charS,J,w,Y,hJ,hw,hY,hm,hv⟩ := ha.live
  have hh := congrArg (fun L : S[X] => L.coeff (∑ i, y i))
    (target_zero ha hab P wa wb hJ hw hY hm)
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem P.z (choice_iff.mpr P.below)] at hh
  · rw [P.bottom,P.top,ite_eq_left rfl] at hh
    exact hv ((factor_unit P.small P.below).mul_right_eq_zero.mp hh)
  intro v hvc hvz
  split
  next ht =>
    have hl := choice_iff.mp hvc
    have hn := second_gt (u:=bin P.f P.d v) (v:=P.g+v) ha hab
      (P.balance_after hl) ht.symm (P.better hl hvz ht)
    have hz : w * value Y (pair W a b (bin P.f P.d v) (P.g+v)) = 0 :=
      Classical.byContradiction fun h0 => hn ⟨S,ringS,charS,J,w,Y,hJ,hw,hY,hm,h0⟩
    rw [hz,mul_zero]
  next => rfl

theorem interlace (ha : Extreme.{u} p k h s A) : Interlace (p-1) A := by
  intro a b hab c
  by_contra! ht
  obtain ⟨P⟩ := make_plan (Fact.out : p.Prime).pos (ha.small a) (ha.small b) ht
  have hh : Extreme.{u} p k h s (pair (rest A a b) a b (A a) (A b)) := by
    rwa [restore _ hab.ne]
  exact impossible hh hab P (by simp [rest]) (by simp [rest])
end Socle
