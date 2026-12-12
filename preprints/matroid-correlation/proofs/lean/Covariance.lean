import TestEnergy

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

variable {κ : Type*} [Fintype κ]
open scoped Classical

def cov (p : κ → ℝ) (i j : κ) := (if j=i then p i else 0) - p i*p j
def proj (z : ℝ) (i j : κ) := (if j=i then z else 0) - z/(Fintype.card κ : ℝ)

lemma point (x y : ℝ) (P : Prop) [Decidable P] :
    ((if P then x else 0) - x*y)^2 = (if P then x^2-2*x^2*y else 0) + x^2*y^2 := by
  split <;> ring

lemma square_cov (p : κ → ℝ) :
    ∑ i, ∑ j, cov p i j ^2 = (∑ i, p i^2) -2*(∑ i, p i^3)+(∑ i, p i^2)^2 := by
  have hl (i : κ) : ∑ j, cov p i j ^2 = p i^2-2*p i^3+p i^2*(∑ j, p j^2) := by
    simp only [cov,point,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true]
    ring
  simp_rw [hl]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
  ring

lemma norm_proj (z : ℝ) (hq : 0 < (Fintype.card κ : ℝ)) :
    ∑ i : κ, ∑ j, proj z i j ^2 = (Fintype.card κ - (1:ℝ))*z^2 := by
  have hl (i : κ) : (∑ j, proj z i j ^2) = z^2-z^2/Fintype.card κ := by
    simp only [proj,sub_sq, sum_add_distrib,sum_sub_distrib,ite_pow,zero_pow,Ne,
      OfNat.ofNat_ne_zero,not_false_eq_true,mul_ite,ite_mul,mul_zero,zero_mul,
      sum_ite_eq', mem_univ,if_true,sum_const,nsmul_eq_mul,card_univ]
    field_simp
    ring
  simp_rw [hl,sum_const,nsmul_eq_mul,card_univ]
  field_simp

lemma product_cov (p : κ → ℝ) (z : ℝ) (h : ∑ i, p i=1) :
    ∑ i, ∑ j, cov p i j * proj z i j = (1-∑ i, p i^2)*z := by
  have hl (i : κ) : ∑ j, cov p i j * proj z i j = (p i - p i^2)*z := by
    have h0 : ∑ j, cov p i j = 0 := by simp [cov,sum_sub_distrib,← mul_sum,h]
    simp only [proj,mul_sub,sum_sub_distrib,← sum_mul,h0,zero_mul,sub_zero,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true]
    simp [cov,sq]
  simp_rw [hl]
  rw [← sum_mul,sum_sub_distrib,h]

theorem newton (p : κ → ℝ) (h : ∑ i, p i=1) (hq : 0 < (Fintype.card κ : ℝ)) (t : ℝ) :
    let S := ∑ i, p i^2
    let V := (∑ i, p i^3)-S^2
    2*t*(1-S)+2*V ≤ (1-S)+(1-1/(Fintype.card κ:ℝ))*t^2 := by
  let q : ℝ := Fintype.card κ
  let s := ∑ i, p i^2
  let z := t/q
  have hh := sum_nonneg (s := univ) fun (i : κ) _ =>
    sum_nonneg (s := univ) fun (j : κ) _ => sq_nonneg (cov p i j - proj z i j)
  simp_rw [sub_sq, mul_assoc, sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  rw [square_cov,norm_proj _ hq,product_cov p z h] at hh
  dsimp only
  have hi : (Fintype.card κ:ℝ)*z = t := by unfold z q; field_simp
  have hj : 1/(Fintype.card κ:ℝ)*t=z := by unfold z q; ring
  have hk := sq_nonneg (1-s-(t-z))
  unfold s at hk
  linear_combination hh + hk + z*hi + t*hj

end Twin
