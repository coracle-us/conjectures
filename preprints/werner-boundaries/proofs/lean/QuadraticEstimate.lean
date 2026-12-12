import CircuitCuts

/-! # The sharp quadratic witness bound -/
noncomputable section
open Finset
namespace WBBoundary

def factor (r : ℕ) (C : ℝ) := 1 + (r : ℝ) * C + (r : ℝ) * C ^ 2

def B (n r : ℕ) (C H : ℝ) := (n : ℝ) ^ 2 * H * factor r C ^ 2

private theorem inner_scalar {C h e t u k d l : ℝ} {r : ℕ}
    (hc : 0 ≤ C) (hh : 0 ≤ h) (he : 0 ≤ e) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hth : t ≤ h) (htl : t ≤ h*l)
    (htu : t ≤ e + (r : ℝ)*C*u) (hdt : d*t ≤ e) (hlu : l*u ≤ e + C*k)
    (hk : k ≤ h*d*l) : t^2 ≤ h * factor r C * e := by
  have htu' : t*u ≤ h*(1+C)*e := by
    rcases hl.eq_or_lt with hl|hl
    · rw [← hl, mul_zero] at htl
      rw [ht.antisymm' htl, zero_mul]
      positivity
    apply le_of_mul_le_mul_left _ hl
    calc
      l*(t*u) = t*(l*u) := by ring
      _ ≤ t*(e+C*k) := mul_le_mul_of_nonneg_left hlu ht
      _ = t*e + C*t*k := by ring
      _ ≤ h*l*e + C*t*(h*d*l) := add_le_add (mul_le_mul_of_nonneg_right htl he)
          (mul_le_mul_of_nonneg_left hk (mul_nonneg hc ht))
      _ = h*l*e + C*h*l*(d*t) := by ring
      _ ≤ h*l*e + C*h*l*e :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdt (by positivity)) _
      _ = l*(h*(1+C)*e) := by ring
  calc
    t^2 = t*t := sq t
    _ ≤ t*(e+(r : ℝ)*C*u) := mul_le_mul_of_nonneg_left htu ht
    _ = t*e + (r : ℝ)*C*(t*u) := by ring
    _ ≤ h*e + (r : ℝ)*C*(h*(1+C)*e) := add_le_add (mul_le_mul_of_nonneg_right hth he)
        (mul_le_mul_of_nonneg_left htu' (by positivity))
    _ = h * factor r C * e := by unfold factor; ring

private theorem outer_scalar {C h e t k : ℝ} {r : ℕ}
    (hc : 0 ≤ C) (hh : 0 ≤ h) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hkh : k ≤ h) (hkt : k ≤ e + (r : ℝ)*C*t) (htk : k*t ≤ h*e) :
    k^2 ≤ h * factor r C * e := by
  calc
    k^2 = k*k := sq k
    _ ≤ k*(e+(r : ℝ)*C*t) := mul_le_mul_of_nonneg_left hkt hk
    _ = k*e + (r : ℝ)*C*(k*t) := by ring
    _ ≤ h*e + (r : ℝ)*C*(h*e) := add_le_add (mul_le_mul_of_nonneg_right hkh he)
        (mul_le_mul_of_nonneg_left htk (by positivity))
    _ ≤ h * factor r C * e := by
      unfold factor
      linarith [show 0 ≤ h * r * C^2 * e by positivity]

variable {α E Y : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {r : ℕ} {C h d l : ℝ} {x : α → E} {y : α → Y} {U : Finset α} {i j k : α}

namespace Outputs
variable (o : Outputs U x y h)
include o

theorem two_bound (hi : i ∈ U) (hj : j ∈ U.erase i) (hk : k ∉ U)
    (hd : Residual x i (U.erase i) d) (hl : Residual x j ((U.erase i).erase j) l) :
    ‖y k‖ ≤ h*d*l := by
  have hi' : i ≠ k := ne_of_mem_of_not_mem hi hk
  have hj' : j ≠ k := ne_of_mem_of_not_mem (mem_of_mem_erase hj) hk
  have hk' : k ∉ U.erase i := fun g => hk (mem_of_mem_erase g)
  obtain ⟨v,hv,he,hvprod⟩ := o.change hi hi' (erase_subset i U) (notMem_erase _ _) hk' hd
    x rfl (fun _ _ => rfl)
  obtain ⟨w,_,he',hwprod⟩ := o.change (mem_of_mem_erase hj) hj'
    ((erase_subset _ _).trans (erase_subset _ _)) (notMem_erase _ _)
    (fun g => hk' (mem_of_mem_erase g)) hl v (hv j (mem_erase.mp hj).1)
    (fun s hs => hv s (mem_erase.mp (mem_of_mem_erase hs)).1)
  have e := o.bound k w
  rwa [he', he, o.eval, hwprod, hvprod, prod_eq_one o.unit, one_mul, ← mul_assoc] at e

variable [Fintype α] (c : Circuits α r C)
include c

theorem inside_bound (hu : U.card = r+1) (hi : i ∈ U) (hk : k ∉ U) :
    ‖y i‖^2 ≤ h * factor r C * Real.sqrt (defect c y) := by
  have hs : (U.erase i).card = r := by rw [card_erase_of_mem hi, hu]; omega
  have hne : (U.erase i).Nonempty := card_pos.mp (by rw [hs]; exact c.order)
  obtain ⟨j,hj,hmax⟩ := exists_max_image (U.erase i) (fun j => ‖y j‖) hne
  have ht : ((U.erase i).erase j).card + 1 = r := by
    rw [card_erase_of_mem hj, hs]
    have := c.order
    omega
  obtain ⟨d,hd,hdle⟩ := o.cut c hi (erase_subset _ _) (notMem_erase _ _) hs
  obtain ⟨l,hl,hlle⟩ := o.cut_extra c (mem_of_mem_erase hj)
    ((erase_subset _ _).trans (erase_subset _ _)) (notMem_erase _ _) ht
    (fun g => hk (mem_of_mem_erase (mem_of_mem_erase g)))
    (ne_of_mem_of_not_mem (mem_of_mem_erase hj) hk).symm
  have htl := o.one_bound (j := i) (mem_of_mem_erase hj) (mem_erase.mp hj).1
    ((erase_subset _ _).trans (erase_subset _ _)) (notMem_erase _ _)
    (fun g => notMem_erase i U (mem_of_mem_erase g)) hl
  exact inner_scalar (zero_le_one.trans c.size) o.nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    hl.nonneg (o.norm_le i) htl (c.spread y hs (notMem_erase _ _) hmax) hdle hlle
    (o.two_bound hi hj hk hd hl)

theorem outside_bound (hu : U.card = r+1) (hk : k ∉ U) :
    ‖y k‖^2 ≤ h * factor r C * Real.sqrt (defect c y) := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image U (fun i => ‖y i‖) (card_pos.mp (by omega))
  have hs : (U.erase i).card = r := by rw [card_erase_of_mem hi, hu]; omega
  have hk' : k ∉ U.erase i := fun g => hk (mem_of_mem_erase g)
  obtain ⟨d,hd,hdle⟩ := o.cut c hi (erase_subset _ _) (notMem_erase _ _) hs
  have hkd := o.one_bound hi (ne_of_mem_of_not_mem hi hk) (erase_subset _ _)
    (notMem_erase _ _) hk' hd
  apply outer_scalar (zero_le_one.trans c.size) o.nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    (o.norm_le k) (c.spread y hs hk' (fun j hj => hmax j (mem_of_mem_erase hj)))
  exact (mul_le_mul_of_nonneg_right hkd (norm_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hdle o.nonneg))

theorem quadratic (hu : U.card = r+1) (hn : r+1 < Fintype.card α) :
    signal y ^ 2 ≤ B (Fintype.card α) r C (h^2) * defect c y := by
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := univ)
    (by rw [card_univ, hu]; exact hn)
  have hall (i : α) : ‖y i‖ ^ 2 ≤ h * factor r C * Real.sqrt (defect c y) := by
    by_cases hi : i ∈ U
    · exact o.inside_bound c hu hi hk
    exact o.outside_bound c hu hi
  have hsum : signal y ≤ ∑ _ : α, h * factor r C * Real.sqrt (defect c y) :=
    sum_le_sum (fun i _ => hall i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  refine (pow_le_pow_left₀ (signal_nonneg y) hsum 2).trans ?_
  unfold B
  rw [mul_pow, mul_pow, Real.sq_sqrt (defect_nonneg _ _), mul_pow]
  exact le_of_eq (by ring)

end Outputs
end WBBoundary
