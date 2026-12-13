import CutFour.Dominance.Polygon

/-! A hypothetical fixed shortest coordinate forces strict diagonal dominance. -/

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace CutDominance

lemma unit_multiplier (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ z * w = ↑‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  refine ⟨↑‖z‖ / z, ?_, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]
  · rw [mul_div_cancel₀ _ hz]

lemma aligned_sum (u d : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖u + d * z‖ = ‖u‖ + ‖d‖ := by
  obtain ⟨s, hs, hu⟩ := unit_multiplier u
  obtain ⟨t, ht, hd⟩ := unit_multiplier d
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; norm_num)
  refine ⟨t / s, by rw [norm_div, ht, hs, div_one], ?_⟩
  calc
    _ = ‖(u + d * (t / s)) * s‖ := by rw [norm_mul, hs, mul_one]
    _ = ‖u‖ + ‖d‖ := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hs0, hd, hu, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Test the large left value and the small right value at two unit phases. -/
lemma circle_comparison {a : ℝ} {b d u : ℂ} (hb : ‖b‖ < a)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖u + d * z‖ < ‖(a : ℂ) + b * z‖) :
    ‖d‖ < a := by
  obtain ⟨z, hz, ha⟩ := aligned_sum u d
  have h₁ := (h z hz).trans_le (norm_add_le (a : ℂ) (b * z))
  rw [ha, Complex.norm_of_nonneg ((norm_nonneg _).trans hb.le), norm_mul, hz, mul_one] at h₁
  obtain ⟨w, hw, he⟩ := unit_multiplier b
  have h₂ := h (-w) (by rw [norm_neg, hw])
  rw [mul_neg, mul_neg, he, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hb.le)] at h₂
  have ht := norm_sub_norm_le (d * w) u
  rw [norm_mul, hw, mul_one, norm_sub_rev] at ht
  linarith

/-- The gap in the indicated row after deleting column h. -/
noncomputable def gap (K : Mat) (h i : Ix) : ℝ :=
  ‖K i i‖ - ∑ j ∈ (univ.erase h).erase i, ‖K i j‖

lemma offdiag_nondominant {C K : Mat} (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    (hK : K = C⁻¹) {i j : Ix} (hij : i ≠ j) :
    ‖K i j‖ ≤ ∑ k ∈ univ.erase j, ‖K i k‖ := by
  have hsum : ∑ k, K i k * C k j = 0 := by
    rw [← Matrix.mul_apply, (inv_id hC hK).2, Matrix.one_apply, if_neg hij]
  have ht := sum_zero_bound hsum j
  rw [hd, mul_one] at ht
  refine ht.trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (entry_le_one hC.posSemidef hd k j)

lemma row_dominant {C K : Mat} (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    (hK : K = C⁻¹)
    (hpoly : ∀ p : Vec, (∃ y : Vec, (∀ i, ‖y i‖ = 1) ∧ star p ⬝ᵥ y = 0) ↔
      ∀ i, ‖p i‖ ≤ ∑ j ∈ univ.erase i, ‖p j‖)
    {i : Ix} (hn : ∀ x : Vec, (∀ j, ‖x j‖ = 1) → (K *ᵥ x) i ≠ 0) :
    ∑ k ∈ univ.erase i, ‖K i k‖ < ‖K i i‖ := by
  by_contra! h
  have hh : ∀ j, ‖star (K.row i) j‖ ≤ ∑ k ∈ univ.erase j, ‖star (K.row i) k‖ := by
    intro j
    simp only [Pi.star_apply, norm_star, row_apply]
    by_cases hij : i = j
    · exact hij ▸ h
    exact offdiag_nondominant hC hd hK hij
  obtain ⟨x, hx, hz⟩ := (hpoly (star (K.row i))).mpr hh
  rw [star_star] at hz
  exact hn x hx hz

lemma gap_lt_of_compare {K : Mat} {i h : Ix} (hi : i ≠ h)
    (hdom : ∑ k ∈ univ.erase i, ‖K i k‖ < ‖K i i‖)
    (hcmp : ∀ x : Vec, (∀ j, ‖x j‖ = 1) → ‖(K *ᵥ x) h‖ < ‖(K *ᵥ x) i‖) :
    ‖K h h‖ < gap K h i := by
  have hb : ‖K i h‖ < gap K h i := by
    rw [gap, lt_sub_iff_add_lt, Finset.erase_right_comm, Finset.add_sum_erase _ (fun k => ‖K i k‖)
      (show h ∈ univ.erase i from mem_erase.mpr ⟨hi.symm, mem_univ _⟩)]
    exact hdom
  choose w hw he using fun j => unit_multiplier (K i j)
  let f : Vec := fun j => if j = i then w j else -w j
  have hf (j : Ix) : ‖f j‖ = 1 := by by_cases hj : j = i <;> simp [f, hj, hw]
  let u := ∑ j ∈ univ.erase h, K h j * f j
  have hin : i ∈ univ.erase h := mem_erase.mpr ⟨hi,mem_univ _⟩
  have eqi : (∑ j ∈ univ.erase h, K i j * f j) = (gap K h i : ℂ) := by
    rw [← Finset.add_sum_erase _ _ hin, gap, Complex.ofReal_sub, Complex.ofReal_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simpa [f] using he i
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [f, if_neg (mem_erase.mp hj).1, mul_neg, he]
  apply circle_comparison (u := u) hb
  intro z hz
  let x : Vec := fun j => if j = h then z else f j
  have hx (j : Ix) : ‖x j‖ = 1 := by by_cases hj : j = h <;> simp [x, hj, hz, hf]
  have eval (r : Ix) :
      (K *ᵥ x) r = (∑ j ∈ univ.erase h, K r j * f j) + K r h * z := by
    change (∑ j, K r j * x j) = _
    rw [← sum_erase_add _ _ (mem_univ h)]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [show x j = f j from if_neg (mem_erase.mp hj).1]
    simp [x]
  have ht := hcmp x hx
  rw [eval, eval, eqi] at ht
  exact ht

end CutDominance
