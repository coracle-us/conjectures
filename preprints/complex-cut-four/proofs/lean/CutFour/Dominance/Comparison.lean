import CutFour.Dominance.Rows

/-! A column of the projected correlation is a witness against the proposed row gaps. -/

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace CutDominance

/-- The two-coordinate lower bound on the inverse diagonal. -/
lemma inverse_diag_lower {C K : Mat} (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    (hK : K = C⁻¹) {j h : Ix} (hj : j ≠ h) :
    1 ≤ ‖K h h‖ * (1 - ‖C h j‖ ^ 2) := by
  have hpd : K.PosDef := hK ▸ hC.inv
  let e : Vec := Pi.single h 1
  let p := K *ᵥ e
  have hp : C *ᵥ p = e := by
    rw [show p = K *ᵥ e from rfl, mulVec_mulVec, (inv_id hC hK).1, one_mulVec]
  have ht : star p ⬝ᵥ e = K h h := by
    rw [show e = Pi.single h 1 from rfl, dotProduct_single, Pi.star_apply, mul_one,
      show p = K *ᵥ Pi.single h 1 from rfl, mulVec_single_one, col_apply,
      hpd.isHermitian.apply h h]
  have hR := residual_psd hC.posSemidef hp
  rw [ht] at hR
  have hsq := entry_sq hR h j
  have hk0 : 0 < K h h := hpd.diag_pos
  have hn := norm_nonneg_complex hk0.le
  have hkpos : 0 < ‖K h h‖ := hn.symm ▸ (Complex.pos_iff.mp hk0).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hd, mul_one,
    vecMulVec_apply, Pi.star_apply, e, Pi.single_apply, if_true, if_neg hj,
    star_zero, star_one, mul_zero, sub_zero, Complex.sub_re, Complex.one_re,
    norm_mul, ← hn] at hsq
  apply le_of_mul_le_mul_left _ hkpos
  nlinarith only [hsq]

/-- A maximum coefficient controls the row gap, without matrix norm conventions. -/
lemma max_row_bound (K : Mat) {h i : Ix} (hi : i ≠ h) (y : Vec)
    (hy : y h = 0) (hmax : ∀ j, ‖y j‖ ≤ ‖y i‖) :
    gap K h i * ‖y i‖ ≤ ‖(K *ᵥ y) i‖ := by
  let s := (univ.erase h).erase i
  let w := ∑ j ∈ s, K i j * y j
  have he : (K *ᵥ y) i = K i i * y i + w := by
    change (∑ j, K i j * y j) = _
    rw [← sum_erase_add _ _ (mem_univ h), hy, mul_zero, add_zero,
      ← add_sum_erase _ _ (show i ∈ univ.erase h from mem_erase.mpr ⟨hi,mem_univ _⟩)]
  have hw : ‖w‖ ≤ (∑ j ∈ s, ‖K i j‖) * ‖y i‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)
  have ht := norm_sub_norm_le (K i i * y i) (-w)
  rw [norm_neg, sub_neg_eq_add, norm_mul, ← he] at ht
  rw [gap, sub_mul]
  exact (sub_le_sub_left hw _).trans ht

/-- Some row remaining after column h is removed has gap at most the hth diagonal. -/
lemma exists_gap_le (C K : Mat) (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    (hK : K = C⁻¹) (h : Ix) : ∃ i, i ≠ h ∧ gap K h i ≤ ‖K h h‖ := by
  obtain ⟨j,hj⟩ := exists_ne h
  let y : Vec := C.col j - C h j • C.col h
  have hy : y h = 0 := by simp [y,hd]
  have hentry : ‖C h j‖ < 1 := entry_lt_one hC hd hj.symm
  have hyj : ‖y j‖ = 1 - ‖C h j‖ ^ 2 := by
    rw [show y j = C j j - C h j * C j h from rfl, hd,
      ← hC.isHermitian.apply j h, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.norm_of_nonneg (by nlinarith [norm_nonneg (C h j)])
  have hpos : 0 < ‖y j‖ := by rw [hyj]; nlinarith [norm_nonneg (C h j)]
  obtain ⟨i, _, him⟩ := exists_max_image univ (fun k => ‖y k‖) univ_nonempty
  have hmax (k : Ix) : ‖y k‖ ≤ ‖y i‖ := him k (mem_univ k)
  have hi0 := hpos.trans_le (hmax j)
  have hi : i ≠ h := by
    intro he
    rw [he, hy, norm_zero] at hi0
    exact lt_irrefl _ hi0
  have hcol (r : Ix) : K *ᵥ C.col r = Pi.single r 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, (inv_id hC hK).2, one_mulVec]
  have hkb : ‖(K *ᵥ y) i‖ ≤ 1 := by
    rw [show y = C.col j - C h j • C.col h from rfl, mulVec_sub, mulVec_smul, hcol, hcol]
    by_cases hij : i = j
    · simp [hij, hj]
    simp [hi, hij]
  refine ⟨i, hi, le_of_mul_le_mul_right ?_ hi0⟩
  calc
    gap K h i * ‖y i‖ ≤ ‖(K *ᵥ y) i‖ := max_row_bound K hi y hy hmax
    _ ≤ 1 := hkb
    _ ≤ ‖K h h‖ * ‖y j‖ := by rw [hyj]; exact inverse_diag_lower hC hd hK hj
    _ ≤ ‖K h h‖ * ‖y i‖ := mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)

/-- No index can be the unique shortest side for every input phase. -/
theorem no_fixed_shortest (C K : Mat) (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    (hK : K = C⁻¹)
    (hpoly : ∀ p : Vec, (∃ y : Vec, (∀ i, ‖y i‖ = 1) ∧ star p ⬝ᵥ y = 0) ↔
      ∀ i, ‖p i‖ ≤ ∑ j ∈ univ.erase i, ‖p j‖)
    (h : Ix) : ∃ x : Vec, (∀ i, ‖x i‖ = 1) ∧
      ∃ i, i ≠ h ∧ ‖(K *ᵥ x) i‖ ≤ ‖(K *ᵥ x) h‖ := by
  obtain ⟨i, hi, hgap⟩ := exists_gap_le C K hC hd hK h
  by_contra! contra
  have hc (x : Vec) (hx : ∀ j, ‖x j‖ = 1) :
      ‖(K *ᵥ x) h‖ < ‖(K *ᵥ x) i‖ := contra x hx i hi
  have hn (x : Vec) (hx : ∀ j, ‖x j‖ = 1) : (K *ᵥ x) i ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hc x hx))
  have hdom := row_dominant hC hd hK hpoly hn
  exact (gap_lt_of_compare hi hdom hc).not_ge hgap

end CutDominance
