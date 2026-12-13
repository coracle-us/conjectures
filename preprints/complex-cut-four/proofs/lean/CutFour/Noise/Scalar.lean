import CutFour.Noise.Det
import Mathlib.Tactic.FieldSimp

/-!
# Scalar estimate for every trace from zero to one

Two exact polynomial identities handle the two possible sizes of
q = A²(1-t²). Bounding the cross term by a sum of squares removes absolute
values from the argument entirely.
-/

noncomputable section
namespace CutNoise

private theorem core {A T t x u D : ℝ} (hA : 1 < A)
    (ht : 0 ≤ 1 - t ^ 2) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hsize : D + 3 * (x ^ 2 + u) ≤ T ^ 2) :
    A ^ 2 * (1 - t ^ 2) * D ≤ (A * T - t * x) ^ 2 - 2 * u ∧
    (T ≠ 0 → (A * T - t * x) ^ 2 - 2 * u ≤ A ^ 2 * (1 - t ^ 2) * D →
      t = 0 ∧ D = T ^ 2) := by
  let q := A ^ 2 * (1 - t ^ 2)
  let v := T ^ 2 - (D + 3 * (x ^ 2 + u))
  have hv : 0 ≤ v := sub_nonneg.mpr hsize
  have ha : 0 < A := by linarith only [hA]
  have ha2 : 0 < A ^ 2 - 1 := by nlinarith only [hA]
  change q * D ≤ _ ∧ (T ≠ 0 → _ ≤ q * D → _)
  rcases le_or_gt q (2/3) with hq | hq
  · have hid : (A * T - t * x) ^ 2 - 2 * u - q * D =
        (A * T - 3 * t * x) ^ 2 / 3 + 2 * (1 - t ^ 2) * x ^ 2 +
        2/3 * (A ^ 2 - 1) * T ^ 2 + (2/3 - q) * D + 2/3 * v := by
      dsimp only [v]
      ring
    have h1 := sq_nonneg (A * T - 3 * t * x)
    have h2 := mul_nonneg ht (sq_nonneg x)
    have h3 := mul_nonneg (sub_nonneg.mpr hq) hD
    constructor
    · linarith only [hid, h1, h2, h3, hv, mul_nonneg ha2.le (sq_nonneg T)]
    · intro hT he
      exfalso
      linarith only [hid, h1, h2, h3, hv, mul_pos ha2 (sq_pos_of_ne_zero hT), he]
  · have hq' : 0 < q := by linarith only [hq]
    have hc : 0 < 3 * q - 2 := by linarith only [hq]
    have hk : 0 < (1 - t ^ 2) * (3 * A ^ 2 - 1) := by
      dsimp only [q] at hq
      nlinarith only [hq, sq_nonneg t]
    have hid : (A * T - t * x) ^ 2 - 2 * u - q * D =
        (A * T * t - x) ^ 2 + (1 - t ^ 2) * (3 * A ^ 2 - 1) * x ^ 2 +
        (3 * q - 2) * u + q * v := by
      dsimp only [v, q]
      ring
    have h1 := sq_nonneg (A * T * t - x)
    have h2 := mul_nonneg hk.le (sq_nonneg x)
    have h3 := mul_nonneg hc.le hu
    have h4 := mul_nonneg hq'.le hv
    constructor
    · linarith only [hid, h1, h2, h3, h4]
    · intro hT he
      have hx : x = 0 := by
        by_contra hx
        linarith only [hid, h1, mul_pos hk (sq_pos_of_ne_zero hx), h3, h4, he]
      have ht' : t = 0 := by
        have heq : A * T * t - x = 0 := by
          nlinarith only [hid, h2, h3, h4, he]
        rw [hx, sub_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero ha.ne' hT)
      have hu' : u = 0 := by
        by_contra hu'
        linarith only [hid, h1, h2, mul_pos hc (hu.lt_of_ne (Ne.symm hu')), h4, he]
      have hv' : v = 0 := by
        by_contra hv'
        linarith only [hid, h1, h2, h3, mul_pos hq' (hv.lt_of_ne (Ne.symm hv')), he]
      dsimp only [v] at hv'
      rw [hx, hu'] at hv'
      exact ⟨ht', by linarith only [hv']⟩

/-- Scalar radius estimate. The additive offset A-1 is strictly positive,
so removing the trace deficit is lossless only at T = 1. -/
theorem scalar {A T t x y z D : ℝ} (hA : 1 < A) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (ht : t ∈ Set.Icc (-1) 1) (hD : 0 ≤ D)
    (hsize : D ≤ T ^ 2 - 3 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    A ^ 2 * (1 - t ^ 2) * D ≤ (A - 1 + T - t * x) ^ 2 - y ^ 2 - z ^ 2 - 2 * t * y * z ∧
    ((A - 1 + T - t * x) ^ 2 - y ^ 2 - z ^ 2 - 2 * t * y * z ≤ A ^ 2 * (1 - t ^ 2) * D →
      T = 1 ∧ t = 0 ∧ D = 1) := by
  have hq : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht.1, ht.2]
  have hu := add_nonneg (sq_nonneg y) (sq_nonneg z)
  have htSize : D + 3 * (x ^ 2 + (y ^ 2 + z ^ 2)) ≤ T ^ 2 := by linarith only [hsize]
  obtain ⟨hc, he⟩ := core hA hq hu hD htSize
  have htx : t * x ≤ T := by
    have hs : (t * x) ^ 2 ≤ T ^ 2 := by
      rw [mul_pow]
      linarith only [htSize, hD, hu, sq_nonneg x, mul_nonneg hq (sq_nonneg x)]
    nlinarith only [hT, hs]
  have hbase : 0 ≤ A * T - t * x := by
    linarith only [htx, mul_nonneg (sub_nonneg.mpr hA.le) hT]
  have hdist : A * T - t * x ≤ A - 1 + T - t * x := by
    linarith only [mul_nonneg (sub_nonneg.mpr hA.le) (sub_nonneg.mpr hT1)]
  have hsq := pow_le_pow_left₀ hbase hdist 2
  have hcross : 2 * t * y * z ≤ y ^ 2 + z ^ 2 := by
    linarith only [sq_nonneg (y - t * z), mul_nonneg hq (sq_nonneg z)]
  constructor
  · linarith only [hc, hsq, hcross]
  · intro h
    have hT' : T = 1 := by
      by_contra hne
      have hlt : A * T - t * x < A - 1 + T - t * x := by
        linarith only [mul_pos (sub_pos.mpr hA) (sub_pos.mpr (hT1.lt_of_ne hne))]
      have hsq' := pow_lt_pow_left₀ hlt hbase (by decide : (2 : ℕ) ≠ 0)
      linarith only [hc, hsq', hcross, h]
    obtain ⟨ht', hD'⟩ := he (by rw [hT']; norm_num) (by linarith only [h, hsq, hcross])
    exact ⟨hT', ht', by rw [hD', hT', one_pow]⟩

theorem lam_sq : lam ^ 2 = 4 / 3 := by
  rw [lam, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem lam_gt_one : 1 < lam := by
  have h : 0 < lam := by unfold lam; positivity
  nlinarith only [h, lam_sq]

private def aStar : ℝ := (lam ^ 2 + lam) / 2

private theorem aStar_gt_one : 1 < aStar := by
  unfold aStar
  linarith only [lam_sq, lam_gt_one]

private theorem multiplier : (lam - 1) ^ 2 * aStar ^ 2 * 27 = 1 := by
  have h : (lam - 1) * aStar = lam / 6 := by
    unfold aStar
    linear_combination lam / 2 * lam_sq
  rw [← mul_pow, h, div_pow, lam_sq]
  norm_num

/-- The sharp radius inequality (5), with a unique equality case for the
contrast Gram matrix and the interval parameter. -/
theorem radius {G : Matrix (Fin 3) (Fin 3) ℝ} (hp : G.PosSemidef) (htr : G.trace ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    (1 - t ^ 2) * G.det ≤ lhs G t ∧
    ((1 - t ^ 2) * G.det = lhs G t ↔ G = (1/3 : ℝ) • 1 ∧ t = 0) := by
  have hd : 0 ≤ 27 * G.det := mul_nonneg (by norm_num) hp.det_nonneg
  obtain ⟨hc, he⟩ := scalar aStar_gt_one hp.trace_nonneg htr ht hd (determinant_bound hp htr)
  have hn : n G / 2 = aStar - 1 + G.trace := by unfold n aStar; ring
  have hs : (1 - t ^ 2) * G.det =
      (lam - 1) ^ 2 * (aStar ^ 2 * (1 - t ^ 2) * (27 * G.det)) := by
    linear_combination -((1 - t ^ 2) * G.det) * multiplier
  have hpos : 0 < (lam - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr lam_gt_one)
  rw [hs, lhs, hn]
  refine ⟨mul_le_mul_of_nonneg_left hc hpos.le, ?_⟩
  constructor
  · intro h
    obtain ⟨hT, ht', hD⟩ := he (mul_left_cancel₀ hpos.ne' h.symm).le
    exact ⟨determinant_rigid hp hT hD, ht'⟩
  · rintro ⟨hG, ht'⟩
    rw [hG, ht']
    congr 1
    simp [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply]
    ring

end CutNoise
