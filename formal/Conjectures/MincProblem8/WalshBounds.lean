/-
Copyright 2026 Jon McBee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Conjectures.MincProblem8.WalshBernstein
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Minc Problem 8 (`n = 4`): Analytic Tier-1/Tier-2 Helper Bounds

This module supplies the 5 algebraic and spectral helper bound families used by the
branch-and-bound certificate in `Order4Complete.lean` / `Order4Outer.lean`:

1. **`L_cs` (`Qcol` SOS & Permanent Coupling):**
   `e2 + K / 2 - 2 * Qcol Y ≥ 0`, `e2 * (per Y)^2 ≤ e3 * (e2 + K / 2 - 2 * Qcol Y)`,
   rational AM-GM bound without `sqrt`, and piecewise `f38(x) = 3/8 x^2 - 3/2 q*(x)` bounds.
2. **`L_x` (Row-Square-Norm Half-Coupling):**
   `Qcol Y ≤ x0*x1 + x0*x2 + x1*x2` for `x_i = √(∑_j Y_{ij}^4)` and
   `Qrow Y + (1/2) Qcol Y ≤ D/2 - (1/4) ∑_{i<r} (x_i - x_r)^2`.
3. **Sharper `2x B1` and `3x B2` global minorants on `[1/4, 1]`:**
   `2*(r - 1/4)*(1/3 - r) ≤ g3 r` and `(3/2)*(r - 1/3)*(1/2 - r) ≤ g3 r`,
   yielding the coupled `s`-bounds `B2_coupled` and `B3_coupled`.
4. **Weyl column bounds & piecewise convexity of `qStar`:**
   `c - √(2K/3) ≤ C_j ≤ a + √(2K/3)` via `Z = Y Yᵀ` / `W = Yᵀ Y` spectral equivalence,
   plus `exists_two_breakpoints_qStar_ge` (10-pair `Phi1` simplex maximum).
5. **`S4` dual identity & Rayleigh column-row coupling:**
   `3/2 * walshS4 Y ≥ ∑_{i,j} (3*v_{ij}*Y_{ij}^2 - 3/2 * (max 0 v_{ij})^2)` and
   `∑_i R_i * Y_{ij}^2 ≥ C_j^2 - √(2K/3) * C_j`.
-/

noncomputable section

open Matrix
open GyiresConjecture20
open GyiresConjecture20.Order4

namespace MincProblem8

/-! ### 1. `L_cs`: `Qcol` SOS Identity, Permanent Cauchy-Schwarz, and `f38` -/

private lemma cs3_sq' (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

private lemma prod3_sq_le (a b c : ℝ) : a * b + a * c + b * c ≤ (a + b + c) ^ 2 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Exact SOS identity for `(ab + ac + bc) + K/2 - 2*Qcol Y`:
it equals the sum of squares of all nine `2 × 2` permanent minors of `Y`. -/
lemma Qcol_sos_identity (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let Y := walshY A
    let Z := walshZ A
    (Z 0 0 * Z 1 1 + Z 0 0 * Z 2 2 + Z 1 1 * Z 2 2) + walshK A / 2 - 2 * Qcol Y =
      (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) ^ 2 + (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) ^ 2 +
      (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) ^ 2 +
      (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0) ^ 2 + (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0) ^ 2 +
      (Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1) ^ 2 +
      (Y 1 0 * Y 2 1 + Y 1 1 * Y 2 0) ^ 2 + (Y 1 0 * Y 2 2 + Y 1 2 * Y 2 0) ^ 2 +
      (Y 1 1 * Y 2 2 + Y 1 2 * Y 2 1) ^ 2 := by
  simp only [walshZ, walshK, Qcol, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Global column-quartic upper bound `Qcol Y ≤ (Z00*Z11 + Z00*Z22 + Z11*Z22) / 2 + K / 4`. -/
lemma Qcol_le_half_e2_add_quarter_K (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let Z := walshZ A
    Qcol (walshY A) ≤ (Z 0 0 * Z 1 1 + Z 0 0 * Z 2 2 + Z 1 1 * Z 2 2) / 2 + walshK A / 4 := by
  have hid := Qcol_sos_identity A
  dsimp only at hid
  have hnn : 0 ≤ (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
      walshZ A 1 1 * walshZ A 2 2) + walshK A / 2 - 2 * Qcol (walshY A) := by
    rw [hid]; positivity
  linarith

/-- Permanent coupling inequality:
`e2 * (per Y)^2 ≤ e3 * (e2 + K / 2 - 2 * Qcol Y)`. -/
lemma e2_mul_perm_sq_le (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let Y := walshY A
    let Z := walshZ A
    let e2 := Z 0 0 * Z 1 1 + Z 0 0 * Z 2 2 + Z 1 1 * Z 2 2
    let e3 := Z 0 0 * Z 1 1 * Z 2 2
    e2 * Y.permanent ^ 2 ≤ e3 * (e2 + walshK A / 2 - 2 * Qcol Y) := by
  intro Y Z e2 e3
  have hz_eq : ∀ i : Fin 3, Z i i = Y i 0 ^ 2 + Y i 1 ^ 2 + Y i 2 ^ 2 := fun i => by
    simp only [Z, walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  have hz_nn : ∀ i : Fin 3, 0 ≤ Z i i := fun i => by rw [hz_eq i]; positivity
  have h0 := cs3_sq' (Y 0 0) (Y 0 1) (Y 0 2)
    (Y 1 1 * Y 2 2 + Y 1 2 * Y 2 1) (Y 1 0 * Y 2 2 + Y 1 2 * Y 2 0) (Y 1 0 * Y 2 1 + Y 1 1 * Y 2 0)
  have h1 := cs3_sq' (Y 1 0) (Y 1 1) (Y 1 2)
    (Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1) (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0) (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0)
  have h2 := cs3_sq' (Y 2 0) (Y 2 1) (Y 2 2)
    (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0)
  have hp0 : Y 0 0 * (Y 1 1 * Y 2 2 + Y 1 2 * Y 2 1) + Y 0 1 * (Y 1 0 * Y 2 2 + Y 1 2 * Y 2 0) +
      Y 0 2 * (Y 1 0 * Y 2 1 + Y 1 1 * Y 2 0) = Y.permanent := by
    simp only [permanent_fin3]; ring
  have hp1 : Y 1 0 * (Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1) + Y 1 1 * (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0) +
      Y 1 2 * (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0) = Y.permanent := by
    simp only [permanent_fin3]; ring
  have hp2 : Y 2 0 * (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) + Y 2 1 * (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) +
      Y 2 2 * (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) = Y.permanent := by
    simp only [permanent_fin3]; ring
  rw [hp0, ← hz_eq 0] at h0
  rw [hp1, ← hz_eq 1] at h1
  rw [hp2, ← hz_eq 2] at h2
  have hm0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg (hz_nn 1) (hz_nn 2))
  have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hz_nn 0) (hz_nn 2))
  have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hz_nn 0) (hz_nn 1))
  have hid := Qcol_sos_identity A
  dsimp only at hid
  have hlhs : e2 * Y.permanent ^ 2 = Z 1 1 * Z 2 2 * Y.permanent ^ 2 +
      Z 0 0 * Z 2 2 * Y.permanent ^ 2 + Z 0 0 * Z 1 1 * Y.permanent ^ 2 := by
    dsimp only [e2]; ring
  have hrhs : e3 * (e2 + walshK A / 2 - 2 * Qcol Y) =
      Z 1 1 * Z 2 2 * (Z 0 0 * ((Y 1 1 * Y 2 2 + Y 1 2 * Y 2 1) ^ 2 +
        (Y 1 0 * Y 2 2 + Y 1 2 * Y 2 0) ^ 2 + (Y 1 0 * Y 2 1 + Y 1 1 * Y 2 0) ^ 2)) +
      Z 0 0 * Z 2 2 * (Z 1 1 * ((Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1) ^ 2 +
        (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0) ^ 2 + (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0) ^ 2)) +
      Z 0 0 * Z 1 1 * (Z 2 2 * ((Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) ^ 2 +
        (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) ^ 2 + (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) ^ 2)) := by
    dsimp only [e3, e2, Z, Y]
    rw [hid]
    ring
  linarith [hm0, hm1, hm2, hlhs, hrhs]

/-- Square-root form of the `L_cs` permanent bound when `0 < e2`. -/
lemma abs_perm_cs_sqrt_le (A : Matrix (Fin 4) (Fin 4) ℝ)
    (he2 : 0 < walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) :
    let Y := walshY A
    let Z := walshZ A
    let e2 := Z 0 0 * Z 1 1 + Z 0 0 * Z 2 2 + Z 1 1 * Z 2 2
    let e3 := Z 0 0 * Z 1 1 * Z 2 2
    |Y.permanent| ≤ Real.sqrt ((e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y)) := by
  intro Y Z e2 e3
  have hmul := e2_mul_perm_sq_le A
  dsimp only at hmul
  have hdiv : Y.permanent ^ 2 ≤ (e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y) := by
    have h1 := div_le_div_of_nonneg_right hmul he2.le
    dsimp only [Y, Z, e2, e3] at h1 ⊢
    rw [mul_div_cancel_left₀ _ he2.ne'] at h1
    exact h1.trans_eq (by ring)
  exact Real.abs_le_sqrt hdiv

/-- Rational AM-GM `L_cs` permanent bound for any positive witness `τ > 0` (zero `sqrt`). -/
lemma abs_perm_cs_amgm_le (A : Matrix (Fin 4) (Fin 4) ℝ)
    (he2 : 0 < walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2)
    {τ : ℝ} (hτ : 0 < τ) :
    let Y := walshY A
    let Z := walshZ A
    let e2 := Z 0 0 * Z 1 1 + Z 0 0 * Z 2 2 + Z 1 1 * Z 2 2
    let e3 := Z 0 0 * Z 1 1 * Z 2 2
    3 / 4 * |Y.permanent| ≤
      3 / 8 * τ + 3 / (8 * τ) * (e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y) := by
  intro Y Z e2 e3
  have hmul := e2_mul_perm_sq_le A
  dsimp only at hmul
  have hdiv : Y.permanent ^ 2 ≤ (e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y) := by
    have h1 := div_le_div_of_nonneg_right hmul he2.le
    dsimp only [Y, Z, e2, e3] at h1 ⊢
    rw [mul_div_cancel_left₀ _ he2.ne'] at h1
    exact h1.trans_eq (by ring)
  have ham : |Y.permanent| ≤ τ / 2 + Y.permanent ^ 2 / (2 * τ) := by
    have hsq : 0 ≤ (|Y.permanent| - τ) ^ 2 := sq_nonneg _
    have h1 : 2 * τ * |Y.permanent| ≤ τ ^ 2 + Y.permanent ^ 2 := by
      nlinarith only [hsq, sq_abs Y.permanent]
    have h2 := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ 2 * τ)
    have h3 : 2 * τ * |Y.permanent| / (2 * τ) = |Y.permanent| := by field_simp [hτ.ne']
    have h4 : (τ ^ 2 + Y.permanent ^ 2) / (2 * τ) = τ / 2 + Y.permanent ^ 2 / (2 * τ) := by
      field_simp [hτ.ne']
    linarith only [h2, h3, h4]
  have hdiv2 : Y.permanent ^ 2 / (2 * τ) ≤
      (e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y) / (2 * τ) :=
    div_le_div_of_nonneg_right hdiv (by linarith)
  linarith only [ham, hdiv2, show 3 / 4 * (τ / 2 + (e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y) / (2 * τ)) =
    3 / 8 * τ + 3 / (8 * τ) * (e3 / e2) * (e2 + walshK A / 2 - 2 * Qcol Y) by field_simp [hτ.ne']; ring]

/-- Diagonal-envelope residual `f38(x) = 3/8 * x^2 - 3/2 * q*(x)`. -/
def f38 (x : ℝ) : ℝ := 3 / 8 * x ^ 2 - 3 / 2 * qStar x

lemma f38_eq_small {x : ℝ} (hx : x ≤ 1 / 3) : f38 x = -(x ^ 2 / 8) := by
  simp only [f38, qStar, hx, ↓reduceIte]
  ring

lemma f38_eq_large {x : ℝ} (hx1 : 1 / 2 ≤ x) (_hx2 : x ≤ 1) : f38 x = 3 / 8 * (2 * x - 1) := by
  by_cases h12 : x ≤ 1 / 2
  · have hxeq : x = 1 / 2 := le_antisymm h12 hx1
    subst hxeq
    simp only [f38, qStar, show ¬ (1 / 2 : ℝ) ≤ 1 / 3 by norm_num, le_rfl, ↓reduceIte]
    have hsq : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
    rw [hsq]; norm_num
  · simp only [f38, qStar, show ¬ x ≤ 1 / 3 by linarith, h12, ↓reduceIte]
    ring

lemma f38_eq_mid {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 1 / 2) :
    f38 x = (-1 + 3 * Real.sqrt (6 * x - 2) ^ 2 - 2 * Real.sqrt (6 * x - 2) ^ 3) / 72 := by
  by_cases h13 : x ≤ 1 / 3
  · have hxeq : x = 1 / 3 := le_antisymm h13 hx1
    subst hxeq
    rw [f38_eq_small le_rfl]
    have hsq : Real.sqrt (6 * (1 / 3 : ℝ) - 2) = 0 := by norm_num
    rw [hsq]; norm_num
  · simp only [f38, qStar, h13, hx2, ↓reduceIte]
    set t := Real.sqrt (6 * x - 2)
    have ht2 : t ^ 2 = 6 * x - 2 := Real.sq_sqrt (by linarith)
    have hxt : x = (2 + t ^ 2) / 6 := by linarith
    rw [hxt]; ring

lemma f38_concave_mid {u v α : ℝ} (hu1 : 1 / 3 ≤ u) (hv2 : v ≤ 1 / 2) (huv : u ≤ v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * f38 u + α * f38 v ≤ f38 ((1 - α) * u + α * v) := by
  set w := (1 - α) * u + α * v
  have hw1 : 1 / 3 ≤ w := by nlinarith
  have hw2 : w ≤ 1 / 2 := by nlinarith
  rw [f38_eq_mid hu1 (huv.trans hv2), f38_eq_mid (hu1.trans huv) hv2, f38_eq_mid hw1 hw2]
  set tu := Real.sqrt (6 * u - 2)
  set tv := Real.sqrt (6 * v - 2)
  set tw := Real.sqrt (6 * w - 2)
  have htu_nn : 0 ≤ tu := Real.sqrt_nonneg _
  have htv_nn : 0 ≤ tv := Real.sqrt_nonneg _
  have htw_nn : 0 ≤ tw := Real.sqrt_nonneg _
  have htu2 : tu ^ 2 = 6 * u - 2 := Real.sq_sqrt (by linarith)
  have htv2 : tv ^ 2 = 6 * v - 2 := Real.sq_sqrt (by linarith)
  have htw2 : tw ^ 2 = 6 * w - 2 := Real.sq_sqrt (by linarith)
  have hlin : (1 - α) * (tu ^ 2 - tw ^ 2) + α * (tv ^ 2 - tw ^ 2) = 0 := by
    rw [htu2, htv2, htw2]; dsimp only [w]; ring
  have htan : ∀ t : ℝ, 0 ≤ t →
      (3 * t ^ 2 - 2 * t ^ 3) - (3 * tw ^ 2 - 2 * tw ^ 3) - (3 - 3 * tw) * (t ^ 2 - tw ^ 2) =
        -(t - tw) ^ 2 * (2 * t + tw) := fun t _ => by ring
  have h1 : (3 * tu ^ 2 - 2 * tu ^ 3) - (3 * tw ^ 2 - 2 * tw ^ 3) ≤
      (3 - 3 * tw) * (tu ^ 2 - tw ^ 2) := by
    have hle : -(tu - tw) ^ 2 * (2 * tu + tw) ≤ 0 := by
      have : 0 ≤ (tu - tw) ^ 2 * (2 * tu + tw) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    linarith [htan tu htu_nn]
  have h2 : (3 * tv ^ 2 - 2 * tv ^ 3) - (3 * tw ^ 2 - 2 * tw ^ 3) ≤
      (3 - 3 * tw) * (tv ^ 2 - tw ^ 2) := by
    have hle : -(tv - tw) ^ 2 * (2 * tv + tw) ≤ 0 := by
      have : 0 ≤ (tv - tw) ^ 2 * (2 * tv + tw) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    linarith [htan tv htv_nn]
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - α)
  have hm2 := mul_le_mul_of_nonneg_left h2 hα0
  have hcomb : (1 - α) * (-1 + 3 * tu ^ 2 - 2 * tu ^ 3) + α * (-1 + 3 * tv ^ 2 - 2 * tv ^ 3) ≤
      -1 + 3 * tw ^ 2 - 2 * tw ^ 3 := by
    have heq : (1 - α) * ((3 - 3 * tw) * (tu ^ 2 - tw ^ 2)) + α * ((3 - 3 * tw) * (tv ^ 2 - tw ^ 2)) =
        (3 - 3 * tw) * ((1 - α) * (tu ^ 2 - tw ^ 2) + α * (tv ^ 2 - tw ^ 2)) := by ring
    rw [hlin, mul_zero] at heq
    linarith
  linarith

lemma f38_iv_mid_ge {a b x : ℝ} (ha1 : 1 / 3 ≤ a) (hb2 : b ≤ 1 / 2) (hax : a ≤ x) (hxb : x ≤ b) :
    min (f38 a) (f38 b) ≤ f38 x := by
  by_cases hab : a = b
  · have hxa : x = a := le_antisymm (hab ▸ hxb) hax
    subst hxa; exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (hax.trans hxb) hab
    set α := (x - a) / (b - a)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hwx : (1 - α) * a + α * b = x := by dsimp only [α]; field_simp [(by linarith : b - a ≠ 0)]; ring
    have hc := f38_concave_mid ha1 hb2 hlt.le hα0 hα1
    rw [hwx] at hc
    have hm1 : (1 - α) * min (f38 a) (f38 b) ≤ (1 - α) * f38 a :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have hm2 : α * min (f38 a) (f38 b) ≤ α * f38 b :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hα0
    linarith

/-- Main `L_cs` Bernstein lower bound decomposition. -/
lemma bernA2_ge_L_cs {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Z := walshZ A
    let e2 := Z 0 0 * Z 1 1 + Z 0 0 * Z 2 2 + Z 1 1 * Z 2 2
    walshS A / 8 + e2 / 4 + f38 (Z 0 0) + f38 (Z 1 1) + f38 (Z 2 2) + walshK A / 4 +
        3 / 4 * (walshY A).permanent - 3 / 2 * Qcol (walshY A) ≤ bernA2 A := by
  intro Z e2
  dsimp only [Z, e2]
  have hbe := bernA2_eq hA
  have hqr := Qrow_le_sum_qStar hA
  rw [Fin.sum_univ_three] at hqr
  have hS : walshS A = walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := walshS_eq_trace_Z A
  have hU : walshU A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 + walshK A := by
    simp only [walshU, walshK, frobNormSq, Fin.sum_univ_three]
    rw [walshZ_symm A 0 1, walshZ_symm A 0 2, walshZ_symm A 1 2]
    ring
  have hQ : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
  rw [hbe, hQ, hS, hU]
  simp only [f38]
  linarith [hqr]

/-! ### 2. `L_x`: Row-Square-Norm Half-Coupling -/

/-- Row `ℓ^4`-root norm `x_i(Y) = √(∑_j Y_{ij}^4)`. -/
def rowSqNorm4 (Y : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : ℝ :=
  Real.sqrt (Y i 0 ^ 4 + Y i 1 ^ 4 + Y i 2 ^ 4)

lemma rowSqNorm4_nonneg (Y : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : 0 ≤ rowSqNorm4 Y i :=
  Real.sqrt_nonneg _

lemma rowSqNorm4_sq (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 3) :
    rowSqNorm4 (walshY A) i ^ 2 = walshZ A i i ^ 2 -
      2 * (walshY A i 0 ^ 2 * walshY A i 1 ^ 2 + walshY A i 0 ^ 2 * walshY A i 2 ^ 2 +
        walshY A i 1 ^ 2 * walshY A i 2 ^ 2) := by
  rw [rowSqNorm4, Real.sq_sqrt (by positivity)]
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

lemma rowSqNorm4_le_diag (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 3) :
    rowSqNorm4 (walshY A) i ≤ walshZ A i i := by
  have hz_eq : walshZ A i i = walshY A i 0 ^ 2 + walshY A i 1 ^ 2 + walshY A i 2 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  have hz_nn : 0 ≤ walshZ A i i := by rw [hz_eq]; positivity
  have hsq : rowSqNorm4 (walshY A) i ^ 2 ≤ walshZ A i i ^ 2 := by
    rw [rowSqNorm4_sq]
    have hnn : 0 ≤ walshY A i 0 ^ 2 * walshY A i 1 ^ 2 + walshY A i 0 ^ 2 * walshY A i 2 ^ 2 +
        walshY A i 1 ^ 2 * walshY A i 2 ^ 2 := by positivity
    linarith
  nlinarith [rowSqNorm4_nonneg (walshY A) i]

private lemma sum_abs_walshY_row_le_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (i : Fin 3) :
    |walshY A i 0| + |walshY A i 1| + |walshY A i 2| ≤ 1 := by
  let u : Fin 4 → ℝ := fun c => (H4 * A) i.succ c
  have hu_abs : ∀ c : Fin 4, |u c| ≤ 1 / 2 := fun c => by
    dsimp only [u]; simp only [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    calc ∑ r : Fin 4, |H4 i.succ r * A r c|
        = ∑ r : Fin 4, (1 / 2 : ℝ) * A r c := Finset.sum_congr rfl fun r _ => by
          rw [abs_mul, abs_of_nonneg (hA.nonneg r c)]
          congr 1
          fin_cases i <;> fin_cases r <;> (simp only [H4, Matrix.of_apply]; norm_num [Fin.ext_iff])
      _ = 1 / 2 * ∑ r : Fin 4, A r c := by rw [← Finset.mul_sum]
      _ = 1 / 2 := by rw [hA.col_sum c, mul_one]
  have hu_sum : u 0 + u 1 + u 2 + u 3 = 0 := by
    dsimp only [u]
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    have hs : ∀ r : Fin 4, H4 i.succ r * (A r 0 + A r 1 + A r 2 + A r 3) = H4 i.succ r := fun r => by
      have hr := hA.row_sum r
      rw [Fin.sum_univ_four] at hr
      rw [hr, mul_one]
    have hcomb : (H4 i.succ 0 * A 0 0 + H4 i.succ 1 * A 1 0 + H4 i.succ 2 * A 2 0 + H4 i.succ 3 * A 3 0) +
        (H4 i.succ 0 * A 0 1 + H4 i.succ 1 * A 1 1 + H4 i.succ 2 * A 2 1 + H4 i.succ 3 * A 3 1) +
        (H4 i.succ 0 * A 0 2 + H4 i.succ 1 * A 1 2 + H4 i.succ 2 * A 2 2 + H4 i.succ 3 * A 3 2) +
        (H4 i.succ 0 * A 0 3 + H4 i.succ 1 * A 1 3 + H4 i.succ 2 * A 2 3 + H4 i.succ 3 * A 3 3) =
        H4 i.succ 0 * (A 0 0 + A 0 1 + A 0 2 + A 0 3) +
        H4 i.succ 1 * (A 1 0 + A 1 1 + A 1 2 + A 1 3) +
        H4 i.succ 2 * (A 2 0 + A 2 1 + A 2 2 + A 2 3) +
        H4 i.succ 3 * (A 3 0 + A 3 1 + A 3 2 + A 3 3) := by ring
    rw [hcomb, hs 0, hs 1, hs 2, hs 3]
    fin_cases i <;> (simp only [H4, Matrix.of_apply]; norm_num [Fin.ext_iff])
  have hy0 : walshY A i 0 = (u 0 + u 1 - u 2 - u 3) / 2 := by
    have hmul : walshY A i 0 = ∑ c : Fin 4, u c * H4 c (Fin.succ 0) := by
      simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply, u]
    rw [hmul, Fin.sum_univ_four]
    simp only [H4, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring
  have hy1 : walshY A i 1 = (u 0 - u 1 + u 2 - u 3) / 2 := by
    have hmul : walshY A i 1 = ∑ c : Fin 4, u c * H4 c (Fin.succ 1) := by
      simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply, u]
    rw [hmul, Fin.sum_univ_four]
    simp only [H4, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring
  have hy2 : walshY A i 2 = (u 0 - u 1 - u 2 + u 3) / 2 := by
    have hmul : walshY A i 2 = ∑ c : Fin 4, u c * H4 c (Fin.succ 2) := by
      simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply, u]
    rw [hmul, Fin.sum_univ_four]
    simp only [H4, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring
  have hpm : ∀ s0 s1 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      s0 * walshY A i 0 + s1 * walshY A i 1 + s2 * walshY A i 2 ≤ 1 := by
    intro s0 s1 s2 hs0 hs1 hs2
    have h0 := abs_le.mp (hu_abs 0)
    have h1 := abs_le.mp (hu_abs 1)
    have h2 := abs_le.mp (hu_abs 2)
    have h3 := abs_le.mp (hu_abs 3)
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      linarith [hy0, hy1, hy2, hu_sum, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  rcases le_or_gt 0 (walshY A i 0) with h0 | h0 <;>
    rcases le_or_gt 0 (walshY A i 1) with h1 | h1 <;>
    rcases le_or_gt 0 (walshY A i 2) with h2 | h2
  · rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
    simpa using hpm 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_neg h2]
    simpa using hpm 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  · rw [abs_of_nonneg h0, abs_of_neg h1, abs_of_nonneg h2]
    simpa using hpm 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  · rw [abs_of_nonneg h0, abs_of_neg h1, abs_of_neg h2]
    simpa using hpm 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  · rw [abs_of_neg h0, abs_of_nonneg h1, abs_of_nonneg h2]
    simpa using hpm (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  · rw [abs_of_neg h0, abs_of_nonneg h1, abs_of_neg h2]
    simpa using hpm (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  · rw [abs_of_neg h0, abs_of_neg h1, abs_of_nonneg h2]
    simpa using hpm (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  · rw [abs_of_neg h0, abs_of_neg h1, abs_of_neg h2]
    simpa using hpm (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)

lemma rowSqNorm4_ge_s_min {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (i : Fin 3) :
    walshZ A i i ^ 2 - 2 * qStar (walshZ A i i) ≤ rowSqNorm4 (walshY A) i ^ 2 := by
  have hsum := sum_abs_walshY_row_le_one hA i
  have hq := quartic_3vec_le_qStar (abs_nonneg (walshY A i 0)) (abs_nonneg (walshY A i 1))
    (abs_nonneg (walshY A i 2)) hsum
  simp only [sq_abs] at hq
  have hz_eq : walshZ A i i = walshY A i 0 ^ 2 + walshY A i 1 ^ 2 + walshY A i 2 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  rw [← hz_eq] at hq
  rw [rowSqNorm4_sq]
  linarith

lemma Qcol_le_sum_rowSqNorm4_prod (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    let x := rowSqNorm4 Y
    Qcol Y ≤ x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  intro x
  have hp : ∀ i r : Fin 3, ∑ j : Fin 3, Y i j ^ 2 * Y r j ^ 2 ≤ x i * x r := fun i r => by
    have hcs := cs3_sq' (Y i 0 ^ 2) (Y i 1 ^ 2) (Y i 2 ^ 2) (Y r 0 ^ 2) (Y r 1 ^ 2) (Y r 2 ^ 2)
    rw [Fin.sum_univ_three]
    have hsq : (Y i 0 ^ 2 * Y r 0 ^ 2 + Y i 1 ^ 2 * Y r 1 ^ 2 + Y i 2 ^ 2 * Y r 2 ^ 2) ^ 2 ≤
        (x i * x r) ^ 2 := by
      have hxi : x i ^ 2 = Y i 0 ^ 4 + Y i 1 ^ 4 + Y i 2 ^ 4 :=
        Real.sq_sqrt (by positivity)
      have hxr : x r ^ 2 = Y r 0 ^ 4 + Y r 1 ^ 4 + Y r 2 ^ 4 :=
        Real.sq_sqrt (by positivity)
      have hid : (Y i 0 ^ 2) ^ 2 + (Y i 1 ^ 2) ^ 2 + (Y i 2 ^ 2) ^ 2 = x i ^ 2 := by
        rw [hxi]; ring
      have hid2 : (Y r 0 ^ 2) ^ 2 + (Y r 1 ^ 2) ^ 2 + (Y r 2 ^ 2) ^ 2 = x r ^ 2 := by
        rw [hxr]; ring
      rw [hid, hid2] at hcs
      linarith [hcs, show x i ^ 2 * x r ^ 2 = (x i * x r) ^ 2 by ring]
    have hnn : 0 ≤ x i * x r := mul_nonneg (rowSqNorm4_nonneg Y i) (rowSqNorm4_nonneg Y r)
    nlinarith [hsq, hnn]
  have hQ : Qcol Y = (∑ j : Fin 3, Y 0 j ^ 2 * Y 1 j ^ 2) +
      (∑ j : Fin 3, Y 0 j ^ 2 * Y 2 j ^ 2) + (∑ j : Fin 3, Y 1 j ^ 2 * Y 2 j ^ 2) := by
    simp only [Qcol, Fin.sum_univ_three]; ring
  linarith [hp 0 1, hp 0 2, hp 1 2]

lemma Qrow_add_half_Qcol_le (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let Y := walshY A
    let Z := walshZ A
    let x := rowSqNorm4 Y
    Qrow Y + 1 / 2 * Qcol Y ≤ (Z 0 0 ^ 2 + Z 1 1 ^ 2 + Z 2 2 ^ 2) / 2 -
      1 / 4 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by
  intro Y Z x
  have h2Q : 2 * Qrow Y = (Z 0 0 ^ 2 + Z 1 1 ^ 2 + Z 2 2 ^ 2) - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    have hr0 := rowSqNorm4_sq A 0
    have hr1 := rowSqNorm4_sq A 1
    have hr2 := rowSqNorm4_sq A 2
    simp only [Qrow, Fin.sum_univ_three]
    dsimp only [x, Y, Z] at hr0 hr1 hr2 ⊢
    linarith
  have hcol := Qcol_le_sum_rowSqNorm4_prod Y
  dsimp only at hcol
  have hid : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) =
      1 / 2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
  linarith

/-! ### 3. Sharper `2x B1` and `3x B2` Global Minorants on `[1/4, 1]` -/

lemma g3_ge_two_B1 {r : ℝ} (hr1 : 1 / 4 ≤ r) (hr2 : r ≤ 1) :
    2 * (r - 1 / 4) * (1 / 3 - r) ≤ g3 r := by
  rcases le_or_gt r (1 / 3) with h13 | h13
  · by_cases heq : r = 1 / 4
    · subst heq; rw [g3]; norm_num
    · have hlt : 1 / 4 < r := lt_of_le_of_ne hr1 (Ne.symm heq)
      simp only [g3, show ¬ r ≤ 1 / 4 by linarith, h13, ↓reduceIte]
      set t := Real.sqrt (12 * r - 3)
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht2 : t ^ 2 = 12 * r - 3 := Real.sq_sqrt (by linarith)
      have ht_le : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hfac : 2 * (r - 1 / 4) * (1 / 3 - r) = t ^ 2 * (1 - t ^ 2) / 72 := by
        have htr : r = (t ^ 2 + 3) / 12 := by linarith
        rw [htr]; ring
      rw [hfac]
      have hdiff : t ^ 2 * (1 - t) * (3 + t) / 144 - t ^ 2 * (1 - t ^ 2) / 72 =
          t ^ 2 * (1 - t) ^ 2 / 144 := by ring
      have hnn : 0 ≤ t ^ 2 * (1 - t) ^ 2 / 144 := by positivity
      linarith
  · have hneg : 2 * (r - 1 / 4) * (1 / 3 - r) ≤ 0 := by nlinarith
    exact hneg.trans (g3_nonneg r)

lemma g3_ge_three_half_B2 {r : ℝ} (_hr1 : 1 / 4 ≤ r) (_hr2 : r ≤ 1) :
    3 / 2 * (r - 1 / 3) * (1 / 2 - r) ≤ g3 r := by
  rcases le_or_gt r (1 / 3) with h13 | h13
  · have hneg : 3 / 2 * (r - 1 / 3) * (1 / 2 - r) ≤ 0 := by nlinarith
    exact hneg.trans (g3_nonneg r)
  · rcases le_or_gt r (1 / 2) with h12 | h12
    · simp only [g3, show ¬ r ≤ 1 / 4 by linarith, show ¬ r ≤ 1 / 3 by linarith, h12, ↓reduceIte]
      set t := Real.sqrt (6 * r - 2)
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht2 : t ^ 2 = 6 * r - 2 := Real.sq_sqrt (by linarith)
      have ht_le : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hfac : 3 / 2 * (r - 1 / 3) * (1 / 2 - r) = t ^ 2 * (1 - t ^ 2) / 24 := by
        have htr : r = (t ^ 2 + 2) / 6 := by linarith
        rw [htr]; ring
      rw [hfac]
      have hdiff : t ^ 2 * (1 - t) * (2 + t) / 36 - t ^ 2 * (1 - t ^ 2) / 24 =
          t ^ 2 * (1 - t) ^ 2 / 72 := by ring
      have hnn : 0 ≤ t ^ 2 * (1 - t) ^ 2 / 72 := by positivity
      linarith
    · have hneg : 3 / 2 * (r - 1 / 3) * (1 / 2 - r) ≤ 0 := by nlinarith
      exact hneg.trans (g3_nonneg r)

private lemma row_sq_sum_ge_quarter_and_le_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (i : Fin 4) :
    1 / 4 ≤ ∑ j : Fin 4, A i j ^ 2 ∧ ∑ j : Fin 4, A i j ^ 2 ≤ 1 := by
  have hr : A i 0 + A i 1 + A i 2 + A i 3 = 1 := by simpa [Fin.sum_univ_four] using hA.row_sum i
  have hsq : ∑ j : Fin 4, A i j ^ 2 = A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2 + A i 3 ^ 2 := by
    rw [Fin.sum_univ_four]
  rw [hsq]
  constructor
  · nlinarith [sq_nonneg (A i 0 - A i 1), sq_nonneg (A i 0 - A i 2), sq_nonneg (A i 0 - A i 3),
      sq_nonneg (A i 1 - A i 2), sq_nonneg (A i 1 - A i 3), sq_nonneg (A i 2 - A i 3)]
  · have hnn := fun j => hA.nonneg i j
    have hle1 : ∀ j : Fin 4, A i j ≤ 1 := fun j => by
      fin_cases j <;> (dsimp; linarith [hr, hnn 0, hnn 1, hnn 2, hnn 3])
    nlinarith [hnn 0, hnn 1, hnn 2, hnn 3, hle1 0, hle1 1, hle1 2, hle1 3]

private lemma sum_row_sq_sum_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    ∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2 = 1 + walshS A := by
  have h1 := walshS_eq_frobNormSq_sub A hA
  have hid : frobNormSq (A - J_mat 4) = (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) - 1 := by
    simp only [frobNormSq, Matrix.sub_apply, J_mat, Matrix.of_apply, Fin.sum_univ_four]
    have hr := fun i : Fin 4 => by simpa [Fin.sum_univ_four] using hA.row_sum i
    have h0 := hr 0; have h1' := hr 1; have h2 := hr 2; have h3 := hr 3
    linarith [show (A 0 0 - 1 / 4) ^ 2 + (A 0 1 - 1 / 4) ^ 2 + (A 0 2 - 1 / 4) ^ 2 + (A 0 3 - 1 / 4) ^ 2 =
        A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 - (A 0 0 + A 0 1 + A 0 2 + A 0 3) / 2 + 1 / 4 by ring,
      show (A 1 0 - 1 / 4) ^ 2 + (A 1 1 - 1 / 4) ^ 2 + (A 1 2 - 1 / 4) ^ 2 + (A 1 3 - 1 / 4) ^ 2 =
        A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2 - (A 1 0 + A 1 1 + A 1 2 + A 1 3) / 2 + 1 / 4 by ring,
      show (A 2 0 - 1 / 4) ^ 2 + (A 2 1 - 1 / 4) ^ 2 + (A 2 2 - 1 / 4) ^ 2 + (A 2 3 - 1 / 4) ^ 2 =
        A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2 + A 2 3 ^ 2 - (A 2 0 + A 2 1 + A 2 2 + A 2 3) / 2 + 1 / 4 by ring,
      show (A 3 0 - 1 / 4) ^ 2 + (A 3 1 - 1 / 4) ^ 2 + (A 3 2 - 1 / 4) ^ 2 + (A 3 3 - 1 / 4) ^ 2 =
        A 3 0 ^ 2 + A 3 1 ^ 2 + A 3 2 ^ 2 + A 3 3 ^ 2 - (A 3 0 + A 3 1 + A 3 2 + A 3 3) / 2 + 1 / 4 by ring]
  linarith

lemma half_sum_g3_ge_two_B1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A / 12 - walshK A / 4 ≤
      walshS A ^ 2 / 4 + walshK A / 4 + 1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
  have hg : ∑ i : Fin 4, 2 * ((∑ j : Fin 4, A i j ^ 2) - 1 / 4) * (1 / 3 - ∑ j : Fin 4, A i j ^ 2) ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbd := row_sq_sum_ge_quarter_and_le_one hA i
    exact g3_ge_two_B1 hbd.1 hbd.2
  have hid : ∑ i : Fin 4, 2 * ((∑ j : Fin 4, A i j ^ 2) - 1 / 4) * (1 / 3 - ∑ j : Fin 4, A i j ^ 2) =
      -2 * (∑ i : Fin 4, (∑ j : Fin 4, A i j ^ 2) ^ 2) +
        7 / 6 * (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) - 2 / 3 := by
    simp_rw [show ∀ r : ℝ, 2 * (r - 1 / 4) * (1 / 3 - r) = -2 * r ^ 2 + 7 / 6 * r - 1 / 6 by intro r; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hid, row_sq_sum_eq hA, sum_row_sq_sum_eq hA] at hg
  linarith

lemma half_sum_g3_ge_three_half_B2 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A ^ 2 + 4 * walshS A - 1) / 16 - walshK A / 8 ≤
      walshS A ^ 2 / 4 + walshK A / 4 + 1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
  have hg : ∑ i : Fin 4, 3 / 2 * ((∑ j : Fin 4, A i j ^ 2) - 1 / 3) * (1 / 2 - ∑ j : Fin 4, A i j ^ 2) ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbd := row_sq_sum_ge_quarter_and_le_one hA i
    exact g3_ge_three_half_B2 hbd.1 hbd.2
  have hid : ∑ i : Fin 4, 3 / 2 * ((∑ j : Fin 4, A i j ^ 2) - 1 / 3) * (1 / 2 - ∑ j : Fin 4, A i j ^ 2) =
      -3 / 2 * (∑ i : Fin 4, (∑ j : Fin 4, A i j ^ 2) ^ 2) +
        5 / 4 * (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) - 1 := by
    simp_rw [show ∀ r : ℝ, 3 / 2 * (r - 1 / 3) * (1 / 2 - r) = -3 / 2 * r ^ 2 + 5 / 4 * r - 1 / 4 by intro r; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hid, row_sq_sum_eq hA, sum_row_sq_sum_eq hA] at hg
  linarith

lemma half_sum_g3_ge_B3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A ^ 2 + 4 * walshS A - 3) / 8 ≤
      walshS A ^ 2 / 4 + walshK A / 4 + 1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
  have hg : ∑ i : Fin 4, ((∑ j : Fin 4, A i j ^ 2) - 1 / 2) * (1 - ∑ j : Fin 4, A i j ^ 2) ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbd := row_sq_sum_ge_quarter_and_le_one hA i
    exact g3_ge_B3_all hbd.1 hbd.2
  have hid : ∑ i : Fin 4, ((∑ j : Fin 4, A i j ^ 2) - 1 / 2) * (1 - ∑ j : Fin 4, A i j ^ 2) =
      -(∑ i : Fin 4, (∑ j : Fin 4, A i j ^ 2) ^ 2) +
        3 / 2 * (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) - 2 := by
    simp_rw [show ∀ r : ℝ, (r - 1 / 2) * (1 - r) = -r ^ 2 + 3 / 2 * r - 1 / 2 by intro r; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hid, row_sq_sum_eq hA, sum_row_sq_sum_eq hA] at hg
  linarith

lemma bernA2_ge_two_B1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A / 12 - walshK A / 4 + walshU A / 4 - 3 / 2 * Qmat (walshY A) ≤ bernA2 A := by
  have h1 := bernA2_ge_row_m3 hA
  have h2 := half_sum_g3_ge_two_B1 hA
  linarith

lemma bernA2_ge_B2_coupled {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A ^ 2 + 4 * walshS A - 1) / 16 - walshK A / 8 + walshU A / 4 -
        3 / 2 * Qmat (walshY A) ≤ bernA2 A := by
  have h1 := bernA2_ge_row_m3 hA
  have h2 := half_sum_g3_ge_three_half_B2 hA
  linarith

lemma bernA2_ge_B3_coupled {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A ^ 2 + 4 * walshS A - 3) / 8 + walshU A / 4 - 3 / 2 * Qmat (walshY A) ≤ bernA2 A := by
  have h1 := bernA2_ge_row_m3 hA
  have h2 := half_sum_g3_ge_B3 hA
  linarith

/-! ### 4. Weyl Column Bounds & Piecewise Convexity of `qStar` -/

private lemma walshZ_off_quad_abs_le (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 3 → ℝ) :
    |2 * (walshZ A 0 1 * x 0 * x 1 + walshZ A 0 2 * x 0 * x 2 + walshZ A 1 2 * x 1 * x 2)| ≤
      Real.sqrt (2 * walshK A / 3) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  have hcs := cs3_sq' (walshZ A 0 1) (walshZ A 0 2) (walshZ A 1 2) (x 0 * x 1) (x 0 * x 2) (x 1 * x 2)
  have hprod := prod3_sq_le (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  have hK : walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2 = walshK A / 2 := by
    simp only [walshK]; ring
  have hsq : (2 * (walshZ A 0 1 * x 0 * x 1 + walshZ A 0 2 * x 0 * x 2 + walshZ A 1 2 * x 1 * x 2)) ^ 2 ≤
      (2 * walshK A / 3) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    have hr : (walshZ A 0 1 * (x 0 * x 1) + walshZ A 0 2 * (x 0 * x 2) + walshZ A 1 2 * (x 1 * x 2)) ^ 2 =
        (walshZ A 0 1 * x 0 * x 1 + walshZ A 0 2 * x 0 * x 2 + walshZ A 1 2 * x 1 * x 2) ^ 2 := by ring
    have hr2 : (x 0 * x 1) ^ 2 + (x 0 * x 2) ^ 2 + (x 1 * x 2) ^ 2 =
        x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 := by ring
    rw [hr, hK, hr2] at hcs
    have hK_nn : 0 ≤ walshK A / 2 := by rw [← hK]; positivity
    have hmul := mul_le_mul_of_nonneg_left hprod hK_nn
    linarith
  have hK_nn : 0 ≤ 2 * walshK A / 3 :=
    div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (walshK_nonneg A)) (by norm_num : (0 : ℝ) ≤ 3)
  have hrhs : (2 * walshK A / 3) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 =
      (Real.sqrt (2 * walshK A / 3) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK_nn]
  rw [hrhs] at hsq
  have hrhs_nn : 0 ≤ Real.sqrt (2 * walshK A / 3) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

/-- Weyl bounds on column squared norms `C_j = (Yᵀ * Y) j j` when `Z 2 2 ≤ Z 1 1 ≤ Z 0 0`:
`Z 2 2 - √(2K/3) ≤ C_j ≤ Z 0 0 + √(2K/3)`. -/
lemma weyl_col_bounds (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0) (j : Fin 3) :
    walshZ A 2 2 - Real.sqrt (2 * walshK A / 3) ≤ ((walshY A).transpose * walshY A) j j ∧
      ((walshY A).transpose * walshY A) j j ≤ walshZ A 0 0 + Real.sqrt (2 * walshK A / 3) := by
  set Y := walshY A
  set Z := walshZ A
  set W := Y.transpose * Y
  have hZ_herm : Z.IsHermitian := by
    ext r c
    simp only [Matrix.conjTranspose_apply, star_trivial, Z]
    exact walshZ_symm A c r
  have hW_herm : W.IsHermitian := by
    ext r c
    simp only [W, Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hchar : W.charpoly = Z.charpoly := by
    dsimp only [W, Z]
    exact Matrix.charpoly_mul_comm Y.transpose Y
  have hZ_ray : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      Z 2 2 - Real.sqrt (2 * walshK A / 3) ≤ dotProduct x (Z.mulVec x) ∧
        dotProduct x (Z.mulVec x) ≤ Z 0 0 + Real.sqrt (2 * walshK A / 3) := fun x hx1 => by
    have hquad : dotProduct x (Z.mulVec x) = Z 0 0 * x 0 ^ 2 + Z 1 1 * x 1 ^ 2 + Z 2 2 * x 2 ^ 2 +
        2 * (Z 0 1 * x 0 * x 1 + Z 0 2 * x 0 * x 2 + Z 1 2 * x 1 * x 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      dsimp only [Z]
      rw [walshZ_symm A 1 0, walshZ_symm A 2 0, walshZ_symm A 2 1]
      ring
    have hoff := walshZ_off_quad_abs_le A x
    rw [hx1, mul_one] at hoff
    have hab := abs_le.mp hoff
    have hdiag_lo : Z 2 2 ≤ Z 0 0 * x 0 ^ 2 + Z 1 1 * x 1 ^ 2 + Z 2 2 * x 2 ^ 2 := by
      have h0 : Z 2 2 * x 0 ^ 2 ≤ Z 0 0 * x 0 ^ 2 := mul_le_mul_of_nonneg_right (h21.trans h10) (sq_nonneg _)
      have h1 : Z 2 2 * x 1 ^ 2 ≤ Z 1 1 * x 1 ^ 2 := mul_le_mul_of_nonneg_right h21 (sq_nonneg _)
      have hz2x : Z 2 2 = Z 2 2 * x 0 ^ 2 + Z 2 2 * x 1 ^ 2 + Z 2 2 * x 2 ^ 2 := by
        calc Z 2 2 = Z 2 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rw [hx1, mul_one]
          _ = _ := by ring
      linarith
    have hdiag_hi : Z 0 0 * x 0 ^ 2 + Z 1 1 * x 1 ^ 2 + Z 2 2 * x 2 ^ 2 ≤ Z 0 0 := by
      have h1 : Z 1 1 * x 1 ^ 2 ≤ Z 0 0 * x 1 ^ 2 := mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
      have h2 : Z 2 2 * x 2 ^ 2 ≤ Z 0 0 * x 2 ^ 2 := mul_le_mul_of_nonneg_right (h21.trans h10) (sq_nonneg _)
      have hz0x : Z 0 0 = Z 0 0 * x 0 ^ 2 + Z 0 0 * x 1 ^ 2 + Z 0 0 * x 2 ^ 2 := by
        calc Z 0 0 = Z 0 0 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rw [hx1, mul_one]
          _ = _ := by ring
      linarith
    constructor <;> linarith
  have heig_mem : ∀ k : Fin 3, ∃ r : Fin 3, hW_herm.eigenvalues k = hZ_herm.eigenvalues r := fun k => by
    have hevW : Polynomial.eval (hW_herm.eigenvalues k) W.charpoly = 0 := by
      rw [hW_herm.charpoly_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [hchar, hZ_herm.charpoly_eq, Polynomial.eval_prod] at hevW
    obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.mp hevW
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
    exact ⟨r, hr⟩
  have heig_bd : ∀ k : Fin 3,
      Z 2 2 - Real.sqrt (2 * walshK A / 3) ≤ hW_herm.eigenvalues k ∧
        hW_herm.eigenvalues k ≤ Z 0 0 + Real.sqrt (2 * walshK A / 3) := fun k => by
    obtain ⟨r, hr⟩ := heig_mem k
    rw [hr, hZ_herm.eigenvalues_eq r]
    set v := (hZ_herm.eigenvectorBasis r).ofLp
    have hv_norm : ‖hZ_herm.eigenvectorBasis r‖ = 1 :=
      (hZ_herm.eigenvectorBasis.orthonormal.1 r)
    have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      have hL2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (hZ_herm.eigenvectorBasis r)
      rw [hv_norm, one_pow, Fin.sum_univ_three] at hL2
      simp only [Real.norm_eq_abs, sq_abs] at hL2
      exact hL2.symm
    have hray := hZ_ray v hsq
    simpa [RCLike.re_to_real, star_trivial] using hray
  -- Write W j j as convex combination ∑ k, (U j k)^2 * hW_herm.eigenvalues k
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hW_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_mul : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hW_herm.eigenvectorUnitary.2
  have hU_sum : U j 0 ^ 2 + U j 1 ^ 2 + U j 2 ^ 2 = 1 := by
    have hjj := congr_fun (congr_fun hU_mul j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq,
      Fin.sum_univ_three] at hjj
    linarith
  have hW_spec : W j j = U j 0 ^ 2 * hW_herm.eigenvalues 0 +
      U j 1 ^ 2 * hW_herm.eigenvalues 1 + U j 2 ^ 2 * hW_herm.eigenvalues 2 := by
    have hs := hW_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hjj := congr_fun (congr_fun hs j) j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_three] at hjj
    convert hjj using 1
    simp only [Fin.isValue, mul_zero, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hW_spec]
  have hb0 := heig_bd 0; have hb1 := heig_bd 1; have hb2 := heig_bd 2
  have h0_nn : 0 ≤ U j 0 ^ 2 := sq_nonneg _
  have h1_nn : 0 ≤ U j 1 ^ 2 := sq_nonneg _
  have h2_nn : 0 ≤ U j 2 ^ 2 := sq_nonneg _
  constructor
  · have m0 := mul_le_mul_of_nonneg_left hb0.1 h0_nn
    have m1 := mul_le_mul_of_nonneg_left hb1.1 h1_nn
    have m2 := mul_le_mul_of_nonneg_left hb2.1 h2_nn
    have hid : U j 0 ^ 2 * (Z 2 2 - Real.sqrt (2 * walshK A / 3)) +
        U j 1 ^ 2 * (Z 2 2 - Real.sqrt (2 * walshK A / 3)) +
        U j 2 ^ 2 * (Z 2 2 - Real.sqrt (2 * walshK A / 3)) =
        Z 2 2 - Real.sqrt (2 * walshK A / 3) := by
      calc _ = (U j 0 ^ 2 + U j 1 ^ 2 + U j 2 ^ 2) * (Z 2 2 - Real.sqrt (2 * walshK A / 3)) := by ring
        _ = Z 2 2 - Real.sqrt (2 * walshK A / 3) := by rw [hU_sum, one_mul]
    linarith [m0, m1, m2, hid]
  · have m0 := mul_le_mul_of_nonneg_left hb0.2 h0_nn
    have m1 := mul_le_mul_of_nonneg_left hb1.2 h1_nn
    have m2 := mul_le_mul_of_nonneg_left hb2.2 h2_nn
    have hid : U j 0 ^ 2 * (Z 0 0 + Real.sqrt (2 * walshK A / 3)) +
        U j 1 ^ 2 * (Z 0 0 + Real.sqrt (2 * walshK A / 3)) +
        U j 2 ^ 2 * (Z 0 0 + Real.sqrt (2 * walshK A / 3)) =
        Z 0 0 + Real.sqrt (2 * walshK A / 3) := by
      calc _ = (U j 0 ^ 2 + U j 1 ^ 2 + U j 2 ^ 2) * (Z 0 0 + Real.sqrt (2 * walshK A / 3)) := by ring
        _ = Z 0 0 + Real.sqrt (2 * walshK A / 3) := by rw [hU_sum, one_mul]
    linarith [m0, m1, m2, hid]

lemma qStar_convex_small {u v α : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3)
    (_hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 3) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v := by
  have hw1 : (1 - α) * u + α * v ≤ 1 / 3 := by nlinarith
  simp only [qStar, hu1, hv1, hw1, ↓reduceIte]
  have hdiff : (1 - α) * (u ^ 2 / 3) + α * (v ^ 2 / 3) - ((1 - α) * u + α * v) ^ 2 / 3 =
      α * (1 - α) * (u - v) ^ 2 / 3 := by ring
  have hnn : 0 ≤ α * (1 - α) * (u - v) ^ 2 / 3 := by
    have : 0 ≤ 1 - α := by linarith
    positivity
  linarith

lemma qStar_convex_large {u v α : ℝ} (hu0 : 1 / 2 ≤ u) (_hu1 : u ≤ 1)
    (hv0 : 1 / 2 ≤ v) (_hv1 : v ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v := by
  have hval : ∀ x : ℝ, 1 / 2 ≤ x → qStar x = (1 - x) ^ 2 / 4 := fun x hx => by
    by_cases h12 : x ≤ 1 / 2
    · have hxeq : x = 1 / 2 := le_antisymm h12 hx
      subst hxeq
      simp only [qStar, show ¬ (1 / 2 : ℝ) ≤ 1 / 3 by norm_num, le_rfl, ↓reduceIte]
      have hsq : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
      rw [hsq]; norm_num
    · simp only [qStar, show ¬ x ≤ 1 / 3 by linarith, h12, ↓reduceIte]
  have hw0 : 1 / 2 ≤ (1 - α) * u + α * v := by nlinarith
  rw [hval u hu0, hval v hv0, hval _ hw0]
  have hdiff : (1 - α) * ((1 - u) ^ 2 / 4) + α * ((1 - v) ^ 2 / 4) -
      (1 - ((1 - α) * u + α * v)) ^ 2 / 4 = α * (1 - α) * (u - v) ^ 2 / 4 := by ring
  have hnn : 0 ≤ α * (1 - α) * (u - v) ^ 2 / 4 := by
    have : 0 ≤ 1 - α := by linarith
    positivity
  linarith

lemma qStar_convex_mid {u v α : ℝ} (hu1 : 1 / 3 ≤ u) (hu2 : u ≤ 1 / 2)
    (hv1 : 1 / 3 ≤ v) (hv2 : v ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v := by
  have hval : ∀ x : ℝ, 1 / 3 ≤ x → x ≤ 1 / 2 →
      qStar x = (16 + 8 * Real.sqrt (6 * x - 2) ^ 3 + 3 * Real.sqrt (6 * x - 2) ^ 4) / 432 := by
    intro x hx1 hx2
    by_cases h13 : x ≤ 1 / 3
    · have hxeq : x = 1 / 3 := le_antisymm h13 hx1
      subst hxeq
      simp only [qStar, le_rfl, ↓reduceIte]
      have hsq : Real.sqrt (6 * (1 / 3 : ℝ) - 2) = 0 := by norm_num
      rw [hsq]; norm_num
    · simp only [qStar, h13, hx2, ↓reduceIte]
  set w := (1 - α) * u + α * v
  have hw1 : 1 / 3 ≤ w := by nlinarith
  have hw2 : w ≤ 1 / 2 := by nlinarith
  rw [hval u hu1 hu2, hval v hv1 hv2, hval w hw1 hw2]
  set tu := Real.sqrt (6 * u - 2)
  set tv := Real.sqrt (6 * v - 2)
  set tw := Real.sqrt (6 * w - 2)
  have htu_nn : 0 ≤ tu := Real.sqrt_nonneg _
  have htv_nn : 0 ≤ tv := Real.sqrt_nonneg _
  have htw_nn : 0 ≤ tw := Real.sqrt_nonneg _
  have htu2 : tu ^ 2 = 6 * u - 2 := Real.sq_sqrt (by linarith)
  have htv2 : tv ^ 2 = 6 * v - 2 := Real.sq_sqrt (by linarith)
  have htw2 : tw ^ 2 = 6 * w - 2 := Real.sq_sqrt (by linarith)
  have hlin : (1 - α) * (tu ^ 2 - tw ^ 2) + α * (tv ^ 2 - tw ^ 2) = 0 := by
    rw [htu2, htv2, htw2]; dsimp only [w]; ring
  have htan : ∀ t : ℝ, 0 ≤ t →
      (16 + 8 * t ^ 3 + 3 * t ^ 4) - (16 + 8 * tw ^ 3 + 3 * tw ^ 4) -
        6 * (2 * tw + tw ^ 2) * (t ^ 2 - tw ^ 2) =
        3 * (t ^ 2 - tw ^ 2) ^ 2 + 4 * (t - tw) ^ 2 * (2 * t + tw) := fun t _ => by ring
  have h1 : 6 * (2 * tw + tw ^ 2) * (tu ^ 2 - tw ^ 2) ≤
      (16 + 8 * tu ^ 3 + 3 * tu ^ 4) - (16 + 8 * tw ^ 3 + 3 * tw ^ 4) := by
    have hnn : 0 ≤ 3 * (tu ^ 2 - tw ^ 2) ^ 2 + 4 * (tu - tw) ^ 2 * (2 * tu + tw) := by
      have : 0 ≤ 2 * tu + tw := by linarith
      positivity
    linarith [htan tu htu_nn]
  have h2 : 6 * (2 * tw + tw ^ 2) * (tv ^ 2 - tw ^ 2) ≤
      (16 + 8 * tv ^ 3 + 3 * tv ^ 4) - (16 + 8 * tw ^ 3 + 3 * tw ^ 4) := by
    have hnn : 0 ≤ 3 * (tv ^ 2 - tw ^ 2) ^ 2 + 4 * (tv - tw) ^ 2 * (2 * tv + tw) := by
      have : 0 ≤ 2 * tv + tw := by linarith
      positivity
    linarith [htan tv htv_nn]
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - α)
  have hm2 := mul_le_mul_of_nonneg_left h2 hα0
  have heq : (1 - α) * (6 * (2 * tw + tw ^ 2) * (tu ^ 2 - tw ^ 2)) +
      α * (6 * (2 * tw + tw ^ 2) * (tv ^ 2 - tw ^ 2)) =
      6 * (2 * tw + tw ^ 2) * ((1 - α) * (tu ^ 2 - tw ^ 2) + α * (tv ^ 2 - tw ^ 2)) := by ring
  rw [hlin, mul_zero] at heq
  linarith

private lemma qStar_piece_endpoints (c_min c_max x : ℝ)
    (hmin0 : 0 ≤ c_min) (hmax1 : c_max ≤ 1) (hx_lo : c_min ≤ x) (hx_hi : x ≤ c_max) :
    ∃ a b : ℝ, (a = c_min ∨ a = 1 / 3 ∨ a = 1 / 2 ∨ a = c_max) ∧
      (b = c_min ∨ b = 1 / 3 ∨ b = 1 / 2 ∨ b = c_max) ∧
      c_min ≤ a ∧ a ≤ x ∧ x ≤ b ∧ b ≤ c_max ∧
      ((0 ≤ a ∧ b ≤ 1 / 3) ∨ (1 / 3 ≤ a ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a ∧ b ≤ 1)) := by
  rcases le_or_gt x (1 / 3) with h13 | h13
  · exact ⟨c_min, min c_max (1 / 3), Or.inl rfl,
      by rcases le_total c_max (1 / 3) with h | h
         · rw [min_eq_left h]; exact Or.inr (Or.inr (Or.inr rfl))
         · rw [min_eq_right h]; exact Or.inr (Or.inl rfl),
      le_rfl, hx_lo, le_min hx_hi h13, min_le_left _ _,
      Or.inl ⟨hmin0, min_le_right _ _⟩⟩
  · rcases le_or_gt x (1 / 2) with h12 | h12
    · exact ⟨max c_min (1 / 3), min c_max (1 / 2),
        by rcases le_total c_min (1 / 3) with h | h
           · rw [max_eq_right h]; exact Or.inr (Or.inl rfl)
           · rw [max_eq_left h]; exact Or.inl rfl,
        by rcases le_total c_max (1 / 2) with h | h
           · rw [min_eq_left h]; exact Or.inr (Or.inr (Or.inr rfl))
           · rw [min_eq_right h]; exact Or.inr (Or.inr (Or.inl rfl)),
        le_max_left _ _, max_le hx_lo h13.le, le_min hx_hi h12, min_le_left _ _,
        Or.inr (Or.inl ⟨le_max_right _ _, min_le_right _ _⟩)⟩
    · exact ⟨max c_min (1 / 2), c_max,
        by rcases le_total c_min (1 / 2) with h | h
           · rw [max_eq_right h]; exact Or.inr (Or.inr (Or.inl rfl))
           · rw [max_eq_left h]; exact Or.inl rfl,
        Or.inr (Or.inr (Or.inr rfl)),
        le_max_left _ _, max_le hx_lo h12.le, hx_hi, le_rfl,
        Or.inr (Or.inr ⟨le_max_right _ _, hmax1⟩)⟩

private lemma qStar_convex_on_piece {a b u v α : ℝ}
    (hpiece : (0 ≤ a ∧ b ≤ 1 / 3) ∨ (1 / 3 ≤ a ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a ∧ b ≤ 1))
    (hu0 : a ≤ u) (hu1 : u ≤ b) (hv0 : a ≤ v) (hv1 : v ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v := by
  rcases hpiece with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact qStar_convex_small (ha.trans hu0) (hu1.trans hb) (ha.trans hv0) (hv1.trans hb) hα0 hα1
  · exact qStar_convex_mid (ha.trans hu0) (hu1.trans hb) (ha.trans hv0) (hv1.trans hb) hα0 hα1
  · exact qStar_convex_large (ha.trans hu0) (hu1.trans hb) (ha.trans hv0) (hv1.trans hb) hα0 hα1

private lemma two_move_to_breakpoint (c_min c_max x y : ℝ)
    (hmin0 : 0 ≤ c_min) (hmax1 : c_max ≤ 1)
    (hx_lo : c_min ≤ x) (hx_hi : x ≤ c_max) (hy_lo : c_min ≤ y) (hy_hi : y ≤ c_max) :
    ∃ x' y' : ℝ, c_min ≤ x' ∧ x' ≤ c_max ∧ c_min ≤ y' ∧ y' ≤ c_max ∧
      x' + y' = x + y ∧ qStar x + qStar y ≤ qStar x' + qStar y' ∧
      (x' = c_min ∨ x' = 1 / 3 ∨ x' = 1 / 2 ∨ x' = c_max ∨
       y' = c_min ∨ y' = 1 / 3 ∨ y' = 1 / 2 ∨ y' = c_max) := by
  obtain ⟨ax, bx, hax_bp, hbx_bp, hax_min, hax_x, hx_bx, hbx_max, hpx⟩ :=
    qStar_piece_endpoints c_min c_max x hmin0 hmax1 hx_lo hx_hi
  obtain ⟨ay, by_, hay_bp, hby_bp, hay_min, hay_y, hy_by, hby_max, hpy⟩ :=
    qStar_piece_endpoints c_min c_max y hmin0 hmax1 hy_lo hy_hi
  set tlo := max (ax - x) (y - by_)
  set thi := min (bx - x) (y - ay)
  have htlo_le : tlo ≤ 0 := max_le (by linarith) (by linarith)
  have hthi_ge : 0 ≤ thi := le_min (by linarith) (by linarith)
  have ht_mem : ∀ t : ℝ, tlo ≤ t → t ≤ thi →
      ax ≤ x + t ∧ x + t ≤ bx ∧ ay ≤ y - t ∧ y - t ≤ by_ := fun t h1 h2 => by
    have h1a : ax - x ≤ t := (le_max_left _ _).trans h1
    have h1b : y - by_ ≤ t := (le_max_right _ _).trans h1
    have h2a : t ≤ bx - x := h2.trans (min_le_left _ _)
    have h2b : t ≤ y - ay := h2.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbp_at_end : ∀ t : ℝ, (t = ax - x ∨ t = y - by_ ∨ t = bx - x ∨ t = y - ay) →
      (x + t = c_min ∨ x + t = 1 / 3 ∨ x + t = 1 / 2 ∨ x + t = c_max ∨
       y - t = c_min ∨ y - t = 1 / 3 ∨ y - t = 1 / 2 ∨ y - t = c_max) := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl
    · simp only [add_sub_cancel]; rcases hax_bp with h | h | h | h <;> simp [h]
    · simp only [sub_sub_cancel]; rcases hby_bp with h | h | h | h <;> simp [h]
    · simp only [add_sub_cancel]; rcases hbx_bp with h | h | h | h <;> simp [h]
    · simp only [sub_sub_cancel]; rcases hay_bp with h | h | h | h <;> simp [h]
  by_cases hzero : tlo = thi
  · have ht0 : tlo = 0 := le_antisymm htlo_le (hzero ▸ hthi_ge)
    have hch : 0 = ax - x ∨ 0 = y - by_ := by
      rcases le_total (ax - x) (y - by_) with h | h
      · rw [show tlo = y - by_ from max_eq_right h] at ht0
        exact Or.inr ht0.symm
      · rw [show tlo = ax - x from max_eq_left h] at ht0
        exact Or.inl ht0.symm
    refine ⟨x, y, hx_lo, hx_hi, hy_lo, hy_hi, rfl, le_rfl, ?_⟩
    have hbp := hbp_at_end 0 (by rcases hch with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    simpa using hbp
  · have hlt : tlo < thi := lt_of_le_of_ne (htlo_le.trans hthi_ge) hzero
    set α := (-tlo) / (thi - tlo)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb_t : (1 - α) * tlo + α * thi = 0 := by
      dsimp only [α]; field_simp [(by linarith : thi - tlo ≠ 0)]; ring
    have hmlo := ht_mem tlo le_rfl hlt.le
    have hmhi := ht_mem thi hlt.le le_rfl
    have hx_conv := qStar_convex_on_piece hpx hmlo.1 hmlo.2.1 hmhi.1 hmhi.2.1 hα0 hα1
    have hy_conv := qStar_convex_on_piece hpy hmlo.2.2.1 hmlo.2.2.2 hmhi.2.2.1 hmhi.2.2.2 hα0 hα1
    have hwx : (1 - α) * (x + tlo) + α * (x + thi) = x := by
      have : (1 - α) * (x + tlo) + α * (x + thi) = x + ((1 - α) * tlo + α * thi) := by ring
      rw [this, hcomb_t, add_zero]
    have hwy : (1 - α) * (y - tlo) + α * (y - thi) = y := by
      have : (1 - α) * (y - tlo) + α * (y - thi) = y - ((1 - α) * tlo + α * thi) := by ring
      rw [this, hcomb_t, sub_zero]
    rw [hwx] at hx_conv
    rw [hwy] at hy_conv
    have hsum : qStar x + qStar y ≤
        (1 - α) * (qStar (x + tlo) + qStar (y - tlo)) + α * (qStar (x + thi) + qStar (y - thi)) := by
      linarith [hx_conv, hy_conv]
    by_cases hcmp : qStar (x + tlo) + qStar (y - tlo) ≤ qStar (x + thi) + qStar (y - thi)
    · have hle_thi : qStar x + qStar y ≤ qStar (x + thi) + qStar (y - thi) := by
        nlinarith
      have hch : thi = bx - x ∨ thi = y - ay := min_choice (bx - x) (y - ay)
      refine ⟨x + thi, y - thi, hax_min.trans hmhi.1, hmhi.2.1.trans hbx_max,
        hay_min.trans hmhi.2.2.1, hmhi.2.2.2.trans hby_max, by ring, hle_thi, ?_⟩
      exact hbp_at_end thi (by rcases hch with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)))
    · push Not at hcmp
      have hle_tlo : qStar x + qStar y ≤ qStar (x + tlo) + qStar (y - tlo) := by
        nlinarith
      have hch : tlo = ax - x ∨ tlo = y - by_ := max_choice (ax - x) (y - by_)
      refine ⟨x + tlo, y - tlo, hax_min.trans hmlo.1, hmlo.2.1.trans hbx_max,
        hay_min.trans hmlo.2.2.1, hmlo.2.2.2.trans hby_max, by ring, hle_tlo, ?_⟩
      exact hbp_at_end tlo (by rcases hch with h | h; exact Or.inl h; exact Or.inr (Or.inl h))

/-- **10-Pair `Phi1` Simplex Reduction for `qStar`:**
For any `c_min ≤ c_max` in `[0, 1]` and `C : Fin 3 → ℝ` with `C j ∈ [c_min, c_max]` and
`C 0 + C 1 + C 2 = s`, there exist `x y z ∈ [c_min, c_max]` with `x + y + z = s`,
`x ∈ {c_min, 1/3, 1/2, c_max}`, `y ∈ {c_min, 1/3, 1/2, c_max}`, and
`∑ j : Fin 3, qStar (C j) ≤ qStar x + qStar y + qStar z`. -/
lemma exists_two_breakpoints_qStar_ge (c_min c_max s : ℝ) (C : Fin 3 → ℝ)
    (hmin0 : 0 ≤ c_min) (hmax1 : c_max ≤ 1)
    (hlo : ∀ j : Fin 3, c_min ≤ C j) (hhi : ∀ j : Fin 3, C j ≤ c_max)
    (hs : C 0 + C 1 + C 2 = s) :
    ∃ x y z : ℝ, c_min ≤ x ∧ x ≤ c_max ∧ c_min ≤ y ∧ y ≤ c_max ∧ c_min ≤ z ∧ z ≤ c_max ∧
      x + y + z = s ∧
      (x = c_min ∨ x = 1 / 3 ∨ x = 1 / 2 ∨ x = c_max) ∧
      (y = c_min ∨ y = 1 / 3 ∨ y = 1 / 2 ∨ y = c_max) ∧
      ∑ j : Fin 3, qStar (C j) ≤ qStar x + qStar y + qStar z := by
  rw [Fin.sum_univ_three]
  obtain ⟨x1, y1, hx1_lo, hx1_hi, hy1_lo, hy1_hi, hsum1, hq1, hbp1⟩ :=
    two_move_to_breakpoint c_min c_max (C 0) (C 1) hmin0 hmax1 (hlo 0) (hhi 0) (hlo 1) (hhi 1)
  rcases hbp1 with h1 | h1 | h1 | h1 | h2 | h2 | h2 | h2
  · obtain ⟨y2, z2, hy2_lo, hy2_hi, hz2_lo, hz2_hi, hsum2, hq2, hbp2⟩ :=
      two_move_to_breakpoint c_min c_max y1 (C 2) hmin0 hmax1 hy1_lo hy1_hi (hlo 2) (hhi 2)
    rcases hbp2 with b1 | b1 | b1 | b1 | b2 | b2 | b2 | b2
    · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
        Or.inl h1, Or.inl b1, by linarith⟩
    · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
        Or.inl h1, Or.inr (Or.inl b1), by linarith⟩
    · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
        Or.inl h1, Or.inr (Or.inr (Or.inl b1)), by linarith⟩
    · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
        Or.inl h1, Or.inr (Or.inr (Or.inr b1)), by linarith⟩
    · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
        Or.inl h1, Or.inl b2, by linarith⟩
    · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
        Or.inl h1, Or.inr (Or.inl b2), by linarith⟩
    · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
        Or.inl h1, Or.inr (Or.inr (Or.inl b2)), by linarith⟩
    · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
        Or.inl h1, Or.inr (Or.inr (Or.inr b2)), by linarith⟩
  all_goals
    first
    | (obtain ⟨y2, z2, hy2_lo, hy2_hi, hz2_lo, hz2_hi, hsum2, hq2, hbp2⟩ :=
        two_move_to_breakpoint c_min c_max y1 (C 2) hmin0 hmax1 hy1_lo hy1_hi (hlo 2) (hhi 2)
       rcases hbp2 with b | b | b | b | b | b | b | b
       · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inl b, by linarith⟩
       · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inr (Or.inl b), by linarith⟩
       · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inr (Or.inr (Or.inl b)), by linarith⟩
       · exact ⟨x1, y2, z2, hx1_lo, hx1_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inr (Or.inr (Or.inr b)), by linarith⟩
       · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inl b, by linarith⟩
       · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inr (Or.inl b), by linarith⟩
       · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inr (Or.inr (Or.inl b)), by linarith⟩
       · exact ⟨x1, z2, y2, hx1_lo, hx1_hi, hz2_lo, hz2_hi, hy2_lo, hy2_hi, by linarith,
           by first | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (Or.inl h1)) | exact Or.inr (Or.inr (Or.inr h1)),
           Or.inr (Or.inr (Or.inr b)), by linarith⟩)
    | (obtain ⟨x2, z2, hx2_lo, hx2_hi, hz2_lo, hz2_hi, hsum2, hq2, hbp2⟩ :=
        two_move_to_breakpoint c_min c_max x1 (C 2) hmin0 hmax1 hx1_lo hx1_hi (hlo 2) (hhi 2)
       rcases hbp2 with b | b | b | b | b | b | b | b
       · exact ⟨y1, x2, z2, hy1_lo, hy1_hi, hx2_lo, hx2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inl b, by linarith⟩
       · exact ⟨y1, x2, z2, hy1_lo, hy1_hi, hx2_lo, hx2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inr (Or.inl b), by linarith⟩
       · exact ⟨y1, x2, z2, hy1_lo, hy1_hi, hx2_lo, hx2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inr (Or.inr (Or.inl b)), by linarith⟩
       · exact ⟨y1, x2, z2, hy1_lo, hy1_hi, hx2_lo, hx2_hi, hz2_lo, hz2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inr (Or.inr (Or.inr b)), by linarith⟩
       · exact ⟨y1, z2, x2, hy1_lo, hy1_hi, hz2_lo, hz2_hi, hx2_lo, hx2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inl b, by linarith⟩
       · exact ⟨y1, z2, x2, hy1_lo, hy1_hi, hz2_lo, hz2_hi, hx2_lo, hx2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inr (Or.inl b), by linarith⟩
       · exact ⟨y1, z2, x2, hy1_lo, hy1_hi, hz2_lo, hz2_hi, hx2_lo, hx2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inr (Or.inr (Or.inl b)), by linarith⟩
       · exact ⟨y1, z2, x2, hy1_lo, hy1_hi, hz2_lo, hz2_hi, hx2_lo, hx2_hi, by linarith,
           by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inr (Or.inr h2)),
           Or.inr (Or.inr (Or.inr b)), by linarith⟩)

/-! ### 5. `S4` Dual Identity & Rayleigh Column-Row Coupling -/

private lemma s4_dual_entry (y v : ℝ) :
    3 * v * y ^ 2 - 3 / 2 * (max 0 v) ^ 2 ≤ 3 / 2 * y ^ 4 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [max_eq_left hv]
    have h1 : 3 * v * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hv) (sq_nonneg _)
    have h2 : 0 ≤ 3 / 2 * y ^ 4 := by positivity
    linarith
  · rw [max_eq_right hv.le]
    nlinarith [sq_nonneg (y ^ 2 - v)]

/-- Pure-quadratic `S4` dual bound:
for any `v : Fin 3 → Fin 3 → ℝ`, `3/2 * walshS4 Y ≥ ∑_{i,j} (3*v_{ij}*Y_{ij}^2 - 3/2 * (max 0 v_{ij})^2)`. -/
lemma walshS4_ge_dual (Y : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (3 * v i j * Y i j ^ 2 - 3 / 2 * (max 0 (v i j)) ^ 2) ≤
      3 / 2 * walshS4 Y := by
  simp only [walshS4, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => s4_dual_entry (Y i j) (v i j)

/-- Rayleigh column-row coupling bound:
`∑_i R_i * Y_{ij}^2 ≥ C_j^2 - √(2K/3) * C_j` where `R_i = Z_{ii}` and `C_j = (Yᵀ * Y)_{jj}`. -/
lemma rayleigh_col_ge (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 3) :
    let Y := walshY A
    let Z := walshZ A
    let Cj := (Y.transpose * Y) j j
    Cj ^ 2 - Real.sqrt (2 * walshK A / 3) * Cj ≤ ∑ i : Fin 3, Z i i * Y i j ^ 2 := by
  intro Y Z Cj
  let y : Fin 3 → ℝ := fun i => Y i j
  have hCj : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = Cj := by
    simp only [Cj, Y, y, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  have hyZy_ge : Cj ^ 2 ≤ dotProduct y (Z.mulVec y) := by
    have hmul : dotProduct y (Z.mulVec y) =
        ∑ k : Fin 3, (∑ i : Fin 3, y i * Y i k) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Z, walshZ, Y, y, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    have hj_eq : (∑ i : Fin 3, y i * Y i j) = Cj := by
      simp only [y, Y, Cj, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    have hle := Finset.single_le_sum (fun k _ => sq_nonneg (∑ i : Fin 3, y i * Y i k)) (Finset.mem_univ j)
    rw [hmul, ← hj_eq]
    exact hle
  have hoff := walshZ_off_quad_abs_le A y
  rw [hCj] at hoff
  have hab := abs_le.mp hoff
  have hquad : dotProduct y (Z.mulVec y) = (∑ i : Fin 3, Z i i * Y i j ^ 2) +
      2 * (Z 0 1 * y 0 * y 1 + Z 0 2 * y 0 * y 2 + Z 1 2 * y 1 * y 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, y]
    dsimp only [Z]
    rw [walshZ_symm A 1 0, walshZ_symm A 2 0, walshZ_symm A 2 1]
    ring
  linarith

/-- Combined `S4` + Rayleigh lower bound for `3/2 * walshS4 Y`:
given `α β γ : Fin 3 → ℝ` with `0 ≤ γ j`, `R_i ≤ Rhi i`,
`3 * ∑ α_i R_i + 3 * ∑ (β_j - γ_j * √(2K/3)) C_j + 3 * ∑ γ_j C_j^2 - 3/2 * ∑_{i,j} (max 0 (α_i + β_j + γ_j Rhi_i))^2 ≤ 3/2 * walshS4 Y`. -/
lemma three_half_walshS4_ge_rayleigh_dual (A : Matrix (Fin 4) (Fin 4) ℝ)
    (α β γ Rhi : Fin 3 → ℝ) (hγ : ∀ j : Fin 3, 0 ≤ γ j) (hRhi : ∀ i : Fin 3, walshZ A i i ≤ Rhi i) :
    let Y := walshY A
    let Z := walshZ A
    let C := fun j : Fin 3 => (Y.transpose * Y) j j
    3 * (∑ i : Fin 3, α i * Z i i) +
      3 * (∑ j : Fin 3, (β j - γ j * Real.sqrt (2 * walshK A / 3)) * C j) +
      3 * (∑ j : Fin 3, γ j * C j ^ 2) -
      3 / 2 * (∑ i : Fin 3, ∑ j : Fin 3, (max 0 (α i + β j + γ j * Rhi i)) ^ 2) ≤
      3 / 2 * walshS4 Y := by
  intro Y Z C
  let v : Fin 3 → Fin 3 → ℝ := fun i j => α i + β j + γ j * Z i i
  have hdual := walshS4_ge_dual Y v
  have hpos_le : ∑ i : Fin 3, ∑ j : Fin 3, (max 0 (v i j)) ^ 2 ≤
      ∑ i : Fin 3, ∑ j : Fin 3, (max 0 (α i + β j + γ j * Rhi i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hv_le : v i j ≤ α i + β j + γ j * Rhi i := by
      dsimp only [v]
      linarith [mul_le_mul_of_nonneg_left (hRhi i) (hγ j)]
    have hm1 : 0 ≤ max 0 (v i j) := le_max_left _ _
    have hm2 : max 0 (v i j) ≤ max 0 (α i + β j + γ j * Rhi i) := max_le_max_left 0 hv_le
    nlinarith
  have hlin_id : ∑ i : Fin 3, ∑ j : Fin 3, 3 * v i j * Y i j ^ 2 =
      3 * (∑ i : Fin 3, α i * Z i i) + 3 * (∑ j : Fin 3, β j * C j) +
        3 * (∑ j : Fin 3, γ j * ∑ i : Fin 3, Z i i * Y i j ^ 2) := by
    have hZ_eq : ∀ i : Fin 3, Z i i = ∑ j : Fin 3, Y i j ^ 2 := fun i => by
      simp only [Z, walshZ, Y, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    have hC_eq : ∀ j : Fin 3, C j = ∑ i : Fin 3, Y i j ^ 2 := fun j => by
      simp only [C, Y, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    simp_rw [v, hZ_eq, hC_eq, Fin.sum_univ_three]
    ring
  have hray : ∑ j : Fin 3, γ j * (C j ^ 2 - Real.sqrt (2 * walshK A / 3) * C j) ≤
      ∑ j : Fin 3, γ j * ∑ i : Fin 3, Z i i * Y i j ^ 2 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rayleigh_col_ge A j) (hγ j)
  have hsum_split : ∑ i : Fin 3, ∑ j : Fin 3, (3 * v i j * Y i j ^ 2 - 3 / 2 * (max 0 (v i j)) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, 3 * v i j * Y i j ^ 2) -
        3 / 2 * (∑ i : Fin 3, ∑ j : Fin 3, (max 0 (v i j)) ^ 2) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hr_eq : 3 * (∑ j : Fin 3, (β j - γ j * Real.sqrt (2 * walshK A / 3)) * C j) +
      3 * (∑ j : Fin 3, γ j * C j ^ 2) =
      3 * (∑ j : Fin 3, β j * C j) +
        3 * (∑ j : Fin 3, γ j * (C j ^ 2 - Real.sqrt (2 * walshK A / 3) * C j)) := by
    simp only [Fin.sum_univ_three]; ring
  linarith [hdual, hpos_le, hlin_id, hray, hsum_split, hr_eq]

end MincProblem8

