import Schmidt.Positive
import Schmidt.PureMoments
import Schmidt.Vertices
import Rect

/-!
# The line endpoint, normalization and parameter bounds
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped ComplexOrder

variable {a b : ℕ} {p : ℝ}

theorem threshold_positive (ha : 0 < a) (hb : 0 < b) : 1 ≤ Rect.threshold a b := by
  have hw := (Rect.isometric_threshold ha hb).feasible.width
  by_contra! h
  rw [show Rect.threshold a b = 0 by omega,zero_mul] at hw
  omega

theorem threshold_two (ha : 0 < a) (hab : a < b) : 2 ≤ Rect.threshold a b := by
  have hw := (Rect.isometric_threshold ha (ha.trans hab)).feasible.width
  by_contra! h
  have hu := Nat.mul_le_mul_right a (show Rect.threshold a b ≤ 1 by omega)
  rw [one_mul] at hu
  omega

theorem limit_den_pos (ha : 2 ≤ a) (hab : a ≤ b) :
    0 < (a:ℝ)*b+b-a := by
  have hb : 0 < b := by omega
  have he : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hp : 0 < (a:ℝ)*b := by positivity
  linarith

theorem limit_pos (ha : 2 ≤ a) (hab : a ≤ b) : 0 < limitP a b :=
  inv_pos.mpr (limit_den_pos ha hab)

theorem le_limit (ha : 2 ≤ a) (hab : a ≤ b) :
    p ≤ limitP a b ↔ p * ((a:ℝ)*b+b-a) ≤ 1 := by
  rw [limitP,←one_div,le_div_iff₀ (limit_den_pos ha hab)]

theorem mass_le_one (ha : 2 ≤ a) (hab : a ≤ b) (hp : 0 ≤ p) (hl : p ≤ limitP a b) :
    p*a*b ≤ 1 := by
  have he : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hd := (le_limit ha hab).mp hl
  linarith [mul_nonneg hp (sub_nonneg.mpr he)]

theorem limit_le_one (ha : 2 ≤ a) (hab : a ≤ b) : limitP a b ≤ 1 := by
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have h₂ : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hm := mul_le_mul h₁ (h₁.trans h₂) zero_le_one (by positivity)
  rw [limitP,←one_div,div_le_iff₀ (limit_den_pos ha hab)]
  linarith

theorem line_zero (a b : ℕ) : line a b 0 = box (Q a) (Q b) := by
  simp [line]

theorem line_zero_separable_pt (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Bound 1 (pt (line a b 0)) := by
  let _ : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  let _ : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  obtain ⟨X,hx,hm⟩ := vertex00 (I := Fin a) (J := Fin b)
  have he := line_moments ha hb 0
  simp only [zero_mul] at he
  exact hm.transfer he (line_werner _ _ _) hx

theorem line_zero_separable (ha : 2 ≤ a) (hb : 2 ≤ b) : Bound 1 (line a b 0) :=
  separable_pt.mp (line_zero_separable_pt ha hb)

theorem line_positive (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (line a b p).PosSemidef := by
  have hQ := (line_zero_separable ha hb).positive
  rw [line_zero] at hQ
  have hP (d : ℕ) : (P d).PosSemidef :=
    (posSemidef_vecMulVec_self_star (vector (1 : Sq (Fin d)))).smul (by positivity)
  have hPP : (box (P a) (P b)).PosSemidef :=
    ((hP a).kronecker (hP b)).submatrix _
  exact (hQ.smul (sub_nonneg.mpr hu)).add (hPP.smul hp)

theorem cap_nonnegative {I : Type} [Fintype I] {X : Op I} (h : X.PosSemidef) :
    0 ≤ capValue X := by
  classical
  have he := h.dotProduct_mulVec_nonneg (fun x => if x.1 = x.2 then 1 else 0)
  simpa [dotProduct,mulVec,Fintype.sum_prod_type,capValue] using he

theorem line_nonnegative (ha : 2 ≤ a) (hb : 2 ≤ b) (h : (line a b p).PosSemidef) :
    0 ≤ p := by
  have he := cap_nonnegative h
  rw [cap_swap,←swap_both,(line_moments ha hb p).both] at he
  have hs := (Complex.nonneg_iff.mp he).1
  rw [Complex.ofReal_re] at hs
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hs (by positivity)) (by positivity)

theorem line_limit (ha : 2 ≤ a) (hab : a ≤ b) (h : (pt (line a b p)).PosSemidef) :
    p ≤ limitP a b := by
  have he := (line_moments ha (ha.trans hab) p).positive_inequality h
  rw [le_limit ha hab]
  linarith

end Schmidt
