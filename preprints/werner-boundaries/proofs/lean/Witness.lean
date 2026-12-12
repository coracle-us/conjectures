import PowerCones

/-! # A common linear witness with explicit margins -/
noncomputable section
namespace WBBoundary

def Kmax (n r : ℕ) (C H : ℝ) : ℝ :=
  (1 + (n.choose (r+1) : ℝ)) * n * C ^ 2 * H

def delta (B K s : ℝ) : ℝ := s ^ 2 / (B * K + 3 * s ^ 2)

theorem delta_range {B K s : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (hs : 0 < s) :
    0 < delta B K s ∧ delta B K s < 1 := by
  unfold delta
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith [mul_nonneg hb hk, sq_pos_of_pos hs]

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

def mix (u v : X) (z : ℝ) := (1-z) • u + z • v

namespace Readings
variable {b m s d : ℝ} {u w z : X} {L : Readings X}

def W (L : Readings X) (b s : ℝ) : X →ₗ[ℝ] ℝ :=
  b • L.K - (2*s) • L.R + (s^2) • L.mass

theorem W_apply (L : Readings X) (b s : ℝ) (u : X) :
    L.W b s u = b * L.K u - 2*s * L.R u + s^2 * L.mass u := rfl

theorem W_nonneg (h : Power 1 (b * L.mass z) (L.R z) (L.K z)) (hb : 0 < b) (s : ℝ) :
    0 ≤ L.W b s z := by
  have ht := nonneg_of_mul_nonneg_right h.scale hb
  rw [W_apply]
  rcases ht.eq_or_lt with ht|ht
  · have he := h.le
    rw [← ht, mul_zero, zero_mul] at he
    have hr : L.R z = 0 := h.signal.eq_or_lt.elim Eq.symm
      (fun g => False.elim ((pow_pos g _).not_ge he))
    rw [← ht,hr,mul_zero,mul_zero,sub_zero,add_zero]
    exact mul_nonneg hb.le h.defect
  apply nonneg_of_mul_nonneg_right _ ht
  have he := h.le
  rw [pow_one] at he
  change L.R z ^ 2 ≤ _ at he
  linarith only [he,sq_nonneg (L.R z - s*L.mass z)]

theorem W_target (hu : L.mass u = 1) (hr : L.R u = s) (hk : L.K u = 0) (b : ℝ) :
    L.W b s u = -(s^2) := by rw [W_apply,hu,hr,hk]; ring

theorem W_noise (hu : L.mass u = 1) (hr : L.R u = s) (hk : L.K u = 0)
    (hw : L.mass w = 1) (hwr : 0 ≤ L.R w) (hwk : L.K w ≤ m)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hs : 0 < s) :
    L.W b s (mix u w (delta b m s)) ≤ -(delta b m s)*s^2 := by
  have hd := (delta_range hb hm hs).1
  have hw' : L.W b s w ≤ b*m+s^2 := by
    rw [W_apply,hw,mul_one]
    linarith only [mul_le_mul_of_nonneg_left hwk hb,mul_nonneg hs.le hwr]
  have he : delta b m s * (b*m+3*s^2) = s^2 :=
    div_mul_cancel₀ _ (by positivity)
  rw [mix,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,W_target hu hr hk]
  linarith only [he,mul_le_mul_of_nonneg_left hw' hd.le]

/-- A one-sided error budget for all three readings. -/
theorem W_approximation {eT eR eK margin : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hw : L.W b s u ≤ -margin)
    (ht : L.mass z ≤ L.mass u + eT) (hr : L.R u - eR ≤ L.R z)
    (hk : L.K z ≤ L.K u + eK) :
    L.W b s z ≤ -margin + (b * eK + 2*s * eR + s^2 * eT) := by
  rw [W_apply] at hw ⊢
  linarith only [hw,mul_le_mul_of_nonneg_left ht (sq_nonneg s),
    mul_le_mul_of_nonneg_left hr hs, mul_le_mul_of_nonneg_left hk hb]

variable {α E Y : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {r : ℕ} {C H : ℝ} {c : Circuits α r C} {A : Set X}

theorem Generated.exclude (g : L.Generated c (r+1) H E Y A)
    (hn : r+1 < Fintype.card α) (hh : 0 < H)
    (hz : L.W (B (Fintype.card α) r C H) s z < 0) : z ∉ PointedCone.hull ℝ A := by
  have hC : 0 < C := zero_lt_one.trans_le c.size
  have hn' : 0 < Fintype.card α := by omega
  intro h
  exact hz.not_ge (W_nonneg (g.quadratic hn h) (by unfold B factor; positivity) s)

theorem Generated.robust_exclusion (g : L.Generated c (r+1) H E Y A)
    (hn : r+1 < Fintype.card α) (hh : 0 < H)
    (hu : L.mass u = 1) (hr : L.R u = s) (hk : L.K u = 0)
    (hw : L.mass w = 1) (hwr : 0 ≤ L.R w) (hwk : L.K w ≤ m)
    (hm : 0 ≤ m) (hs : 0 < s)
    (hB : b = B (Fintype.card α) r C H)
    (hd : d = delta b m s) {eT eR eK : ℝ}
    (ht' : L.mass z ≤ L.mass (mix u w d) + eT) (hr' : L.R (mix u w d) - eR ≤ L.R z)
    (hk' : L.K z ≤ L.K (mix u w d) + eK)
    (herr : b * eK + 2*s * eR + s^2 * eT < d * s^2) :
    z ∉ PointedCone.hull ℝ A := by
  subst b d
  have hb : 0 ≤ B (Fintype.card α) r C H := by unfold B; positivity
  have hnz := W_noise hu hr hk hw hwr hwk hb hm hs
  rw [neg_mul] at hnz
  exact g.exclude hn hh ((W_approximation hb hs.le hnz ht' hr' hk').trans_lt (by linarith))

end Readings
end WBBoundary
