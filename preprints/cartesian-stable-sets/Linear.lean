import Best

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


variable {V W : Type*} [Fintype V] [Fintype W]
  {G : V → V → Prop} {H : W → W → Prop}

theorem mix_clip {r s t b : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hb : 0 ≤ b)
    (hsum : r + s ≤ 0) (hmax : mix t r s ≤ t * b) :
    mix t r s ≤ mix t (clip b r) (clip b s) := by
  have hneg : -b ≤ b := by linarith
  by_cases hr : b ≤ r
  · have hs : s ≤ -b := by linarith
    rw [clip, clip, min_eq_left hr, max_eq_right hneg, min_eq_right (hs.trans hneg),
      max_eq_left hs]
    exact hmax.trans_eq (by unfold mix; ring)
  by_cases hs : b ≤ s
  · have he : r ≤ -b := by linarith
    rw [clip, clip, min_eq_left hs, max_eq_right hneg, min_eq_right (he.trans hneg),
      max_eq_left he]
    unfold mix
    linarith [mul_nonpos_of_nonneg_of_nonpos h0 (show r-s+2*b ≤ 0 by linarith)]
  unfold mix clip
  rw [min_eq_right (le_of_not_ge hr), min_eq_right (le_of_not_ge hs)]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))

def row (X : Pick (V × W)) (i : V) : Pick W := fun y => X ((i,y.1),y.2)
def col (X : Pick (V × W)) (j : W) : Pick V := fun x => X ((x.1,j),x.2)

theorem good_row {X : Pick (V × W)} (h : Good (square G H) X) (i : V) :
    Good H (row X i) := by
  intro x y e
  apply h ((i,x.1),x.2) ((i,y.1),y.2)
  rcases e with ⟨e,r⟩|⟨r,e⟩
  · exact .inl ⟨.inr ⟨rfl,e⟩,r⟩
  exact .inr ⟨congrArg (Prod.mk i) r,e⟩

theorem good_col {X : Pick (V × W)} (h : Good (square G H) X) (j : W) :
    Good G (col X j) := by
  intro x y e
  apply h ((x.1,j),x.2) ((y.1,j),y.2)
  rcases e with ⟨e,r⟩|⟨r,e⟩
  · exact .inl ⟨.inl ⟨e,rfl⟩,r⟩
  exact .inr ⟨congrArg (fun i => (i,j)) r,e⟩

theorem score_tensor (p : Law V) (q : Law W) (X : Pick (V × W)) (t : ℝ) :
    score (p.tensor q) X t 0 = p.avg (fun i => score q (row X i) t 0) := by
  simp only [score_eq, Gap, Law.nest, Law.mix_avg]
  rfl

theorem product_zero (G : V → V → Prop) (H : W → W → Prop)
    (p : Law V) (q : Law W) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    profile (square G H) (p.tensor q) t 0 ≤ profile G p t 0 * profile H q t 0 := by
  have hb := profile_nn H q t 0
  apply profile_le _ h0 (mul_nonneg (profile_nn _ _ _ _) hb)
  intro X hX
  have hclip := clip_bound (ladder G) (p.ladder h0.le h1) q
    (fun x j => col X j x) (good_col hX)
    (K := t * profile G p t 0) (fun D hD => by
       rw [score_avg]; exact score_le p (G := G) hD h0 0)
    hb (profile_one H q h0 le_rfl)
  rw [Law.fold, mul_comm (profile H q t 0), mul_assoc t] at hclip
  rw [score_tensor]
  apply le_trans _ hclip
  apply p.mono
  intro i
  have r := good_row hX i
  have b := score_le q r h0 0
  rw [score_eq] at b ⊢
  exact mix_clip h0.le h1 hb (Gap.sum q r) b


theorem shift (G : V → V → Prop) (p : Law V) {t d : ℝ} (ht : 0 < t)
    (hd : 0 ≤ d) : profile G p t 0 ≤ profile G p t d + 2*d/t := by
  apply profile_le _ ht (add_nonneg (profile_nn _ _ _ _) (by positivity))
  intro D hD
  rw [mul_add, mul_div_cancel₀ _ ht.ne']
  have h := score_le p hD ht d
  unfold score loss at h ⊢; linarith

theorem shift_estimate {A B a b c d : ℝ} (hB : B ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hB0 : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : A ≤ a + c) (hu : B ≤ b + d) : A*B ≤ a*b + c + d := by
  calc
    A*B ≤ (a+c)*B := mul_le_mul_of_nonneg_right hs hB0
    _ = a*B + c*B := add_mul _ _ _
    _ ≤ a*(b+d) + c*1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hB hc)
    _ = a*b + c + a*d := by ring
    _ ≤ a*b + c + d := by linarith [mul_le_mul_of_nonneg_right ha1 hd]

theorem product_profile (G : V → V → Prop) (H : W → W → Prop)
    (p : Law V) (q : Law W) {t d e : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    profile (square G H) (p.tensor q) t (d+e) ≤ profile G p t d * profile H q t e := by
  apply profile_le _ h0 (mul_nonneg (profile_nn _ _ _ _) (profile_nn _ _ _ _))
  intro X hX
  have bound := (product_zero G H p q h0 h1).trans
    (shift_estimate (profile_one H q h0 le_rfl)
      (profile_nn _ _ _ _) (profile_one G p h0 hd) (profile_nn _ _ _ _)
      (by positivity) (by positivity) (shift G p h0 hd) (shift H q h0 he))
  have h := (score_le _ hX h0 0).trans (mul_le_mul_of_nonneg_left bound h0.le)
  rw [mul_add, mul_add, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h
  unfold score loss at h ⊢; linarith

end Cart
