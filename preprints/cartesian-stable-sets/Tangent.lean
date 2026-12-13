import Linear

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


def J (D L : ℝ) := D^2 - 2*L - L^2

def T (t a z : ℝ) := 2*(t-a)*z - (1-t^2)*z^2

theorem J_eq (t a z : ℝ) : J (a+z) (t*z) = a^2 - T t a z := by
  unfold J T; ring

theorem support {D L D' L' t : ℝ} (hL' : 0 ≤ L') (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (ht : D = t*(1+L)) (h : t*D-L ≤ t*D'-L') : J D L ≤ J D' L' := by
  have he := mul_nonneg (show 0 ≤ 1-t^2 by nlinarith) (sq_nonneg (D'-D))
  have hh : J D' (L+t*(D'-D)) = J D L + (1-t^2)*(D'-D)^2 := by
    unfold J; rw [ht]; ring
  have h2 : L' ≤ L+t*(D'-D) := by linarith
  have h3 := pow_le_pow_left₀ hL' h2 2
  exact (show J D L ≤ J D' (L+t*(D'-D)) by linarith only [hh,he]).trans
    (by unfold J; linarith only [h2,h3])

theorem slope {D L : ℝ} (hD : D ≤ 1) (hD0 : 0 ≤ D) (hL : 0 ≤ L) (hj : 0 < J D L) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ D = t*(1+L) ∧ 0 < t*D-L := by
  unfold J at hj
  have h : 0 < D := lt_of_le_of_ne hD0 (by intro e; rw [← e] at hj; nlinarith)
  have h1 : 0 < 1+L := by linarith
  refine ⟨D/(1+L), div_pos h h1, (div_le_iff₀ h1).mpr (by linarith),
     (div_mul_cancel₀ D h1.ne').symm, ?_⟩
  rw [div_mul_eq_mul_div, sub_pos, lt_div_iff₀ h1]
  nlinarith

def Witness (t a A z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 1-a ∧ 0 ≤ T t a z ∧ (z = 0 ∨ a ≤ t) ∧ a^2 - T t a z ≤ A

theorem reset {t a A z : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1-a) (hJ : J (a+z) (t*z) ≤ A) : ∃ z', Witness t a A z' := by
  rw [J_eq] at hJ
  by_cases h : T t a z ≤ 0
  · refine ⟨0, le_rfl, by linarith, by simp [T], .inl rfl, ?_⟩
    rw [show T t a 0 = 0 by simp [T]]; linarith
  have h' : a ≤ t := by
    by_contra! ha'
    apply h
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith) hz).trans
       (mul_nonneg (by nlinarith) (sq_nonneg z)))
  exact ⟨z, hz, hz1, (not_le.mp h).le, .inr h', hJ⟩


theorem T_bound {t a A b B z y : ℝ} (h0 : 0 ≤ t) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hz : Witness t a A z) (hy : Witness t b B y) :
    b^2*T t a z + a^2*T t b y ≤ T t (a*b) (b*z+a*y) := by
  have hA : 0 ≤ 2*t*a*(1-a)*y :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha1)) hy.1
  have hB : 0 ≤ 2*b*z*(t*(1-b)-(1-t^2)*a*y) := by
    rcases hz.2.2.2.1 with he|he
    · rw [he]; simp
    apply mul_nonneg (mul_nonneg (by positivity) hz.1)
    apply sub_nonneg.mpr
    calc
      (1-t^2)*a*y ≤ 1*a*y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith) ha) hy.1
      _ ≤ t*(1-b) := mul_le_mul (by simpa) hy.2.1 hy.1 h0
  have eqn : T t (a*b) (b*z+a*y) = b^2*T t a z + a^2*T t b y +
      (2*t*a*(1-a)*y + 2*b*z*(t*(1-b)-(1-t^2)*a*y)) := by
    unfold T; ring
  rw [eqn]
  exact le_add_of_nonneg_right (add_nonneg hA hB)

theorem multiply_bound {a b u v A B x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a^2-u ≤ A) (hb : b^2-v ≤ B) (hx : 0 < x)
    (hs : x ≤ (a*b)^2 - (b^2*u + a^2*v)) : x ≤ A*B := by
  have ha' : 0 < a^2-u := by
    by_contra! h
    linarith only [hs,hx,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h,
      mul_nonneg (sq_nonneg a) hv]
  have hb' : 0 < b^2-v := by
    by_contra! h
    linarith only [hs,hx,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h,
      mul_nonneg (sq_nonneg b) hu]
  apply le_trans _ (mul_le_mul ha hb hb'.le (ha'.le.trans ha))
  linarith only [hs,mul_nonneg hu hv]

theorem product_J {D L t a A b B z y : ℝ} (hD : D = t*(1+L))
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hz : Witness t a A z) (hy : Witness t b B y) (hj : 0 < J D L)
    (hh : t*D-L ≤ t*(a*b)) : J D L ≤ A*B := by
  let Z := b*z+a*y
  have hn : 0 ≤ Z := add_nonneg (mul_nonneg hb hz.1) (mul_nonneg ha hy.1)
  have hJ := support (D' := a*b+Z) (L' := t*Z) (mul_nonneg h0 hn) h0 h1 hD
    (by linarith only [hh])
  rw [J_eq] at hJ
  exact multiply_bound hz.2.2.1 hy.2.2.1 hz.2.2.2.2 hy.2.2.2.2 hj
    (hJ.trans (sub_le_sub_left (T_bound h0 ha ha1 hb hz hy) _))

end Cart
