import Multiplier.Vanish

/-! The exact success upper bound. Keeping the other copies mixed while
discarding each separable summand is essential to the rank estimate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped ComplexOrder

variable {A B K L : Type} {p q : ℝ} {r s c d n : ℕ}

def mix (p : ℝ) (Y Z : Op K L) := (1-p) • Z + p • Y

variable [Fintype A] [Fintype B] [Fintype K] [Fintype L]
variable {X : Op A B} {Y Z : Op K L}

/-- The all-Y term is a positive summand of the entire input. -/
theorem all_good_summand (hp : 0 ≤ p) (hu : p ≤ 1) (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (hz : Z.PosSemidef) (n : ℕ) :
    ∃ R, PosSemidef R ∧ copies X (mix p Y Z) n = p^n • copies X Y n + R := by
  induction n with
  | zero => exact ⟨0,.zero,by rw [pow_zero,one_smul,add_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨R,hR,he⟩ := ih
    have hm := (hz.smul (sub_nonneg.mpr hu)).add (hy.smul hp)
    have hn : (copies X (mix p Y Z) n).PosSemidef :=
      ((positive_bound hx).copies (positive_bound hm) n).positive
    refine ⟨par R (p • Y) + par (copies X (mix p Y Z) n) ((1-p) • Z),
      (par_positive hR (hy.smul hp)).add (par_positive hn (hz.smul (sub_nonneg.mpr hu))),?_⟩
    change par (copies X (mix p Y Z) n) ((1-p) • Z + p • Y) =
      p^(n+1) • par (copies X Y n) Y + _
    rw [par_add_right,add_comm,he,par_add_left,par_scale_left,par_scale_right,
      smul_smul,pow_succ,add_assoc]

/-- At an exact maximal-rank output, no pattern containing Z contributes.
The induction keeps the gain of the remaining mixed tail. -/
theorem all_good_only (hp : 0 < p) (hu : p ≤ 1) (hs : 1 < s)
    (hx : Bound r X) (hy : Y.PosSemidef) (hz : Bound 1 Z) (hm : Bound s (mix p Y Z))
    (E : Op (Levels A K n) (Levels B L n) →ₗ[ℝ] Op (Fin d) (Fin d))
    (hg : Gain c E) (hd : r*s^n*c ≤ d) (hd' : 0 < d)
    (he : E (copies X (mix p Y Z) n) = q • P d) :
    E (copies X (mix p Y Z) n) = p^n • E (copies X Y n) := by
  induction n generalizing c with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    let T := copies X (mix p Y Z) n
    let U := copies X Y n
    let F : Op (Levels A K n × K) (Levels B L n × L) →ₗ[ℝ] Op (Fin d) (Fin d) := E
    have hf : Gain c F := hg
    have hT : Bound (r*s^n) T := hx.copies hm n
    have hgap : r*s^n*c < d := by
      rw [pow_succ,←Nat.mul_assoc,Nat.mul_right_comm] at hd
      nlinarith
    have hE : F (par T (mix p Y Z)) = q • P d := he
    have hz' : F (par T ((1-p) • Z)) = 0 := by
      have h1 := hf _ _ (hT.par (hz.scale (sub_nonneg.mpr hu)))
      rw [Nat.mul_one] at h1
      have h2 := hf.positive (par_positive hT.positive (hy.smul hp.le))
      rw [mix,par_add_right,map_add] at hE
      exact vanishes hgap h1 h2 hE
    obtain ⟨R,hR,hdec⟩ := all_good_summand hp.le hu hx.positive hy hz.positive n
    change T = p^n • U + R at hdec
    have hzU : F (par U ((1-p) • Z)) = 0 := by
      rw [hdec,par_add_left,par_scale_left,map_add,map_smul] at hz'
      have hU : U.PosSemidef := ((positive_bound hx.positive).copies (positive_bound hy) n).positive
      have hZ := hz.positive.smul (sub_nonneg.mpr hu)
      have h0 := zero_of_positive_add
        ((hf.positive (par_positive hU hZ)).smul (pow_nonneg hp.le n))
        (hf.positive (par_positive hR hZ)) hz'
      exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hp.ne')
    have hi := ih (F.comp (appendMap (mix p Y Z))) (hf.append hm)
      (by rw [pow_succ,←Nat.mul_assoc,Nat.mul_assoc (r*s^n)] at hd; exact hd) hE
    change F (par T (mix p Y Z)) = p^n • F (par U (mix p Y Z)) at hi
    change F (par T (mix p Y Z)) = p^(n+1) • F (par U Y)
    rw [hi,mix,par_add_right,map_add,hzU,zero_add,par_scale_right,map_smul,smul_smul,pow_succ]

theorem success_upper (hp : 0 < p) (hu : p ≤ 1) (hs : 1 < s)
    (hx : State X) (hr : Bound r X) (hy : State Y) (hz : Bound 1 Z)
    (hm : Bound s (mix p Y Z)) (hd : 0 < d) (hd' : r*s^n ≤ d)
    (E : Op (Levels A K n) (Levels B L n) →ₗ[ℝ] Op (Fin d) (Fin d))
    (hg : Gain 1 E) (ht : TraceBound E)
    (he : E (copies X (mix p Y Z) n) = q • P d) : q ≤ p^n := by
  have h := all_good_only hp hu hs hr hy.1 hz hm E hg (by simpa using hd') hd he
  rw [he] at h
  have h1 := congrArg (fun M => M.trace.re) h
  rw [trace_smul,trace_smul,Complex.real_smul,Complex.real_smul,(P_state hd).2,
    mul_one,Complex.ofReal_re,Complex.re_ofReal_mul] at h1
  have h2 := ht _ (hx.copies hy n).1
  rw [(hx.copies hy n).2,Complex.one_re] at h2
  rw [h1]
  exact mul_le_of_le_one_right (by positivity) h2

end Multiplier
