import CutFour.Inequality

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour CutDisks
namespace CutTorus


open CutNoise (minor)
open CutPauli (o)

/-- The right side is sixteen times the squared cyclic quadrilateral area. -/
def Brahmagupta (a b c d ω : ℝ) : Prop :=
  4 * ω ^ 2 ≤ 2 * (a*b + a*c + a*d + b*c + b*d + c*d) -
    (a^2 + b^2 + c^2 + d^2) + 8 * Real.sqrt (a*b*c*d)

def areaTest (C : Out) : Prop :=
  Brahmagupta (minor C 0) (minor C 1) (minor C 2) (minor C 3) (o C)

theorem area_iff {a b c d ω : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Brahmagupta a b c d ω ↔ check a b c d ω := by
  have hx := mul_nonneg ha hb
  have hy := mul_nonneg hc hd
  rw [Brahmagupta,check,show a*b*c*d=a*b*(c*d) by ring, Real.sqrt_mul hx,
    add_sq (Real.sqrt _),Real.sq_sqrt hx,Real.sq_sqrt hy]
  constructor <;> intro h <;> linarith only [h]

theorem areaTest_iff {C : Out} (hp : C.PosSemidef) : areaTest C ↔ Test C :=
  area_iff (minor_nonneg hp _) (minor_nonneg hp _) (minor_nonneg hp _) (minor_nonneg hp _)

theorem scale_check {a b c d ω r : ℝ}
    (hr : 0 ≤ r) (h : check a b c d ω) :
    check (r*a) (r*b) (r*c) (r*d) (r*ω) := by
  rw [check, show r*a*(r*b)=r^2*(a*b) by ring, show r*c*(r*d)=r^2*(c*d) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  apply le_trans (le_of_eq (show _ = r^2*(((a+b-c-d)/2)^2 + ω^2) by ring))
  exact hs.trans (le_of_eq (by ring))

theorem minor_scale (C : Out) (i : Fin 4) (r : ℝ) :
    minor (r • C) i = r ^ 3 * minor C i := by
  change (r • (C.submatrix i.succAbove i.succAbove)).det.re = _
  rw [minor,← Complex.coe_smul,Matrix.det_smul,
    Fintype.card_fin,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem o_scale (C : Out) (r : ℝ) : o (r • C) = r ^ 3 * o C := by
  simp only [o,Matrix.smul_apply,Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem test_scale {C : Out} {r : ℝ} (hr : 0 ≤ r) (ht : Test C) : Test (r • C) := by
  simp only [Test,minor_scale,o_scale]
  exact scale_check (pow_nonneg hr 3) ht

/-- The determinant inequalities on the angle interval imply the two-disk
test. The special choice of weights makes the arithmetic-geometric slack zero. -/
theorem check_of_angles {a b c d ω : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
      α*β*(((a+b-c-d)/2)^2 + ω^2) ≤ (α*a+β*c)*(α*d+β*b)) :
    check a b c d ω := by
  let x := Real.sqrt (c*b)
  let y := Real.sqrt (a*d)
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos hc hb)
  have hy : 0 < y := Real.sqrt_pos.mpr (mul_pos ha hd)
  let α := x/(x+y)
  let β := y/(x+y)
  have hxy : 0 < x+y := add_pos hx hy
  have hα : 0 < α := div_pos hx hxy
  have hβ : 0 < β := div_pos hy hxy
  have hsum : α + β = 1 := by rw [show α + β = (x+y)/(x+y) from (add_div _ _ _).symm,
    div_self hxy.ne']
  have h0 : α*y = β*x := by unfold α β; ring
  have h1 : x*y = Real.sqrt (a*b)*Real.sqrt (c*d) := by
    unfold x y
    rw [← Real.sqrt_mul (mul_pos hc hb).le,← Real.sqrt_mul (mul_pos ha hb).le]
    congr 1
    ring
  have he : (α*a+β*c)*(α*d+β*b) =
      α*β*(Real.sqrt (a*b)+Real.sqrt (c*d))^2 := by
    calc
      _ = α^2*y^2 + α*β*(a*b+c*d) + β^2*x^2 := by
        rw [show y^2 = a*d from Real.sq_sqrt (mul_pos ha hd).le,
            show x^2 = c*b from Real.sq_sqrt (mul_pos hc hb).le]
        ring
      _ = α*β*(a*b+2*(x*y)+c*d) := by
        linarith only [show (α*y-β*x)^2=0 by rw [h0,sub_self]; norm_num]
      _ = _ := by
        rw [h1, add_sq (Real.sqrt _),Real.sq_sqrt (mul_pos ha hb).le,
          Real.sq_sqrt (mul_pos hc hd).le]
        ring
  apply (mul_le_mul_iff_right₀ (mul_pos hα hβ)).mp
  rw [← he]
  exact h α β hα hβ hsum

end CutTorus
