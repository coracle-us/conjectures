import CutFour.Minors

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour CutDisks
namespace CutTorus


open CutNoise (minor)
open CutPauli (o)

def diskTest (C : Out) : Prop :=
  ‖g C * h C / (B C : ℂ) - k C * l C / (D₀ C : ℂ)‖ ≤
    Real.sqrt (d₁ C * d₂ C) / B C + Real.sqrt (d₃ C * d₄ C) / D₀ C

def check (a b c d ω : ℝ) : Prop :=
  ((a+b-c-d)/2)^2 + ω^2 ≤ (Real.sqrt (a*b) + Real.sqrt (c*d))^2

def Test (C : Out) : Prop :=
  check (minor C 0) (minor C 1) (minor C 2) (minor C 3) (o C)

theorem test_iff {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1) :
    Test C ↔ ‖link C‖ ^ 2 ≤
      (Real.sqrt (d₁ C * d₂ C) + Real.sqrt (d₃ C * d₄ C)) ^ 2 := by
  rw [Test,check,minor0 hh hd,minor1 hh hd,minor2 hh hd,minor3 hh hd,link_modulus hh]

theorem disk_scale (p q : ℂ) (x y : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖p / (r : ℂ) - q / (s : ℂ)‖ ≤ x/r+y/s ↔
    ‖(s : ℂ)*p - (r : ℂ)*q‖ ≤ s*x + r*y := by
  have h : 0 < r*s := mul_pos hr hs
  have h₁ : (r*s) * ‖p / (r : ℂ) - q / (s : ℂ)‖ = ‖(s : ℂ)*p - (r : ℂ)*q‖ := by
    rw [← abs_of_pos h,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,Complex.ofReal_mul]
    congr 1
    have er : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have es : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp
  have h₂ : (r*s) * (x/r+y/s) = s*x+r*y := by
    field_simp
  rw [← mul_le_mul_iff_right₀ h,h₁,h₂]

theorem square_flip {a b c d p w r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 ≤ a*b) (hy : 0 ≤ c*d) (hp : 0 ≤ p)
    (he : p^2 - s^2*a*b - r^2*c*d = r*s*(w-a*b-c*d)) :
    p ≤ s*Real.sqrt (a*b) + r*Real.sqrt (c*d) ↔
      w ≤ (Real.sqrt (a*b)+Real.sqrt (c*d))^2 := by
  have hi : p^2 - (s*Real.sqrt (a*b) + r*Real.sqrt (c*d))^2 =
      r*s*(w-(Real.sqrt (a*b)+Real.sqrt (c*d))^2) := by
    rw [sub_sub,sub_eq_iff_eq_add] at he
    rw [he,add_sq,add_sq,mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
    ring
  rw [← sq_le_sq₀ hp (by positivity),← sub_nonpos,hi,
    mul_sub,sub_nonpos,mul_le_mul_iff_right₀ (mul_pos hr hs)]

theorem disk_iff_test {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hr : 0 < B C) (hs : 0 < D₀ C) : diskTest C ↔ Test C := by
  have h := hp.isHermitian
  rw [diskTest,disk_scale _ _ _ _ hr hs,test_iff h hd]
  have hu : 0 ≤ d₁ C * d₂ C := by
    rw [← minor0 h hd,← minor1 h hd]
    exact mul_nonneg (minor_nonneg hp _) (minor_nonneg hp _)
  have hv : 0 ≤ d₃ C * d₄ C := by
    rw [← minor2 h hd,← minor3 h hd]
    exact mul_nonneg (minor_nonneg hp _) (minor_nonneg hp _)
  exact square_flip hr hs hu hv (norm_nonneg _) (eliminate C)


theorem minor_bounds {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) :
    0 ≤ d₁ C ∧ 0 ≤ d₂ C ∧ 0 ≤ d₃ C ∧ 0 ≤ d₄ C := by
  have hh := hp.isHermitian
  rw [← minor0 hh hd,← minor1 hh hd,← minor2 hh hd,← minor3 hh hd]
  exact ⟨minor_nonneg hp _,minor_nonneg hp _,minor_nonneg hp _,minor_nonneg hp _⟩

theorem norm_vanish {z : ℂ} (hn : ‖z‖ ^ 2 ≤ 0) : z = 0 :=
  norm_eq_zero.mp (by nlinarith [norm_nonneg z])

theorem edge_test {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (he : B C = 0 ∨ D₀ C = 0) : Test C := by
  obtain ⟨hu,hv,hw,hx⟩ := minor_bounds hp hd
  rw [test_iff hp.isHermitian hd,link_sq]
  rcases he with he|he
  · have hg : g C = 0 := norm_vanish (by simpa [d₁,he] using hu)
    have hh : h C = 0 := norm_vanish (by simpa [d₂,he] using hv)
    have hz : d₁ C = 0 := by simp [d₁,he,hg]
    rw [hz,zero_mul,Real.sqrt_zero,zero_add,Real.sq_sqrt (mul_nonneg hw hx),he,hg,hh,
      zero_mul,zero_sub,norm_neg,norm_mul,norm_zero]
    unfold d₃ d₄
    exact le_of_eq (by ring)
  · have hk : k C = 0 := norm_vanish (by simpa [d₃,he] using hw)
    have hl : l C = 0 := norm_vanish (by simpa [d₄,he] using hx)
    have hz : d₃ C = 0 := by simp [d₃,he,hk]
    rw [hz,zero_mul,Real.sqrt_zero,add_zero,Real.sq_sqrt (mul_nonneg hu hv),he,hk,hl,
      zero_mul,sub_zero,norm_mul,norm_zero]
    unfold d₁ d₂
    exact le_of_eq (by ring)

end CutTorus
