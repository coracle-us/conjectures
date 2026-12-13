import CutFour.Test

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


def chord (a b c : ℂ) : ℂ := 1 + 8 * a * b * conj c

theorem chord_sq {a b c : ℂ} (ha : ‖a‖ = 1/2) (hb : ‖b‖ = 1/2) (hc : ‖c‖ = 1/2) :
    (1-‖c‖^2)*(1-‖b‖^2) - ‖a-c*conj b‖^2 = ‖chord a b c‖^2/8 := by
  rw [chord,Complex.sq_norm (a-_),Complex.sq_norm (1+_),Complex.normSq_sub,
    Complex.normSq_add,one_mul,Complex.conj_re]
  simp only [Complex.normSq_eq_norm_sq,norm_one,Complex.norm_conj,ha,hb,hc,
    map_mul,Complex.conj_conj]
  have hn : ‖(8:ℂ)‖ = 8 := by norm_num
  rw [hn,show (8:ℂ)*a*b*conj c = 8 * (a*(conj c * b)) by ring]
  rw [Complex.mul_re (8:ℂ),show (8:ℂ).re = 8 by norm_num,show (8:ℂ).im = 0 by norm_num]
  ring

def L₁ (C : Out) := chord (C 1 2) (C 2 3) (C 1 3)
def L₂ (C : Out) := chord (C 0 3) (conj (C 0 2)) (C 2 3)
def L₃ (C : Out) := chord (C 0 3) (conj (C 0 1)) (C 1 3)
def L₄ (C : Out) := chord (C 1 2) (C 0 1) (C 0 2)

def Corner (C : Out) := ∀ i j, i < j → ‖C i j‖ = 1/2

theorem corner_minors {C : Out} (hC : Corner C) :
    d₁ C = ‖L₁ C‖^2/8 ∧ d₂ C = ‖L₂ C‖^2/8 ∧
    d₃ C = ‖L₃ C‖^2/8 ∧ d₄ C = ‖L₄ C‖^2/8 := by
  have ha := hC 0 1 (by decide)
  have hb := hC 0 2 (by decide)
  have hc := hC 0 3 (by decide)
  have hd := hC 1 2 (by decide)
  have he := hC 1 3 (by decide)
  have hf := hC 2 3 (by decide)
  refine ⟨chord_sq hd hf he,?_,?_,?_⟩
  · simpa only [d₂,B,E,h,L₂,Complex.norm_conj,Complex.conj_conj] using
      chord_sq hc ((Complex.norm_conj _).trans hb) hf
  · simpa only [d₃,A,D₀,k,L₃,Complex.norm_conj,Complex.conj_conj] using
      chord_sq hc ((Complex.norm_conj _).trans ha) he
  · rw [d₄,mul_comm (D₀ C),l,mul_comm (conj (C 0 1))]
    exact chord_sq hd ha hb

theorem corner_link {C : Out} (hC : Corner C) :
    (8:ℂ) * link C = L₁ C * L₂ C - L₃ C * L₄ C := by
  have h : C 2 3 * conj (C 2 3) = C 0 1 * conj (C 0 1) := by
    rw [← sq_abs,← sq_abs,hC 2 3 (by decide),hC 0 1 (by decide)]
  unfold link L₁ L₂ L₃ L₄ chord
  linear_combination (-8-64*(C 1 2)*(C 0 3)*conj (C 1 3)*conj (C 0 2)) * h

theorem corner_estimate {C : Out} (hC : Corner C) :
    ‖link C‖ ≤ Real.sqrt (d₁ C*d₂ C) + Real.sqrt (d₃ C*d₄ C) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := corner_minors hC
  have hs (x y : ℂ) : Real.sqrt (‖x‖^2/8 * (‖y‖^2/8)) = ‖x*y‖/8 := by
    rw [← Real.sqrt_sq (div_nonneg (norm_nonneg (x*y)) (by norm_num : (0:ℝ) ≤ 8))]
    rw [norm_mul]
    congr 1
    ring
  rw [h₁,h₂,h₃,h₄,hs,hs,← add_div,le_div_iff₀ (by norm_num : (0:ℝ) < 8),
      mul_comm,← show ‖(8:ℂ)‖ = 8 by norm_num,← norm_mul,corner_link hC]
  exact norm_sub_le _ _

end CutTorus
