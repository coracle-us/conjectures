import CutFour.Noise
import CutFour.Test

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutNoise (lam n lhs shift lam_gt_one lam_sq)
open CutPauli (o)

def gap (a b c d ω α β : ℝ) :=
  (α*a+β*c)*(α*d+β*b) - α*β*(((a+b-c-d)/2)^2+ω^2)

theorem shift_pd {C : Out} (hp : C.PosSemidef) : (shift C).PosDef := by
  rw [shift,add_comm]
  exact (Matrix.PosDef.one.smul (sub_pos.mpr lam_gt_one)).add_posSemidef hp

theorem minor_pos {C : Out} (hp : C.PosDef) (i : Fin 4) :
    0 < CutNoise.minor C i :=
  (Complex.pos_iff.mp (hp.submatrix (e := i.succAbove) Fin.succAbove_right_injective).det_pos).1

theorem shift_o (C : Out) : o (shift C) = o C := by
  simp [o,shift]

set_option maxHeartbeats 600000 in
theorem gap_formula (G : Matrix (Fin 3) (Fin 3) ℝ) (ω α β : ℝ) (ht : α + β = 1)
    (ho : ω^2 = 16*G.det) :
    gap ((lam-1)*(n G-2*G 0 1-2*G 0 2-2*G 1 2))
        ((lam-1)*(n G+2*G 0 1+2*G 0 2-2*G 1 2))
        ((lam-1)*(n G+2*G 0 1-2*G 0 2+2*G 1 2))
        ((lam-1)*(n G-2*G 0 1+2*G 0 2+2*G 1 2))
        ω α β =
    4*(lhs G (α-β) - (1-(α-β)^2)*G.det) := by
  rw [gap, lhs,ho,show β=1-α by linarith]
  ring

def weighted (C : Out) (α β : ℝ) :=
  gap (CutNoise.minor C 0) (CutNoise.minor C 1) (CutNoise.minor C 2)
    (CutNoise.minor C 3) (o C) α β

def equi (C : Out) : Prop :=
  ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3

theorem weighted_shift {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hr : C.rank ≤ 2) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (ht : α + β = 1) :
    0 ≤ weighted (shift C) α β ∧ (weighted (shift C) α β = 0 → equi C) := by
  obtain ⟨G,hG,htr,ho,h₀,h₁,h₂,h₃,he⟩ := CutNoise.contrasts hp hd hr
  rw [weighted,h₀,h₁,h₂,h₃,shift_o, gap_formula G _ _ _ ht ho]
  have hi : α-β ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨hn,hz⟩ := CutNoise.radius hG htr hi
  exact ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr hn), fun h =>
    he ((hz.mp (by linarith only [h])).1)⟩

theorem low_test {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hr : C.rank ≤ 2) : Test (shift C) := by
  have h := minor_pos (shift_pd hp)
  exact check_of_angles (h _) (h _) (h _) (h _) fun _ _ ha hb ht =>
    sub_nonneg.mp (weighted_shift hp hd hr ha hb ht).1

end CutTorus
