import CutFour.Visibility
import CutFour.Sic

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutSic (H M rad H_hermitian H_hollow H_ne_zero M_diag M_psd)

def linearScore (W : Out) : Out →ₗ[ℝ] ℝ where
  toFun X := (W * X).trace.re
  map_add' X Y := by rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' a X := by
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re]
    rfl

theorem atom_max (W : Out) :
    ∃ X ∈ ordinaryAtoms 4, ∀ Y ∈ cut, linearScore W Y ≤ linearScore W X := by
  have hn : (ordinaryAtoms 4).Nonempty :=
    ⟨atom (fun _ => 1),fun _ => 1,fun _ => norm_one, rfl⟩
  obtain ⟨X,hx,hm⟩ := (ordinaryAtoms_compact 4).exists_isMaxOn hn
    (LinearMap.continuous_of_finiteDimensional (linearScore W)).continuousOn
  refine ⟨X,hx,?_⟩
  have hv : Convex ℝ {Y | linearScore W Y ≤ linearScore W X} := by
    intro A ha B hb a b ha' hb' h
    change linearScore W (a • A+b • B) ≤ linearScore W X
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    calc
      _ ≤ a*linearScore W X+b*linearScore W X :=
        add_le_add (mul_le_mul_of_nonneg_left ha ha') (mul_le_mul_of_nonneg_left hb hb')
      _ = _ := by rw [← add_mul,h,one_mul]
  exact fun _ h => convexHull_min (show ordinaryAtoms 4 ⊆ _ from fun _ h' => hm h') hv h

theorem hollow_identity {W : Out} (hw : ∀ i, W i i = 0) : linearScore W 1 = 0 := by
  change (W * 1).trace.re = 0
  simp [Matrix.trace,hw]

theorem hollow_mix {W C : Out} (hw : ∀ i, W i i = 0) (t : ℝ) :
    linearScore W (mix t C) = t * linearScore W C := by
  rw [mix,map_add,map_smul,map_sub,hollow_identity hw,zero_add,sub_zero,smul_eq_mul]

/-- Universal one-sided inequality at a fixed matrix size, on zero-diagonal objectives. -/
def Domination (r : ℝ) : Prop := 0 ≤ r ∧
  ∀ W : Matrix (Fin 4) (Fin 4) ℂ, W.IsHermitian → (∀ i, W i i = 0) →
  ∀ C : Matrix (Fin 4) (Fin 4) ℂ, C.PosSemidef → (∀ i, C i i = 1) →
    ∃ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) ∧
       (W * C).trace.re ≤ r * (W * Matrix.vecMulVec x (star x)).trace.re

theorem domination : Domination (2/Real.sqrt 3) := by
  refine ⟨by positivity,fun W _ hw C hp hd => ?_⟩
  obtain ⟨X,⟨x,hx,rfl⟩,hm⟩ := atom_max W
  have h := hm (mix vis C) (universal hp hd)
  rw [hollow_mix hw] at h
  refine ⟨x,hx,?_⟩
  change linearScore W C ≤ _ * linearScore W _
  rw [show 2/Real.sqrt 3=vis⁻¹ by rw [vis,inv_div]]
  exact (le_inv_mul_iff₀ vis_pos).mpr h

theorem optimal_domination : IsLeast {r : ℝ | Domination r} (2/Real.sqrt 3) := by
  refine ⟨domination,fun r hr => ?_⟩
  obtain ⟨x,hx,h⟩ := hr.2 H H_hermitian H_hollow (M rad) M_psd (M_diag _)
  change CutSic.score (M rad) ≤ r * CutSic.score (CutSic.atom x) at h
  have hs := h.trans (mul_le_mul_of_nonneg_left (CutSic.phase_bound x hx) hr.1)
  rw [CutSic.score_M] at hs
  rw [show 2/Real.sqrt 3=2*rad by unfold rad;ring]
  linarith

theorem equality_requires_sic {W C : Out} (hw : ∀ i, W i i = 0)
    (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hpos : 0 < (W*C).trace.re)
    (h : ∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) →
      (W * Matrix.vecMulVec x (star x)).trace.re ≤ (Real.sqrt 3/2) * (W*C).trace.re) :
    ∃ (π : Equiv.Perm (Fin 4)) (z : Fin 4 → ℂ), (∀ i, ‖z i‖ = 1) ∧
      ∀ i j, C i j = z i * M rad (π i) (π j) * conj (z j) := by
  apply classified hp hd
  intro t ht
  obtain ⟨X,⟨x,hx,rfl⟩,hm⟩ := atom_max W
  have hi := hm (mix t C) ht
  rw [hollow_mix hw] at hi
  exact (mul_le_mul_iff_left₀ hpos).mp (hi.trans (h x hx))

end CutTorus
