import CutFour.Hollow

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutSic (H M rad)

theorem phase_score_pos {W : Out} (hg : W.IsHermitian)
    (hw : ∀ i, W i i = 0) (hne : W ≠ 0) :
    ∃ x : Vec, UnitPhase x ∧ 0 < (W * atom x).trace.re := by
  obtain ⟨t,ht,hp,_⟩ := perturb_interval hg hne
  have hd (i : Fin 4) : (1 + t • W) i i = 1 := by simp [hw]
  have hu : mix vis (1 + t • W) ∈ cut := universal hp hd
  obtain ⟨X,⟨x,hx,rfl⟩,hm⟩ := atom_max W
  refine ⟨x,hx,lt_of_lt_of_le ?_ (hm _ hu)⟩
  rw [hollow_mix hw,map_add,hollow_identity hw,zero_add,map_smul,smul_eq_mul]
  apply mul_pos vis_pos (mul_pos ht _)
  have hi := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self W).trace_nonneg
  change 0 < (W * W).trace.re
  rw [← show Wᴴ * W = W * W by rw [hg.eq]]
  exact hi.1.lt_of_ne (fun he => hne
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext he.symm hi.2.symm)))

def SharpPair (G C : Out) : Prop :=
  ∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) →
    (G * Matrix.vecMulVec x (star x)).trace.re ≤ (Real.sqrt 3 / 2) * (G * C).trace.re

def TetrahedralPair (G C : Out) : Prop :=
    ∃ (π : Equiv.Perm (Fin 4)) (z : Fin 4 → ℂ) (t : ℝ), (∀ i, ‖z i‖ = 1) ∧ 0 < t ∧
      (∀ i j, C i j = z i * M rad (π i) (π j) * conj (z j)) ∧
      ∀ i j, G i j = t • (z i * H (π i) (π j) * conj (z j))

/-- For nonzero hollow directions and arbitrary correlations, equality is
equivalent to a single simultaneous tetrahedral orbit, with positive scale. -/
theorem sharp_pair_iff {G C : Out} (hg : G.IsHermitian) (hw : ∀ i, G i i = 0)
    (hne : G ≠ 0) (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) :
    SharpPair G C ↔ TetrahedralPair G C := by
  constructor
  · intro hs
    obtain ⟨x,hx,hpos⟩ := phase_score_pos hg hw hne
    have ha : 0 < (G*C).trace.re := pos_of_mul_pos_right
      (hpos.trans_le (hs x hx)) vis_pos.le
    obtain ⟨π,z,hz,he⟩ := equality_requires_sic hw hp hd ha hs
    obtain ⟨t,ht,ht'⟩ := (CutSic.sharp_direction_iff hg hw hne π z hz he).mp hs
    exact ⟨π,z,t,hz,ht,he,ht'⟩
  · rintro ⟨π,z,t,hz,ht,he,ht'⟩
    exact (CutSic.sharp_direction_iff hg hw hne π z hz he).mpr ⟨t,ht,ht'⟩

end CutTorus
