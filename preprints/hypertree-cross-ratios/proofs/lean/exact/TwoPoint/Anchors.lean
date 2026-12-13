import Hypertree

/-! Plücker relations and reconstruction from two bracket rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


variable {I : Type} [LinearOrder I] {T : Type} {f : T → Triple I}
    {U V : Configuration I}

theorem in_triple (h : SameEdges f U V) (t : T) (i j : I)
    (hi : i ∈ (f t).vertices) (hj : j ∈ (f t).vertices) :
    br V i j = br U i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h ⟨i, j, hlt, t, hi, hj⟩).symm
  · simp
  · rw [br_swap V, br_swap U]
    exact congrArg Neg.neg (h ⟨j, i, hgt, t, hj, hi⟩).symm

omit [LinearOrder I] in
theorem plucker (V : Configuration I) (i j k l : I) :
    br V i j * br V k l - br V i k * br V j l + br V i l * br V j k = 0 := by
  unfold br wedge
  ring

omit [LinearOrder I] in
theorem add_of_edges {a b c : I} (hab : a ≠ b)
    (hac : br V a c = br V a b) (hbc : br V b c = -br V a b) (i : I) :
    br V i c = br V i a + br V i b := by
  have he := plucker V i a b c
  rw [hac, hbc] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_right (br_ne V hab)
  linear_combination he

omit [LinearOrder I] in
theorem reconstruct {a b : I} (hab : a ≠ b)
    (ha : br U a = br V a) (hb : br U b = br V b) :
    point U = point V := by
  have hUV : br U a b = br V a b := congrFun ha b
  have hdet := br_ne U hab
  let A := (V.col a).1 * (U.col b).2 - (V.col b).1 * (U.col a).2
  let B := (V.col b).1 * (U.col a).1 - (V.col a).1 * (U.col b).1
  let C := (V.col a).2 * (U.col b).2 - (V.col b).2 * (U.col a).2
  let D := (V.col b).2 * (U.col a).1 - (V.col a).2 * (U.col b).1
  apply point_eq_iff.mpr
  refine ⟨A, B, C, D, fun _ ↦ (br U a b)⁻¹, ?_, fun _ ↦ inv_ne_zero hdet, ?_⟩
  · rw [show A * D - B * C = br U a b * br V a b by unfold A B C D br wedge; ring]
    exact mul_ne_zero hdet (br_ne _ hab)
  · intro i
    apply Prod.ext
    · dsimp only
      rw [eq_inv_mul_iff_mul_eq₀ hdet]
      calc
        _ = (V.col b).1 * br V a i - (V.col a).1 * br V b i := by
          rw [hUV]
          unfold br wedge
          ring
        _ = _ := by rw [← ha, ← hb]; unfold A B br wedge; ring
    · dsimp only
      rw [eq_inv_mul_iff_mul_eq₀ hdet]
      calc
        _ = (V.col b).2 * br V a i - (V.col a).2 * br V b i := by
          rw [hUV]
          unfold br wedge
          ring
        _ = _ := by rw [← ha, ← hb]; unfold C D br wedge; ring

end TwoPoint
