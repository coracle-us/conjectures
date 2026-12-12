import PowerAddition
import PowerEstimate
import QuadraticEstimate
import Mathlib.Geometry.Convex.Cone.Pointed

/-! # Linear readings and conic hulls -/
noncomputable section
open Finset
namespace WBBoundary

structure Readings (X : Type*) [AddCommGroup X] [Module ℝ X] where
  mass : X →ₗ[ℝ] ℝ
  R : X →ₗ[ℝ] ℝ
  K : X →ₗ[ℝ] ℝ

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {A : Set X} {z : X}
variable {α E Y : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {r k a : ℕ} {C H : ℝ}

namespace Readings

def cone (L : Readings X) (a : ℕ) (D : ℝ) : PointedCone ℝ X where
  carrier := {z | Power a (D * L.mass z) (L.R z) (L.K z)}
  zero_mem' := by simpa using Power.zero a
  add_mem' := by
    intro u v hu hv
    rw [Set.mem_ofPred_eq, map_add, map_add, map_add, mul_add]
    exact Power.add hu hv
  smul_mem' := by
    rintro ⟨s,hs⟩ u hu
    change Power a (D * L.mass (s • u)) (L.R (s • u)) (L.K (s • u))
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm]
    exact Power.scale_by hu hs

theorem hull (L : Readings X) {d : ℝ}
    (h : ∀ u ∈ A, Power a (d * L.mass u) (L.R u) (L.K u))
    (hz : z ∈ PointedCone.hull ℝ A) : Power a (d * L.mass z) (L.R z) (L.K z) := by
  have hp : PointedCone.hull ℝ A ≤ L.cone a d := Submodule.span_le.mpr (fun _ hu => h _ hu)
  exact hp hz

/-- Data on the generating projectors of a test. The singleton set can
vary with the projector. -/
def Generated (L : Readings X) (c : Circuits α r C) (k : ℕ) (H : ℝ)
    (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : Set X) : Prop :=
  ∀ u ∈ A, ∃ (U : Finset α) (x : α → E) (y : α → Y) (h : ℝ),
    U.card = k ∧ Nonempty (Outputs U x y h) ∧ h^2 = H * L.mass u ∧
    L.R u = signal y ∧ L.K u = defect c y

variable {L : Readings X} {c : Circuits α r C}

theorem Generated.power (g : L.Generated c (r+a) H E Y A) (hn : r+a < Fintype.card α)
    (hz : z ∈ PointedCone.hull ℝ A) :
    Power a (D (Fintype.card α) r a C H * L.mass z) (L.R z) (L.K z) := by
  apply L.hull _ hz
  intro u hu
  obtain ⟨U,x,y,h,hU,⟨o⟩,he,hr,hk⟩ := g u hu
  have hscale : D (Fintype.card α) r a C H * L.mass u =
      D (Fintype.card α) r a C (h^2) := by unfold D; rw [he]; ring
  rw [hscale, hr, hk]
  refine ⟨?_, signal_nonneg _, defect_nonneg _ _, o.power c hU hn⟩
  unfold D
  rw [pow_mul]
  positivity

theorem Generated.quadratic (g : L.Generated c (r+1) H E Y A) (hn : r+1 < Fintype.card α)
    (hz : z ∈ PointedCone.hull ℝ A) :
    Power 1 (B (Fintype.card α) r C H * L.mass z) (L.R z) (L.K z) := by
  apply L.hull _ hz
  intro u hu
  obtain ⟨U,x,y,h,hU,⟨o⟩,he,hr,hk⟩ := g u hu
  have hscale : B (Fintype.card α) r C H * L.mass u =
      B (Fintype.card α) r C (h^2) := by unfold B; rw [he]; ring
  rw [hscale, hr, hk]
  refine ⟨?_, signal_nonneg _, defect_nonneg _ _, ?_⟩
  · unfold B; positivity
  simpa using o.quadratic c hU hn

end Readings
end WBBoundary
