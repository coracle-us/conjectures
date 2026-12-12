import WhiteBounds
import Simultaneous

/-! # The analytic singleton-boundary estimates -/
noncomputable section
namespace WBBoundary
variable {α E Y : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {V : Submodule ℝ X} {L : Readings X} {S : Set X}
  {u v w A : X} {r a : ℕ} {μ ρ M s C H : ℝ} {c : Circuits α r C}

/-- With controlled approximation modulo an absorbable subspace, the
same singleton count gives both sides of the threshold estimates. -/
theorem generated_sharp
    (g : L.Generated c (r+a) H E Y S) (hn : r+a < Fintype.card α)
    (ha : 0 < a) (hh : 0 < H) (p : Path L u v w μ s)
    (hw : w ∈ interior (PointedCone.hull ℝ S : Set X))
    (hρ : 0 < ρ) (hb : Absorbs (PointedCone.hull ℝ S) u V ρ)
    (hap : Approximation (PointedCone.hull ℝ S) V v A a M) :
    Sharp L (PointedCone.hull ℝ S) u v w μ a := by
  have hC := zero_lt_one.trans_le c.size
  have hr := c.rho_pos (by omega)
  have hd : 0 < D (Fintype.card α) r a C H := by
    unfold D bZero
    positivity
  obtain ⟨l,h,δ,hl,hhi,hδ,hz⟩ := sharp ha hd (fun _ hz => g.power hn hz) p hw hρ hb hap
  exact ⟨l,h,δ,hl,hhi,hδ,fun t ht => (if_neg ha.ne').mpr (hz t ht)⟩

end WBBoundary

#print axioms WBBoundary.Readings.Generated.power
#print axioms WBBoundary.Readings.Generated.quadratic
#print axioms WBBoundary.Readings.Generated.robust_exclusion
#print axioms WBBoundary.Readings.noise_bounds
#print axioms WBBoundary.Power.mass_lower
#print axioms WBBoundary.generated_sharp
#print axioms WBBoundary.Sharp.simultaneous
