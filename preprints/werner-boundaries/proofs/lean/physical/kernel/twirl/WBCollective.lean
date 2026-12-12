import Embed

/-! # Identifying the embedded low-dimensional Werner subspace -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace WBBoundary.Collective
variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
  {X : Operator ι β} {A : Matrix β α ℂ}

theorem recover (ha : Aᴴ * A = 1) (hx : Werner X) {R : Operator ι α}
    (he : readings R = readings X) : liftMap ι A R = X :=
  invariant_eq (invariant _) hx ((lift_read ha R).trans he)

theorem low_iff (ha : Aᴴ * A = 1) (hn : 2 ≤ Fintype.card ι)
    (hd : Fintype.card α = Fintype.card ι - 2) (hx : Werner X) (hh : X.IsHermitian) :
    Y X = 0 ↔ ∃ R : Operator ι α, R.IsHermitian ∧ liftMap ι A R = X := by
  constructor
  · intro hz
    obtain ⟨R,hR,he⟩ := (Kernel.hermitian_iff hd hn hh).mp hz
    exact ⟨R,hR,recover ha hx he⟩
  rintro ⟨R,_,rfl⟩
  rw [lift_Y ha,Kernel.Y_zero (by omega)]

theorem marginal_iff (ha : Aᴴ * A = 1) (hn : 1 ≤ Fintype.card ι)
    (hd : Fintype.card α = Fintype.card ι - 1) (hx : Werner X) (hh : X.IsHermitian) :
    Kernel.anti X = 0 ↔ ∃ R : Operator ι α, R.IsHermitian ∧ liftMap ι A R = X := by
  rw [Kernel.anti_hermitian_iff hd hn hh]
  exact ⟨fun ⟨R,hR,he⟩ => ⟨R,hR,recover ha hx he⟩,
    fun ⟨R,hR,he⟩ => ⟨R,hR,by rw [← he,lift_read ha]⟩⟩

theorem bounded_recovery (ha : Aᴴ * A = 1) (hn : 2 ≤ Fintype.card ι)
    (hd : Fintype.card α = Fintype.card ι - 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : Operator ι β, Werner X → X.IsHermitian → Y X = 0 →
      ∃ R : Operator ι α, R.IsHermitian ∧ liftMap ι A R = X ∧ ‖R‖ ≤ c * ‖X‖ := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨c,hc,h⟩ := Kernel.bounded_lift hd.ge q β
  refine ⟨c,hc,fun X hx hh hz => ?_⟩
  obtain ⟨R,hR,he,hB⟩ := h X hh hz
  exact ⟨R,hR,recover ha hx he,hB⟩

end WBBoundary.Collective
#print axioms WBBoundary.Collective.schur_weyl
#print axioms WBBoundary.Collective.invariant_eq
#print axioms WBBoundary.Collective.in_orbit_hull
#print axioms WBBoundary.Collective.twirl_tested
#print axioms WBBoundary.Collective.lift_tested
#print axioms WBBoundary.Collective.low_iff
#print axioms WBBoundary.Collective.marginal_iff
#print axioms WBBoundary.Collective.bounded_recovery
