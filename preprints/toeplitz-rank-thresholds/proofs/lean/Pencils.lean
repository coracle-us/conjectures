import Pencils.Positivstellensatz
import Pencils.Separation
import Pencils.Endpoint
import Pencils.Exact
import Pencils.Threshold
import Pencils.ToeplitzDistinct

/-!
Pencils.toeplitz_threshold is the general theorem. The expanded statement adds
independence of the phase evaluation vectors and distinctness of the points.
-/
open scoped ComplexOrder ComplexConjugate
namespace Pencils

theorem vandermonde_below_threshold {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (T : Matrix (Grid m) (Grid m) ℂ)
    (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hr : Below m T.rank) :
    ∃ (a : Fin T.rank → ℝ) (ζ : Fin T.rank → ι → ℂ),
      (∀ t, 0 < a t) ∧ (∀ t i, ‖ζ t i‖ = 1) ∧ Function.Injective ζ ∧
      LinearIndependent ℂ (fun t ↦ evalPhase m (ζ t)) ∧
      ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y) :=
  (toeplitz_threshold m T hm hp ht hr).distinct

end Pencils
