import BoundedProducts

/-!
# Compactness of the pure product families

The bounded parameter set is compact. The block-dependence equations
and the trace constraint are closed conditions, and the projector
depends continuously on the parameters.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} {d : α → ℕ} {P : Setoid α}

theorem box_compact (d : α → ℕ) (P : Setoid α) : IsCompact (box d P) := by
  have hc : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) 1
  exact hc.prod (isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => hc)))

theorem continuous_factor (b : Quotient P) (w : Word d) :
    Continuous (fun p : Params d P => p.2 b w) :=
  (continuous_apply w).comp ((continuous_apply b).comp continuous_snd)

theorem local_closed (d : α → ℕ) (P : Setoid α) : IsClosed (localParams d P) := by
  simp only [localParams, Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_eq (continuous_factor b u) (continuous_factor b v)

variable [Fintype α]

theorem continuous_evaluate (d : α → ℕ) (P : Setoid α) :
    Continuous (evaluate (d := d) (P := P)) := by
  classical
  exact continuous_pi fun w => continuous_fst.mul
    (continuous_finsetProd _ fun b _ => continuous_factor b w)

theorem continuous_product (d : α → ℕ) (P : Setoid α) :
    Continuous (fun p : Params d P => projector (evaluate p)) :=
  (continuous_evaluate d P).matrix_vecMulVec (continuous_evaluate d P).star

variable [DecidableEq α] [Nonempty α]

theorem pure_compact (d : α → ℕ) (P : Setoid α) : IsCompact (pure d P) := by
  let s := box d P ∩ localParams d P ∩ {p : Params d P | (projector (evaluate p)).trace = 1}
  have hc : IsCompact s := ((box_compact d P).inter_right (local_closed d P)).inter_right
    (isClosed_eq (continuous_product d P).matrix_trace continuous_const)
  have he : pure d P = (fun p : Params d P => projector (evaluate p)) '' s := by
    ext B
    constructor
    · rintro ⟨x, hx, ht, rfl⟩
      obtain ⟨p, hp, rfl⟩ := bounded_products hx ht
      exact ⟨p, ⟨hp, ht⟩, rfl⟩
    · rintro ⟨p, ⟨⟨_, hp⟩, ht⟩, rfl⟩
      exact ⟨_, evaluate_product hp, ht, rfl⟩
  rw [he]
  exact hc.image (continuous_product d P)

theorem generators_compact (d : α → ℕ) (L : Ideal α) :
    IsCompact (generators (pure d) L) := by
  have he : generators (pure d) L = ⋃ P ∈ L.val, pure d P := by
    ext B
    simp [generators]
  rw [he]
  exact (Set.toFinite _).isCompact_biUnion fun P _ => pure_compact d P

end
end PartitionClasses.Labels
