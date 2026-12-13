import CutFour.PolygonCriterion
import CutFour.PolygonSectors

/-! # What a disconnected fiber forces

For lengths a ≤ b ≤ c ≤ d the connected regime is b − a ≤ d − c.
In the other regime the shorter pair has a unique shortest edge and its
entire annulus is strictly inside the annulus of the longer pair.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

theorem fiber_preconnected (p : Vec)
    (h : low (left (order p) p) ≤ low (right (order p) p)) : IsPreconnected (fiber p) := by
  rcases (fiber p).eq_empty_or_nonempty with he | hn
  · rw [he]
    exact isPreconnected_empty
  rw [fiber_image (order p)]
  exact (quad_preconnected h (high_order p) (enough_room p (polygon_necessary p hn))).image _
    (continuous_join _).continuousOn

theorem strict_low (p : Vec) (h : ¬ IsPreconnected (fiber p)) :
    low (right (order p) p) < low (left (order p) p) :=
  lt_of_not_ge (fun hle ↦ h (fiber_preconnected p hle))

theorem unique_shortest (p : Vec) (h : ¬ IsPreconnected (fiber p)) (i : Fin 4)
    (hi : i ≠ order p 0) : ‖p (order p 0)‖ < ‖p i‖ := by
  have hl := strict_low p h
  rw [right_low, left_low] at hl
  have h₀ : ‖p (order p 0)‖ < ‖p (order p 1)‖ := by
    linarith [sorted p (show (2 : Fin 4) ≤ 3 from by decide)]
  obtain ⟨j,rfl⟩ := (order p).surjective i
  have hj : j ≠ 0 := fun e ↦ hi (congrArg (order p) e)
  exact h₀.trans_le (sorted _ (by omega))

theorem strict_high (p : Vec) (h : ¬ IsPreconnected (fiber p)) :
    high (left (order p) p) < high (right (order p) p) := by
  simp only [high,left,right,norm_neg,Complex.norm_conj]
  have hs := unique_shortest p h (order p 2) ((order p).injective.ne (by decide))
  exact add_lt_add_of_lt_of_le hs (sorted _ (by decide))

theorem strict_nonzero (p : Vec) (h : ¬ IsPreconnected (fiber p)) :
    (right (order p) p).1 ≠ 0 ∧ (right (order p) p).2 ≠ 0 := by
  have hz (i : Fin 4) (hi : i ≠ 0) : p (order p i) ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt
      (unique_shortest p h _ ((order p).injective.ne hi)))
  simp [right,hz 2 (by decide),hz 3 (by decide)]

/-- A weakly oriented completion with the first two phases fixed. -/
def choice (e : Perm) (u : Pair) (s : Bool) (p y : Vec) : Prop :=
  (split e y).1 = u ∧ oriented (right e p) s (split e y).2

theorem choice_exists (e : Perm) {u : Pair} (hu : u ∈ circles) (s : Bool) (p : Vec)
    (hlo : low (right e p) ≤ low (left e p)) (hhi : high (left e p) ≤ high (right e p)) :
    ∃ y ∈ fiber p, choice e u s p y := by
  have hb := bounds (left e p) hu
  obtain ⟨v,hv,he,hs⟩ := oriented_exists (right e p) s (total (left e p) u)
    (hlo.trans hb.1) (hb.2.trans hhi)
  refine ⟨join e (u,v), ?_, ?_⟩
  · rw [← split_closed e, split_join]
    exact ⟨⟨hu,hv⟩,he.symm⟩
  · rw [choice, split_join]
    exact ⟨rfl,hs⟩

theorem choice_unique {p y z : Vec} {u : Pair} {s : Bool}
    (h : ¬ IsPreconnected (fiber p))
    (hy : y ∈ fiber p) (hcy : choice (order p) u s p y)
    (hz : z ∈ fiber p) (hcz : choice (order p) u s p z) : y = z := by
  let e := order p
  let t := total (left e p) u
  have hy' := (split_closed e _ _).mpr hy
  have hz' := (split_closed e _ _).mpr hz
  have hu : u ∈ circles := hcy.1 ▸ hy'.1.1
  have ht : t ≠ 0 := by
    have h₀ : 0 ≤ low (right e p) := abs_nonneg _
    exact norm_pos_iff.mp ((h₀.trans_lt (strict_low p h)).trans_le (bounds (left e p) hu).1)
  have ha : (split e y).2 ∈ triangle (right e p) s t :=
    ⟨hy'.1.2,hy'.2.symm.trans (congrArg (total (left e p)) hcy.1),hcy.2⟩
  have hb : (split e z).2 ∈ triangle (right e p) s t :=
    ⟨hz'.1.2,hz'.2.symm.trans (congrArg (total (left e p)) hcz.1),hcz.2⟩
  have he : split e y = split e z := Prod.ext (hcy.1.trans hcz.1.symm)
    (phases_unique ht (strict_nonzero p h).1 (strict_nonzero p h).2 ha hb)
  exact (join_split e y).symm.trans ((congrArg (join e) he).trans (join_split e z))

end
end CutPolygon
