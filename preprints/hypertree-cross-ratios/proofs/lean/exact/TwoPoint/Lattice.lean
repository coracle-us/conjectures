import Hypertree

/-! Integer lifts of twice one label and of differences of labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


variable {I T : Type} [LinearOrder I] {f : T → Triple I}

def atom (e : Edge f) : Edge f → ℤ := by
  classical
  exact Pi.single e 1

def unit (i : I) : I → ℤ := Pi.single i 1

variable [Fintype I]

theorem atom_incidence (e : Edge f) : incidence (atom e) = unit e.left + unit e.right := by
  classical
  ext i
  change (∑ t : Edge f, t.incident i (atom e t)) = _
  rw [Finset.sum_eq_single e]
  · simp [atom, Edge.incident, unit, Pi.single_apply]
  · intro t _ h
    simp [atom, Edge.incident, h]
  · simp

def Liftable (f : T → Triple I) (z : I → ℤ) : Prop :=
  ∃ u : Edge f → ℤ, incidence u = z

theorem Liftable.adjacent {i j : I} (h : i ≠ j) (t : T)
    (hi : i ∈ (f t).vertices) (hj : j ∈ (f t).vertices) :
    Liftable f (unit i + unit j) := by
  rcases lt_or_gt_of_ne h with hij | hji
  · let e : Edge f := ⟨i, j, hij, t, hi, hj⟩
    exact ⟨atom e, atom_incidence e⟩
  · let e : Edge f := ⟨j, i, hji, t, hj, hi⟩
    exact ⟨atom e, (atom_incidence e).trans (add_comm _ _)⟩

theorem Liftable.triangle {i j k : I}
    (p : Liftable f (unit i + unit j)) (q : Liftable f (unit i + unit k))
    (r : Liftable f (unit j + unit k)) : Liftable f (unit i + unit i) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  obtain ⟨r, hr⟩ := r
  refine ⟨p + q - r, ?_⟩
  rw [map_sub, map_add, hp, hq, hr]
  ext l
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem Liftable.self (f : T → Triple I) (o : I) : Liftable f (unit o - unit o) :=
  ⟨0, by simp⟩

theorem Liftable.step {o i j : I}
    (center : Liftable f (unit o + unit o)) (path : Liftable f (unit i - unit o))
    (edge : Liftable f (unit i + unit j)) : Liftable f (unit j - unit o) := by
  obtain ⟨p, hp⟩ := center
  obtain ⟨q, hq⟩ := path
  obtain ⟨r, hr⟩ := edge
  refine ⟨r - q - p, ?_⟩
  rw [map_sub, map_sub, hp, hq, hr]
  ext l
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- An integral gauge at the chosen origin. -/
structure Gauge (f : T → Triple I) (o : I) : Prop where
  center : Liftable f (unit o + unit o)
  paths : ∀ i, Liftable f (unit i - unit o)

theorem Gauge.weights {o : I} (h : Gauge f o) :
    ∃ (u : Edge f → ℤ) (v : I → Edge f → ℤ),
      ∀ e : Edge f, incidence (atom e) = incidence (u + (v e.left + v e.right)) := by
  obtain ⟨u, hu⟩ := h.center
  choose v hv using h.paths
  refine ⟨u, v, fun e ↦ ?_⟩
  rw [atom_incidence, map_add, map_add, hu, hv, hv]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end TwoPoint
