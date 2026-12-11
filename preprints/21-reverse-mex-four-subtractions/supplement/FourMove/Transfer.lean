import FourMove.Family
namespace FourMove
namespace Extra

def Early (s : Steps) (g : Nat → Nat) (x : Nat) :=
  IsMex (g x) (fun k => ∃ u, s.Has u ∧ u ≤ x ∧ g (x-u) = k)

theorem edge {s : Steps} {g : Nat → Nat} {x u : Nat} (h : Early s g (x+u))
    (hs : s.Has u) : g x ≠ g (x+u) := by
  intro he
  exact h.1 ⟨u, hs, by omega, by rw [Nat.add_sub_cancel, he]⟩

-- Certify one ordinary period and exactly the newly legal backward edges.
theorem wall_of_seam {s : Steps} {g : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hper : ∀ x, g (x+p) = g x)
    (hfirst : ∀ x, x < p → Early s g x)
    (hwrap : ∀ x u, s.Has u → x < u → g x ≠ g (x+p-u)) :
    Wall s g := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < p
    · exact hfirst x h
    let y := x-p
    have hy : x = y+p := by unfold y; omega
    have ih' := ih y (by omega)
    rw [hy, hper]
    constructor
    · rintro ⟨u, hu, _, he⟩
      by_cases le : u ≤ y
      · rw [show y+p-u = y-u+p by omega, hper] at he
        exact ih'.1 ⟨u, hu, le, he⟩
      · exact hwrap y u hu (by omega) he.symm
    · intro k hk
      obtain ⟨u, hu, le, he⟩ := ih'.2 k hk
      exact ⟨u, hu, by omega, by rw [show y+p-u = y-u+p by omega, hper, he]⟩

theorem rev_mod {s : Steps} {g : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hper : ∀ x, g (x+p) = g x) (x r : Nat) :
    Reverse s g x r ↔ Reverse s g (x%p) r := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < p
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (by omega), ← ih (x-p) (by omega)]
      unfold Reverse
      have hopt : (fun k => ∃ u, s.Has u ∧ g (x+u) = k) =
          (fun k => ∃ u, s.Has u ∧ g (x-p+u) = k) := by
        funext k
        apply propext
        apply exists_congr
        intro u
        rw [show x+u = x-p+u+p by omega, hper]
      rw [hopt]

theorem per_mod {g : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hper : ∀ x, g (x+p) = g x) (x : Nat) : g x = g (x%p) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < p
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (by omega), ← ih (x-p) (by omega)]
      exact (show g x = g (x-p+p) from congrArg g (by omega)).trans (hper _)

theorem full_zero {s : Steps} {g : Nat → Nat} (hr : ∀ x, Reverse s g x (g x)) :
    ∀ x, g x = 0 ↔ Reverse s g x 0 := by
  intro x
  constructor
  · intro h
    exact h ▸ hr x
  · exact fun h => mex_unique (hr x) h

theorem classify_control {m d : Nat} {g : Nat → Nat} (hm : 1 ≤ m)
    (hx : Nat) (same : ∀ j, j ≤ hx → g j = before m j)
    (extra : d ≤ hx → g (hx-d) ≠ g hx) : Early (enlarged m d) g hx := by
  have hf := (triple m hm).2.1 hx
  have h0 := same hx (Nat.le_refl _)
  constructor
  · rintro ⟨u, hu, le, he⟩
    rcases hu with h | h | h | h
    · exact hf.1 ⟨u, Or.inl h, le, by rw [← same (hx-u) (by omega), ← h0]; exact he⟩
    · exact hf.1 ⟨u, Or.inr (Or.inl h), le, by rw [← same (hx-u) (by omega), ← h0]; exact he⟩
    · exact hf.1 ⟨u, Or.inr (Or.inr (Or.inl h)), le,
        by rw [← same (hx-u) (by omega), ← h0]; exact he⟩
    · change u = d at h
      subst u
      exact extra le he
  · intro k hk
    rw [h0] at hk
    obtain ⟨u, hu, le, he⟩ := hf.2 k hk
    refine ⟨u, ?_, le, by rw [same _ (by omega), he]⟩
    simp only [Steps.Has, base] at hu
    simp only [Steps.Has, enlarged]
    omega

theorem reverse_control {m d : Nat} {g : Nat → Nat} (hm : 1 ≤ m)
    (x : Nat) (same : ∀ j, j ≤ x+(4*m+2) → g j = before m j)
    (hw : Wall (enlarged m d) g) : Reverse (enlarged m d) g x (g x) := by
  have hrev := (triple m hm).2.2.2.2 x
  constructor
  · rintro ⟨u, hu, he⟩
    exact edge (x:=x) (u:=u) (hw (x+u)) hu he.symm
  · intro k hk
    rw [same _ (by omega)] at hk
    obtain ⟨u, hu, he⟩ := hrev.2 k hk
    simp only [Steps.Has, base] at hu
    refine ⟨u, ?_, by rw [same _ (by omega), he]⟩
    simp only [Steps.Has, enlarged]
    omega

end Extra
end FourMove
