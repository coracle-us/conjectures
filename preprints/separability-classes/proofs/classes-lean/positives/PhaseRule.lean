import ColorWords

/-!
# Four-phase selector

A pair of sites and a color determine a difference of indicators.
Averaging the four fourth roots of unity selects precisely the pairs
of words whose differences agree at these two sites.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexConjugate

def bit (p : Bool) : ℤ := if p then 1 else 0

def twist (p q : Bool) (z : ℂ) : ℂ :=
  (if p then z else 1) * conj (if q then z else 1)

def weight (p q r s : Bool) (z : ℂ) := twist p q z * conj (twist r s z)

theorem selector (p q r s : Bool) :
    weight p q r s 1 + weight p q r s (-1) +
      weight p q r s Complex.I + weight p q r s (-Complex.I) =
    if bit p - bit r = bit q - bit s then 4 else 0 := by
  cases p <;> cases q <;> cases r <;> cases s <;>
    norm_num [bit, weight, twist, Complex.I_mul_I]

variable {α : Type} {q : ℕ}

abbrev Key (α : Type) (q : ℕ) := α × α × Fin q

def phase (k : Key α q) (z : ℂ) (w : Color α q) : ℂ :=
  twist (decide (w k.1 = k.2.2)) (decide (w k.2.1 = k.2.2)) z

def delta (a b c : Fin q) : ℤ := bit (decide (b = a)) - bit (decide (c = a))

def agrees (k : Key α q) (u v : Color α q) :=
  delta k.2.2 (u k.1) (v k.1) = delta k.2.2 (u k.2.1) (v k.2.1)

theorem delta_pos {a b c : Fin q} (h : delta a b c = 1) : b = a := by
  by_contra hn
  by_cases hc : c = a <;> norm_num [delta, bit, hn, hc] at h

theorem delta_neg {a b c : Fin q} (h : delta a b c = -1) : c = a := by
  by_contra hn
  by_cases hb : b = a <;> norm_num [delta, bit, hn, hb] at h

theorem agrees_all (u v : Color α q) :
    (∀ k, agrees k u v) ↔ u = v ∨ monoColor u ∧ monoColor v := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    have hu : ∀ j, u j = u i := by
      intro j
      apply delta_pos (c := v j)
      rw [show delta (u i) (u j) (v j) = _ from h (j, i, u i)]
      norm_num [delta, bit, Ne.symm hi]
    have hv : ∀ j, v j = v i := by
      intro j
      apply delta_neg (b := u j)
      rw [show delta (v i) (u j) (v j) = _ from h (j, i, v i)]
      norm_num [delta, bit, hi]
    exact ⟨fun j l => (hu j).trans (hu l).symm, fun j l => (hv j).trans (hv l).symm⟩
  · rintro (rfl | ⟨hu, hv⟩) ⟨i, j, a⟩
    · simp [agrees, delta]
    · exact congrArg₂ (delta a) (hu i j) (hv i j)

end
end PartitionClasses.Labels
