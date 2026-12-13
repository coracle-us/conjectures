import Pencils.SharpCriterion
import Pencils.SharpInterpolation

/-! Concrete product-indexed matrix statements for sharpness. -/

noncomputable section
namespace Pencils.Sharp

abbrev PairIndex (a b : ℕ) := Axis a (Fin (b + 1))
abbrev TripleIndex (a : ℕ) := Axis a (Fin 2 × Fin 2)

abbrev PairMatrix (a b : ℕ) := Matrix (PairIndex a b) (PairIndex a b) ℝ
abbrev TripleMatrix (a : ℕ) := Matrix (TripleIndex a) (TripleIndex a) ℝ

/-- Invariance under all decompositions of a fixed sum of two grid points. -/
def PairHankel {a b : ℕ} (M : PairMatrix a b) : Prop :=
  ∀ s t u v, s.1.val + t.1.val = u.1.val + v.1.val →
    s.2.val + t.2.val = u.2.val + v.2.val → M s t = M u v

def TripleHankel {a : ℕ} (M : TripleMatrix a) : Prop :=
  ∀ s t u v, s.1.val + t.1.val = u.1.val + v.1.val →
    s.2.1.val + t.2.1.val = u.2.1.val + v.2.1.val →
    s.2.2.val + t.2.2.val = u.2.2.val + v.2.2.val → M s t = M u v

/-- Arbitrarily many positive weighted binary evaluation projectors. Only
the first pair is required to be nonzero, so zero residual terms are allowed. -/
def PairSum {a b : ℕ} (M : PairMatrix a b) : Prop :=
  ∃ (n : ℕ) (d u v w z : Fin n → ℝ),
    (∀ t, 0 < d t) ∧ (∀ t, u t ≠ 0 ∨ v t ≠ 0) ∧
    ∀ s q, M s q = ∑ t, d t *
      (binary a (u t) (v t) s.1 * binary b (w t) (z t) s.2) *
      (binary a (u t) (v t) q.1 * binary b (w t) (z t) q.2)

/-- The two degree-one factors are arbitrary vectors on Fin 2. -/
def TripleSum {a : ℕ} (M : TripleMatrix a) : Prop :=
  ∃ (n : ℕ) (d u v : Fin n → ℝ) (w z : Fin n → Fin 2 → ℝ),
    (∀ t, 0 < d t) ∧ (∀ t, u t ≠ 0 ∨ v t ≠ 0) ∧
    ∀ s q, M s q = ∑ t, d t *
      (binary a (u t) (v t) s.1 * (w t s.2.1 * z t s.2.2)) *
      (binary a (u t) (v t) q.1 * (w t q.2.1 * z t q.2.2))

/-- A convenient explicit supply of distinct real nodes. -/
def nodes (r : ℕ) (l : Fin r) : ℝ := l.val

theorem nodes_injective (r : ℕ) : Function.Injective (nodes r) := by
  intro i j h
  unfold nodes at h
  exact Fin.ext (Nat.cast_injective h)

/-- Summing a multiple of a low barycentric moment makes it disappear. -/
theorem cancel_weight {r p : ℕ} {x : Fin r → ℝ} (hx : Function.Injective x)
    (hp : p + 1 < r) (D : ℝ) (f : Fin r → ℝ) :
    (∑ l, (f l + D * (weight x l * x l ^ p))) = ∑ l, f l := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, weight_zero hx hp, mul_zero, add_zero]

end Pencils.Sharp
