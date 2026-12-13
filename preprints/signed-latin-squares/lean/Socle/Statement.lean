import Mathlib
set_option autoImplicit false
noncomputable section
namespace Socle
open Matrix
universe u
variable {m n : ℕ} {R : Type u} [CommRing R]

def kills (k : ℕ) (Y : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (a : Fin (k+1) → Fin m) (b : Fin (k+1) → Fin n), (Y.submatrix a b).det = 0

def entries (Y : Matrix (Fin m) (Fin n) R) (Q : ℕ) : Ideal R :=
  Ideal.span (Set.range (fun x : Fin m × Fin n => Y x.1 x.2 ^ Q))

def limit (m k Q h : ℕ) : ℕ := m*k*(Q-1)+Q*h

def Containment : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p]
    (m n k e h : ℕ) (Y : Matrix (Fin m) (Fin n) R), n ≤ m → kills k Y →
    entries Y 1 ^ (limit m k (p^e) h + 1) ≤ entries Y (p^e) ^ (h+1)

namespace Generic
open MvPolynomial

abbrev S (R : Type u) [CommRing R] (m n : ℕ) := MvPolynomial (Fin m × Fin n) R

def matrix (R : Type u) [CommRing R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) (S R m n) := of (fun i j => X (i,j))

def minors (R : Type u) [CommRing R] (m n k : ℕ) : Ideal (S R m n) :=
  Ideal.span (Set.range (fun x : (Fin (k+1) → Fin m) × (Fin (k+1) → Fin n) =>
    ((matrix R m n).submatrix x.1 x.2).det))

/-- The preimage of the containment in the generic determinantal ring. -/
def Included (R : Type u) [CommRing R] (m n k Q h D : ℕ) : Prop :=
  entries (matrix R m n) 1 ^ D ≤ minors R m n k ⊔ entries (matrix R m n) Q ^ (h+1)

def Sharp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [Nontrivial R] [CharP R p]
    (m n k e h D : ℕ), n ≤ m → k ≤ n → (0 < k ∨ h = 0) →
    (Included R m n k (p^e) h D ↔ limit m k (p^e) h < D)

def Last (R : Type u) [CommRing R] (m n k Q : ℕ) : ℕ :=
  sSup {D : ℕ | ¬ Included R m n k Q 0 D}

def DiagonalThreshold : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [Nontrivial R] [CharP R p]
    (m n k : ℕ), n ≤ m → k ≤ n →
    (∀ e : ℕ, Last R m n k (p^e) = m*k*(p^e-1)) ∧
    Filter.Tendsto (fun e : ℕ => (Last R m n k (p^e) : ℝ) / (p : ℝ)^e)
      Filter.atTop (nhds ((m:ℝ)*k))

end Generic
end Socle
