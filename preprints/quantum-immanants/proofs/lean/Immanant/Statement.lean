import Mathlib

/-! Proof-free definitions for the literal last word in Problem 5.8.
We test a diagonal input of size 15. Rows and columns of a generalized
submatrix are selected by multisets in their original order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

abbrev W (n : ℕ) := Equiv.Perm (Fin n)

/-- Trace equality on multiplying one adjacent Hecke generator on
either side. The normalized generators have roots v and −1/v. -/
def Cyclic (v : K) (f : W n → K) : Prop :=
  ∀ (s t : Fin n), s.val + 1 = t.val → ∀ w : W n,
    f (Equiv.swap s t * w) + (if w.symm s > w.symm t then (v-v⁻¹)*f w else 0) =
    f (w * Equiv.swap s t) + (if w s > w t then (v-v⁻¹)*f w else 0)

def invs (w : W n) :=
  ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ w p.1 > w p.2).card

def quantumDet {A : Type} [CommRing A] (u : A) (B : Matrix (Fin n) (Fin n) A) :=
  ∑ w : W n, (-u)^invs w * ∏ i, B i (w i)

abbrev D (K : Type) [Field K] := MvPolynomial (Fin 15) K

/-- The ordered diagonal x_{ii} consists of independent indeterminates. -/
def alphaN (n : ℕ) (v : K) (k : ℕ) : MvPolynomial (Fin n) K :=
  let u := Polynomial.C (MvPolynomial.C v⁻¹)
  let x : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial (Fin n) K)) :=
    Matrix.diagonal (fun i => 1 + Polynomial.X * Polynomial.C (MvPolynomial.X i))
  (quantumDet u x).coeff k

def alpha (v : K) (k : ℕ) : D K := alphaN 15 v k

/-- λ = (3,3,3,2,2,1,1) has transpose (7,5,3). -/
def jacobi (v : K) : Matrix (Fin 3) (Fin 3) (D K) :=
  Matrix.of fun i j => alpha v (7 - 3*i.val + j.val)

def im {A : Type} [CommRing A] [Algebra K A] (B : Matrix (Fin 3) (Fin 3) A)
    (a b : Fin r → Fin 3) (f : W r → K) :=
  ∑ w : W r, algebraMap K A (f w) * ∏ i, B (a i) (b (w i))

def admissible {A : Type} [CommRing A] [Algebra K A] (v : K)
    (B : Matrix (Fin 3) (Fin 3) A) : Set A :=
  {g | ∃ (r : ℕ) (a b : Fin r → Fin 3) (f : W r → K),
    Monotone a ∧ Monotone b ∧ Cyclic v f ∧ g = im B a b f}

def Literal : Prop :=
  ∀ (K : Type) [Field K] (v : K), v ≠ 0 → v^2 ≠ 1 →
    (jacobi v).det ∉ Submodule.span K (admissible v (jacobi v))
end Immanant
