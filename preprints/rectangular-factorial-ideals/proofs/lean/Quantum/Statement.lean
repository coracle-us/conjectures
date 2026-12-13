import Mathlib

/-! Proof-free sheet of the three implications and the integral chain ideal. -/
set_option autoImplicit false
noncomputable section
namespace Rectangular
open Finset Matrix Polynomial

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

def interval (Q : A) (a b : ℕ) :=
  ∏ i ∈ Ico a b, ∑ j ∈ range (i+1), Q^j

def C (Q : A) (r m : ℕ) (z : ℕ → ℕ) :=
  (∏ j ∈ range m, interval Q ((∑ i ∈ range (j+1), z i)+j) (r+j)) *
  (∏ j ∈ range m, interval Q 0 (z j) ^ (m-j))

def J (Q : A) (r m : ℕ) : Ideal A :=
  Ideal.span {t | ∃ z : ℕ → ℕ, (∑ i ∈ range (m+1), z i) = r ∧ t = C Q r m z}

def entryIdeal (G : Matrix ι ι A) := Ideal.span {t | ∃ i j, t = G i j}

def diagonalizable (G : Matrix ι ι A) : Prop :=
  ∃ (U V : (Matrix ι ι A)ˣ) (d : ι → A), U.val * G * V.val = diagonal d

def hypotheses (Q : A) (r m : ℕ) (G H : Matrix ι ι A) : Prop :=
  entryIdeal G = J Q r m ∧ entryIdeal H ≤ J Q m r ∧
  ∃ U V : (Matrix ι ι A)ˣ,
    G * U.val * H * V.val = (∏ i ∈ range r, interval Q i (m+i)) • (1 : Matrix ι ι A)

def Global : Prop :=
  ∀ (r m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (G H : Matrix ι ι (LaurentPolynomial ℤ)),
    3 ≤ r → r ≤ m → hypotheses (LaurentPolynomial.T 1) r m G H →
    ¬diagonalizable G ∧ ¬diagonalizable H

/-- Our polynomial variable is −Q. -/
def P (p : ℕ) : Ideal ℤ[X] :=
  RingHom.ker (eval₂RingHom (Int.castRingHom (ZMod p)) 1)

def Local : Prop :=
  ∀ (p r m : ℕ) [Fact p.Prime] [ (P p).IsPrime ]
    (A : Type) [CommRing A] [Algebra ℤ[X] A] [IsLocalization.AtPrime A (P p)]
    (ι : Type) [Fintype ι] [DecidableEq ι] (G H : Matrix ι ι A),
    p < r → r < 2*p → r ≤ m → hypotheses (-(algebraMap ℤ[X] A X)) r m G H →
    ¬diagonalizable G ∧ ¬diagonalizable H

def Formula : Prop :=
  ∀ (p r m : ℕ) [Fact p.Prime] [ (P p).IsPrime ]
    (A : Type) [CommRing A] [Algebra ℤ[X] A] [IsLocalization.AtPrime A (P p)],
    p < r → r < 2*p → r ≤ m →
    let Q := -(algebraMap ℤ[X] A X)
    let Y := algebraMap ℤ[X] A (cyclotomic (if p=2 then 4 else p) ℤ)
    J Q r m = Ideal.span {t | ∃ k ≤ r-p,
        t = (1+Q)^(r*r/4+k*(m-r+k)) * Y^(r-p-k)}

end Rectangular
