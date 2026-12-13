import Rotation.Statement
/-! Proof-free statements about the products with the full vertex on the positive side. -/
set_option autoImplicit false
noncomputable section
namespace CubeSheet
open Polynomial SpinSheet

def grid {R : Type} [CommRing R] (p : ℕ) (F : ℕ → R) : List ℕ → ℕ → R × R
  | [], m => (F m, 1)
  | u::l, m =>
    let a := grid p F l (m+p*u)
    let b := grid p F l m
    (a.1*b.2, a.2*b.1)

def Covers (p r d : ℕ) (z : ℤ) : Prop :=
  (r=3 ∧ p≠11 ∧ d=p ∧ z=(-11)) ∨
  (r=3 ∧ p=11 ∧ d=20 ∧ z=9) ∨
  (r=4 ∧ 5 ≤ p ∧ d=2*p-1 ∧ z=24) ∨
  (r=5 ∧ 7 ≤ p ∧ d=2*p ∧ z=30)

def ExactContent : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime] (l : List ℕ) (d : ℕ) (z : ℤ),
    l.prod ≠ 0 → Covers p l.length d z →
    let Y := grid p j l m
    let q := p^(l.length-1)*l.prod
    (p:ℤ[X])^k ∣ Y.1 - Y.2 ↔ k ≤ padicValNat p q

def Location : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (l : List ℕ) (d : ℕ) (z : ℤ),
    l.prod ≠ 0 → Covers p l.length d z →
    let Y := grid p j l m
    let N := Y.1.natDegree
    let f := Y.1 - Y.2
    let q := p^(l.length-1)*l.prod
    let w := (p:ℤ)^(padicValNat p q+1)
    Y.2.natDegree = N ∧ d ≤ N ∧ (∀ i < d, w ∣ f.coeff (N-i)) ∧
      w ∣ f.coeff (N-d) - (q:ℤ)*z ∧ ¬ w ∣ f.coeff (N-d)
end CubeSheet

