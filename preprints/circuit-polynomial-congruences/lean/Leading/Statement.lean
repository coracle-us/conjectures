import Rotation.Statement
/-! Proof-free questions for translation review. -/
set_option autoImplicit false
noncomputable section
namespace SharpSheet
open Polynomial SpinSheet

def rectangle (p m u v : ℕ) : ℤ[X] :=
  j (m+p*(u+v))*j m - (X^p-X)^(p*u*v) * (j (m+p*u)*j (m+p*v))

def top (p m u v : ℕ) := (m+p*(u+v)).choose 2 + m.choose 2

def ExactContent : Prop :=
  ∀ (p m u v k : ℕ) [Fact p.Prime], 0 < u → 0 < v →
    ((p:ℤ[X])^k ∣ rectangle p m u v ↔ k ≤ padicValNat p (p*u*v))

def Location : Prop :=
  ∀ (p m u v : ℕ) [Fact p.Prime], 0 < u → 0 < v →
    let f := rectangle p m u v
    let n := top p m u v
    let d := if p=3 then 3 else p-1
    let q := p*u*v
    let l := (p:ℤ)^(padicValNat p q+1)
    let c := if p=3 then 1 else 3
    d ≤ n ∧ f.natDegree ≤ n ∧ (∀ i < d, l ∣ f.coeff (n-i)) ∧
    l ∣ f.coeff (n-d) + ((c*q:ℕ):ℤ) ∧ ¬ l ∣ f.coeff (n-d)

def reverseAt (n : ℕ) := reflect (n.choose 2) (j n)

def multDelta {S : Type} [CommRing S] (g : ℕ → S) : ℕ → ℕ → S
  | 0 => g
  | k+1 => fun b => multDelta g k (b+1) * Ring.inverse (multDelta g k b)

def Locality : Prop :=
  ∀ (S : Type) [CommRing S] (φ : ℤ[X] →+* S), IsNilpotent (φ X) →
    ∀ k b : ℕ, IsUnit (multDelta (φ ∘ reverseAt) k b) ∧
      (φ X)^(max 1 (k-2)) ∣ multDelta (φ ∘ reverseAt) k b - 1

end SharpSheet
