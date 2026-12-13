import Rotation.Statement

/-! Proof-free questions on circuit partition polynomials. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace TerraceSheet
open Finset Equiv Polynomial SpinSheet

def P (p : ℕ) : Ideal ℤ[X] := Ideal.span {(p:ℤ[X])}

def B (p a m r : ℕ) := p*(a.choose 2 - (r+1).choose 2) + a*m

def E (p a m r : ℕ) := B p a m r + min (r*r) (r*(p-m))

def Fixed : Prop :=
  ∀ (p a f : ℕ) [Fact p.Prime], 3 ≤ p → 1 ≤ a →
    restricted p a f ∈ ⨆ r : ℕ, ⨆ _ : r < a, P p ^ r * I p ^ (B p a f r + r*r)

def Full : Prop :=
  ∀ (p a m : ℕ) [Fact p.Prime], 3 ≤ p → m < p →
    j (a*p+m) ∈ P p ^ a ⊔ (⨆ r : ℕ, ⨆ _ : r < a, P p ^ r * I p ^ E p a m r)

def Taylor : Prop :=
  ∀ (p a m r : ℕ) [Fact p.Prime], 3 ≤ p → m < p → r < a →
    ∀ (z : ℤ) (i : ℕ), i < E p a m r →
      (p:ℤ)^(r+1) ∣ (taylor z (j (a*p+m))).coeff i

def Sharp : Prop :=
  ∀ (p a m : ℕ) [Fact p.Prime], 3 ≤ p →
    let d := p*a.choose 2+a*m
    (((taylor (1-(m:ℤ)) (j (a*p+m))).coeff d : ℤ) : ZMod p) =
      (-1:ZMod p)^(a+d) * (((j m).eval (1-(m:ℤ)) : ℤ) : ZMod p)

def Multiple : Prop :=
  ∀ (p a : ℕ) [Fact p.Prime], 3 ≤ p →
    let d := p*a.choose 2
    (((taylor 1 (j (a*p))).coeff d : ℤ) : ZMod p) = (-1:ZMod p)^(a+d)

end TerraceSheet
