import Rotation.Statement
/-!
Propositions only. Latin squares, AT, U and j are defined in
Rotation/Statement.lean, also a proof-free sheet.
-/
set_option autoImplicit false
noncomputable section
namespace PositiveSheet
open Polynomial Finset SpinSheet
open scoped Nat

def Unsigned : Prop :=
  ∀ p n y u : ℕ, 0 < p → y*(p-1)+u*p < n-1 →
    (p:ℤ)^n ∣ (derivative^[u] (j n)).eval (y:ℤ)

def A (a : ℕ) : ℤ[X] := ∏ i ∈ range a, (X-C (-(i:ℤ)))^(a-i)
def P (a k : ℕ) : ℤ[X] := A a * (X-C 1)^k
def F (p a m : ℕ) : ℤ[X] := (j (a*p+m)).comp (C (p:ℤ)*X+C (1-(m:ℤ)))

def Digit : Prop :=
  ∀ (p a m c d k b t l : ℕ) [NeZero (a*p+m)], Nat.Prime p → a ≤ p → 1 ≤ m → m ≤ p →
    a*p+m=c*p+d → k ≤ a+m-p → (¬ (p:ℤ)^(l+1) ∣ ((A a).eval 1)^k) →
    (p:ℤ)^b ∣ (P a k).eval (-(a:ℤ)) → b+t+l ≤ a*p+m → t ≤ μ p c d →
    t ≤ c+(L a+k)+1 →
    (((a*p+m-1)!:ℕ):ℤ) * U (a*p+m) ≡
      (P a k).eval (-(a:ℤ)) * (F p a m).coeff (L a+k) [ZMOD (p:ℤ)^(b+t)]

def e (p a m : ℕ) : ℕ := L a+(a+m-p)+(if a+1=p then a+m-p else 0)

def Interior : Prop :=
  ∀ (p a m : ℕ) [NeZero (a*p+m)], Nat.Prime p → 5 ≤ p → 1 ≤ a → a < p →
    1 ≤ m → m ≤ p → (3 ≤ a ∨ 2 ≤ m) →
    (p:ℤ)^e p a m ∣ AT (a*p+m)

def Boundary : Prop :=
  ∀ (p a : ℕ) [NeZero (a*p+p)], Nat.Prime p → 4 ≤ a → a < p →
    (p:ℤ)^(e p a p+1) ∣ AT (a*p+p)

def Collision : Prop :=
  ∀ (p m : ℕ) [NeZero (p*p+m)], Nat.Prime p → 7 ≤ p → 1 ≤ m → m ≤ p →
    (p:ℤ)^(L p+m+(p-1)) ∣ AT (p*p+m)

def PrimeSquare : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → ∀ [NeZero (p^2)],
    (p:ℤ)^(L p+(p-1)) ∣ AT (p^2)

def Sample : Prop :=
  (11:ℤ)^79 ∣ AT 124 ∧ (13:ℤ)^48 ∣ AT 124 ∧ (31:ℤ)^9 ∣ AT 124

end PositiveSheet
