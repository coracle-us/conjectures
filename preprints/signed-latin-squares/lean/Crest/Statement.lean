import Universal.Statement
/-! Proof-free questions on consecutive Taylor coefficients. -/
set_option autoImplicit false
noncomputable section
namespace CrestSheet
open Polynomial Finset Universal
open scoped Nat

def accurate (p n t : ℕ) : Prop :=
  let L := (n-1-1)/(p-1)
  V p n + t + L + V p L ≤ n ∧
  ∀ k q x : ℕ, 0 < q → n=x+p*(p^k*q) →
    let a := p^k*q
    let b := (k+1)*q+V p q+V p x
    H p n+t+b+(p^k-1)*(b-1) ≤ a*(a-1+x)+H p x

def valid (p n t : ℕ) :=
  0 < t ∧ ((4*p < n ∧ (p*(t+9)<2*n ∨ (t=1 ∧ (p,n)≠(5,25)))) ∨ accurate p n t)

def c (n i : ℕ) : ℤ := (taylor (1-(n:ℤ)) (SpinSheet.j n)).coeff i

def block (p n t : ℕ) : ℤ[X] :=
  ∑ i ∈ range t, monomial (H p n + i)
    ((p:ℤ)^(H p n + i) * c n (H p n + i))

def R (p n t : ℕ) := (block p n t) /ₘ (rootProduct p n)

def Window : Prop :=
  ∀ p n t : ℕ, p.Prime → 5 ≤ p → valid p n t →
    ∀ j : ℕ, j ≤ t → (p:ℤ)^(V p n) ∣ c n (H p n+j)

def PolynomialDigits : Prop :=
  ∀ p n t : ℕ, p.Prime → 5 ≤ p → valid p n t →
    (p:ℤ[X])^(V p n+H p n+t) ∣ scaled p n - rootProduct p n * R p n t

def LatinDigits : Prop :=
  ∀ (p n t : ℕ) [NeZero n], p.Prime → 5 ≤ p → valid p n t →
    ((n-1)!:ℤ) * ((-1:ℤ)^(n*(n-1)/2)*SpinSheet.AT n) ≡
      (rootProduct p n).eval 0 * (R p n t).eval 0
        [ZMOD (p:ℤ)^(V p n+H p n+t+B p n)]

def Test : Prop :=
  ∀ (p n t : ℕ) [NeZero n], p.Prime → 5 ≤ p → valid p n t →
    (((p:ℤ)^(H p n+B p n+padicValNat p n+t) ∣ SpinSheet.AT n) ↔
    ((p:ℤ)^(V p n+H p n+t) ∣ (R p n t).eval 0))

def First : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 5 ≤ p → 4*p < n → (p,n)≠(5,25) →
    (((p:ℤ)^(H p n+B p n+padicValNat p n+1) ∣ SpinSheet.AT n) ↔
    ((p:ℤ)^(V p n+1) ∣ c n (H p n)))

end CrestSheet
