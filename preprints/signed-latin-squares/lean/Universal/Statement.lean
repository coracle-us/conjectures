import Bridge.Statement
/-! Statement sheet independent of the proofs. -/
set_option autoImplicit false
noncomputable section
namespace Universal
open Finset Polynomial
open scoped Nat

def losses (p n : ℕ) : ℕ :=
  if n=2*p ∨ n=3*p then 2 else
    if n=p ∨ n=p+1 ∨ n=2*p+1 ∨ n=4*p then 1 else 0

def H (p n : ℕ) := ∑ i ∈ range (n-1), Bridge.h p (n-1) (i+1)
def B (p n : ℕ) := ∑ i ∈ range (n-1), Bridge.h p (n-1) (i+1)*padicValNat p (i+1)
def V (p n : ℕ) := padicValNat p (n)!
def scaled (p n : ℕ) := (SpinSheet.j n).comp (C (p:ℤ)*X+C (1-(n:ℤ)))
def rootProduct (p n : ℕ) : ℤ[X] :=
  ∏ i ∈ range (n-1), (X-C ((i+1:ℕ):ℤ))^Bridge.h p (n-1) (i+1)

def TwoEstimates : Prop :=
  ∀ p n : ℕ, p.Prime → 5 ≤ p →
    ∃ Q E : ℤ[X], scaled p n = rootProduct p n * Q + E ∧
      (p:ℤ[X])^(V p n + H p n - losses p n) ∣ Q ∧
      (p:ℤ[X])^(V p n + 1 + H p n) ∣ E ∧
      (p:ℤ)^(V p n + 1 + H p n + B p n) ∣ E.eval 0

def AllCoefficients : Prop :=
  ∀ p n : ℕ, p.Prime → 5 ≤ p →
    (p:ℤ[X])^(V p n + H p n - losses p n) ∣ scaled p n

def AllOrders : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 5 ≤ p →
    (p:ℤ)^(Bridge.profile p (n-1) + padicValNat p n - losses p n) ∣ SpinSheet.AT n

def Beyond : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 5 ≤ p → 4*p < n →
    (p:ℤ)^(Bridge.profile p (n-1) + padicValNat p n) ∣ SpinSheet.AT n

def Comparison : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 5 ≤ p → losses p n=0 →
    ∀ z : ℕ, (∀ M : Carry.ArrayExp n, (p:ℤ)^z ∣ Carry.signed (n-1) M) →
      (p:ℤ)^(z+padicValNat p n) ∣ SpinSheet.AT n

end Universal
