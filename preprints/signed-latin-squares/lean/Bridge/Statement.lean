import Carry.Statement
import Rotation.Statement
/-!
Queries only. The imported sheets define the coefficient and the Latin sum.
-/
set_option autoImplicit false
noncomputable section
namespace Bridge
open Finset Carry
open scoped Nat

def h (p r w : ℕ) := min w (r - w*(p-1))
def profile (p r : ℕ) := ∑ i ∈ range r, h p r (i+1) * (1+padicValNat p (i+1))

def Profile : Prop :=
  ∀ p r m : ℕ, p.Prime → 3 ≤ p → 0 < m → r ≤ m →
    sharp p r m (profile p r)

def Normalized : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 5 ≤ p → n ≤ p^2 →
    n ≠ p+1 → n ≠ 2*p+1 →
    ∀ z : ℕ, (∀ M : ArrayExp n, (p:ℤ)^z ∣ signed (n-1) M) →
      (p:ℤ)^z ∣ SpinSheet.AT n

def Extra : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 5*p ≤ n → n ≤ p^2 → p ∣ n →
    ∀ z : ℕ, (∀ M : ArrayExp n, (p:ℤ)^z ∣ signed (n-1) M) →
      (p:ℤ)^(z+1) ∣ SpinSheet.AT n

def After : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 7 ≤ p → p^2 < n → n < p^2+p →
    ∀ z : ℕ, (∀ M : ArrayExp n, (p:ℤ)^z ∣ signed (n-1) M) →
      (p:ℤ)^z ∣ (p:ℤ) * SpinSheet.AT n

end Bridge
