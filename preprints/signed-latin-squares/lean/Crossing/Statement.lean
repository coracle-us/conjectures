import Pivot.Statement

/-! Independent of the construction. The shared definitions are in Pivot/Statement.lean. -/
set_option autoImplicit false
noncomputable section
namespace CrossingSheet
open Classical Finset PivotSheet

def pattern {N : ℕ} [NeZero N] (t : Packet N) (i j : Fin N) :=
   (i ≠ 0 ∧ (i,0) ∈ t.2) ∧ (j ≠ 0 ∧ (0,j) ∉ t.2)

def U (p : ℕ) : ℤ :=
  ∑ t : Packet (2*p+1), ∑ i, ∑ j,
    if (allowed (p-2) t ∧ PivotSheet.bit t = 0 ∧ pattern t i j ∧ crossing t i j = 2) ∧ ordered t i j
    then sgn t else 0

def Vanish : Prop :=
   ∀ p : ℕ, p.Prime → 5 ≤ p → D p 0 2 ≡ 0 [ZMOD (p:ℤ)]

def OneCount : Prop :=
   ∀ p : ℕ, p.Prime → 5 ≤ p →
     (p:ℤ)^3 ∣ AT (2*p+2) ∧
     U p ≡ -18 * (AT (2*p+2) / (p:ℤ)^3) [ZMOD (p:ℤ)]

end CrossingSheet
end
