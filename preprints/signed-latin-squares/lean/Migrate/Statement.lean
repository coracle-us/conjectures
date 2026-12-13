import Pivot.Statement
set_option autoImplicit false
noncomputable section
namespace MigrateSheet
open Classical Finset PivotSheet

def Kbit (p : ℕ) (a : Fin 2) : ℤ :=
  ∑ t : Packet (2*p+1),
    if allowed (p-2) t ∧ PivotSheet.bit t = a then sgn t else 0

def Moment : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
   (p:ℤ)^4 ∣ Kbit p 0 ∧ (p:ℤ)^4 ∣ Kbit p 1 ∧
   (2*(p:ℤ)+1)*Kbit p 1 ≡ ((p:ℤ)-2)*K p [ZMOD (p:ℤ)^5]

def EitherTriple : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
   (p:ℤ)^3 ∣ AT (2*p+2) ∧
   E p 0 ≡ 72 * (AT (2*p+2) / (p:ℤ)^3) [ZMOD (p:ℤ)] ∧
   E p 1 ≡ -108 * (AT (2*p+2) / (p:ℤ)^3) [ZMOD (p:ℤ)]

end MigrateSheet
end
