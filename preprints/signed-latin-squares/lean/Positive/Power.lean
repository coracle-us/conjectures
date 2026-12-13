import Positive.Price
import Positive.Range
/-!
# Latin consequences of both signs and the independent rotation parameters
-/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

variable {p a m k r : ℕ} [hp : Fact p.Prime]

def bonus (p a k : ℕ) := if a+1=p then k else 0

lemma bonus_value (p a k : ℕ) : (p:ℤ)^(bonus p a k) ∣ value a k := by
  unfold bonus
  split
  · exact value_last (by assumption)
  · exact zero_value a k p

lemma bonus_le (p a k : ℕ) : bonus p a k ≤ k := by
  unfold bonus
  split <;> omega

theorem interior [NeZero (a*p+m)] (hp5 : 5 ≤ p) (hl : 1 ≤ a) (ha : a < p)
    (hm : 1 ≤ m) (hu : m ≤ p) (he : 3 ≤ a ∨ 2 ≤ m) :
    (p:ℤ)^(tri a+(a+m-p)+bonus p a (a+m-p)) ∣ unipotentSignedCount (a*p+m) := by
  obtain ⟨hn,ho⟩ := ordinary hp5 hl ha hm hu he
  have hi := divisor ha.le hm hu (le_refl (a+m-p)) (unit_loss ha (a+m-p))
    (bonus_value p a (a+m-p)) (by have := bonus_le p a (a+m-p);omega)
    (rfl : a*p+m=a*p+m) ho le_rfl
  apply strip hm hu
  rw [price_zero ha,zero_add,show tri a+(a+m-p)+bonus p a (a+m-p)+a =
      bonus p a (a+m-p)+(a+(tri a+(a+m-p))) by omega]
  exact hi

theorem boundary [NeZero (a*p+p)] (ha : 4 ≤ a) (h : a < p) :
    (p:ℤ)^(tri a+a+bonus p a a+1) ∣ unipotentSignedCount (a*p+p) := by
  obtain ⟨hn,ho⟩ := multiple ha h
  have he : a*p+p = (a+1)*p+0 := by ring
  have hi := divisor h.le (m:=p) hp.out.pos le_rfl (show a ≤ a+p-p by omega)
    (unit_loss h a) (bonus_value p a a) (t:=a+1+(tri a+a))
    (by have := bonus_le p a a;omega) he ho le_rfl
  apply strip hp.out.pos le_rfl
  rw [price_zero h,zero_add,show tri a+a+bonus p a a+1+a =
      bonus p a a+(a+1+(tri a+a)) by omega]
  exact hi

theorem collision [NeZero (p*p+m)] (hp7 : 7 ≤ p) (hm : 1 ≤ m) (hu : m ≤ p) :
    (p:ℤ)^(tri p+m+(p-1)) ∣ unipotentSignedCount (p*p+m) := by
  obtain ⟨hn,ho⟩ := beyond hp7 hm hu
  have hi := divisor le_rfl hm hu (show m ≤ p+m-p by omega) (one_collision p m)
    (value_more p m hp.out.pos) hn (rfl : p*p+m=p*p+m) ho le_rfl
  apply strip hm hu
  rw [price_one,show tri p+m+(p-1)+(1+p) = p+(p+(tri p+m)) by omega]
  exact hi

end Positive
