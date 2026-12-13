import Positive.Power
import Positive.Statement
import Rotation.Review

/-! Derivation of the independent statement sheet. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

theorem unsigned : PositiveSheet.Unsigned := by
  intro p n y u hp h
  rw [same_j]
  exact positive_derivative p n y u hp h

theorem first : PositiveSheet.Digit := by
  intro p a m c d k b t l h hp ha hl hm he hk hs hb hn ho ht
  let _ : Fact p.Prime := ⟨hp⟩
  change (p:ℤ)^b ∣ (full a k).eval (-(a:ℤ)) at hb
  rw [full_eval] at hb
  have eq := digit ha hl hm hk hs hb hn he ho ht
  rw [input_eval,← sameU] at eq
  have hf : PositiveSheet.F p a m = input p a m := by
    rw [PositiveSheet.F,same_j];rfl
  have heval : (PositiveSheet.P a k).eval (-(a:ℤ)) = value a k := full_eval a k
  rw [hf,heval]
  exact eq

lemma strip_sign {p n r : ℕ} [NeZero n] (h : (p:ℤ)^r ∣ unipotentSignedCount n) :
    (p:ℤ)^r ∣ SpinSheet.AT n := by
  rw [← sameU,SpinSheet.U] at h
  have d := dvd_mul_of_dvd_right h ((-1:ℤ)^(n*(n-1)/2))
  rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at d
  exact d

theorem in_range : PositiveSheet.Interior := by
  intro p a m h hp hp5 hl ha hm hu he
  let _ : Fact p.Prime := ⟨hp⟩
  exact strip_sign (interior hp5 hl ha hm hu he)

theorem at_multiple : PositiveSheet.Boundary := by
  intro p a h hp ha hu
  let _ : Fact p.Prime := ⟨hp⟩
  rw [PositiveSheet.e,Nat.add_sub_cancel]
  exact strip_sign (boundary ha hu)

theorem after_square : PositiveSheet.Collision := by
  intro p m h hp hp7 hl hm
  let _ : Fact p.Prime := ⟨hp⟩
  exact strip_sign (collision hp7 hl hm)

theorem square : PositiveSheet.PrimeSquare := by
  intro p hp hp5 inst
  have he : (p-1)*p+p=p^2 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos,sq]
  have ee : PositiveSheet.e p (p-1) p + 1=SpinSheet.L p+(p-1) := by
    rw [PositiveSheet.e,ite_eq_left_iff.mpr (by intro h;omega),Nat.add_sub_cancel]
    unfold SpinSheet.L
    rw [Nat.sub_add_cancel hp.pos,add_mul,one_mul,
      Nat.mul_sub_left_distrib,mul_one]
    have hh := Nat.mul_le_mul_left p (show 1 ≤ p from hp.pos)
    rw [mul_one] at hh
    omega
  have aux (n : ℕ) [NeZero n] (hn : (p-1)*p+p=n) :
      (p:ℤ)^(SpinSheet.L p+(p-1)) ∣ SpinSheet.AT n := by
    subst n
    rw [← ee]
    exact at_multiple p (p-1) hp (by omega) (by omega)
  exact aux _ he

theorem sample : PositiveSheet.Sample := by
  refine ⟨?_,?_,?_⟩
  · exact after_square 11 3 (by decide) (by decide) (by decide) (by decide)
  · exact in_range 13 9 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact in_range 31 3 31 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

end Positive
