import Rotation.Normalize
/-!
# The full range of the bound. Specialization at the first unsettled even offset
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open AlonTarsiOrders Finset

lemma level {a p m : ℕ} (hl : 1 ≤ a) (ha : a < p) (hm : 1 ≤ m)
    (he : 3 ≤ a ∨ 2 ≤ m) : a + tri a ≤ order p a m := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hl
  unfold tri order
  rw [show 1+b-1=b by omega]
  have h := Nat.mul_le_mul_left b (show b+2 ≤ p by omega)
  have heq : (1+b+1)*(1+b) = b*b+3*b+2 := by ring
  have g : (1+b)*(b+m) = b*b+b+b*m+m := by ring
  rw [heq,g]
  rw [mul_add] at h
  have hs := Nat.mul_le_mul_left b hm
  rw [mul_one] at hs
  rw [le_min_iff]
  rcases he with he|he
  · have hv : 2*b ≤ b*b := Nat.mul_le_mul_right b (by omega)
    omega
  · have hv : b ≤ b*b := Nat.le_self_pow (by decide : 2 ≠ 0) b |>.trans_eq (sq b)
    omega

theorem bound {a p m : ℕ} [Fact p.Prime] [NeZero (a*p+m)]
    (hl : 1 ≤ a) (ha : a < p) (hm : 1 ≤ m) (hu : m ≤ p)
    (he : 3 ≤ a ∨ 2 ≤ m) :
    (p:ℤ)^(tri a) ∣ unipotentSignedCount (a*p+m) :=
  triangular ha hm hu (level hl ha hm he)

theorem cubic {p : ℕ} [hp : Fact p.Prime] (h : 5 ≤ p) :
    (p:ℤ)^2 ∣ moment p 2 2 ∧
    unipotentSignedCount (2*p+2) ≡
     -2 * (p:ℤ)^3 * (moment p 2 2 / (p:ℤ)^2) [ZMOD (p:ℤ)^4] := by
  have ho : 2+tri 2+1 ≤ order p 2 2 := by
    norm_num [tri,order]
    omega
  refine ⟨moment_dvd (by omega),?_⟩
  have e := normalized (show 2 < p by omega) (show 1 ≤ 2 by decide) (by omega) ho
  norm_num [tri,unit,factor,prod_range_succ] at e
  have h2 : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hi : IsCoprime ((p:ℤ)^4) (2:ℤ) := by simpa using h2.isCoprime.pow_left (m:=4)
  rw [Int.modEq_iff_dvd]
  apply hi.dvd_of_dvd_mul_left
  rw [mul_sub,show (2:ℤ) * (-2 * (p:ℤ)^3 * (moment p 2 2 / (p:ℤ)^2)) =
      (p:ℤ)^3 * (moment p 2 2 / (p:ℤ)^2) * (-4) by ring, mul_neg]
  exact Int.modEq_iff_dvd.mp e

end Rotation
