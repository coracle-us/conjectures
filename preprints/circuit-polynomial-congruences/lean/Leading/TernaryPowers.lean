import Leading.LiftThree
/-! Exponent bookkeeping with two step lengths divisible by three. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Cumulants (mDiff mDiff_unit)
variable {R : Type} [CommRing R] {x a b : R} {F : ℕ → R}
variable {m n i k r u v p : ℕ}

lemma two_unit3 (hn : IsNilpotent (3:R)) : IsUnit (2:R) := by
  have h₀ : IsNilpotent ((3:ℕ):R) := by simpa using hn
  simpa using small_unit h₀ (by decide : 0 < 2) (by decide)

lemma choose_two_3 (hn : IsNilpotent (3:R)) (hq : 3*(3*(u:R)*v)=0) :
    ((3*u).choose 2:R)*v = 3*(u:R)*v := by
  have he : (3*u).choose 2 * 2 * v = 3*u*(3*u-1)*v := by
    rw [mul_choose (3*u) 1,Nat.choose_one_right]
  have hv := congrArg (fun t : ℕ => (t:R)) he
  by_cases hu : u=0
  · simp [hu]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ 3*u by omega)] at hv
  push_cast at hv
  apply (two_unit3 hn).mul_right_cancel
  linear_combination hv + ((u:R)-1)*hq

lemma choose_three_3 (hq : 3*(3*(u:R)*v)=0) :
    ((3*u).choose 3:R)*(3*(v:R)) = 3*(u:R)*v := by
  simpa [stepPower] using exterior (p:=3) (u:=u) (v:=v) (R:=R) (by simpa using hq)

lemma choose_four_3 (hn : IsNilpotent (3:R)) (hq : 3*(3*(u:R)*v)=0) :
    ((3*u).choose 4:R)*(3*(v:R)) = 0 := by
  have he := mul_choose (3*u) 3
  have hv := congrArg (fun t : ℕ => (t:R)) he
  norm_num at hv
  have hu : IsUnit (4:R) := by convert (two_unit3 hn).pow 2 using 1;norm_num
  apply hu.mul_right_cancel
  linear_combination 3*(v:R)*hv + ((3*u-1).choose 3:R)*hq

lemma choose_mix_3 (hn : IsNilpotent (3:R)) (hq : 3*(3*(u:R)*v)=0) :
    ((3*u).choose 2:R)*((3*v).choose 3:R) = 3*(u:R)*v := by
  obtain ⟨z,hz⟩ := long (R:=R) (p:=3) v
  rw [Nat.cast_ofNat] at hz
  rw [eq_add_of_sub_eq hz]
  have he := choose_two_3 hn hq
  linear_combination (3*z+1)*he + z*hq

lemma choose_two_two (hn : IsNilpotent (3:R)) (hq : 3*(3*(u:R)*v)=0) :
    ((3*u).choose 2:R)*((3*v).choose 2:R)=0 := by
  have hh : IsNilpotent ((3:ℕ):R) := by simpa using hn
  have h₀ := interior (u:=u) (v:=v) hh (by simpa using hq)
    (by decide : 1+1 < 3) (by decide : 1+1 < 3)
  simpa [stepPower] using h₀

lemma power4 (hx : x^4=0) (h : x^2 ∣ a-1) (n : ℕ) :
    a^n = 1 + (n:R)*(a-1) := by
  apply pow_sq
  have hv := pow_dvd_pow_of_dvd h 2
  rw [← pow_mul,hx,zero_dvd_iff] at hv
  exact hv

lemma power3 (hn : IsNilpotent (3:R)) (hx : x^4=0) (h : x ∣ a-1)
    (hq : 3*(3*(u:R)*v)=0) :
    a^((3*u).choose 2 * (3*v)) = 1 + 3*(u:R)*v*(a^3-1) := by
  have hv := choose_two_3 hn hq
  have he : (((3*u).choose 2 * v : ℕ):R)=3*(u:R)*v := by rwa [Nat.cast_mul]
  rw [show (3*u).choose 2 * (3*v)=3*((3*u).choose 2*v) by ring,
    pow_third hn hx h (by rw [he];exact hq),he]

lemma quad3_prod (h : Profile x F) (hx : x^4=0) (m u v : ℕ) :
    quad F m u v =
    H F 2 m^(u*v) * (H F 3 m^(u.choose 2*v)*H F 3 m^(v.choose 2*u)) *
    (H F 4 m^(u.choose 3*v)*H F 4 m^(v.choose 3*u)*H F 4 m^(u.choose 2*v.choose 2)) *
    (H F 5 m^(u.choose 4*v)*H F 5 m^(v.choose 4*u)*H F 5 m^(u.choose 2*v.choose 3)*
      H F 5 m^(v.choose 2*u.choose 3)) := by
  rw [quad_pad (U:=4) (V:=4) h.unit (by
    intro i j hi
    rw [h.truncate hx (by omega),one_pow])]
  norm_num [prod_range_succ,stepPower]
  rw [h.truncate hx (by decide : 4+2 ≤ 6),h.truncate hx (by decide : 4+2 ≤ 7),
      h.truncate hx (by decide : 4+2 ≤ 8)]
  simp only [one_pow,mul_one,Nat.mul_comm u _,Nat.mul_comm (u.choose 3) (v.choose 2)]
  ring

end Leading
