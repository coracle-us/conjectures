import Leading.Newton
/-! The only binomial factors that survive at this precision. -/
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

variable [hp : Fact p.Prime]

lemma small_unit (hn : IsNilpotent (p:R)) (hi : 0 < i) (hlt : i < p) : IsUnit (i:R) := by
  obtain ⟨d,hd⟩ := hn
  have hh : Nat.Coprime i p := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hi hlt)).symm
  have hu : IsCoprime (i:R) ((p:R)^d) := by
    simpa using (hh.pow_right d).isCoprime.map (Int.castRingHom R)
  exact hu.isUnit_of_dvd (by rw [hd];exact dvd_zero _)

lemma mul_choose (n i : ℕ) : n.choose (i+1) * (i+1) = n * (n-1).choose i := by
  cases n with
  | zero => simp
  | succ n => exact (Nat.add_one_mul_choose_eq _ _).symm

lemma short (hn : IsNilpotent (p:R)) (n : ℕ) (hi : i+1 < p) :
    (n:R) ∣ (n.choose (i+1) : R) := by
  apply (small_unit hn (Nat.succ_pos i) hi).dvd_mul_right.mp
  rw [← Nat.cast_mul,mul_choose,Nat.cast_mul]
  exact dvd_mul_right _ _

lemma long_exact (u : ℕ) :
    (p*u).choose p = u * (p*u-1).choose (p-1) := by
  have h := mul_choose (p*u) (p-1)
  rw [Nat.sub_add_cancel hp.out.pos] at h
  apply Nat.eq_of_mul_eq_mul_right hp.out.pos
  rw [h]
  ring

lemma long_last (hu : 0 < u) :
    (p*u-1).choose (p-1) ≡ 1 [MOD p] := by
  have hl : p-1 < p := Nat.sub_lt hp.out.pos Nat.one_pos
  have hr : (p*u-1)%p = p-1 := by
    rw [show p*u-1=(p-1)+p*(u-1) by
      have hp' := hp.out.pos
      rw [Nat.mul_sub,Nat.mul_one]
      have := Nat.mul_le_mul_left p hu
      omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  simpa only [hr,Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,Nat.choose_self,Nat.choose_zero_right,
    mul_one] using (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n:=p*u-1) (k:=p-1) (p:=p))

lemma long (u : ℕ) :
    (p:R)*u ∣ ((p*u).choose p : R) - u := by
  by_cases hu : u = 0
  · rw [long_exact,hu]
    simp
  have hd : (p:R) ∣ (((p*u-1).choose (p-1):ℕ):R) - 1 := by
    simpa using Int.cast_dvd_cast (α:=R) _ _ (long_last (p:=p) (Nat.pos_of_ne_zero hu)).symm.dvd
  rw [long_exact,Nat.cast_mul,mul_comm (p:R),show
    (u:R)*((p*u-1).choose (p-1):R)-u=u*(((p*u-1).choose (p-1):R)-1) by ring]
  exact mul_dvd_mul_left _ hd

lemma kill_pow (hn : IsNilpotent (p:R)) (hx : x^p = 0) (ha : x ∣ a-1) (h : (n:R) = 0) :
    a^n = 1 := by
  obtain ⟨y,hy⟩ := ha
  have hz : (a-1)^p = 0 := by rw [hy,mul_pow,hx,zero_mul]
  rw [← sub_add_cancel a 1,add_pow,sum_eq_single 0]
  · simp
  · intro i _ hi
    by_cases ht : i < p
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hd := short hn n ht
      rw [h,zero_dvd_iff] at hd
      rw [hd,mul_zero]
    · rw [pow_eq_zero_of_le (le_of_not_gt ht) hz,zero_mul,zero_mul]
  · simp

lemma pow_sq (ha : (a-1)^2 = 0) (n : ℕ) : a^n = 1 + (n:R)*(a-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n:R)*ha

lemma vanish (hx : x^p = 0) (h : x^(p-1) ∣ a-1) : (a-1)^2 = 0 := by
  have hd : x^p ∣ (a-1)^2 := by
    have h₀ := pow_dvd_pow_of_dvd h 2
    rw [← pow_mul] at h₀
    have := hp.out.two_le
    exact (pow_dvd_pow _ (by omega)).trans h₀
  rwa [hx,zero_dvd_iff] at hd

lemma sq_close (hx : x^p = 0) (ha : x ∣ a-1) :
    x^(p-1)*a = x^(p-1) := by
  obtain ⟨y,hy⟩ := ha
  have hz : x^(p-1)*x=0 := by rw [← pow_succ,Nat.sub_add_cancel hp.out.pos,hx]
  rw [eq_add_of_sub_eq hy,mul_add,← mul_assoc,hz,zero_mul,zero_add,mul_one]

end Leading
