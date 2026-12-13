import Leading.Translate
/-! Two leading terms suffice for the prime input, including the binary case by direct reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] {φ : ℤ[X] →+* R} {n i : ℕ}

omit hp in
lemma zero_nil (hc : (p:R) = 0) : IsNilpotent (p:R) := hc.symm ▸ IsNilpotent.zero

lemma kernel_shift (hc : (p:R) = 0) (hx : φ X ^ p = 0) (ho : 2 < p) (c : ℕ) :
    φ (reflect (p.choose 2) ((circuitPolyStar p).comp (X+(c:ℤ[X])))) =
      1 + (((p-1)/2 : ℕ):R) * (φ X^(p-2) * (1+(c:R)*φ X)^2) := by
  let f (i : ℕ) := φ X^(p.choose 2 - i) * (1+(c:R)*φ X)^i
  have hz (i : ℕ) (hi : i+p ≤ p.choose 2) : f i = 0 := by
    unfold f
    rw [pow_eq_zero_of_le (by omega : p ≤ p.choose 2-i) hx,zero_mul]
  have hr (j : ℕ) : (1+(c:R)*φ X)^(p*j) = 1 := by
    apply kill_pow (zero_nil hc) hx
    · rw [add_sub_cancel_left]
      exact dvd_mul_left _ _
    · rw [Nat.cast_mul,hc,zero_mul]
  rw [prime_eval hc (prime_translate kernel_reduction c),kernel,Polynomial.sum_comp,
    reflect_sum,_root_.map_sum]
  refine Eq.trans ?_ (Eq.trans (high_sum ho f hz) ?_)
  · apply sum_congr rfl
    intro π _
    rw [pow_comp,X_comp,reflect_shift c (ceiling ho _)]
    simp [f]
  · have hi := deficit ho
    unfold f
    rw [Nat.sub_self,pow_zero,pow_add,hr,one_mul,
      show p.choose 2 - (p*((p-1)/2-1)+2) = p-2 by omega,N_half ho,hr,one_mul]

lemma kernel_top (hc : (p:R) = 0) (hx : φ X ^ p = 0) (ho : 2 < p) :
    φ (P p) = 1 + (((p-1)/2 : ℕ):R) * φ X^(p-2) := by
  simpa [P] using kernel_shift hc hx ho 0

lemma prime_tangent (hc : (p:R) = 0) (hx : φ X ^ p = 0) (ho : 2 < p) :
    φ (reflect (p.choose 2) ((circuitPolyStar p).comp (X+1))) =
      φ (P p) - φ X^(p-1) := by
  have hb : (2:R)*(((p-1)/2 : ℕ):R) = -1 := by
    have he := congrArg (fun n : ℕ => (n:R)) (twice ho)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hp.out.pos,hc,zero_sub,Nat.cast_one] at he
    exact he
  have hk := kernel_shift hc hx ho 1
  rw [Nat.cast_one,Nat.cast_one,one_mul] at hk
  have hz : φ X^(p-2)*φ X^2 = 0 := by rw [← pow_add,Nat.sub_add_cancel (by omega),hx]
  rw [hk,kernel_top hc hx ho,show φ X^(p-1)=φ X^(p-2)*φ X by rw [← pow_succ,show p-2+1=p-1 by omega]]
  linear_combination φ X^(p-2)*φ X*hb + (((p-1)/2 : ℕ):R)*hz

lemma small_j (hi : i ≤ 2) : circuitPolyStar i = X^(i.choose 2) := by
  have h := congrArg (reflect (i.choose 2)) (tiny hi)
  rwa [P,reflect_reflect,reflect_one] at h

lemma P_ratio (hc : (p:R) = 0) (hx : φ X ^ p = 0) :
    φ (P (p+1)) = (1 - 2*φ X^(p-1)) * φ (P p) := by
  rw [P_shift hc,tiny (by decide : 1 ≤ 2),_root_.map_one,mul_one,pow_one,Nat.cast_one]
  rcases (hp.out.two_le).eq_or_lt with he|ho
  · subst p
    rw [small_j (by decide : 2 ≤ 2),show Nat.choose 2 2=1 by decide,pow_one,X_comp,
      reflect_add,reflect_one_X,reflect_one,pow_one,tiny (by decide : 2 ≤ 2)]
    norm_num at hc hx ⊢
    rw [hc]
    linear_combination -hx
  · have hu := _root_.map_dvd φ (head_one p)
    rw [_root_.map_sub,_root_.map_one] at hu
    rw [prime_tangent hc hx ho]
    linear_combination sq_close hx hu + square_top hx

end Leading
