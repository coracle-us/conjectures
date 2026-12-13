import Trail.Quadratic
/-! # The graph derivative determines the digit -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

lemma ladder_dvd (hp : 5 ≤ p) : (p:ℤ)^4 ∣ (ladderPoly (2*p+2)).eval (-1) := by
  have h := Rotation.vanish (by omega : 1 < p)
    (show 1+1*p < 2*p+2-1 by omega)
  obtain ⟨u,he,hu,_⟩ := oneblock hp
  have h5 := (pow_dvd_pow (p:ℤ) (show 5 ≤ 2*p+2 by omega)).trans h
  rw [taylor_coeff_one,derivative_circuitPolyStar_eval_neg_eq (by omega),
    show 2*p+2-2-1=2*p-1 by omega,he] at h5
  have hn : (p:ℤ) ≠ 0 := by omega
  rw [pow_succ' _ 4] at h5
  norm_num only [Nat.factorial_one,Nat.cast_one,pow_one,neg_mul,one_mul,
    dvd_neg,mul_assoc] at h5
  rw [mul_comm _ (-((p:ℤ)*↑u)),neg_mul,dvd_neg,mul_assoc] at h5
  exact hu.isCoprime.pow_left.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hn).mp h5)

lemma quad_derivative (hp : 5 ≤ p) :
    quad p ≡ -(((2*p-1)!:ℕ):ℤ) * primeTerm p [ZMOD (p:ℤ)^4] := by
  obtain ⟨Q,hQ,he⟩ := ascPochhammer_eq_mul_of_lt (n:=2*p+2) (k:=1) (by omega)
  rw [show 2*p+2-2-1=2*p-1 by omega] at he
  norm_num at he
  have ht : taylor (-1:ℤ) (X + C ((1:ℕ):ℤ)) = X := by
    rw [map_add,taylor_X,taylor_C];simp
  rw [quad,circuitPolyStar_eq_mul_ladderPoly,hQ,mul_assoc,taylor_mul,ht,
    coeff_X_mul _ 1,taylor_coeff_one,derivative_mul,eval_add,eval_mul,eval_mul,he]
  exact (Int.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (ladder_dvd hp) ((derivative Q).eval (-1)))).add_right _ |>.trans
    (by rw [zero_add];exact Int.ModEq.refl _)

lemma quad_three (hp : 5 ≤ p) : (p:ℤ)^3 ∣ quad p := by
  have h := (quadratic hp).of_dvd (pow_dvd_pow (p:ℤ) (show 3 ≤ 4 by decide))
  exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr
    (by rw [pow_succ'];exact mul_dvd_mul dvd_rfl (Rotation.cubic hp).1)))

lemma prime_two (hp : 5 ≤ p) : (p:ℤ)^2 ∣ primeTerm p := by
  have h := (quad_derivative hp).symm.of_dvd (pow_dvd_pow (p:ℤ) (show 3 ≤ 4 by decide))
  have h3 := Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (quad_three hp)))
  obtain ⟨u,he,hu,_⟩ := oneblock hp
  rw [he,neg_mul,dvd_neg,mul_assoc,pow_succ' _ 2] at h3
  exact hu.isCoprime.pow_left.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (by omega : (p:ℤ) ≠ 0)).mp h3)

theorem derivative_digit (hp : 5 ≤ p) :
    unipotentSignedCount (2*p+2) ≡ 2 * ((p:ℤ) * primeTerm p) [ZMOD (p:ℤ)^4] := by
  apply (quad_AT hp).trans
  apply ((quad_derivative hp).mul_left (-2)).trans
  obtain ⟨u,he,_,hd⟩ := oneblock hp
  rw [he,Int.modEq_iff_dvd,show 2 * ((p:ℤ) * primeTerm p) - -2 * (-(↑p*↑u) * primeTerm p)
    = -2 * ((p:ℤ) * ((↑u-1) * primeTerm p)) by ring,pow_succ',pow_succ' _ 2]
  exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (mul_dvd_mul hd (prime_two hp))) _

end Trail
