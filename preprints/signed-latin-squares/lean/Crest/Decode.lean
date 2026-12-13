import Crest.Slice
/-! Removal of the price paid for nonunit roots and of the normalizing factorial. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p n t j : ℕ} [hp : Fact p.Prime]

def tcoeff (n i : ℕ) : ℤ := (taylor (1-(n:ℤ)) (SpinSheet.j n)).coeff i

omit hp in
lemma scale (p n j : ℕ) : (liftAt p n).coeff j=(p:ℤ)^j*tcoeff n j := by
  rw [liftAt,Rotation.zoom_coeff,tcoeff,Rotation.same_j]

theorem Taylor (hp5 : 5 ≤ p) (hu : works p n t) (hj : j ≤ t) :
    (p:ℤ)^fac p n ∣ tcoeff n (power p n+j) := by
  have h := high hp5 (smaller hu hj) le_rfl
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [add_assoc,add_comm (fac p n),pow_add,scale,mul_dvd_mul_iff_left (pow_ne_zero _ hp0)] at h
  exact h

lemma decoded (hp5 : 5 ≤ p) (hu : works p n t) [NeZero n] :
    ((n-1)!:ℤ) * SpinSheet.U n ≡ (layers p n).eval 0 * (readout p n t).eval 0
      [ZMOD (p:ℤ)^(fac p n+power p n+t+tailCost p n)] := by
  have h := recover hp5 hu
  rw [Ideal.mem_inf,Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton] at h
  have h0 : (p:ℤ)^(fac p n+power p n+t+tailCost p n) ∣
      (liftAt p n - layers p n * readout p n t).eval 0 := h.2
  rw [eval_sub,latin_eval,eval_mul] at h0
  exact (Int.modEq_iff_dvd.mpr h0).symm

omit hp in
lemma nonzero (p n : ℕ) : (layers p n).eval 0 ≠ 0 := by
  rw [layers,eval_prod]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [eval_pow]
  apply pow_ne_zero
  rw [eval_sub,eval_X,eval_C,zero_sub]
  exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero _))

lemma value (p n : ℕ) [Fact p.Prime] :
    padicValInt p ((layers p n).eval 0)=tailCost p n := by
  have h0 := nonzero p n
  rw [layers,eval_prod] at h0 ⊢
  rw [Carry.zprod _ _ _ (prod_ne_zero_iff.mp h0),tailCost]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_pow,eval_sub,eval_X,eval_C,zero_sub,padicValInt,Int.natAbs_pow,Int.natAbs_neg,
    Int.natAbs_natCast,padicValNat.pow]

lemma shift {a z : ℕ} {b : ℤ} (h : b ≠ 0) (hb : padicValInt p b = a) (y : ℤ) :
    (p:ℤ)^(a+z) ∣ b*y ↔ (p:ℤ)^z ∣ y := by
  by_cases hy : y=0
  · simp [hy]
  rw [padicValInt_dvd_iff,padicValInt_dvd_iff,padicValInt.mul h hy,hb,
    or_iff_right (mul_ne_zero h hy),or_iff_right hy]
  omega

theorem iff_more (hp5 : 5 ≤ p) (hu : works p n t) [NeZero n] :
    ((p:ℤ)^(power p n+tailCost p n+padicValNat p n+t) ∣ SpinSheet.AT n) ↔
    ((p:ℤ)^(fac p n+power p n+t) ∣ (readout p n t).eval 0) := by
  have h := (decoded hp5 hu).dvd_iff
  conv_rhs at h => rw [add_comm,shift (nonzero p n) (value p n)]
  have h0 : ((n-1)!:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf : padicValInt p ((n-1)!:ℤ) = fac p (n-1) := by rw [padicValInt.of_nat,fac]
  conv_lhs at h =>
    rw [show fac p n+power p n+t+tailCost p n =
          fac p (n-1)+(power p n+tailCost p n+padicValNat p n+t) by rw [fac_step];omega,
      shift h0 hf,SpinSheet.U,← Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact h

end Crest
