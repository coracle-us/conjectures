import Summit.Monic
/-! Removing the factorial and sign in the loopless specialization. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
lemma latin_eval (p n : ℕ) [NeZero n] :
    (liftAt p n).eval 0=((n-1)!:ℤ) * ((-1:ℤ)^(n*(n-1)/2)*SpinSheet.AT n) := by
  rw [liftAt,Rotation.zoom_eval,mul_zero,zero_add,circuitPolyStar_eval_one_sub,
    diagSignedCount_eq,← Rotation.sameU,SpinSheet.U]

lemma fac_step (p n : ℕ) [Fact p.Prime] [NeZero n] :
    fac p n = fac p (n-1)+padicValNat p n := by
  have hn := NeZero.ne n
  unfold fac
  rw [← Nat.mul_factorial_pred hn,padicValNat.mul hn (Nat.factorial_ne_zero _),add_comm]

theorem latin (hp5 : 5 ≤ p) (hf : FlagClaim p) (n : ℕ) [NeZero n] :
    (p:ℤ)^(Bridge.profile p (n-1) + padicValNat p n - loss p n) ∣ SpinSheet.AT n := by
  have hd := centre hp5 hf n
  rw [latin_eval,← Int.natAbs_dvd_natAbs] at hd
  rw [← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,
    Int.natAbs_one,one_pow,one_mul] at hd ⊢
  by_cases hz : (SpinSheet.AT n).natAbs = 0
  · rw [hz]; exact dvd_zero _
  rw [padicValNat_dvd_iff_le (Nat.mul_ne_zero (Nat.factorial_ne_zero _) hz),
    padicValNat.mul (Nat.factorial_ne_zero _) hz,← fac,atTop,fac_step] at hd
  rw [padicValNat_dvd_iff_le hz,energy]
  omega

theorem beyond (hp5 : 5 ≤ p) (hf : FlagClaim p) {n : ℕ} [NeZero n] (hn : 4*p < n) :
    (p:ℤ)^(Bridge.profile p (n-1) + padicValNat p n) ∣ SpinSheet.AT n := by
  have h := latin hp5 hf n
  rw [show loss p n=0 by unfold loss;split_ifs <;> omega,Nat.sub_zero] at h
  exact h
end Summit
