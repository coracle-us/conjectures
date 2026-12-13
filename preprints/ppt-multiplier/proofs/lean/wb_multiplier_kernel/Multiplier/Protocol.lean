import Multiplier.Measurement
import Multiplier.Labels

/-! A one-way protocol attaining p per resource, with no divisibility growth. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {a s l n : ℕ} {p : ℝ}

theorem act_sqrt {A B C D : Type} [Fintype A] [Fintype B]
    (F : Joint A B C D) (X : Op A B) {q : ℝ} (hq : 0 ≤ q) :
    act (Real.sqrt q • F) X = q • act F X := by
  rw [act_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hq,act_apply]

theorem raw_branch [NeZero a] (ha : 2 ≤ a) (s : ℕ) (p : ℝ) (t : Outcome a) :
    act (raw (a*s) t ⊗ₖ raw (a*s) t) (par (P a) (tau a s p)) = p • P (a*s) := by
  rw [P,par_scale_left,map_smul,←insertBell_act,←act_comp,raw_contract,contract_tau ha,
    smul_smul,mul_comm p,inv_mul_cancel_left₀ (by positivity)]

theorem branch [NeZero a] (ha : 2 ≤ a) (s : ℕ) (p : ℝ) (t : Outcome a) :
    act (alice (a*s) t ⊗ₖ bob (a*s) t) (par (P a) (tau a s p)) =
      (Fintype.card (Outcome a):ℝ)⁻¹ • (p • P (a*s)) := by
  rw [alice,bob,smul_kronecker,kronecker_smul,act_sqrt _ _ (by positivity),
    act_sqrt _ _ (by positivity),raw_branch ha,smul_smul]
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_inv,mul_comm (a:ℝ)⁻¹]

theorem single_seed (ha : 2 ≤ a) (s : ℕ) (p : ℝ) :
    OneWay (par (P a) (tau a s p)) (p • P (a*s)) := by
  let _ : NeZero a := ⟨by omega⟩
  refine ⟨Outcome a,inferInstance,alice (a*s),bob (a*s),
    alice_complete _,bob_complete _,?_⟩
  rw [family_apply]
  simp_rw [branch ha]
  rw [sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity)]

theorem arbitrary_seed (ha : 2 ≤ a) (s : ℕ) (p : ℝ) (hl : a ∣ l) :
    OneWay (par (P l) (tau a s p)) (p • P (l*s)) :=
  enlarge_seed hl rfl (single_seed ha s p)

theorem protocol (ha : 2 ≤ a) (s : ℕ) (p : ℝ) (hl : a ∣ l) (n : ℕ) :
    OneWay (copies (P l) (tau a s p) n) (p^n • P (l*s^n)) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Nat.mul_one,one_smul]
    exact .refl _
  | succ n ih =>
    have h := ih.right (tau a s p)
    rw [par_scale_left] at h
    have ht := (arbitrary_seed ha s p (dvd_mul_of_dvd_left hl (s^n))).scale (p^n)
    rw [smul_smul,←pow_succ,Nat.mul_assoc,←pow_succ] at ht
    exact h.trans ht

end Multiplier
