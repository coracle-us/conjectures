import Crest.Decode
/-! Exact criterion for attaining the lower bound. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
lemma top_unique (p n : ℕ) {A : ℤ[X]}
    (ha : ∀ i, power p n ≤ i → (layers p n*A).coeff i=0) : A=0 := by
  by_contra h
  have hm := monic_layers p n
  have h1 := hm.natDegree_mul' h
  rw [degree_layers] at h1
  have h2 := ha (layers p n*A).natDegree (by omega)
  exact h (hm.mul_right_eq_zero_iff.mp (leadingCoeff_eq_zero.mp h2))

omit hp in
lemma read_one (p n : ℕ) :
    readout p n 1 = C ((p:ℤ)^power p n*tcoeff n (power p n)) := by
  rw [← scale,← sub_eq_zero]
  apply top_unique p n
  intro j hj
  rw [mul_sub,coeff_sub,readout,above _ hj,coeff_mul_C]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [slice_coeff]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp only [zero_lt_one,ite_true,add_zero]
    have h := (monic_layers p n).coeff_natDegree
    rw [degree_layers] at h
    rw [h,one_mul,sub_self]
  · rw [ite_eq_right (by omega),coeff_eq_zero_of_natDegree_lt
      (show (layers p n).natDegree < power p n+i by rw [degree_layers]; omega),
      zero_mul,sub_self]

theorem exact_iff (hp5 : 5 ≤ p) (ht : works p n 1) [NeZero n] :
    ((p:ℤ)^(power p n+tailCost p n+padicValNat p n+1) ∣ SpinSheet.AT n) ↔
    ((p:ℤ)^(fac p n+1) ∣ tcoeff n (power p n)) := by
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [iff_more hp5 ht,read_one,eval_C,add_comm (fac p n),add_assoc,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp0)]

end Crest
