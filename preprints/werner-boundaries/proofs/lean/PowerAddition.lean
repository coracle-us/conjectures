import ExteriorData

/-! # Adding the homogeneous power inequalities

A polynomial tangent estimate gives the finite-mixture argument,
including summands with zero circuit defect.
-/
noncomputable section
namespace WBBoundary

theorem young_nat (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((a:ℝ)+1) * y^a * x ≤ x^(a+1) + a * y^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    push_cast
    rw [show a+1+1 = a+2 from rfl]
    have h := mul_le_mul_of_nonneg_left ih hx
    have hsq : 0 ≤ ((a:ℝ)+1) * y^a * (x-y)^2 := by positivity
    simp only [pow_succ] at *
    linarith only [h, hsq]

/-- T is the trace multiplied by the fixed constant. -/
structure Power (a : ℕ) (T R K : ℝ) : Prop where
  scale : 0 ≤ T
  signal : 0 ≤ R
  defect : 0 ≤ K
  le : R^(a+1) ≤ T * K^a

namespace Power
variable {a : ℕ} {T R K T' R' K' : ℝ}

theorem zero (a : ℕ) : Power a 0 0 0 :=
  ⟨le_rfl,le_rfl,le_rfl,by simp⟩

theorem no_defect (h : Power a T R K) (ha : 0 < a) (hk : K = 0) : R = 0 := by
  have hle := h.le
  rw [hk, zero_pow ha.ne', mul_zero] at hle
  exact h.signal.eq_or_lt.elim Eq.symm (fun hpos => False.elim ((pow_pos hpos _).not_ge hle))

theorem tangent (h : Power a T R K) (ha : 0 < a) {m q : ℝ} (hm : 0 ≤ m) (hq : 0 ≤ q) :
    ((a:ℝ)+1) * m^a * q * R ≤ T * q^(a+1) + a * m^(a+1) * K := by
  rcases h.defect.eq_or_lt with hk|hk
  · rw [h.no_defect ha hk.symm, ← hk, mul_zero, mul_zero, add_zero]
    exact mul_nonneg h.scale (pow_nonneg hq _)
  apply le_of_mul_le_mul_right _ (pow_pos hk a)
  have h1 := young_nat a (mul_nonneg hq h.signal) (mul_nonneg hm h.defect)
  have h2 := mul_le_mul_of_nonneg_left h.le (pow_nonneg hq (a+1))
  rw [mul_pow,mul_pow,mul_pow] at h1
  simp only [pow_succ] at h1 h2 ⊢
  linarith only [h1,h2]

theorem add (h : Power a T R K) (h' : Power a T' R' K') :
    Power a (T+T') (R+R') (K+K') := by
  have hm := add_nonneg h.signal h'.signal
  have hq := add_nonneg h.defect h'.defect
  refine ⟨add_nonneg h.scale h'.scale, hm, hq, ?_⟩
  rcases Nat.eq_zero_or_pos a with ha|ha
  · subst a
    simpa using add_le_add h.le h'.le
  rcases hq.eq_or_lt with hk|hk
  · have h0 : K = 0 := by linarith [h.defect,h'.defect]
    have h0' : K' = 0 := by linarith [h.defect,h'.defect]
    rw [h.no_defect ha h0, h'.no_defect ha h0', add_zero, zero_pow (Nat.succ_ne_zero _)]
    exact mul_nonneg (add_nonneg h.scale h'.scale) (pow_nonneg hq _)
  apply le_of_mul_le_mul_right _ hk
  have h1 := h.tangent ha hm hq
  have h2 := h'.tangent ha hm hq
  simp only [pow_succ] at *
  linarith only [h1,h2]

theorem scale_by (h : Power a T R K) {s : ℝ} (hs : 0 ≤ s) :
    Power a (s*T) (s*R) (s*K) := by
  refine ⟨mul_nonneg hs h.scale, mul_nonneg hs h.signal, mul_nonneg hs h.defect, ?_⟩
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left h.le (pow_nonneg hs (a+1))).trans
    (le_of_eq (by ring))

end Power
end WBBoundary
