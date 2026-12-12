import Family

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Corr

theorem sandwich (K : Type) [Field K] [Fintype K] :
    4*(Fintype.card K : ℝ)/(3*Fintype.card K + 1) ≤ fieldConstant K ∧
    fieldConstant K ≤ 1/(factor (Fintype.card K))^2 :=
  ⟨lower K,finite_field_upper K⟩

lemma order_sufficient (x y : ℝ)
    (h : (x=2 ∧ 3 ≤ y) ∨ (x=3 ∧ 8 ≤ y) ∨ (x=4 ∧ 28 ≤ y)) :
    1/(factor x)^2 < 4*y/(3*y+1) := by
  have hp : 1 ≤ x := by rcases h with h | h | h <;> linarith [h.1]
  have hy : 0 < y := by rcases h with h | h | h <;> linarith [h.2]
  have hs : (1414213:ℝ)/1000000 ≤ Real.sqrt 2 := by
    rw [← sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  apply (div_lt_div_iff₀ (pow_pos (factor_pos _ hp) _) (by positivity)).mpr
  have h₂ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
      (hw : 3*b+1 < 4*b*a^2) (ht : b ≤ y) (hl : a ≤ factor x) :
      1*(3*y+1) < 4*y*(factor x)^2 := by
    have hl' : b*(3*y+1)<b*(4*y*a^2) := by
      nlinarith [mul_lt_mul_of_pos_left hw hy]
    have hr := (mul_lt_mul_iff_right₀ hb).mp hl'
    rw [one_mul]
    exact hr.trans_le (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha (ha.trans hl)).mpr hl) (by positivity))
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · apply h₂ (914213/1000000) 3 (by norm_num) (by norm_num) (by norm_num) h
    unfold factor; linarith
  · apply h₂ (885617/1000000) 8 (by norm_num) (by norm_num) (by norm_num) h
    unfold factor; linarith
  apply h₂ (871319/1000000) 28 (by norm_num) (by norm_num) (by norm_num) h
  unfold factor; linarith

theorem compare (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
    (h : (Fintype.card K=2 ∧ 3 ≤ Fintype.card L) ∨ (Fintype.card K=3 ∧ 8 ≤ Fintype.card L) ∨
      (Fintype.card K=4 ∧ 28 ≤ Fintype.card L)) :
    fieldConstant K < fieldConstant L :=
  (finite_field_upper K).trans_lt ((order_sufficient _ _ (by exact_mod_cast h)).trans_le (lower L))

end Twin

