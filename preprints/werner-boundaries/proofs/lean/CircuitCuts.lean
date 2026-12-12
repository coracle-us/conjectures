import ColumnOps

/-! # Contracting a circuit to one input factor -/
noncomputable section
open Finset
namespace WBBoundary
variable {α E Y : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {r : ℕ} {C h e : ℝ} {x : α → E} {y : α → Y} {U S : Finset α} {i j : α}

theorem Outputs.residual (o : Outputs U x y h) (hi : i ∈ U) (hs : S ⊆ U)
    (a : α → ℂ) (ha : 1 ≤ ‖a i‖) (he : ‖a i • y i + ∑ k ∈ S, a k • y k‖ ≤ e) :
    ∃ d, Residual x i S d ∧ d * ‖y i‖ ≤ e := by
  by_cases hy : ‖y i‖ = 0
  · refine ⟨_, ⟨fun _ => 0, rfl⟩, ?_⟩
    rw [hy, mul_zero]
    exact (norm_nonneg _).trans he
  obtain ⟨f,hf,hfi,hfk⟩ := o.contraction i hi
  let b := a i * (‖y i‖ : ℂ)
  have hb : ‖b‖ = ‖a i‖ * ‖y i‖ := by simp [b]
  have hb' : b ≠ 0 := norm_pos_iff.mp (by
    rw [hb]
    exact mul_pos (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)))
  have hrep : ∀ k, ∃ z : ℂ, k ∈ S → f (y k) = z • x k := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨z,hz⟩ := hfk k (hs hk)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0, fun h => False.elim (hk h)⟩
  choose z hz using hrep
  let v : α → ℂ := fun k => b⁻¹ * (a k * z k)
  have heq : b • (x i + ∑ k ∈ S, v k • x k) =
      f (a i • y i + ∑ k ∈ S, a k • y k) := by
    rw [smul_add, map_add, map_smul, hfi, smul_smul, Finset.smul_sum, map_sum]
    refine congrArg (b • x i + ·) (sum_congr rfl ?_)
    intro k hk
    rw [map_smul, hz k hk, smul_smul, smul_smul]
    simp [v, ← mul_assoc, hb']
  refine ⟨_, ⟨v,rfl⟩, ?_⟩
  have hl : ‖y i‖ ≤ ‖b‖ := by
    rw [hb]
    exact le_mul_of_one_le_left (norm_nonneg _) ha
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ?_
  rw [← norm_smul, heq]
  exact (hf _).trans he

variable [Fintype α]

theorem Outputs.cut (o : Outputs U x y h) (c : Circuits α r C)
    (hi : i ∈ U) (hs : S ⊆ U) (his : i ∉ S) (hc : S.card = r) :
    ∃ d, Residual x i S d ∧ d * ‖y i‖ ≤ Real.sqrt (defect c y) := by
  have hcard : (insert i S).card = r + 1 := by rw [card_insert_of_notMem his, hc]
  apply o.residual hi hs (c.coeff (insert i S)) (c.lower _ hcard i (mem_insert_self _ _))
  have he := c.estimate y hcard
  rwa [sum_insert his] at he

theorem Outputs.cut_extra (o : Outputs U x y h) (c : Circuits α r C)
    (hi : i ∈ U) (hs : S ⊆ U) (his : i ∉ S) (hc : S.card + 1 = r)
    (hj : j ∉ S) (hji : j ≠ i) :
    ∃ d, Residual x i S d ∧ d * ‖y i‖ ≤ Real.sqrt (defect c y) + C * ‖y j‖ := by
  have hj' : j ∉ insert i S := skip_insert.mpr ⟨hji,hj⟩
  let T := insert j (insert i S)
  have hcard : T.card = r + 1 := by
    rw [show T = insert j (insert i S) from rfl, card_insert_of_notMem hj',
      card_insert_of_notMem his, hc]
  apply o.residual hi hs (c.coeff T) (c.lower _ hcard i (mem_insert_of_mem (mem_insert_self _ _)))
  have hjc := c.upper T hcard j (mem_insert_self _ _)
  have he := c.estimate y hcard
  let a := c.coeff T j • y j
  let b := c.coeff T i • y i + ∑ k ∈ S, c.coeff T k • y k
  have he' : ‖a + b‖ ≤ Real.sqrt (defect c y) := by
    change ‖∑ k ∈ insert j (insert i S), c.coeff T k • y k‖ ≤ _ at he
    rwa [sum_insert hj', sum_insert his] at he
  have ha : ‖a‖ ≤ C * ‖y j‖ := by
    rw [show a = c.coeff T j • y j from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right hjc (norm_nonneg _)
  exact (show ‖b‖ ≤ ‖a+b‖ + ‖a‖ by simpa using norm_sub_le (a+b) a).trans
    (add_le_add he' ha)

theorem Circuits.spread (c : Circuits α r C) (y : α → Y) (hc : S.card = r)
    (hi : i ∉ S) {b : ℝ} (hb : ∀ k ∈ S, ‖y k‖ ≤ b) :
    ‖y i‖ ≤ Real.sqrt (defect c y) + (r : ℝ) * C * b := by
  let a := c.coeff (insert i S)
  have hcard : (insert i S).card = r+1 := by rw [card_insert_of_notMem hi, hc]
  have he := c.estimate y hcard
  rw [sum_insert hi] at he
  let z := ∑ k ∈ S, a k • y k
  have hsz : ‖z‖ ≤ (r : ℝ) * C * b := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, C * b := by
        apply sum_le_sum
        intro k hk
        rw [norm_smul]
        exact mul_le_mul (c.upper _ hcard _ (mem_insert_of_mem hk)) (hb k hk)
          (norm_nonneg _) (zero_le_one.trans c.size)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc, mul_assoc]
  have hp : ‖y i‖ ≤ ‖a i • y i‖ := by
    rw [norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) (c.lower _ hcard _ (mem_insert_self _ _))
  exact hp.trans ((show ‖a i • y i‖ ≤ ‖a i • y i + z‖ + ‖z‖ by
    simpa using norm_sub_le (a i • y i + z) z).trans (add_le_add he hsz))

end WBBoundary
