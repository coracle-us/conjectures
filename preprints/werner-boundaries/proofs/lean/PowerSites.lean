import CircuitCuts

/-! # Selecting pivot sites without an ordering of the sites -/
noncomputable section
open Finset
namespace WBBoundary

def rho (n r : ℕ) (C : ℝ) : ℝ := 2 * r * C * Real.sqrt n

def bZero (n r : ℕ) (C : ℝ) : ℝ := 1 / rho n r C

def D (n r a : ℕ) (C H : ℝ) : ℝ :=
  H * ((C+1) / bZero n r C) ^ (2*(a+1))

variable {α E Y : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {a r : ℕ} {C h b : ℝ} {x : α → E} {y : α → Y} {U S : Finset α} {i : α}

omit [NormedSpace ℂ Y] in
theorem split_sites (hu : U.card = r + a) (hr : 1 ≤ r) (hb : ∀ Q ⊆ U, Q.card = r →
    ∃ i ∈ Q, b ≤ ‖y i‖) :
    ∃ S T : Finset α, ∃ i, S ⊆ U ∧ S.card + 1 = r ∧ i ∈ U ∧ i ∉ S ∧
      T ⊆ U ∧ T.card = a ∧ Disjoint T (insert i S) ∧
      b ≤ ‖y i‖ ∧ ∀ k ∈ T, b ≤ ‖y k‖ := by
  let small := U.filter (fun i => ‖y i‖ < b)
  have hs : small ⊆ U := filter_subset _ _
  have hc : small.card ≤ r - 1 := by
    by_contra! h
    obtain ⟨Q,hq,hqr⟩ := exists_subset_card_eq (s := small) (n := r) (by omega)
    obtain ⟨i,hi,hbi⟩ := hb Q (hq.trans hs) hqr
    exact ((mem_filter.mp (hq hi)).2).not_ge hbi
  obtain ⟨S,hsS,hSU,hSr⟩ := exists_subsuperset_card_eq hs hc (by omega)
  obtain ⟨i,hi,his⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := U) (by omega)
  have hS : S.card + 1 = r := by omega
  have hSi := insert_subset_iff.mpr ⟨hi,hSU⟩
  have hb' (k : α) (hk : k ∈ U) (hkS : k ∉ S) : b ≤ ‖y k‖ :=
    le_of_not_gt (fun he => hkS (hsS (mem_filter.mpr ⟨hk,he⟩)))
  refine ⟨S, U \ insert i S, i, hSU, hS, hi, his, sdiff_subset, ?_,
    disjoint_left.mpr (fun _ hk => (mem_sdiff.mp hk).2), hb' i hi his, ?_⟩
  · rw [card_sdiff_of_subset hSi, hu, card_insert_of_notMem his, hS]
    omega
  intro k hk
  exact hb' k (mem_sdiff.mp hk).1 (fun g => (mem_sdiff.mp hk).2 (mem_insert_of_mem g))

variable [Fintype α]

omit [DecidableEq α] [Fintype α] in
theorem Circuits.weight (c : Circuits α r C) : 1 ≤ (r : ℝ) * C :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast c.order) c.size

omit [DecidableEq α] in
theorem Circuits.rho_pos (c : Circuits α r C) (hn : 0 < Fintype.card α) :
    0 < rho (Fintype.card α) r C := by
  unfold rho
  have : 0 < C := zero_lt_one.trans_le c.size
  have : 0 < r := c.order
  positivity

theorem Outputs.pivot_scale (o : Outputs U x y h) (c : Circuits α r C)
    (hn : 0 < Fintype.card α) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ h ∧ b * rho (Fintype.card α) r C = Real.sqrt (signal y) ∧
      (b ≤ Real.sqrt (defect c y) ∨ ∀ Q ⊆ U, Q.card = r → ∃ i ∈ Q, b ≤ ‖y i‖) := by
  have hr := c.rho_pos hn
  let b := Real.sqrt (signal y) / rho (Fintype.card α) r C
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) hr.le
  have heq : b * rho (Fintype.card α) r C = Real.sqrt (signal y) :=
    div_mul_cancel₀ _ hr.ne'
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun i => ‖y i‖) (card_pos.mp (by rwa [card_univ]))
  have hmax : 2 * ((r : ℝ) * C) * b ≤ ‖y m‖ := by
    have hsum : signal y ≤ ∑ _ : α, ‖y m‖ ^ 2 :=
      sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hm i hi) _)
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    have hs := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), ← heq] at hs
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt (Fintype.card α) by positivity)
    exact (show Real.sqrt (Fintype.card α) * (2 * ((r : ℝ) * C) * b) =
      b * rho (Fintype.card α) r C by unfold rho; ring).le.trans hs
  have hscale : b ≤ r * C * b := le_mul_of_one_le_left hb c.weight
  have hbm : b ≤ ‖y m‖ := by linarith
  refine ⟨b,hb,hbm.trans (o.norm_le m), heq, ?_⟩
  by_cases he : b ≤ Real.sqrt (defect c y)
  · exact Or.inl he
  right
  intro Q _ hq
  by_contra! hnq
  have hm' : m ∉ Q := fun g => (hnq m g).not_ge hbm
  have hs := c.spread y hq hm' (fun i hi => (hnq i hi).le)
  linarith

end WBBoundary
