import PortScalar

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr.Pair


variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {i j X Y Z : Finset α} {w g : α → ℝ} {l : ℝ}

lemma Q_active (hI : d.I.Nonempty) (hS : d.S.Nonempty) : d.Q.Nonempty := by
  obtain ⟨i,hi⟩ := hI
  obtain ⟨X,hx⟩ := Cne hS i hi
  exact ⟨X,(memC.mp hx).1⟩

lemma P_active (hI : d.I.Nonempty) (hS : d.S.Nonempty) : d.P.Nonempty := by
  have h := Q_active (d := d.flip) (by rw [flip_I]; exact hI) (by rw [flip_S]; exact hS)
  rw [flip_Q] at h; exact h

lemma common_le (d : Pair α) (hw : ∀ x, 0 < w x) : volume w d.common ≤ volume w d.Q :=
  sum_le_sum_of_subset_of_nonneg inter_subset_left (fun X _ _ => (coin_pos hw X).le)

theorem Port.refined (h : d.Port w g l) (hI : d.I.Nonempty) (hS : d.S.Nonempty)
    {k : ℕ} (hk : 0 < k) (hb : d.Bounded k) :
    (l * volume w d.S - volume w (d.P \ d.Q))^2 ≤
       volume w d.S * l * volume w d.common * (1 - volume w d.common / (k * volume w d.Q)) ∧
    (3 + volume w d.common / (k * volume w d.Q)) * volume w d.I * volume w d.S ≤
       4 * volume w d.Q * volume w d.P := by
  have hq := Q_active hI hS
  have hp := volume_pos h.pos hq
  have hs := volume_pos h.pos hS
  have hv := volume_nn h.pos d.common
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  have hl := pos_of_mul_pos_left (h.constant.symm ▸ volume_pos h.pos hI :
    0 < l * volume w d.Q) hp.le
  have he := reserve_scalar hp hs hl hk' h.constant h.identity (h.lower hb) (h.upper hI hq)
  have hc : volume w d.common / (k * volume w d.Q) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos hk' hp)]
    linarith only [common_le d h.pos,mul_le_mul_of_nonneg_right h1 hp.le]
  refine ⟨he,?_⟩
  rw [volume_common]
  exact (odds_scalar hp hs hl hv h.constant (by positivity) hc
    (fun hv' => div_pos hv' (mul_pos hk' hp)) he).1

theorem Port.sharp (h : d.Port w g l) (hI : d.I.Nonempty) (hS : d.S.Nonempty) :
    0 < volume w d.Q ∧ 0 < volume w d.P ∧
    3 * volume w d.I * volume w d.S < 4 * volume w d.Q * volume w d.P ∧
    (l * volume w d.S - volume w (d.P \ d.Q))^2 ≤ volume w d.S * l * volume w d.common ∧
    (0 < volume w d.common →
      (l * volume w d.S - volume w (d.P \ d.Q))^2 < volume w d.S * l * volume w d.common) := by
  obtain ⟨k,hk,hb⟩ := d.bounded
  have hp := volume_pos h.pos (Q_active hI hS)
  have hs := volume_pos h.pos hS
  have hv := volume_nn h.pos d.common
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  have hl := pos_of_mul_pos_left (h.constant.symm ▸ volume_pos h.pos hI :
    0 < l * volume w d.Q) hp.le
  have hc : volume w d.common / (k * volume w d.Q) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos hk' hp)]
    linarith only [common_le d h.pos,mul_le_mul_of_nonneg_right h1 hp.le]
  refine ⟨hp,volume_pos h.pos (P_active hI hS),?_⟩
  rw [volume_common]
  exact (odds_scalar hp hs hl hv h.constant (by positivity) hc
    (fun hv' => div_pos hv' (mul_pos hk' hp)) (h.refined hI hS hk hb).1).2


/-- Main statement with the same ordering of marks and stripped cells as in ONEPORT. -/
theorem tested_contraction (d : Pair α) (w g : α → ℝ) (l : ℝ) (hw : ∀ x, 0 < w x)
    (hI : d.I.Nonempty) (hS : d.S.Nonempty)
    (hr : ∀ i ∈ d.I, (∑ X ∈ d.P with i ⊆ X, ∑ x ∈ X \ i, g x) = 1)
    (hc : ∀ X ∈ d.P, (∑ i ∈ d.I with i ⊆ X, ∑ x ∈ X \ i, g x / w x) = l) :
    l = volume w d.I / volume w d.P ∧
    0 < volume w d.P ∧ 0 < volume w d.Q ∧
    3 * volume w d.I * volume w d.S < 4 * volume w d.P * volume w d.Q ∧
    (l * volume w d.S - volume w (d.Q \ d.P))^2 ≤ volume w d.S * l * volume w d.common ∧
    (0 < volume w d.common →
      (l * volume w d.S - volume w (d.Q \ d.P))^2 < volume w d.S * l * volume w d.common) := by
  have h : d.flip.Port w g l := by
    refine ⟨hw,?_,?_⟩
    · simp only [C,flip_I,flip_Q,step]; exact hr
    simp only [rows,flip_I,flip_Q,step,Pi.div_apply]; exact hc
  have h1 : d.flip.common = d.common := by rw [common,common,flip_Q,flip_P,inter_comm]
  have he := h.constant
  have hs := h.sharp (by rwa [flip_I]) (by rwa [flip_S])
  rw [flip_Q,flip_I] at he
  rw [flip_Q,flip_P,flip_I,flip_S,h1] at hs
  exact ⟨(eq_div_iff hs.1.ne').mpr he,hs⟩

end Corr.Pair
