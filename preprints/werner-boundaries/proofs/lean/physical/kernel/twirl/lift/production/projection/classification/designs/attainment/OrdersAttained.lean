import Threshold

/-! # Exact thresholds at the two-sided power scales -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

variable {P : PointedCone ℝ (Operator ι β)} {J : Type}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {w : ι → J}
  {Z : Operator ι β} {a r : ℕ} {C t l u z d : ℝ} {c : Circuits ι r C}

def growth (Z : Operator ι β) (w : ι → J) : ℝ :=
  width ι β ^ 2 * (‖white ι β‖ + (‖Z‖ + ‖E β (gramOf w)‖))

theorem optimal_bounds (hm : 0 ≤ massSlope w)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : (line Z w t).trace = 1)
    (hb : Bounds (observables β c) P (line Z w t) (white ι β) l u)
    (ho : Optimal P (line Z w t) z d) :
    l ≤ z ∧ z ≤ u ∧ l / width ι β ≤ d ∧ d ≤ u * growth Z w := by
  obtain ⟨hz,hiff,Y,⟨hY,hYt⟩,rfl,hmin⟩ := ho
  obtain ⟨b,hb',hmem,hhigh⟩ := hb.2.2
  refine ⟨hb.1 z hz ((hiff z hz).mpr le_rfl),((hiff b hb').mp hmem).trans hhigh,?_,?_⟩
  · rw [div_le_iff₀ width_pos,mul_comm]
    exact (hb.2.1 Y hY (by rw [mass_apply,hYt,Complex.one_re])).trans (traceNorm_lower _)
  have h := hmin _ ⟨hmem,mix_trace hx (white_trace _ _) b⟩
  refine h.trans ((traceNorm_upper _).trans ?_)
  have hu := (mix_bound hm ht hb'.1 Z (E β (gramOf w)) (white ι β)).trans
    (mul_le_mul_of_nonneg_right hhigh (by positivity))
  rw [growth,mul_left_comm u]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

def SharpMinimum (P : PointedCone ℝ (Operator ι β)) (Z : Operator ι β) (w : ι → J) (a : ℕ) : Prop :=
  ∃ l h δ : ℝ, 0 < l ∧ 0 < h ∧ 0 < δ ∧ ∀ t ∈ Set.Ioc 0 δ,
    ∃ z d : ℝ, Optimal P (line Z w t) z d ∧
      if a = 0 then z = 0 ∧ d = 0 else
        l * t ^ exponent a ≤ z ∧ z ≤ h * t ^ exponent a ∧
        l * t ^ exponent a ≤ d ∧ d ≤ h * t ^ exponent a

theorem sharp_minimum (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (ht : Z.trace = 1) (hz : Y Z = 0)
    (hc : IsCompact (normalized P)) (hw : white ι β ∈ P)
    (h : Sharp (observables β c) P Z (E β (gramOf w)) (white ι β) (massSlope w) a) :
    SharpMinimum P Z w a := by
  obtain ⟨l,u,δ,hl,hu,hδ,H⟩ := h
  have hn := d.room
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have p := section_path c hd q ht hz d.center d.positive d.circuit
  have hp := width_pos (ι:=ι) (β:=β)
  refine ⟨l / width ι β,max u (u * growth Z w),min 1 δ,div_pos hl hp,
    hu.trans_le (le_max_left _ _),lt_min zero_lt_one hδ,?_⟩
  intro t hT
  have h1 := H t ⟨hT.1,hT.2.trans (min_le_right _ _)⟩
  have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨hT.1.le,hT.2.trans (min_le_left _ _)⟩
  have ht' := (line_values c q hd d.center d.positive d.circuit ht hz hT.1).2.1
  by_cases ha : a = 0
  · rw [if_pos ha] at h1
    exact ⟨0,0,optimal_zero hw h1 ht',by simp [ha]⟩
  rw [if_neg ha] at h1
  obtain ⟨z,dist,ho⟩ := optimal_exists hc hw ht'
  obtain ⟨hlz,huz,hld,hud⟩ := optimal_bounds p.nonneg ht1 ht' h1 ho
  have ht0 := Real.rpow_nonneg hT.1.le (exponent a)
  refine ⟨z,dist,ho,?_⟩
  rw [if_neg ha]
  refine ⟨(mul_le_mul_of_nonneg_right (div_le_self hl.le width_one) ht0).trans hlz,
    huz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0),?_,hud.trans ?_⟩
  · rw [div_mul_eq_mul_div]; exact hld
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht0

end WBBoundary.Attainment
