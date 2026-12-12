import CenterCorrection

/-! # Physical mass and distance lower bounds -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Physical
variable {α β J : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {r a : ℕ} {C ε t : ℝ}
  {L : Set (Setoid α)} {X Z : Operator α β} {v : α → J}

def correctedGram (v : α → J) (ε : ℝ) : Mat α := gramOf v + (ε:ℂ) • Pzero α

def Da (α : Type*) [Fintype α] (r a : ℕ) (C : ℝ) := D (Fintype.card α) r a C (H α)

omit [DecidableEq α] in
theorem Da_pos (c : Circuits α r C) (hn : 0 < Fintype.card α) (a : ℕ) :
    0 < Da α r a C := by
  have hr := c.rho_pos hn
  have hh := H_pos α
  have hc := zero_lt_one.trans_le c.size
  unfold Da D bZero
  positivity

omit [Nonempty β] in
theorem corrected_readings (c : Circuits α r C) (hv : ∑ i, v i = 0)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (hY : Y X = correctedGram v ε) :
    (observables β c).R X = signal v + ε * signal (@centeredBasis α _ _) ∧
    (observables β c).K X = ε * kappa c := by
  rw [R_apply,K_apply,hY,correctedGram,Pzero,trace_add,trace_smul,smul_eq_mul,
    gram_trace,gram_trace,map_add,map_smul,target_null c _ hv hc,
    gram_defect,smul_eq_mul,zero_add,Complex.add_re,Complex.ofReal_re,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
  exact ⟨rfl,rfl⟩

theorem mass_lower (c : Circuits α r C) (hL : AtLeast (r+a) L)
    (hn : r+a < Fintype.card α) (hv : ∑ i, v i = 0)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (hε : 0 ≤ ε) (hx : X ∈ tested β L) (hY : Y X = correctedGram v ε) :
    signal v ^ (a+1) ≤ Da α r a C * (kappa c)^a * (X.trace.re * ε^a) := by
  obtain ⟨hr,hk⟩ := corrected_readings c hv hc hY
  exact ((generated c hL (by omega)).power hn hx).mass_lower (signal_nonneg v)
    (by rw [hr]; exact le_add_of_nonneg_right (mul_nonneg hε (signal_nonneg _))) hk.le

omit [InnerProductSpace ℂ J] in
theorem cost_strict (c : Circuits α r C) (ha : 0 < a) (hn : r+a < Fintype.card α)
    (hs : 0 < signal v) :
    0 < signal v ^ (a+1) / (Da α r a C * (kappa c)^a) :=
  div_pos (pow_pos hs _) (mul_pos (Da_pos c (by omega) _) (pow_pos (kappa_pos c (by omega)) _))

def line (Z : Operator α β) (v : α → J) (t : ℝ) : Operator α β :=
  ray Z (E β (gramOf v)) (massSlope v) t

theorem distance_lower (c : Circuits α r C) (hL : AtLeast (r+a) L)
    (ha : 0 < a) (hn : r+a < Fintype.card α) (hd : Fintype.card α - 1 ≤ Fintype.card β)
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (ht : Z.trace = 1) (hz : Y Z = 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ X ∈ tested β L, X.trace = 1 →
      l * t ^ exponent a ≤ ‖X-line Z v t‖ := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  have p := section_path c hd q ht hz hv hs hc
  have hb := Da_pos c (by omega) a
  have hq : 0 < signal v / (1+massSlope v) := div_pos hs (by linarith [p.nonneg])
  have hl := lower_pos a hb hq (slope_pos (observables β c))
  refine ⟨_,Real.rpow_pos_of_pos hl (a:ℝ)⁻¹,?_⟩
  intro t hT X hx hm
  obtain ⟨_,hr,hk⟩ := p.along hT
  refine lower_root ha hT.1 hl.le (norm_nonneg _) ?_
  exact Readings.distance_lower ((generated c hL (by omega)).power hn hx)
    (by rw [mass_apply,hm,Complex.one_re]) hb hq hT hr hk

theorem noise_lower (c : Circuits α r C) (hL : AtLeast (r+a) L)
    (ha : 0 < a) (hn : r+a < Fintype.card α) (hd : Fintype.card α - 1 ≤ Fintype.card β)
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (ht : Z.trace = 1) (hz : Y Z = 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
      mix (line Z v t) (white α β) z ∈ tested β L → l * t ^ exponent a ≤ z := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  have p := section_path c hd q ht hz hv hs hc
  have hb := Da_pos c (by omega) a
  let s := signal v / (1+massSlope v)
  let d := max s (cap α r C)
  have hq : 0 < s := div_pos hs (by linarith [p.nonneg])
  have hQ : s ≤ d := le_max_left _ _
  have hl := lower_pos a hb hq (hq.trans_le hQ)
  obtain ⟨hw,hwr,hwk⟩ := white_bounds (β:=β) c q
  refine ⟨_,Real.rpow_pos_of_pos hl (a:ℝ)⁻¹,?_⟩
  intro t hT z hZ hx
  obtain ⟨hu,hr,hk⟩ := p.along hT
  refine lower_root ha hT.1 hl.le hZ.1 ?_
  exact Readings.noise_lower ((generated c hL (by omega)).power hn hx) hu hw hb hq hT hZ
    hr hk hwr hQ (hwk.trans (le_max_right _ _))

end WBBoundary.Physical
