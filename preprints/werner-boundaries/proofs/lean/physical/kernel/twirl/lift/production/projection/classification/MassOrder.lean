import Effective

/-! # Two-sided estimates at the exact cost exponent of every nonempty list -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Classification
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}
  {L : Set (Setoid ι)} {r : ℕ} {C : ℝ}

variable {c : Circuits ι r C}

def MassOrder (β : Type) [Fintype β] [DecidableEq β] (L : Set (Setoid ι))
    (w : ι → J) (a : ℕ) : Prop :=
  ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
    (∀ X ∈ tested β L, Y X = correctedGram w ε → l ≤ X.trace.re * ε^a) ∧
    (∃ X ∈ tested β L, Werner X ∧ Y X = correctedGram w ε ∧ X.trace.re * ε^a ≤ h)

omit [FiniteDimensional ℂ J] in
theorem Design.lower (d : Design c w) (hL : L.Nonempty) :
    ∃ l : ℝ, 0 < l ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ X ∈ tested β L,
      Y X = correctedGram w ε → l ≤ X.trace.re * ε^(excess r L) := by
  have hn := d.room
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  by_cases h : excess r L = 0
  · refine ⟨signal w / H ι,div_pos d.positive (H_pos _),?_⟩
    intro ε hε X hx hY
    have hR := (corrected_readings c d.center d.circuit hY).1
    have hb := (positive_bounds c q (tested_positive hx)).2.1
    rw [hR] at hb
    rw [h,pow_zero,mul_one,div_le_iff₀ (H_pos _),mul_comm]
    exact (le_add_of_nonneg_right (mul_nonneg hε (signal_nonneg _))).trans hb
  have hp := Nat.pos_of_ne_zero h
  obtain ⟨hc,hk⟩ := excess_power hL hn hp
  refine ⟨_,cost_strict c hp hk d.positive,?_⟩
  intro ε hε X hx hY
  rw [div_le_iff₀ (mul_pos (Da_pos c (by omega) _) (pow_pos (kappa_pos c (by omega)) _)),
    mul_comm]
  exact mass_lower c hc hk d.center d.circuit hε hx hY

theorem Design.mass_order (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hL : L.Nonempty) :
    MassOrder β L w (excess r L) := by
  obtain ⟨l,hl,hl'⟩ := d.lower (β:=β) hL
  obtain ⟨M,hM⟩ := d.list_upper hd hL
  refine ⟨l,max 1 M,hl,zero_lt_one.trans_le (le_max_left _ _),fun ε hε => ⟨hl' _ hε.1.le,?_⟩⟩
  obtain ⟨X,hX,hY,hB⟩ := hM ε hε
  refine ⟨_,twirl_tested hX,invariant _,(twirl_Y X).trans hY,?_⟩
  rw [twirl_trace,mul_comm]
  exact hB.trans (le_max_right _ _)

end WBBoundary.Classification
