import PowersBetween

/-! # Interior membership or strict exclusion throughout each interval -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
open WBBoundary.Rational Filter Topology
namespace WBBoundary.Intervals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

variable {L : Set (Setoid ι)} {r : ℕ} {z y : ℝ} {Z : Operator ι β}
  {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {w : ι → J}

theorem beyond_interior (hL : L.Nonempty) (ht : X.trace = 1)
    (hx : mix X (white ι β) y ∈ tested β L) (hy : y < z) (hz : z < 1) :
    Robust (mix X (white ι β) z) L := by
  have hp := sub_pos.mpr (hy.trans hz)
  let v := (z-y)/(1-y)
  have hv : 0 < v := div_pos (sub_pos.mpr hy) hp
  have hv' : v < 1 := (div_lt_one hp).mpr (by linarith)
  have he : mix (mix X (white ι β) y) (white ι β) v = mix X (white ι β) z := by
    rw [mix,mix,mix,smul_add,smul_smul,smul_smul,add_assoc,← add_smul]
    have he₁ : (1-v)*(1-y) = 1-z := by unfold v; field_simp; ring
    have he₂ : (1-v)*y + v = z := by unfold v; field_simp; ring
    rw [he₁,he₂]
  refine robust_hull hL (mix_trace ht (white_trace ι β) z)
    (mul_pos hv (whiteRad_pos (ι:=ι) (β:=β))) ?_
  intro B hB hb
  rw [← he]
  exact mix_ball hv hv' hL hx hB hb

def band (k : ℕ) (t : ℝ) := Set.Ioo (gate k t) (2 * gate k t)

def Correct (r k : ℕ) (L : Set (Setoid ι)) (X : Operator ι β) : Prop :=
  (X ∈ separable β L ↔ excess r L ≤ k) ∧ (excess r L ≤ k → Robust X L)

theorem band_correct (hL : L.Nonempty) (h : SharpMinimum (tested β L) Z w (excess r L))
    (ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (line Z w t).trace = 1) (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ band k t,
      Correct r k L (mix (line Z w t) (white ι β) z) := by
  obtain ⟨l,u,δ,hl,hu,hδ,H⟩ := h
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc 0 δ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨δ,hδ,Set.Subset.rfl⟩
  by_cases hk : excess r L ≤ k
  · have hh : ∀ᶠ t in 𝓝[>] (0:ℝ),
        excess r L ≠ 0 → u * t ^ exponent (excess r L) < gate k t := by
      by_cases he : excess r L = 0
      · exact Eventually.of_forall fun _ h => False.elim (h he)
      filter_upwards [power_lt (exponent_larger (Nat.pos_of_ne_zero he) hk) zero_lt_one u]
        with t h
      intro _
      simpa [gate] using h
    filter_upwards [hs,hh,ht,gate_range k] with t hs' hh' hx h'
    obtain ⟨y,d,ho,he⟩ := H t hs'
    have hy : y < gate k t := by
      by_cases ha : excess r L = 0
      · rw [if_pos ha] at he
        exact he.1.trans_lt h'.1
      rw [if_neg ha] at he
      exact he.2.1.trans_lt (hh' ha)
    intro z hz
    have hR := beyond_interior hL hx ((ho.2.1 y ho.1).mpr le_rfl)
      (hy.trans hz.1) (hz.2.trans h'.2.2)
    exact ⟨⟨fun _ => hk,fun _ => hR.mem⟩,fun _ => hR⟩
  have he := lt_of_not_ge hk
  filter_upwards [hs,power_lt (exponent_smaller he) hl 2,gate_range k] with t hs' hh h'
  obtain ⟨y,d,ho,hy⟩ := H t hs'
  rw [if_neg (show excess r L ≠ 0 by omega)] at hy
  intro z hz
  refine ⟨⟨?_,fun h => False.elim (hk h)⟩,fun h => False.elim (hk h)⟩
  intro hx
  have hzz : z ∈ Set.Icc (0:ℝ) 1 := ⟨(h'.1.trans hz.1).le,(hz.2.trans h'.2.2).le⟩
  have hzy := (ho.2.1 z hzz).mp (hull_le hx)
  exact False.elim ((lt_of_lt_of_le (hz.2.trans hh) hy.1).not_ge hzy)

end WBBoundary.Intervals
