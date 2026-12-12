import Profiles

/-! # A uniform perturbation ball for every accepted list -/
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

open Filter Topology
variable {c : Circuits ι r C}
  {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Matrix β α ℂ}

theorem mix_ball {X B : Operator ι β} {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hL : L.Nonempty) (hx : X ∈ tested β L) (hh : B.IsHermitian)
    (hb : ‖B‖ ≤ z * whiteRad ι β) :
    mix X (white ι β) z + B ∈ tested β L := by
  have he : ‖z⁻¹ • B‖ ≤ whiteRad ι β := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_le_iff₀ hz]
    exact hb
  have h := PointedCone.smul_mem _ hz.le
    (white_ball hL (hh.smul (by simp [IsSelfAdjoint])) he)
  rw [smul_add,smul_inv_smul₀ hz.ne'] at h
  rw [mix,add_assoc]
  exact (tested _ _).add_mem (PointedCone.smul_mem _ (sub_nonneg.mpr hz'.le) hx) h

theorem Design.exact_profile (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let X := line (base ι A) w t
      X.PosSemidef ∧ X.trace = 1 ∧ Werner X ∧
      Y X = (((1+t*massSlope w)⁻¹ * t : ℝ):ℂ) • gramOf w ∧
      ∀ L, X ∈ tested β L ↔ Allowed r L := by
  have hn := d.sites
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  filter_upwards [d.line_membership ha hm hd,self_mem_nhdsWithin] with t hmem ht
  obtain ⟨hs,ht',hr,hk⟩ := line_values c q hd d.center d.positive d.circuit
    (base_trace ha) (base_zero ha hm.le) ht
  refine ⟨tested_positive (hmem _ (top_allowed c.order)),ht',line_werner,?_,?_⟩
  · rw [line,ray,Y_real,Y_add,base_zero ha hm.le,zero_add,Y_real,
      inverse hd (gram_centered d.center),smul_smul,Complex.ofReal_mul]
  intro L
  refine ⟨?_,hmem L⟩
  intro hx
  by_contra hL
  have h := quadratic c (allowed_not.mp hL) d.room hx
  rw [hk,mul_zero,hr] at h
  exact (sq_pos_of_pos hs).not_ge h

theorem Design.interior (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let δ := fraction ι r C (target w t)
      0 < δ * whiteRad ι β ∧ ∀ L, Allowed r L →
        ∀ B : Operator ι β, B.IsHermitian → ‖B‖ ≤ δ * whiteRad ι β →
          noisy c (base ι A) w t + B ∈ tested β L := by
  filter_upwards [d.profile ha hm hd,d.line_membership ha hm hd] with t hp hmem
  refine ⟨mul_pos hp.noise.1 whiteRad_pos,fun L hL B hh hb => ?_⟩
  have hx := hmem L hL
  obtain ⟨π,hπ,_⟩ := hL
  exact mix_ball hp.noise.1 hp.noise.2 ⟨π,hπ⟩ hx hh hb

end WBBoundary.Classification
