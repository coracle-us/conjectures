import Transfer

/-! # Simultaneous acceptance and exclusion for the noisy state -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace WBBoundary.Lift
variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
  {A : Matrix β α ℂ} {L : Set (Setoid ι)} {X : Operator ι β}

open Filter Topology
variable {γ J : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {v : ι → J}
  {r : ℕ} {C t : ℝ} {B : Matrix β γ ℂ}

def Allowed (r : ℕ) (L : Set (Setoid ι)) : Prop := ∃ π ∈ L, (singles π).card ≤ r

theorem allowed_not : ¬ Allowed r L ↔ AtLeast (r+1) L := by
  simp [Allowed,AtLeast]

omit [Nonempty β] in
theorem white_werner : Werner (white ι β) := by
  exact werner_smul _ (werner_of_commute (fun _ => Commute.one_right _))

omit [Nonempty α] in
theorem line_werner : Werner (line (base ι A) v t) :=
  werner_smul _ (werner_add (base_werner A) (werner_smul _ (E_werner _)))

omit [Nonempty α] in
theorem noisy_werner (c : Circuits ι r C) : Werner (noisy c (base ι A) v t) :=
  werner_add (werner_smul _ line_werner) (werner_smul _ white_werner)

theorem noisy_definite {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hx : X.PosSemidef) :
    (mix X (white ι β) z).PosDef := by
  have hw : (white ι β).PosDef :=
    PosDef.one.smul (by positivity : 0 < (Fintype.card (Word ι β):ℝ)⁻¹)
  exact PosDef.posSemidef_add (hx.smul (sub_nonneg.mpr hz'.le)) (hw.smul hz)

theorem top_allowed (hr : 0 < r) : Allowed r ({⊤} : Set (Setoid ι)) := by
  refine ⟨⊤,Set.mem_singleton _,le_trans ?_ hr⟩
  apply card_le_one.mpr
  intro i hi j _
  exact (mem_singles.mp hi j (Quotient.sound (show (⊤ : Setoid ι).r j i from trivial))).symm

theorem simultaneous (c : Circuits ι r C)
    (ha : Aᴴ * A = 1) (hd : Fintype.card α + 2 = Fintype.card ι)
    (hb : Bᴴ * B = 1) (hβ : Fintype.card ι - 1 ≤ Fintype.card β)
    (hv : ∑ i, v i = 0)
    (hp : ∀ π : Setoid ι, (singles π).card ≤ r → Makes γ {π} (gramOf v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L, Allowed r L → line (base ι A) v t ∈ tested β L := by
  let : Finite (Setoid ι) := Finite.of_injective (@Setoid.r ι)
    (fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j))
  apply eventually_all.mpr
  intro L
  by_cases h : Allowed r L
  · obtain ⟨π,hπ,hk⟩ := h
    obtain ⟨_,_,δ,_,_,hδ,H⟩ := exact c ha hd hb hβ (Set.singleton_nonempty π) hv (hp π hk)
    apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
    refine ⟨δ,hδ,fun t ht _ => ?_⟩
    exact tested_mono (Set.singleton_subset_iff.mpr hπ) ((if_pos rfl).mp (H t ht))
  exact Eventually.of_forall fun _ h' => False.elim (h h')

structure Profile (r : ℕ) (X W : Operator ι β) (d s : ℝ) : Prop where
  positive : X.PosDef
  trace : X.trace = 1
  invariant : Werner X
  observable : W.IsHermitian
  invariant_obs : Werner W
  noise : 0 < d ∧ d < 1
  signal : 0 < s
  margin : (Matrix.trace (X*W)).re ≤ -d*s^2
  tests : ∀ L, X ∈ tested β L ↔ Allowed r L
  valid : ∀ L, AtLeast (r+1) L → ∀ T ∈ tested β L, 0 ≤ (Matrix.trace (T*W)).re

end WBBoundary.Lift
