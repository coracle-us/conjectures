import Profile

/-! # A state with the entire list profile from moment realizations -/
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

theorem all_lists (c : Circuits ι r C)
    (ha : Aᴴ * A = 1) (hd : Fintype.card α + 2 = Fintype.card ι)
    (hb : Bᴴ * B = 1) (hβ : Fintype.card ι - 1 ≤ Fintype.card β)
    (hr : 0 < r) (hn : r+1 < Fintype.card ι)
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset ι, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (hp : ∀ π : Setoid ι, (singles π).card ≤ r → Makes γ {π} (gramOf v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Profile r (noisy c (base ι A) v t) (witness β c (target v t))
      (fraction ι r C (target v t)) (target v t) := by
  filter_upwards [simultaneous c ha hd hb hβ hv hp,self_mem_nhdsWithin] with t hmem ht
  obtain ⟨hs',hd0,hd1,hW,hw,ht',hm,h⟩ :=
    common_witness c hn hβ hv hs hc (base_trace ha) (base_zero ha hd.le) ht
  have hx := tested_positive (hmem _ (top_allowed hr))
  refine ⟨noisy_definite hd0 hd1 hx,ht',noisy_werner c,hW,hw,⟨hd0,hd1⟩,hs',hm,?_,
    fun L hk => (h L hk).2⟩
  intro L
  constructor
  · intro he
    by_contra hL
    exact (h L (allowed_not.mp hL)).1 he
  intro hL
  have hlin := hmem L hL
  obtain ⟨π,hπ,_⟩ := hL
  exact (tested β L).add_mem (PointedCone.smul_mem _ (sub_nonneg.mpr hd1.le) hlin)
    (PointedCone.smul_mem _ hd0.le (white_mem ⟨π,hπ⟩))

end WBBoundary.Lift
#print axioms WBBoundary.Lift.Polar.ball_fixed
#print axioms WBBoundary.Lift.white_direction
#print axioms WBBoundary.Lift.absorbs
#print axioms WBBoundary.Lift.transfer_exact
#print axioms WBBoundary.Lift.transfer_approximation
#print axioms WBBoundary.Lift.exact
#print axioms WBBoundary.Lift.rate
#print axioms WBBoundary.Lift.all_lists
