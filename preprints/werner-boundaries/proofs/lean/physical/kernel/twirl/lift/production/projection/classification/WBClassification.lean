import InteriorLists

/-! # The list theorem for a centered family with full spark and circuit data -/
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

structure BoundaryLaw (c : Circuits ι r C) (w : ι → J) (Z : Operator ι β) : Prop where
  design : Design c w
  reference : Z.PosSemidef ∧ Z.trace = 1 ∧ Werner Z ∧ Y Z = 0
  exact : ∀ᶠ t in 𝓝[>] (0:ℝ),
    let X := line Z w t
    X.PosSemidef ∧ X.trace = 1 ∧ Werner X ∧
    Y X = (((1+t*massSlope w)⁻¹ * t : ℝ):ℂ) • gramOf w ∧
    ∀ L, X ∈ tested β L ↔ Allowed r L
  profile : ∀ᶠ t in 𝓝[>] (0:ℝ), Profile r (noisy c Z w t) (witness β c (target w t))
    (fraction ι r C (target w t)) (target w t)
  interior : ∀ᶠ t in 𝓝[>] (0:ℝ),
    let δ := fraction ι r C (target w t)
    0 < δ * whiteRad ι β ∧ ∀ L, Allowed r L →
      ∀ B : Operator ι β, B.IsHermitian → ‖B‖ ≤ δ * whiteRad ι β →
        noisy c Z w t + B ∈ tested β L
  mass : ∀ L : Set (Setoid ι), L.Nonempty → MassOrder β L w (excess r L)
  sharp : ∀ L : Set (Setoid ι), L.Nonempty →
    Sharp (observables β c) (tested β L) Z (E β (gramOf w)) (white ι β)
      (massSlope w) (excess r L)
  intersection : ∀ {η : Type} [Fintype η] (L : η → Set (Setoid ι)), (∀ i, (L i).Nonempty) →
    ∀ i, (∀ j, excess r (L j) ≤ excess r (L i)) →
      Sharp (observables β c) (⨅ j, tested β (L j)) Z (E β (gramOf w)) (white ι β)
        (massSlope w) (excess r (L i))

theorem Design.boundary {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix β α ℂ} {c : Circuits ι r C}
    (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    BoundaryLaw c w (base ι A) :=
  ⟨d,⟨tested_positive (base_mem (Set.singleton_nonempty ⊤)),base_trace ha,
    base_werner A,base_zero ha hm.le⟩,d.exact_profile ha hm hd,d.profile ha hm hd,
    d.interior ha hm hd,fun _ h => d.mass_order hd h,fun _ h => d.sharp ha hm hd h,
    fun L h => d.intersection ha hm hd L h⟩

end WBBoundary.Classification
#print axioms WBBoundary.Classification.Design.exact
#print axioms WBBoundary.Classification.Design.mass_order
#print axioms WBBoundary.Classification.Design.exact_profile
#print axioms WBBoundary.Classification.Design.profile
#print axioms WBBoundary.Classification.Design.sharp
#print axioms WBBoundary.Classification.Design.intersection
#print axioms WBBoundary.Classification.Design.boundary
