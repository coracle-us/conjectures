import MassOrder

/-! # Simultaneous exact list profile and matching one-sided rate estimates -/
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

omit [Nonempty β] in
theorem unitary_one : (1 : Mat β)ᴴ * 1 = 1 := by simp

theorem Design.profile (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Profile r (noisy c (base ι A) w t) (witness β c (target w t))
      (fraction ι r C (target w t)) (target w t) :=
  all_lists c ha hm unitary_one hd c.order d.room d.center d.positive d.circuit (d.exact hd)

theorem Design.line_membership (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L, Allowed r L → line (base ι A) w t ∈ tested β L :=
  simultaneous c ha hm unitary_one hd d.center (d.exact hd)

theorem Design.sharp (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hL : L.Nonempty) :
    Sharp (observables β c) (tested β L) (base ι A) (E β (gramOf w))
      (white ι β) (massSlope w) (excess r L) := by
  by_cases h : excess r L = 0
  · rw [h]
    exact Lift.exact c ha hm unitary_one hd hL d.center
      (d.list_exact hd ((effective_iff hL d.room).mpr h))
  have hp := Nat.pos_of_ne_zero h
  obtain ⟨hk,hn⟩ := excess_power hL d.room hp
  obtain ⟨M,hM⟩ := d.list_upper hd hL
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  exact rate c ha hm unitary_one hd hL hk hn hp d.center d.positive d.circuit
    (correction_centered q) hM

theorem Design.intersection {η : Type} [Fintype η] (d : Design c w) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (L : η → Set (Setoid ι))
    (hL : ∀ i, (L i).Nonempty) (i : η) (hmax : ∀ j, excess r (L j) ≤ excess r (L i)) :
    Sharp (observables β c) (⨅ j, tested β (L j)) (base ι A) (E β (gramOf w))
      (white ι β) (massSlope w) (excess r (L i)) :=
  Sharp.simultaneous (fun j => tested β (L j)) (fun j => excess r (L j)) i hmax
    (fun j => white_mem (hL j)) (fun j => d.sharp ha hm hd (hL j))

end WBBoundary.Classification
