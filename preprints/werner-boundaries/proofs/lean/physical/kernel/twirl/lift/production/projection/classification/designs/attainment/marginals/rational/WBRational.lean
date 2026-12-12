import HullCertificate

/-! # Real rational states with a complete list rule and one rational witness -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Rational
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

open Filter Topology

theorem rational_path {r : ℕ} (D : Data ι r) (ha : Aᴴ * A = 1)
    (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Q (t : ℝ) →
      Certificate r (noisy D.circuits (base ι A) D.columns t)
        (witness β D.circuits (target D.columns t)) := by
  have H := complete ha hm hd (D.design.boundary ha hm hd)
  filter_upwards [H.regular,H.optimum.boundary.profile,H.optimum.boundary.interior] with t hR h hI
  intro ht
  exact certificate_of_profile h (noisy_rational D ha hd ht)
    (witness_rational D (target_rational D ht)) rfl hI hR

theorem choose_step {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Q (t : ℝ) → p t)
    {ε : ℝ} (hε : 0 < ε) : ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < ε ∧ p q := by
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hδ hε)
  exact ⟨q,hq,hq'.trans_le (min_le_right _ _),H ⟨hq,hq'.le.trans (min_le_left _ _)⟩
    (by rw [Complex.ofReal_ratCast]; exact Q.rat q)⟩

theorem explicit_certificate (n d r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) (hd : n-1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    let F := concrete n r hr hn
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < ε ∧
      Certificate r (noisy F.circuits (reference n d (by omega) hd) F.columns q)
        (witness (Fin d) F.circuits (target F.columns q)) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin (n-2)) := ⟨⟨0,by omega⟩⟩
  exact choose_step (rational_path (concrete n r hr hn) (embedding_isometry (firstSlots n d hd))
    (by simp; omega) (by simp; omega)) hε

theorem main (n d r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) (hd : n-1 ≤ d) :
    ∃ X W : Operator (Fin n) (Fin d), Certificate r X W := by
  obtain ⟨_,_,_,h⟩ := explicit_certificate n d r hr hn hd zero_lt_one
  exact ⟨_,_,h⟩

end WBBoundary.Rational
#print axioms WBBoundary.Rational.rational_invariant
#print axioms WBBoundary.Rational.Entries.reference
#print axioms WBBoundary.Rational.noisy_rational
#print axioms WBBoundary.Rational.witness_rational
#print axioms WBBoundary.Rational.normalized_hull
#print axioms WBBoundary.Rational.certificate_of_profile
#print axioms WBBoundary.Rational.explicit_certificate
#print axioms WBBoundary.Rational.main
