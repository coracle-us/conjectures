import Companions

/-! # Exact realization on all allowed partitions -/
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

structure Design (c : Circuits ι r C) (w : ι → J) : Prop where
  room : r + 1 < Fintype.card ι
  center : ∑ i, w i = 0
  positive : 0 < signal w
  circuit : ∀ U : Finset ι, U.card = r+1 → ∑ i ∈ U, c.coeff U i • w i = 0
  independent : ∀ S : Finset ι, S.card ≤ r → IndependentOn w S
  first : r = 1 → ∃ v : ι → ℂ, gramOf v = gramOf w ∧ ∑ i, v i = 0 ∧
    ∀ i j, i ≠ j → v i + v j ≠ 0

variable {c : Circuits ι r C}

omit [DecidableEq ι] [FiniteDimensional ℂ J] in
theorem Design.sites (d : Design c w) : 3 ≤ Fintype.card ι := by
  have := c.order
  have := d.room
  omega

omit [Nonempty β] in
theorem Design.ordinary_exact (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hf : Partners π S f)
    (hs : S.Nonempty) (h : S.card ≤ r) : Makes β {π} (gramOf w) := by
  obtain ⟨s,hS⟩ := hs
  exact partition_exact hf (by have := d.room; omega) ⟨s,hS⟩ hd d.center (d.independent S h)

omit [Nonempty β] in
theorem Design.pair_exact (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (hne : i ≠ j)
    (hij : Quotient.mk π j = Quotient.mk π i) (hf : Partners π {i,j} f) :
    Makes β {π} (gramOf w) := by
  by_cases hr : 2 ≤ r
  · exact d.ordinary_exact hd hf (insert_nonempty _ _) (by rw [card_pair hne]; exact hr)
  have hs := partner_room hf (by rw [card_pair hne]; exact d.sites)
  obtain ⟨e⟩ := label_exists hs i
  obtain ⟨v,hv,hsum,hadd⟩ := d.first (by have := c.order; omega)
  rw [← hv]
  exact raise_makes ((card_levels hs).le.trans hd)
    (paired_rank_one e hf rfl hij hne v hsum (hadd i j hne))

omit [Nonempty β] in
theorem Design.exact (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (π : Setoid ι)
    (h : (singles π).card ≤ r) : Makes β {π} (gramOf w) := by
  rcases (singles π).eq_empty_or_nonempty with he|hs
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by have := d.sites; omega)
    rcases reclassify he i with ⟨f,hf⟩|⟨j,hne,hij,f,hf⟩
    · exact d.ordinary_exact hd hf (singleton_nonempty i) (by rw [card_singleton]; exact c.order)
    exact d.pair_exact hd hne hij hf
  obtain ⟨f,hf⟩ := ordinary π
  exact d.ordinary_exact hd hf hs h

omit [Nonempty β] in
theorem Design.list_exact (d : Design c w)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (h : Allowed r L) :
    Makes β L (gramOf w) := by
  obtain ⟨π,hπ,hk⟩ := h
  obtain ⟨X,hX,hY⟩ := d.exact hd π hk
  exact ⟨X,tested_mono (Set.singleton_subset_iff.mpr hπ) hX,hY⟩

end WBBoundary.Classification
