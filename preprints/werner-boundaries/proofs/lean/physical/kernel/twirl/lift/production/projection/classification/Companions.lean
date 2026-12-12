import WBProjection

/-! # Producing a nonempty distinguished set with a partner on every other site -/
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

omit [Fintype ι] in
theorem partner_choice
    (h : ∀ i, i ∉ S → ∃ j, j ∉ S ∧ i ≠ j ∧ Quotient.mk π j = Quotient.mk π i) :
    ∃ f, Partners π S f := by
  have he : ∀ i, ∃ j, i ∉ S → j ∉ S ∧ i ≠ j ∧ Quotient.mk π j = Quotient.mk π i := by
    intro i
    by_cases hi : i ∈ S
    · exact ⟨i,fun g => False.elim (g hi)⟩
    obtain ⟨j,hj⟩ := h i hi
    exact ⟨j,fun _ => hj⟩
  choose f hf using he
  exact ⟨f,hf⟩

theorem partner_room (hf : Partners π S f) (hS : S.card < Fintype.card ι) :
    S.card + 2 ≤ Fintype.card ι := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ)
    (by rw [card_univ]; exact hS)
  obtain ⟨hk,hne,_⟩ := hf j hj
  have he : ({j,f j} : Finset ι) ⊆ Sᶜ :=
    insert_subset (mem_compl.mpr hj) (singleton_subset_iff.mpr (mem_compl.mpr hk))
  have hi := card_le_card he
  rw [card_pair hne,card_compl] at hi
  omega

theorem ordinary (π : Setoid ι) : ∃ f, Partners π (singles π) f := by
  apply partner_choice
  intro i hi
  rw [mem_singles] at hi
  push Not at hi
  obtain ⟨j,he,hne⟩ := hi
  exact ⟨j,fun g => hne.symm (mem_singles.mp g i he.symm),hne.symm,he⟩

theorem triple (h : singles π = ∅)
    (hij : Quotient.mk π j = Quotient.mk π i) (hne : i ≠ j)
    {k : ι} (hki : k ≠ i) (hkj : k ≠ j) (he : Quotient.mk π k = Quotient.mk π i) :
    ∃ f, Partners π {i} f := by
  obtain ⟨g,hg⟩ := ordinary π
  apply partner_choice
  intro l hl
  by_cases hli : Quotient.mk π l = Quotient.mk π i
  · by_cases hlj : l = j
    · subst l
      exact ⟨k,by simp [hki],hkj.symm,he.trans hij.symm⟩
    exact ⟨j,by simp [hne.symm],hlj,hij.trans hli.symm⟩
  obtain ⟨_,hn,he'⟩ := hg l (by simp [h])
  have hn' : g l ≠ i := fun e => hli (by rw [← he',e])
  exact ⟨g l,by simp [hn'],hn,he'⟩

theorem pair (h : singles π = ∅)
    (hij : Quotient.mk π j = Quotient.mk π i)
    (ht : ¬∃ k, k ≠ i ∧ k ≠ j ∧ Quotient.mk π k = Quotient.mk π i) :
    ∃ f, Partners π {i,j} f := by
  obtain ⟨g,hg⟩ := ordinary π
  apply partner_choice
  intro l hl
  obtain ⟨hli,hlj⟩ := (show l ≠ i ∧ l ≠ j by simpa using hl)
  obtain ⟨_,hn,he'⟩ := hg l (by simp [h])
  have hli' : Quotient.mk π l ≠ Quotient.mk π i := fun e => ht ⟨l,hli,hlj,e⟩
  have hn' : g l ≠ i := fun e => hli' (by rw [← he',e])
  have hn'' : g l ≠ j := fun e => hli' (by rw [← he',e,hij])
  exact ⟨g l,by simp [hn',hn''],hn,he'⟩

theorem reclassify (h : singles π = ∅) (i : ι) :
    (∃ f, Partners π {i} f) ∨
      ∃ j, i ≠ j ∧ Quotient.mk π j = Quotient.mk π i ∧ ∃ f, Partners π {i,j} f := by
  obtain ⟨g,hg⟩ := ordinary π
  obtain ⟨_,hne,hij⟩ := hg i (by simp [h])
  by_cases ht : ∃ k, k ≠ i ∧ k ≠ g i ∧ Quotient.mk π k = Quotient.mk π i
  · obtain ⟨k,hki,hkj,he⟩ := ht
    exact Or.inl (triple h hij hne hki hkj he)
  exact Or.inr ⟨g i,hne,hij,pair h hij ht⟩

end WBBoundary.Classification
