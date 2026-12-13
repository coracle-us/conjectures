import CutFour.DisksBlocks

/-! # Rank at a five-row boundary

Two singular four-row Gram blocks have dimension at most three. Their common
positive definite three-row block spans both, and together they cover all rows.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace
open Module (finrank)
noncomputable section

theorem rank_singular {n : ℕ} {M : Sq n} (hp : M.PosSemidef) (hn : ¬ M.PosDef) :
    M.rank < n := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at h
  have hn' : finrank ℂ (LinearMap.ker M.mulVecLin) ≠ 0 := by
    intro he
    apply hn
    apply hp.posDef_iff_isUnit.mpr
    apply Matrix.mulVec_injective_iff_isUnit.mp
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  unfold Matrix.rank
  omega

private theorem included₁ :
    ∀ (a b : Bool) (i : Fin 3), ∃ j, slab false a j = core a b i := by decide

private theorem included₂ :
    ∀ (a b : Bool) (i : Fin 3), ∃ j, slab true b j = core a b i := by decide

private theorem covers :
    ∀ (a b : Bool) (i : Fin 5), (∃ j, slab false a j = i) ∨ (∃ j, slab true b j = i) := by
  decide

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem span_inclusion {α β γ : Type} (v : γ → H) {r : α → γ} {s : β → γ}
    (he : ∀ i, ∃ j, s j = r i) :
    Submodule.span ℂ (Set.range (v ∘ r)) ≤ Submodule.span ℂ (Set.range (v ∘ s)) := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := he i
  exact ⟨j,congrArg v hj⟩

variable [FiniteDimensional ℂ H]

private theorem span_core {D : Five} {v : Fin 5 → H}
    (hg : ∀ i j, ⟪v i,v j⟫_ℂ = D i j)
    {a b : Bool} (h : (D.submatrix (core a b) (core a b)).PosDef) :
    finrank ℂ (Submodule.span ℂ (Set.range (v ∘ core a b))) = 3 := by
  rw [CutShort.gram_rank (v ∘ core a b) _ (fun i j ↦ hg (core a b i) (core a b j))]
  exact Matrix.rank_of_isUnit _ h.isUnit

private theorem span_slab {D : Five} {v : Fin 5 → H}
    (hp : D.PosSemidef) (hg : ∀ i j, ⟪v i,v j⟫_ℂ = D i j)
    {s : Fin 4 → Fin 5} (hn : ¬ (D.submatrix s s).PosDef) :
    finrank ℂ (Submodule.span ℂ (Set.range (v ∘ s))) ≤ 3 := by
  rw [CutShort.gram_rank (v ∘ s) (D.submatrix s s) (fun i j ↦ hg (s i) (s j))]
  exact Nat.le_of_lt_succ (rank_singular (hp.submatrix s) hn)

theorem boundary_rank {C : Out} (hp : C.PosDef) (hc : ∀ i, C i i = 1)
    (hn : ¬ ∃ D, Completes C D ∧ D.PosDef) {D : Five} (h : Completes C D) :
    D.rank = 3 := by
  obtain ⟨a,ha⟩ := singular_slab h hn false
  obtain ⟨b,hb⟩ := singular_slab h hn true
  obtain ⟨S,v,_,hg⟩ := CutShort.gram_space D h.psd
  let P := Submodule.span ℂ (Set.range (v ∘ core a b))
  have hdim : finrank ℂ P = 3 := span_core hg (core_pd hp hc h a b)
  have h₁ : P = Submodule.span ℂ (Set.range (v ∘ slab false a)) :=
    Submodule.eq_of_le_of_finrank_le (span_inclusion v (included₁ a b))
      ((span_slab h.psd hg ha).trans_eq hdim.symm)
  have h₂ : P = Submodule.span ℂ (Set.range (v ∘ slab true b)) :=
    Submodule.eq_of_le_of_finrank_le (span_inclusion v (included₂ a b))
      ((span_slab h.psd hg hb).trans_eq hdim.symm)
  have hs : Submodule.span ℂ (Set.range v) = P := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rcases covers a b i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · rw [h₁]
        exact Submodule.subset_span ⟨j,rfl⟩
      · rw [h₂]
        exact Submodule.subset_span ⟨j,rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨core a b i,rfl⟩
  rw [← CutShort.gram_rank v D hg,hs,hdim]

end
end CutDisks
