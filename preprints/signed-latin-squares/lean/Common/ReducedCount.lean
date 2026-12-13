/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.LatinSquare
import Common.PermanentFormula

/-!
# Reduced Latin squares

`L_(n+1) = (n+1)! n! R_(n+1)`, where `R_(n+1)` (`reducedCount n`) counts the Latin squares of order `n + 1` whose first
row and first column are in natural order.

Proof: a bijection `latinEquiv` between Latin squares `L` and triples `(σ, ρ, R)` with `σ` any permutation,
`ρ 0 = 0` and `R` reduced, via `L i j = σ (R (ρ i) j)`. Forward: `σ` is row `0` of `L` (`symPerm`), `ρ` is column `0`
of `σ⁻¹ ∘ L` (`colPerm`), `R i j = σ⁻¹ (L (ρ⁻¹ i) j)` (`red`). Permutations fixing `0` correspond to permutations of
`Fin n` via `Equiv.Perm.decomposeFin` (`stabEquiv`).
-/

namespace ReducedCount

open LatinSquare

open Classical in
/-- The number of reduced Latin squares of order `n + 1` (first row and first column in natural order). -/
noncomputable def reducedCount (n : ℕ) : ℕ :=
  Fintype.card {L : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) //
    LatinSquare.IsLatin L ∧ (∀ j, L 0 j = j) ∧ (∀ i, L i 0 = i)}

variable {n : ℕ}

/-- Latin squares of order `n + 1`. -/
abbrev Latin (n : ℕ) := {L : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) // IsLatin L}

/-- Reduced Latin squares of order `n + 1`. -/
abbrev Reduced (n : ℕ) := {L : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) //
    IsLatin L ∧ (∀ j, L 0 j = j) ∧ (∀ i, L i 0 = i)}

/-- Permutations fixing `0`. -/
abbrev Stab (n : ℕ) := {ρ : Equiv.Perm (Fin (n + 1)) // ρ 0 = 0}

/-- Symbol and row permutations preserve being Latin. -/
lemma rlc_isLatin_comp (σ ρ : Equiv.Perm (Fin (n + 1)))
    {R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)} (hR : IsLatin R) :
    IsLatin (fun i j => σ (R (ρ i) j)) :=
  ⟨fun _ => σ.injective.comp (hR.row_inj _),
   fun j => σ.injective.comp ((hR.col_inj j).comp ρ.injective)⟩

/-- Symbol permutation of a Latin square: its row `0`. -/
noncomputable def symPerm (L : Latin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (L.1 0) (L.2.row_bij rfl 0)

/-- Column `0` after normalizing the symbols. -/
noncomputable def colPerm (L : Latin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun i => (symPerm L).symm (L.1 i 0))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨(symPerm L).symm.injective.comp (L.2.col_inj 0), rfl⟩)

/-- The row permutation fixes `0`. -/
lemma rlc_colPerm_zero (L : Latin n) : colPerm L 0 = 0 := by
  show (symPerm L).symm (L.1 0 0) = 0
  rw [Equiv.symm_apply_eq]
  rfl

/-- The reduced square of `L`. -/
noncomputable def red (L : Latin n) : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) :=
  fun i j => (symPerm L).symm (L.1 ((colPerm L).symm i) j)

/-- The square `red L` is Latin and reduced. -/
lemma rlc_red_reduced (L : Latin n) :
    IsLatin (red L) ∧ (∀ j, red L 0 j = j) ∧ (∀ i, red L i 0 = i) := by
  refine ⟨rlc_isLatin_comp (symPerm L).symm (colPerm L).symm L.2, fun j => ?_, fun i => ?_⟩
  · have h0 : (colPerm L).symm 0 = 0 := by
      rw [Equiv.symm_apply_eq, rlc_colPerm_zero]
    simp only [red, h0, Equiv.symm_apply_eq]
    rfl
  · show colPerm L ((colPerm L).symm i) = i
    exact Equiv.apply_symm_apply _ _

/-- Normalization: Latin squares correspond to triples of a symbol permutation, a row permutation fixing `0` and
a reduced square. -/
noncomputable def latinEquiv (n : ℕ) :
    Latin n ≃ Equiv.Perm (Fin (n + 1)) × Stab n × Reduced n where
  toFun L := (symPerm L, ⟨colPerm L, rlc_colPerm_zero L⟩, ⟨red L, rlc_red_reduced L⟩)
  invFun x := ⟨fun i j => x.1 (x.2.2.1 (x.2.1.1 i) j), rlc_isLatin_comp _ _ x.2.2.2.1⟩
  left_inv L := by
    apply Subtype.ext
    funext i j
    simp [red]
  right_inv x := by
    obtain ⟨σ, ⟨ρ, hρ⟩, ⟨R, hRl, hR0, hRc⟩⟩ := x
    set L : Latin n := ⟨fun i j => σ (R (ρ i) j), rlc_isLatin_comp σ ρ hRl⟩
    have h1 : symPerm L = σ := Equiv.ext fun j => by
      show σ (R (ρ 0) j) = σ j
      rw [hρ, hR0]
    have h2 : colPerm L = ρ := Equiv.ext fun i => by
      show (symPerm L).symm (σ (R (ρ i) 0)) = ρ i
      rw [h1, Equiv.symm_apply_apply, hRc]
    have h3 : red L = R := by
      funext i j
      show (symPerm L).symm (σ (R (ρ ((colPerm L).symm i)) j)) = R i j
      rw [h1, h2, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    simp only [Prod.mk.injEq, Subtype.mk.injEq]
    exact ⟨h1, h2, h3⟩

/-- Permutations fixing `0` correspond to the permutations of `Fin n`. -/
noncomputable def stabEquiv (n : ℕ) : Stab n ≃ Equiv.Perm (Fin n) where
  toFun ρ := (Equiv.Perm.decomposeFin ρ.1).2
  invFun e := ⟨Equiv.Perm.decomposeFin.symm (0, e), by
    rw [Equiv.Perm.decomposeFin_symm_apply_zero]⟩
  left_inv ρ := by
    apply Subtype.ext
    obtain ⟨ρ, hρ⟩ := ρ
    show Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin ρ).2) = ρ
    have h1 : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
      conv_rhs => rw [← hρ]
      conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply ρ]
      rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    rw [← h1]
    exact Equiv.Perm.decomposeFin.symm_apply_apply ρ
  right_inv e := by
    simp

/-- There are `n!` permutations of `Fin (n + 1)` fixing `0`. -/
lemma rlc_card_stab (n : ℕ) : Fintype.card (Stab n) = n.factorial := by
  rw [Fintype.card_congr (stabEquiv n), Fintype.card_perm, Fintype.card_fin]

open Classical in
/-- The number of Latin squares of order `n + 1` is `(n+1)! n!` times the number of reduced ones:
`L_(n+1) = (n+1)! n! R_(n+1)`. -/
theorem rlc_latinCount_eq (n : ℕ) :
    PermanentFormula.latinCount (n + 1) = (n + 1).factorial * n.factorial * reducedCount n := by
  unfold PermanentFormula.latinCount reducedCount
  rw [Fintype.card_congr (latinEquiv n), Fintype.card_prod, Fintype.card_prod, rlc_card_stab,
    Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- There is a reduced Latin square of every order `n + 1`: the cyclic square `(i, j) ↦ i + j`. -/
theorem rlc_reducedCount_pos (n : ℕ) : 0 < reducedCount n := by
  classical
  unfold reducedCount
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i j => i + j, ⟨fun i _ _ h => add_left_cancel h,
    fun j _ _ h => add_right_cancel h⟩, fun j => zero_add j, fun i => add_zero i⟩⟩

end ReducedCount
