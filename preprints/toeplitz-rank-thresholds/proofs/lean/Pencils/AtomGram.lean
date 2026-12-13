import Pencils.AtomModel
import Mathlib.Analysis.Matrix.Order

/-!
Pass from a positive semidefinite matrix to spanning Gram columns in a space
of precisely its rank. The rank also forces every row of a rank-length
factorization to be nonzero.
-/

noncomputable section
open scoped MatrixOrder RealInnerProductSpace
open Module (finrank)

namespace Pencils.Atom

/-- Restrict the column vectors of a square root to their span. -/
private theorem gram_space {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (hpsd : M.PosSemidef) :
    ∃ (S : Submodule ℝ (EuclideanSpace ℝ κ)) (g : κ → S),
      finrank ℝ S = M.rank ∧ Submodule.span ℝ (Set.range g) = ⊤ ∧
        ∀ x y, ⟪g x, g y⟫ = M x y := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  let e : (κ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ κ := (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm
  let v := e ∘ B.col
  let S := Submodule.span ℝ (Set.range v)
  let g : κ → S := fun j => ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨S, g, ?_, ?_, ?_⟩
  · rw [hB, Matrix.star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self,
      Matrix.rank_eq_finrank_span_cols]
    have he := e.finrank_map_eq (Submodule.span ℝ (Set.range B.col))
    rw [Submodule.map_span, ← Set.range_comp] at he
    exact he
  · apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  · intro x y
    rw [Submodule.coe_inner, hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply, Matrix.conjTranspose_apply, star_trivial]
    rfl

variable {ι : Type} {m : ι → ℕ}

/-- Natural coordinates of a grid point. -/
def coords (x : Grid m) : ι → ℕ := fun i => (x i).val

theorem coords_le (x : Grid m) : coords x ≤ m :=
  fun i => Nat.le_of_lt_succ (x i).isLt

private def restrictBox (m : ι → ℕ) (x : ι → ℕ) : Grid m :=
  fun i => ⟨min (x i) (m i), Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem restrict_coords (x : Grid m) : restrictBox m (coords x) = x := by
  funext i
  exact Fin.ext (min_eq_left (coords_le x i))

private theorem restrict_val {x : ι → ℕ} (hx : x ≤ m) (i : ι) :
    (restrictBox m x i).val = x i := min_eq_left (hx i)

variable [DecidableEq ι]

private theorem inc_le {x : ι → ℕ} {i : ι} (hx : Short m i x) : inc i x ≤ m := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [inc] using hx.2
  simpa [inc, h] using hx.1 j

/-- Coordinatewise sum invariance supplies all the local identities. -/
private theorem local_hankel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Matrix (Grid m) (Grid m) ℝ} (hh : MatrixHankel m M)
    (g : Grid m → H) (hg : ∀ x y, ⟪g x, g y⟫ = M x y) :
    Hankel m (g ∘ restrictBox m) 1 := by
  intro i x y hx hy
  simp only [Module.End.one_apply, Function.comp_apply, hg]
  apply hh
  intro j
  rw [restrict_val (inc_le hx), restrict_val hy.1, restrict_val hx.1, restrict_val (inc_le hy)]
  by_cases h : j = i
  · subst j; simp only [inc, Function.update_self]; omega
  simp [inc, h]

variable [Fintype ι]

/-- Use the threshold theorem in a Gram space of exactly the matrix rank. -/
theorem matrix_rows (h : GramThreshold ι) (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ)
    (hm : ∀ i, 1 ≤ m i) (hpsd : M.PosSemidef) (hh : MatrixHankel m M)
    (hb : Below m M.rank) :
    ∃ w : Fin M.rank → (ι → ℕ) → ℝ,
      (∀ t, OneRow m (w t)) ∧
      ∀ x y : Grid m, M x y = ∑ t, w t (coords x) * w t (coords y) := by
  obtain ⟨S, g, hr, hfull, hg⟩ := gram_space M hpsd
  have hf : Full m (g ∘ restrictBox m) := by
    unfold Full
    apply top_unique
    rw [← hfull]
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨coords x, coords_le x, by simp only [Function.comp_apply, restrict_coords]⟩
  rw [← hr] at hb ⊢
  obtain ⟨w, hw, hs⟩ := h S m _ hm hf (local_hankel hh g hg) hb
  refine ⟨w, hw, fun x y => ?_⟩
  simpa only [Function.comp_apply, restrict_coords, hg] using
    hs (coords x) (coords y) (coords_le x) (coords_le y)

/-- A zero row would shorten a factorization of already minimal length. -/
theorem row_nonzero {κ : Type} [Fintype κ] (M : Matrix κ κ ℝ)
    (w : Fin M.rank → κ → ℝ) (h : ∀ x y, M x y = ∑ t, w t x * w t y) :
    ∀ t, ∃ x, w t x ≠ 0 := by
  let W := Matrix.of w
  have hM : M = W.transpose * W := Matrix.ext fun x y => by
    rw [Matrix.mul_apply]
    exact h x y
  have hr : M.rank = W.rank := (congrArg Matrix.rank hM).trans W.rank_transpose_mul_self
  have hi : LinearIndependent ℝ W.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row]
    exact hr
  intro t
  by_contra! hz
  exact hi.ne_zero t (funext hz)

end Pencils.Atom
