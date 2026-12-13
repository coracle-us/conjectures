import CutFour.FlatWitness

/-! # A phase correlation without a rank-preserving paired lift

This is the rational example from the independent cut-four review, §5, in x, y, z, 1
order. Existence and uniqueness of the lift are included. The obstruction persists
at every degree m ≥ 2, and the least extension rank is always four.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open CutShort (I Paired ordinaryAtoms)
open scoped Matrix ComplexOrder

theorem no_rank_preserving :
    ¬ ∃ T : Matrix (I 3) (I 3) ℂ, T.PosSemidef ∧ Paired T ∧
      T.submatrix pick pick = X ∧ T.rank = X.rank := by
  rintro ⟨T,hp,ht,hx,hr⟩
  rw [lift_rank hp ht hx, X_rank] at hr
  contradiction

theorem counterexample :
    X.PosSemidef ∧ (∀ i, X i i = 1) ∧ X.rank = 3 ∧
    X ∈ convexHull ℝ (ordinaryAtoms 4) ∧
    (∃! T : Matrix (I 3) (I 3) ℂ, T.PosSemidef ∧ Paired T ∧ T.submatrix pick pick = X) ∧
    ∀ T : Matrix (I 3) (I 3) ℂ, T.PosSemidef → Paired T → T.submatrix pick pick = X →
      T.rank = 4 := by
  obtain ⟨T,h⟩ := exists_lift
  exact ⟨X_psd, X_diag, X_rank, X_hull, ⟨T,h,fun _ g ↦ unique g h⟩,
    fun _ ↦ lift_rank⟩

theorem least_extension_rank {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {r : ℕ | ∃ M : Matrix (Q m) (Q m) ℂ, M.PosSemidef ∧ Difference M ∧
      M.submatrix (first hm) (first hm) = X ∧ M.rank = r} 4 := by
  refine ⟨⟨moments m, moments_psd m, moments_difference m, moments_first hm, moments_rank hm⟩, ?_⟩
  rintro r ⟨M,hp,hd,hx,rfl⟩
  exact extension_rank_ge hm hp hd hx

end CutFlat
