import Pencils.Pieces
import Pencils.Charts
import Pencils.Atoms

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


omit [Fintype ι] in
private theorem one_dimensional {m : ι → ℕ} {g : (ι → ℕ) → H}
    (hg : Hankel m g 1) (hr : finrank ℝ H ≤ 1) :
    Factors m g := by
  let b := stdOrthonormalBasis ℝ H
  let w := fun (t : Fin (finrank ℝ H)) (x : ι → ℕ) => ⟪b t,g x⟫
  have he (x y : ι → ℕ) : ⟪g x,g y⟫ = ∑ t, w t x * w t y := by
    have hh := congrArg (fun z => ⟪z,g y⟫) (b.sum_repr (g x))
    simpa only [w,sum_inner,real_inner_smul_left,OrthonormalBasis.repr_apply_apply] using hh.symm
  refine ⟨w,?_,fun x y _ _ => he x y⟩
  intro t i x y hx hy
  have hh (u v : ι → ℕ) : ⟪g u,g v⟫ = w t u * w t v := by
    rw [he,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    intro z _ hne
    exact False.elim (hne (Fin.ext (by omega)))
  rw [← hh,← hh]
  exact hg i x y hx hy

omit [Fintype ι] [DecidableEq ι] in
private theorem Below.smaller {m : ι → ℕ} {a b : ℕ} (hb : Below m b) (ha : a < b) :
    Below m a := by
  exact ⟨fun i j hij hi hj => lt_trans (Nat.add_lt_add_right ha 2) (hb.1 i j hij hi hj),
    fun i j k hij hjk hik => lt_trans (Nat.add_lt_add_right ha 2) (hb.2 i j k hij hjk hik)⟩

/-- Number of atoms equals the real Gram dimension. -/
theorem gram_threshold (ι : Type) [Fintype ι] [DecidableEq ι] : GramThreshold ι := by
  have hall : ∀ r : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (m : ι → ℕ) (g : (ι → ℕ) → E), finrank ℝ E = r →
      (∀ i, 1 ≤ m i) → Full m g → Hankel m g 1 → Below m (finrank ℝ E) → Factors m g := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro E _ _ _ m g hr hm hf hg hb
      by_cases hs : 2 ≤ finrank ℝ E
      · obtain ⟨T,ht,hz,ho⟩ := split_off (charts ι E) hm hf hg hb hs
        have hu := ht.compl hg
        have hd := cut_dimension ht.2.1
        have hp := image_pos hz
        have hq := image_pos (T:=1-T) (sub_ne_zero.mpr (Ne.symm ho))
        apply ht.join hu
        · exact ih _ (by omega) T.range _ _ rfl hm (full_project hf T)
            ht.residual (hb.smaller (by omega))
        · exact ih _ (by omega) (1-T).range _ _ rfl hm (full_project hf (1-T))
            hu.residual (hb.smaller (by omega))
      · exact one_dimensional hg (by omega)
  intro E _ _ _ m g
  exact hall (finrank ℝ E) E m g rfl

/-- The real positive multihankel matrix theorem, all positive degrees. -/
theorem real_threshold (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ)
    (hm : ∀ i, 1 ≤ m i) (hpsd : M.PosSemidef)
    (hh : MatrixHankel m M) (hb : Below m M.rank) : RealAtoms m M :=
  real_atoms (gram_threshold ι) m M hm hpsd hh hb

end Pencils

#print axioms Pencils.gram_threshold
#print axioms Pencils.real_threshold
