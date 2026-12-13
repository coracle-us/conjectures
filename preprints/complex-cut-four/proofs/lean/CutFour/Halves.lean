import CutFour.Model

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

variable {T Z : Big}

def half (b : Bool) (w : N → ℂ) : J → ℂ :=
  fun i => if i.1 = b then w i.2 else 0

theorem eval_half (b : Bool) (w : N → ℂ) (i : J) :
    (T *ᵥ half b w) i = ∑ j, T i (b,j) * w j := by
  cases b <;> simp [Matrix.mulVec, dotProduct, half, Fintype.sum_prod_type]

theorem half_ker (ht : Paired T) (hp : T.PosSemidef) (b : Bool)
    {w : N → ℂ} (hw : base T *ᵥ w = 0) : T *ᵥ half b w = 0 := by
  have hides (i : N) : (T *ᵥ half b w) (b,i) = 0 := by
    rw [eval_half]
    have he : ∀ j, T (b,i) (b,j) = base T i j := by
      intro j
      cases b
      · rfl
      · exact (ht.2.1 i j).symm
    simp only [he]
    exact congrFun hw i
  apply (hp.dotProduct_mulVec_zero_iff _).mp
  apply Finset.sum_eq_zero
  rintro ⟨c,i⟩ _
  by_cases h : c = b
  · subst c
    rw [hides,mul_zero]
  · simp [half,h]

theorem block_injective (ht : Paired T) (hi : Function.Injective (base T).mulVec)
    (b : Bool) (x : J → ℂ) (hx : T *ᵥ x = 0) (hz : ∀ j, x (!b,j) = 0) : x = 0 := by
  let w : N → ℂ := fun j => x (b,j)
  have he : x = half b w := by
    funext i
    obtain ⟨c,j⟩ := i
    cases c <;> cases b <;> simp [w,half] at hz ⊢ <;> exact hz _
  rw [he] at hx ⊢
  have hw : w = 0 := by
    apply hi
    rw [Matrix.mulVec_zero]
    funext i
    have h := congrFun hx (b,i)
    rw [eval_half] at h
    have e : ∀ j, T (b,i) (b,j) = base T i j := by
      intro j
      cases b
      · rfl
      · exact (ht.2.1 i j).symm
    simp only [e] at h
    exact h
  simp [hw,half,funext_iff]

theorem col_ker (hc : T * Z = 0) (p : J) : T *ᵥ Z.col p = 0 := by
  funext i
  exact congrFun (congrFun hc i) p

/-- For rank at least four and invertible base block, complementary
slackness and triangular sparsity together erase a coordinate. -/
theorem omitted (ht : Paired T) (hi : Function.Injective (base T).mulVec)
    (hr : 4 ≤ T.rank) (hz : Z.IsHermitian) (hs : Sparse Z)
    (hc : T * Z = 0) : ∃ p, Z.col p = 0 := by
  have lower (i : N) (hi' : i ≠ 0) (h : Z (false,i) (true,i) = 0) :
      Z.col (true,i) = 0 := by
    refine block_injective ht hi true _ (col_ker hc _) ?_
    intro j
    by_cases he : j = i
    · subst j; exact h
    exact hs j i he hi'
  rcases one_diagonal hs (slack_at_most_two hr hc) with h|h|h
  · refine ⟨(false,0),block_injective ht hi false _ (col_ker hc _) ?_⟩
    intro j
    change Z (true,j) (false,0) = 0
    rw [← hz.apply]
    by_cases he : j = 0
    · subst j; rw [h, star_zero]
    rw [hs 0 j (Ne.symm he) he, star_zero]
  · exact ⟨_,lower 1 (by decide) h⟩
  · exact ⟨_,lower 2 (by decide) h⟩

end CutFour

