import Pencils.AtomModel

/-!
A criterion that rules out finite sums of positive real evaluation projectors.
The coefficient vectors of one Gram realization are indexed by spectral nodes.
When the shortened columns span, any row of another positive factorization
satisfying the first-axis recurrence is supported at a single node. A defect
in a residual quadratic identity at just one node then excludes the whole sum.
-/

noncomputable section
namespace Pencils.Sharp

variable {I J L T : Type}

section Factorization

variable [Fintype I] [Fintype L] [Fintype T]

private theorem expand (g : I → L → ℝ) (d : L → ℝ) (u : I → ℝ) :
    (∑ l, d l * (Fintype.linearCombination ℝ g u l) * (Fintype.linearCombination ℝ g u l)) =
      ∑ i, ∑ j, u i * u j * (∑ l, d l * g i l * g j l) := by
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [Fintype L] in
private theorem single [DecidableEq I] (g : I → L → ℝ) (i : I) :
    Fintype.linearCombination ℝ g (Pi.single i 1) = g i := by
  simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

/-- With a spanning first factorization, every row of the second one factors
through the first Gram space. For each basis coordinate, at least one of these
rows is nonzero there. -/
theorem functional_at [DecidableEq L] (g : I → L → ℝ) (f : I → T → ℝ) (d : T → ℝ)
    (hd : ∀ t, 0 < d t) (hspan : Submodule.span ℝ (Set.range g) = ⊤)
    (he : ∀ x y, (∑ l, g x l * g y l) = ∑ t, d t * f x t * f y t) (l : L) :
    ∃ (t : T) (φ : (L → ℝ) →ₗ[ℝ] ℝ), φ (Pi.single l 1) ≠ 0 ∧ ∀ x, φ (g x) = f x t := by
  classical
  let A := Fintype.linearCombination ℝ g
  let B := Fintype.linearCombination ℝ f
  have hq (u : I → ℝ) : (∑ j, A u j * A u j) = ∑ t, d t * B u t * B u t := by
    have h := expand g (fun _ => 1) u
    simp only [one_mul, he] at h
    exact h.trans (expand f d u).symm
  have hk (u : I → ℝ) (hu : A u = 0) : B u = 0 := by
    have h := (hq u).symm
    simp only [hu, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    have hnn (t : T) (_ : t ∈ Finset.univ) : 0 ≤ d t * B u t * B u t := by
      rw [mul_assoc]
      exact mul_nonneg (hd t).le (mul_self_nonneg _)
    funext t
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h t (Finset.mem_univ _)
    simpa [mul_eq_zero, (hd t).ne'] using hz
  have ha : A.range = ⊤ := (Fintype.range_linearCombination ℝ g).trans hspan
  obtain ⟨R, hR⟩ := A.exists_rightInverse_of_surjective ha
  have hr (z) : A (R z) = z := DFunLike.congr_fun hR z
  let e : L → ℝ := Pi.single l 1
  have hn : ∃ t, B (R e) t ≠ 0 := by
    by_contra! hz
    have h := hq (R e)
    simp [hr, hz, e, Pi.single_apply] at h
  obtain ⟨t, ht⟩ := hn
  refine ⟨t, (LinearMap.proj t).comp (B.comp R), ht, ?_⟩
  intro x
  have hx : A (Pi.single x 1) = g x := single g x
  have hkx := hk (R (g x) - Pi.single x 1) (by rw [map_sub, hr, hx, sub_self])
  rw [map_sub, sub_eq_zero] at hkx
  exact congrFun (hkx.trans (single f x)) t

end Factorization

section Spectrum

variable [Fintype L] [DecidableEq L]

/-- A homogeneous eigenvalue condition on a nonzero functional excludes the
point at infinity and isolates one coordinate of the diagonal operator. -/
theorem locate (x : L → ℝ) (hx : Function.Injective x) (φ : (L → ℝ) →ₗ[ℝ] ℝ)
    (l : L) (hl : φ (Pi.single l 1) ≠ 0) (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0)
    (he : ∀ z, u * φ (x * z) = v * φ z) :
    ∀ z, φ z = z l * φ (Pi.single l 1) := by
  let e : L → L → ℝ := fun j => Pi.single j 1
  have hs (j) : x * e j = x j • e j := by
    funext k
    by_cases h : k = j
    · subst k; simp [e]
    simp [e, h]
  have eig (j) (hj : φ (e j) ≠ 0) : u * x j = v := by
    have h := he (e j)
    rw [hs, map_smul, smul_eq_mul, ← mul_assoc] at h
    exact mul_right_cancel₀ hj h
  have hu : u ≠ 0 := by
    intro h
    exact hn.resolve_left (not_not.mpr h) (by rw [← eig l hl, h, zero_mul])
  have off (j) (hj : j ≠ l) : φ (e j) = 0 := by
    by_contra hz
    exact hj (hx (mul_left_cancel₀ hu ((eig j hz).trans (eig l hl).symm)))
  intro z
  have dec : (∑ j, z j • e j) = z := by
    simp only [e, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  calc
    φ z = φ (∑ j, z j • e j) := congrArg φ dec.symm
    _ = ∑ j, z j * φ (e j) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = z l * φ (Pi.single l 1) := Fintype.sum_eq_single l fun j hj => by rw [off j hj, mul_zero]

end Spectrum

end Pencils.Sharp
