import Conjectures.MincProblem8.WalshBernstein

/-!
# Quantitative radial estimate in order four

The centered cubic bound and the derivative gap hold for every doubly
stochastic matrix, independently of the endpoint computation. A nonnegative
endpoint at the given matrix then suffices for strict increase unless flat.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace MincProblem8

/-- The sum of entrywise cubes after centering at the flat matrix. -/
noncomputable def flagCenteredCubes (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, ∑ j, ((A - J_mat 4) i j) ^ 3

/-- For a centered probability row, the negative cubic moment is bounded
by one sixth of the quadratic moment. -/
theorem flag_row_cubic_bound {x : Fin 4 → ℝ} (hsum : ∑ j, x j = 0)
    (hlower : ∀ j, -(1 : ℝ) / 4 ≤ x j) :
    -(∑ j, x j ^ 2) / 6 ≤ ∑ j, x j ^ 3 := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  let a := -x k
  have hka : x k = -a := by simp [a]
  have ha : 0 ≤ a := by
    have h : (∑ _j : Fin 4, x k) ≤ ∑ j, x j :=
      Finset.sum_le_sum fun j hj => hmin j hj
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    norm_num at h
    linarith
  have ha' : a ≤ 1 / 4 := by linarith [hlower k]
  let p (j : Fin 4) := (x j - a / 3) ^ 2 * (x j + 4 * a / 3)
  have hp : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (sq_nonneg _) (by linarith [hmin j (Finset.mem_univ j)])
  have hkval : p k = 16 * a ^ 3 / 27 := by
    unfold p
    rw [hka]
    ring
  have hid : ∑ j, p j = (∑ j, x j ^ 3) + (2 * a / 3) * (∑ j, x j ^ 2) +
      16 * a ^ 3 / 27 := by
    have hexpand (j : Fin 4) : p j = x j ^ 3 + (2 * a / 3) * x j ^ 2 -
        (7 * a ^ 2 / 9) * x j + 4 * a ^ 3 / 27 := by
      unfold p
      ring
    simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← Finset.sum_erase_add _ _ hk, hkval] at hid
  have h2 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hextra := mul_nonneg (sub_nonneg.mpr ha') h2
  linarith

/-- Summing the row inequality gives the global centered cubic bound. -/
theorem flag_centered_cubic_bound {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    -frobNormSq (A - J_mat 4) / 6 ≤ flagCenteredCubes A := by
  unfold frobNormSq flagCenteredCubes
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => flag_row_cubic_bound
    (hA.sub_J_mat_row_sum (by decide) i) ?_
  intro j
  simp only [Matrix.sub_apply, GyiresConjecture20.J_mat_apply]
  norm_num
  linarith [hA.nonneg i j]

/-- The fourth finite difference isolates the leading coefficient of the
permanent polynomial, by expansion of each product of four affine factors. -/
theorem flag_quartic_difference (A : Matrix (Fin 4) (Fin 4) ℝ) :
    24 * (A - J_mat 4).permanent =
      mincP8Poly A (-2) - 4 * mincP8Poly A (-1) + 6 * mincP8Poly A 0 -
        4 * mincP8Poly A 1 + mincP8Poly A 2 := by
  unfold mincP8Poly Matrix.permanent
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Fin.prod_univ_four, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, GyiresConjecture20.J_mat_apply]
  norm_num
  ring

/-- Express the leading Walsh coefficient as the centered permanent. -/
theorem flag_centered_permanent {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    (A - J_mat 4).permanent =
      (walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * GyiresConjecture20.Order4.Qmat (walshY A) := by
  have h := flag_quartic_difference A
  simp_rw [mincP8Poly_eq_walsh hA] at h
  linarith

/-- Convert the cubic Walsh permanent to the entrywise centered moment. -/
theorem flag_walsh_permanent_cubes {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    (walshY A).permanent = 2 / 3 * flagCenteredCubes A := by
  have h := bernA1_eq_sum_cubes hA
  rw [bernA1_eq hA, sum_Aij_cubed_eq hA] at h
  unfold flagCenteredCubes
  linarith

/-- The centered cubic estimate also bounds the order-three subpermanent sum. -/
theorem flag_sigma3_lower {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    3 / 2 + 7 * frobNormSq (A - J_mat 4) / 18 ≤ sigma3 A := by
  rw [sigma3_walsh hA, walshS_eq_frobNormSq_sub A hA, flag_walsh_permanent_cubes hA]
  linarith [flag_centered_cubic_bound hA]

/-- Exact polynomial in centered coordinates. -/
theorem flag_poly_expansion {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (t : ℝ) :
    mincP8Poly A t = 3 / 32 + t ^ 2 * frobNormSq (A - J_mat 4) / 16 +
      t ^ 3 * flagCenteredCubes A / 6 + t ^ 4 * (A - J_mat 4).permanent := by
  rw [mincP8Poly_eq_walsh hA, flag_centered_permanent hA,
    ← walshS_eq_frobNormSq_sub A hA, flag_walsh_permanent_cubes hA]
  ring

/-- Exact derivative formula in the original centered matrix coordinates. -/
theorem flag_deriv_expansion {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (t : ℝ) :
    deriv (mincP8Poly A) t = t * frobNormSq (A - J_mat 4) / 8 +
      t ^ 2 * flagCenteredCubes A / 2 + 4 * t ^ 3 * (A - J_mat 4).permanent := by
  rw [deriv_mincP8Poly, mincP8Deriv_eq_bernstein hA, bernA0_eq hA, bernA1_eq hA,
    bernA2_eq hA, flag_centered_permanent hA, ← walshS_eq_frobNormSq_sub A hA,
    flag_walsh_permanent_cubes hA]
  ring

/-- The cubic power of the parameter cancels the leading permanent term. -/
theorem flag_deriv_gap_identity {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (t : ℝ) :
    deriv (mincP8Poly A) t - t ^ 3 * deriv (mincP8Poly A) 1 =
      t * (1 - t) * (frobNormSq (A - J_mat 4) * (1 + t) / 8 +
        t * flagCenteredCubes A / 2) := by
  rw [flag_deriv_expansion hA t, flag_deriv_expansion hA 1]
  ring

/-- Quantitative estimate independent of the endpoint certificate. -/
theorem flag_deriv_gap_bound {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t * (1 - t) * (3 + t) * frobNormSq (A - J_mat 4) / 24 ≤
      deriv (mincP8Poly A) t - t ^ 3 * deriv (mincP8Poly A) 1 := by
  rw [flag_deriv_gap_identity hA]
  have h := mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2))
    (sub_nonneg.mpr (flag_centered_cubic_bound hA))
  linarith

/-- A single weak endpoint inequality gives an explicit derivative lower bound. -/
theorem flag_deriv_bound_of_endpoint {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (hend : 0 ≤ 16 * A.permanent - sigma3 A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t * (1 - t) * (3 + t) * frobNormSq (A - J_mat 4) / 24 ≤
      deriv (mincP8Poly A) t := by
  have h1 : 0 ≤ deriv (mincP8Poly A) 1 := by
    rw [deriv_mincP8Poly, mincP8Deriv_at_one, bernA2]
    linarith
  exact (flag_deriv_gap_bound hA ht).trans (sub_le_self _ (mul_nonneg (pow_nonneg ht.1 3) h1))

/-- Strict increase for a nonflat matrix uses only its own endpoint inequality. -/
theorem flag_strictMono_of_endpoint {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (hne : A ≠ J_mat 4)
    (hend : 0 ≤ 16 * A.permanent - sigma3 A) :
    StrictMonoOn (mincP8Poly A) (Set.Icc 0 1) := by
  have hs : 0 < frobNormSq (A - J_mat 4) := by
    refine lt_of_le_of_ne (GyiresConjecture20.frobNormSq_nonneg _) ?_
    exact fun h => hne ((GyiresConjecture20.frobNormSq_sub_J_mat_eq_zero_iff A).mp h.symm)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (differentiable_mincP8Poly A).continuous.continuousOn
  rw [interior_Icc]
  intro t ht
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  exact lt_of_lt_of_le (by positivity) (flag_deriv_bound_of_endpoint hA hend ⟨ht.1.le, ht.2.le⟩)

/-- The zero-diagonal matrix with all other entries one third attains
the gap bound with nonzero quadratic moment, for every parameter. -/
theorem flag_gap_sharp_example :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsDoublyStochastic A ∧
      frobNormSq (A - J_mat 4) = 1 / 3 ∧
      ∀ t : ℝ, deriv (mincP8Poly A) t - t ^ 3 * deriv (mincP8Poly A) 1 =
        t * (1 - t) * (3 + t) * frobNormSq (A - J_mat 4) / 24 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then 0 else 1 / 3
  have hentry (i j : Fin 4) : A i j = 1 / 3 - (if i = j then 1 / 3 else 0) := by
    simp only [A, Matrix.of_apply]
    split <;> ring
  have hA : IsDoublyStochastic A := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [A, Matrix.of_apply]
      split <;> norm_num
    · intro i
      norm_num [hentry, Finset.sum_sub_distrib]
    · intro j
      norm_num [hentry, Finset.sum_sub_distrib]
  have hpow (n : ℕ) (i j : Fin 4) : ((A - J_mat 4) i j) ^ n =
      (1 / 12) ^ n + (if i = j then (-1 / 4) ^ n - (1 / 12) ^ n else 0) := by
    simp only [Matrix.sub_apply, A, Matrix.of_apply, GyiresConjecture20.J_mat_apply]
    split <;> norm_num
  have hs : frobNormSq (A - J_mat 4) = 1 / 3 := by
    simp only [frobNormSq, hpow]
    norm_num [Finset.sum_add_distrib]
  have hc : flagCenteredCubes A = -1 / 18 := by
    simp only [flagCenteredCubes, hpow]
    norm_num [Finset.sum_add_distrib]
  refine ⟨A, hA, hs, ?_⟩
  intro t
  rw [flag_deriv_gap_identity hA t, hs, hc]
  ring

end MincProblem8
