import Augmented

/-! # Exact square-root scaling by singleton contrasts -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

variable {T : Finset ι}

omit [Fintype ι] in
theorem small_minor {M : Mat S} {d : ℂ} (h : T ⊆ S)
    (ht : ∀ i j : S, i.val ∈ T → j.val ∈ T → M i j = if i = j then 1 else 0)
    (ho : ∀ i j : S, j.val ∉ T → M i j = if i = j then d else 0) :
    M.det = d^(S.card - T.card) := by
  rw [Matrix.det_apply',sum_eq_single 1]
  · change sgn (1 : Perm S) * ∏ i : S, M i i = _
    rw [sgn_one,one_mul]
    calc
      _ = ∏ i : S, if i.val ∈ T then 1 else d := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i.val ∈ T
        · rw [ht i i hi hi,if_pos rfl,if_pos hi]
        rw [ho i i hi,if_pos rfl,if_neg hi]
      _ = ∏ i ∈ S, if i ∈ T then 1 else d :=
        (prod_subtype S (fun _ => Iff.rfl) (fun i => if i ∈ T then 1 else d)).symm
      _ = _ := by
        rw [prod_ite,prod_const_one,one_mul,prod_const,
          show S.filter (fun i => ¬i ∈ T) = S \ T by ext; simp,
          card_sdiff_of_subset h]
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    by_contra hnz
    have he : ∀ j : S, M (σ j) j ≠ 0 := fun j hj => hnz (prod_eq_zero (mem_univ j) hj)
    have hfix (j : S) (hj : j.val ∉ T) : σ j = j := by
      by_contra hj'
      exact he j (by rw [ho _ _ hj,if_neg hj'])
    apply hσ
    apply Perm.ext
    intro j
    change σ j = j
    by_cases hj : j.val ∈ T
    · by_contra hj'
      have hi : (σ j).val ∈ T := by
        by_contra hi'
        exact hj' (σ.injective (hfix _ hi'))
      exact he j (by rw [ht _ _ hi hj,if_neg hj'])
    exact hfix j hj
  simp

def difference (i q : ι) : Local ι →ₗ[ℂ] ℂ :=
  EuclideanSpace.projₗ i - EuclideanSpace.projₗ q

def functionals (S : Finset ι) (q : ι) (A : Tests J T) : Tests (Joined ι J) S :=
  fun j => if h : j.val ∈ T then
    (A ⟨j.val,h⟩).comp (WithLp.fstₗ 2 ℂ J (Local ι))
  else (difference j.val q).comp (WithLp.sndₗ 2 ℂ J (Local ι))

omit [FiniteDimensional ℂ J] in
theorem samples_det (h : T ⊆ S) (hq : q ∉ S) (A : Tests J T)
    (ha : ∀ i j : T, A j (w i.val) = if i = j then 1 else 0) (ε : ℝ) :
    (samples (functionals S q A) (augmented w ε)).det =
      (Real.sqrt ε:ℂ)^(S.card-T.card) := by
  apply small_minor h
  · intro i j hi hj
    rw [samples,Matrix.of_apply,functionals,dif_pos hj]
    change A ⟨j.val,hj⟩ (w (⟨i.val,hi⟩ : T).val) = _
    rw [ha]
    simp only [Subtype.ext_iff]
  intro i j hj
  rw [samples,Matrix.of_apply,functionals,dif_neg hj]
  change difference j.val q ((Real.sqrt ε:ℂ) • centeredBasis i.val) = _
  rw [map_smul,smul_eq_mul]
  change (Real.sqrt ε:ℂ) * (centeredBasis i.val j.val - centeredBasis i.val q) = _
  rw [center_diff i.val j.val q (fun he => hq (he ▸ i.property))]
  simp only [Subtype.ext_iff,mul_ite,mul_one,mul_zero]

omit [FiniteDimensional ℂ J] in
theorem sample_power (h : T ⊆ S) (hq : q ∉ S) (hi : IndependentOn w T) :
    ∃ A : Tests (Joined ι J) S, ∀ ε : ℝ, 0 ≤ ε →
      ‖(samples A (augmented w ε)).det‖ ^ 2 = ε ^ (S.card-T.card) := by
  obtain ⟨A,ha⟩ := dual_tests hi
  refine ⟨functionals S q A,fun ε he => ?_⟩
  rw [samples_det h hq A ha,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← pow_mul,mul_comm, pow_mul,Real.sq_sqrt he]

end WBBoundary.Projection
