import Full
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Uniformly bounded columns for G + ε P₀ -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

abbrev Joined (ι J : Type) := WithLp 2 (J × Local ι)

def augmented (w : ι → J) (ε : ℝ) (i : ι) : Joined ι J :=
  WithLp.toLp 2 (w i, (Real.sqrt ε : ℂ) • centeredBasis i)

def size (w : ι → J) : ℝ :=
  1 + ∑ i, 2 * (‖w i‖ + ‖centeredBasis i‖)

omit [InnerProductSpace ℂ J] [FiniteDimensional ℂ J] in
theorem one_le_size (w : ι → J) : 1 ≤ size w :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

omit [FiniteDimensional ℂ J] in
theorem augmented_sum (q : ι) (hw : ∑ i, w i = 0) (ε : ℝ) : ∑ i, augmented w ε i = 0 := by
  let L := WithLp.linearEquiv 2 ℂ (J × Local ι)
  apply L.injective
  rw [map_sum,map_zero]
  apply Prod.ext
  · change (∑ i, (w i,(Real.sqrt ε:ℂ) • centeredBasis i)).fst = _
    rw [Prod.fst_sum]; exact hw
  change (∑ i, (w i,(Real.sqrt ε:ℂ) • centeredBasis i)).snd = _
  rw [Prod.snd_sum]
  simp [← Finset.smul_sum,center_sum q]

omit [InnerProductSpace ℂ J] [FiniteDimensional ℂ J] in
theorem augmented_bound (w : ι → J) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) (i : ι) :
    2 * ‖augmented w ε i‖ ≤ size w := by
  have hs : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε.2
  have ha : ‖augmented w ε i‖ ≤ ‖w i‖ + ‖centeredBasis i‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖w i‖^2 + ‖(Real.sqrt ε:ℂ) • centeredBasis i‖^2 ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have ha := pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg (centeredBasis i)) hs) 2
    nlinarith [mul_nonneg (norm_nonneg (w i)) (norm_nonneg (centeredBasis i))]
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
    ((single_le_sum (f := fun j => 2 * (‖w j‖ + ‖centeredBasis j‖))
      (fun _ _ => by positivity) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

omit [FiniteDimensional ℂ J] in
theorem gram_augmented (w : ι → J) {ε : ℝ} (hε : 0 ≤ ε) :
    gramOf (augmented w ε) = correctedGram w ε := by
  ext i j
  simp only [gramOf,correctedGram,Pzero,Matrix.add_apply,Matrix.smul_apply,
    Matrix.of_apply,augmented,WithLp.prod_inner_apply,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,
    Real.mul_self_sqrt hε]

omit [Fintype ι] [FiniteDimensional ℂ J] in
theorem dual_tests (hi : IndependentOn w S) :
    ∃ A : Tests J S, ∀ i j : S, A j (w i.val) = if i = j then 1 else 0 := by
  let b := Module.Basis.span hi
  choose A hA using fun j => (b.coord j).exists_extend
  refine ⟨A,?_⟩
  intro i j
  have he := LinearMap.congr_fun (hA j) (b i)
  change A j (b i).val = b.coord j (b i) at he
  rw [Module.Basis.coord_apply,Module.Basis.repr_self] at he
  have hb : (b i).val = w i.val := by
    unfold b
    exact congrArg Subtype.val (Module.Basis.span_apply hi i)
  simpa [hb,Finsupp.single_apply,eq_comm] using he

theorem center_diff (i j q : ι) (hi : i ≠ q) :
    centeredBasis i j - centeredBasis i q = if i = j then 1 else 0 := by
  have he (a : ι) : Physical.centroid ι a = (Fintype.card ι:ℂ)⁻¹ := by
    let L : Local ι →ₗ[ℂ] ℂ := EuclideanSpace.projₗ a
    change L (Physical.centroid ι) = _
    rw [Physical.centroid,map_smul,map_sum,smul_eq_mul]
    have h : ∀ i, L (basisVector i) = if a = i then 1 else 0 := fun i => coord_basis i a
    simp [h]
  simp [centeredBasis,coord_basis,he,hi.symm,eq_comm]

end WBBoundary.Projection
