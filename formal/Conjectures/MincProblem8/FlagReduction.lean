import Conjectures.MincProblem8.Defs

/-!
# Consequences of the order-four endpoint certificate

The face enumeration and its arithmetic are external to this module.  The
endpoint hypothesis is explicit in the theorems using it.  The scaling
identity, the two-ray subdivision, and the terminal criterion are unconditional.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace MincProblem8

/-- The quartic at an interpolated matrix is four times the scaled derivative.
No division by the parameter is required, including at zero. -/
theorem flag_scaling (A : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    16 * ((1 - t) • J_mat 4 + t • A).permanent -
      sigma3 ((1 - t) • J_mat 4 + t • A) = 4 * (t * mincP8Deriv A t) := by
  let B := (1 - t) • J_mat 4 + t • A
  have he : mincP8Deriv B 1 = t * mincP8Deriv A t := by
    unfold mincP8Deriv
    simp only [sub_self, zero_smul, one_smul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    apply congrArg (fun z : ℝ => z * ∏ i ∈ Finset.univ.erase k, B (σ i) i)
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [mincP8Deriv_at_one] at he
  unfold bernA2 at he
  change 16 * B.permanent - sigma3 B = _
  linarith

/-- A positive matrix cannot be the midpoint of two permutations of order four. -/
theorem flag_positive_excludes_midpoint {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hpos : ∀ i j, 0 < A i j) : ¬ IsFourCycleMidpoint A := by
  rintro ⟨P, Q, _, rfl⟩
  have missing : ∀ a b : Fin 4, ∃ j : Fin 4, a ≠ j ∧ b ≠ j := by decide
  obtain ⟨j, hj, hj'⟩ := missing (P 0) (Q 0)
  specialize hpos 0 j
  simp [permMat, Matrix.smul_apply, hj, hj'] at hpos

/-- The derivative at the barycenter vanishes by averaging each column
over the four cyclic translations of the row labels. -/
theorem flag_deriv_zero {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) : deriv (mincP8Poly A) 0 = 0 := by
  have hsum (k : Fin 4) :
      ∑ σ : Equiv.Perm (Fin 4), (A (σ k) k - J_mat 4 (σ k) k) = 0 := by
    let f : Fin 4 → ℝ := fun i => A i k - J_mat 4 i k
    have hshift (x : Fin 4) :
        (∑ σ : Equiv.Perm (Fin 4), f (x + σ k)) =
        ∑ σ : Equiv.Perm (Fin 4), f (σ k) :=
      Fintype.sum_equiv (Equiv.mulLeft (Equiv.addLeft x)) _ _ (fun _ => rfl)
    have htotal : (∑ x : Fin 4, ∑ σ : Equiv.Perm (Fin 4), f (x + σ k)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun σ _ => ?_
      calc
        _ = ∑ i, f i := Fintype.sum_equiv (Equiv.addRight (σ k)) _ _ (fun _ => rfl)
        _ = 0 := hA.sub_J_mat_col_sum (by decide) k
    simp_rw [hshift] at htotal
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
    exact (mul_eq_zero.mp htotal).resolve_left (by norm_num)
  have hprod (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
      (∏ i ∈ Finset.univ.erase k, J_mat 4 (σ i) i) = (1 / 4 : ℝ) ^ 3 := by
    simp [J_mat, Finset.card_erase_of_mem]
  rw [deriv_mincP8Poly]
  unfold mincP8Deriv
  simp only [sub_zero, one_smul, zero_smul, add_zero, hprod]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_mul, hsum k, zero_mul]

section Bound

variable (hbound : ∀ B : Matrix (Fin 4) (Fin 4) ℝ, IsDoublyStochastic B →
  0 ≤ 16 * B.permanent - sigma3 B)

include hbound

/-- The weak endpoint bound suffices for nonnegativity on the closed interval. -/
theorem flag_deriv_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ deriv (mincP8Poly A) t := by
  rcases eq_or_lt_of_le ht.1 with he | hp
  · subst t
    exact (flag_deriv_zero hA).ge
  have h := hbound _ ((GyiresConjecture20.J_mat_isDoublyStochastic (n := 4) (by decide)).convex
    hA ht.1 ht.2)
  rw [flag_scaling, ← mul_assoc] at h
  rw [deriv_mincP8Poly]
  exact nonneg_of_mul_nonneg_right h (mul_pos (by norm_num) hp)

/-- Monotonicity only needs the universal weak endpoint bound. -/
theorem flag_monotone {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    MonotoneOn (mincP8Poly A) (Set.Icc 0 1) := by
  have hd := differentiable_mincP8Poly A
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
    hd.differentiableOn ?_
  exact fun _ ht => flag_deriv_nonneg hbound hA (interior_subset ht)

end Bound

section Endpoint

variable (hflag : ∀ B : Matrix (Fin 4) (Fin 4) ℝ, IsDoublyStochastic B →
  0 ≤ 16 * B.permanent - sigma3 B ∧
  (16 * B.permanent - sigma3 B = 0 ↔ B = J_mat 4 ∨ IsFourCycleMidpoint B))

include hflag

/-- Interior derivative positivity follows from the equality locus at the
interpolated point, which is positive and nonflat. -/
theorem flag_deriv_pos {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (hne : A ≠ J_mat 4) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < deriv (mincP8Poly A) t := by
  let B := (1 - t) • J_mat 4 + t • A
  have hB : IsDoublyStochastic B :=
    (GyiresConjecture20.J_mat_isDoublyStochastic (n := 4) (by decide)).convex hA ht.1.le ht.2.le
  have hpos : ∀ i j, 0 < B i j := by
    intro i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (by norm_num [J_mat]))
      (mul_nonneg ht.1.le (hA.nonneg i j))
  have hnonflat : B ≠ J_mat 4 := by
    intro he
    apply hne
    ext i j
    have heij := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X i j) he
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at heij
    apply mul_left_cancel₀ ht.1.ne'
    linarith
  obtain ⟨hb, hz⟩ := hflag B hB
  have hp : 0 < 16 * B.permanent - sigma3 B :=
    lt_of_le_of_ne hb fun h => (hz.mp h.symm).elim hnonflat (flag_positive_excludes_midpoint hpos)
  unfold B at hp
  rw [flag_scaling, ← mul_assoc] at hp
  rw [deriv_mincP8Poly]
  exact pos_of_mul_pos_right hp (mul_nonneg (by norm_num) ht.1.le)

/-- The strict conclusion on the closed interval permits a stationary endpoint. -/
theorem flag_strictMonoOn_iff {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    StrictMonoOn (mincP8Poly A) (Set.Icc 0 1) ↔ A ≠ J_mat 4 := by
  constructor
  · rintro hs rfl
    have h := hs (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
    rw [mincP8Poly_zero, mincP8Poly_one, GyiresConjecture20.J_mat_permanent,
      GyiresConjecture20.d_n_four] at h
    exact (lt_irrefl _ h)
  · intro hne
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (differentiable_mincP8Poly A).continuous.continuousOn
    rw [interior_Icc]
    exact fun _ ht => flag_deriv_pos hflag hA hne ht

/-- The endpoint characterization expressed with the actual derivative. -/
theorem flag_endpoint_zero_iff {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    deriv (mincP8Poly A) 1 = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A := by
  rw [← (hflag A hA).2, deriv_mincP8Poly, mincP8Deriv_at_one]
  unfold bernA2
  constructor <;> intro h <;> linarith

/-- The full radial conclusion, conditional on the universal endpoint certificate. -/
theorem flag_order4_of_endpoint {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (mincP8Poly A) t) ∧
    MonotoneOn (mincP8Poly A) (Set.Icc 0 1) ∧
    (A ≠ J_mat 4 → ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (mincP8Poly A) t) ∧
    (StrictMonoOn (mincP8Poly A) (Set.Icc 0 1) ↔ A ≠ J_mat 4) ∧
    (deriv (mincP8Poly A) 1 = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A) := by
  have hb := fun B hB => (hflag B hB).1
  exact ⟨fun _ ht => flag_deriv_nonneg hb hA ht, flag_monotone hb hA,
    fun hne _ ht => flag_deriv_pos hflag hA hne ht,
    flag_strictMonoOn_iff hflag hA, flag_endpoint_zero_iff hflag hA⟩

end Endpoint

/-- Splitting at the sum of two rays covers every nonnegative combination.
Unchanged generators can be added to either side. -/
theorem flag_two_ray_cover {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u v : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ a • u + b • v = x • (u + v) + y • v) ∨
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ a • u + b • v = x • u + y • (u + v)) := by
  rcases le_total a b with h | h
  · refine Or.inl ⟨a, b - a, ha, sub_nonneg.mpr h, ?_⟩
    rw [smul_add, sub_smul]
    abel
  · refine Or.inr ⟨a - b, b, sub_nonneg.mpr h, hb, ?_⟩
    rw [smul_add, sub_smul]
    abel

/-- The ordered quartic sum for a finite table of polarized entries. -/
noncomputable def flagQuartic {ι : Type*} [Fintype ι]
    (T : ι → ι → ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ q : ι × ι × ι × ι,
    T q.1 q.2.1 q.2.2.1 q.2.2.2 * a q.1 * a q.2.1 * a q.2.2.1 * a q.2.2.2

/-- At a terminal cone, nonnegative entries and strictly positive mixed
two-plus-two entries between distinct zero diagonals force every nontrivial
equality combination to be supported on just one zero diagonal. -/
theorem flag_terminal_criterion {ι : Type*} [Fintype ι]
    {T : ι → ι → ι → ι → ℝ} {a : ι → ℝ}
    (hT : ∀ i j k l, 0 ≤ T i j k l) (ha : ∀ i, 0 ≤ a i)
    (hmix : ∀ i j, i ≠ j → T i i i i = 0 → T j j j j = 0 → 0 < T i i j j) :
    0 ≤ flagQuartic T a ∧
      (flagQuartic T a = 0 ↔ (∀ i, a i = 0) ∨
        ∃ i, 0 < a i ∧ T i i i i = 0 ∧ ∀ j, j ≠ i → a j = 0) := by
  let w (q : ι × ι × ι × ι) :=
    T q.1 q.2.1 q.2.2.1 q.2.2.2 * a q.1 * a q.2.1 * a q.2.2.1 * a q.2.2.2
  have hw : ∀ q ∈ Finset.univ, 0 ≤ w q := by
    rintro ⟨i,j,k,l⟩ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hT i j k l)
      (ha i)) (ha j)) (ha k)) (ha l)
  have eq : flagQuartic T a = ∑ q, w q := rfl
  rw [eq, Finset.sum_eq_zero_iff_of_nonneg hw]
  refine ⟨Finset.sum_nonneg hw, ?_⟩
  constructor
  · intro hz
    have hdiag (i : ι) (hi : 0 < a i) : T i i i i = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (hT i i i i) (Ne.symm hn)
      have hp' : 0 < w (i,i,i,i) := mul_pos (mul_pos (mul_pos (mul_pos hp hi) hi) hi) hi
      exact hp'.ne' (hz _ (Finset.mem_univ _))
    by_cases hall : ∀ i, a i = 0
    · exact Or.inl hall
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hip := lt_of_le_of_ne (ha i) (Ne.symm hi)
    refine Or.inr ⟨i, hip, hdiag i hip, ?_⟩
    intro j hji
    by_contra hj
    have hjp := lt_of_le_of_ne (ha j) (Ne.symm hj)
    have hp := hmix i j hji.symm (hdiag i hip) (hdiag j hjp)
    have hp' : 0 < w (i,i,j,j) := mul_pos (mul_pos (mul_pos (mul_pos hp hip) hip) hjp) hjp
    exact hp'.ne' (hz _ (Finset.mem_univ _))
  · rintro (h | ⟨i, _, hzero, hrest⟩) ⟨p,q,r,s⟩ _
    · simp [w, h]
    · by_cases hp : p = i
      · by_cases hq : q = i
        · by_cases hr : r = i
          · by_cases hs : s = i
            · simp [w, hp, hq, hr, hs, hzero]
            · simp [w, hrest s hs]
          · simp [w, hrest r hr]
        · simp [w, hrest q hq]
      · simp [w, hrest p hp]

/-- A nonzero equality combination is a positive multiple of a generator
with zero diagonal. No independence of the generators is needed. -/
theorem flag_terminal_ray {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    {T : ι → ι → ι → ι → ℝ} {a : ι → ℝ} {v : ι → V}
    (hT : ∀ i j k l, 0 ≤ T i j k l) (ha : ∀ i, 0 ≤ a i)
    (hmix : ∀ i j, i ≠ j → T i i i i = 0 → T j j j j = 0 → 0 < T i i j j)
    (hzero : flagQuartic T a = 0) (hne : (∑ j, a j • v j) ≠ 0) :
    ∃ i, 0 < a i ∧ T i i i i = 0 ∧ (∑ j, a j • v j) = a i • v i := by
  rcases (flag_terminal_criterion hT ha hmix).2.mp hzero with hall | ⟨i, hi, hz, hrest⟩
  · exact (hne (by simp [hall])).elim
  · refine ⟨i, hi, hz, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_⟩
    intro j _ hji
    rw [hrest j hji, zero_smul]

end MincProblem8
