import TraceMetric

/-! # Comparing trace norm with the entrywise supremum -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

def width (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] : ℝ :=
  Fintype.card (Word ι β)

omit [DecidableEq β] in
theorem width_one : 1 ≤ width ι β := by
  unfold width
  exact_mod_cast (show 1 ≤ Fintype.card (Word ι β) from Fintype.card_pos)

omit [DecidableEq β] in
theorem width_pos : 0 < width ι β := zero_lt_one.trans_le width_one

omit [DecidableEq β] [Nonempty β] in
theorem column_energy (X : Operator ι β) (j : Word ι β) :
    ((Xᴴ * X) j j).re = ∑ i, ‖X i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [DecidableEq β] in
theorem same_square {X Z : Operator ι β} (h : Xᴴ * X = Zᴴ * Z) :
    ‖X‖ ≤ width ι β * ‖Z‖ := by
  have hn := width_one (ι:=ι) (β:=β)
  have hp := width_pos (ι:=ι) (β:=β)
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ ∑ k, ‖X k j‖^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
    _ = ∑ k, ‖Z k j‖^2 := by rw [← column_energy,h,column_energy]
    _ ≤ ∑ _ : Word ι β, ‖Z‖^2 := sum_le_sum (fun _ _ =>
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_entry_le_entrywise_sup_norm Z) _)
    _ = width ι β * ‖Z‖^2 := by rw [sum_const,card_univ,nsmul_eq_mul]; rfl
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by decide : 2 ≠ 0)) (sq_nonneg _)

omit [DecidableEq β] [Nonempty β] in
theorem trace_le (X : Operator ι β) : X.trace.re ≤ width ι β * ‖X‖ := by
  rw [Matrix.trace,Complex.re_sum]
  refine (sum_le_sum (g:=fun _ => ‖X‖) (fun i _ => ?_)).trans ?_
  · exact (Complex.re_le_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm X)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_rfl

omit [Nonempty β] in
theorem traceNorm_nonneg (X : Operator ι β) : 0 ≤ traceNorm X :=
  (norm_nonneg _).trans (norm_le_trace (magnitude_positive X))

theorem traceNorm_lower (X : Operator ι β) : ‖X‖ ≤ width ι β * traceNorm X :=
  (same_square (magnitude_square X).symm).trans
    (mul_le_mul_of_nonneg_left (norm_le_trace (magnitude_positive X)) width_pos.le)

theorem traceNorm_upper (X : Operator ι β) : traceNorm X ≤ width ι β ^ 2 * ‖X‖ := by
  rw [sq,mul_assoc]
  exact (trace_le (magnitude X)).trans
    (mul_le_mul_of_nonneg_left (same_square (magnitude_square X)) width_pos.le)

end WBBoundary.Attainment
