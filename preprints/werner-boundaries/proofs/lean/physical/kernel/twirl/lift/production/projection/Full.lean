import Mixed

/-! # The codimension-one input list and change of local dimension -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

theorem complete_projection (hw : ∑ i, w i = 0) {T : Local (without q) →ₗᵢ[ℂ] J}
    (ht : ∀ s : ↥(without q), T (pull T (w s.val)) = w s.val) :
    gramOf (pull T ∘ w) = gramOf w := by
  have ha : ∀ i, i ≠ q → leftover T (w i) = 0 := by
    intro i hi
    exact sub_eq_zero.mpr (ht ⟨i,mem_without.mpr hi⟩).symm
  have hq : leftover T (w q) = 0 := by
    have h : ∑ i, leftover T (w i) = 0 := by rw [← map_sum,hw,map_zero]
    rw [sum_eq_single q (fun i _ hi => ha i hi) (by simp)] at h
    exact h
  have hz : ∀ i, leftover T (w i) = 0 := fun i =>
    if h : i = q then h.symm ▸ hq else ha i h
  ext i j
  simp only [gramOf,Matrix.of_apply,Function.comp_apply]
  rw [split_inner T (w i) (w j),hz,inner_zero_left,add_zero]

def fullBudget (A : Tests J (without q)) (R : ℝ) : ℝ :=
  (R ^ Fintype.card ι)^2 * scale A ^ 2

theorem full_upper (π : Setoid ι) (hw : ∑ i, w i = 0) (hb : ∀ i, 2 * ‖w i‖ ≤ R)
    {m : ℝ} (hm : m ∈ Set.Ioc 0 1) (A : Tests J (without q))
    (hd : m ≤ ‖(samples A w).det‖^2) :
    ∃ X ∈ tested ↥(without q) {π}, Y X = gramOf w ∧ X.trace.re * m ≤ fullBudget A R := by
  have hi := samples_independent (A:=A) (w:=w) (by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hd
    exact hm.1.not_ge hd)
  obtain ⟨T,ht⟩ := exists_frame hi
  have hq : ∑ i, (pull T ∘ w) i = 0 := by simp only [Function.comp_apply,← map_sum,hw,map_zero]
  have hb' : ∀ i, ‖(pull T ∘ w) i‖ ≤ R := fun i =>
    (pull_bound _ _).trans (by linarith [norm_nonneg (w i),hb i])
  obtain ⟨X,hX,hx,hbX⟩ := discrete_production π hq (projected_determinant hi ht) hb'
  refine ⟨X,hX,hx.trans (complete_projection hw ht),?_⟩
  have hn := nonnegative hX
  refine (mul_le_mul_of_nonneg_left (hd.trans (volume_bound A ht)) hn).trans ?_
  rw [← mul_assoc,mul_comm X.trace.re]
  exact mul_le_mul_of_nonneg_right hbX (sq_nonneg _)

variable {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] {L : Set (Setoid ι)}

omit [Nonempty β] in
theorem raise_makes (hd : Fintype.card γ ≤ Fintype.card β) {G : Mat ι}
    (h : Makes γ L G) : Makes β L G := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  obtain ⟨X,hX,hx⟩ := h
  exact ⟨_,transport_tested (embedding e) hX,(transport_Y (embedding_isometry e) X).trans hx⟩

omit [Nonempty β] in
theorem raise_upper (hd : Fintype.card γ ≤ Fintype.card β) {G : Mat ι} {m b : ℝ}
    (h : ∃ X ∈ tested γ L, Y X = G ∧ X.trace.re * m ≤ b) :
    ∃ X ∈ tested β L, Y X = G ∧ X.trace.re * m ≤ b := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  obtain ⟨X,hX,hx,hb⟩ := h
  exact ⟨_,transport_tested (embedding e) hX,(transport_Y (embedding_isometry e) X).trans hx,
    by rw [transport_trace (embedding_isometry e)]; exact hb⟩

end WBBoundary.Projection
