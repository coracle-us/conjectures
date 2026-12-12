import DistinctWords

/-! # A single omitted site detects its diagonal moment -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


theorem one_missing (h : S.card = Fintype.card ι - 1) (hn : 0 < Fintype.card ι) :
    ∃ j, ∀ i, i ∈ S ↔ i ≠ j := by
  have hc : Sᶜ.card = 1 := by rw [card_compl]; omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  exact ⟨j,fun i => by rw [← not_iff_not,← mem_compl,hj,mem_singleton,not_not]⟩

omit [Nonempty β] in
theorem marginal_anti {j : ι} (hs : ∀ i, i ∈ S ↔ i ≠ j) (X : Operator ι β) :
    Kernel.anti (marginal S X) = Y X j j := by
  rw [Y,Matrix.of_apply,← sum_fiber,Kernel.anti]
  apply sum_bij (fun τ _ => Perm.ofSubtype τ)
  · intro τ _
    exact mem_fiber.mpr (Perm.ofSubtype_apply_of_not_mem _ (by simp [hs]))
  · exact fun _ _ _ _ he => Perm.ofSubtype_injective he
  · intro σ hσ
    have hf := mem_fiber.mp hσ
    have hh : ∀ i, σ i ∈ S ↔ i ∈ S := by
      intro i
      rw [hs,hs,← hf,σ.injective.ne_iff,hf]
    refine ⟨σ.subtypePerm hh,mem_univ _,Perm.ofSubtype_subtypePerm hh ?_⟩
    intro i hi
    exact (hs i).mpr (fun hi' => hi (by rw [hi',hf]))
  intro τ _
  rw [marginal_read,sgn,sgn,Perm.sign_ofSubtype]

omit [Nonempty β] in
theorem subtract_anti (X Y : Operator ι β) (s : ℝ) :
    Kernel.anti (X - s • Y) = Kernel.anti X - (s:ℂ) * Kernel.anti Y := by
  simp only [Kernel.anti,readings,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
    Complex.real_smul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [mul_left_comm (s:ℂ)]

omit [Nonempty α] in
theorem recover_signed (ha : Aᴴ * A = 1) (hn : 1 ≤ Fintype.card ι)
    (hm : Fintype.card α = Fintype.card ι - 1) (hd : Fintype.card ι ≤ Fintype.card β)
    (hx : Werner X) (hh : X.IsHermitian) {s : ℝ} (hs : 0 ≤ s) (h : Kernel.anti X = s) :
    ∃ R : Operator ι α, R.IsHermitian ∧ ∃ V : Operator ι β,
      (∀ L : Set (Setoid ι), L.Nonempty → V ∈ tested β L) ∧ X = liftMap ι A R + V := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  let V := s • independent e
  have hw : Werner V := by
    intro U hu
    unfold V
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (s • ·) (invariant _ U hu)
  have hv : V.IsHermitian :=
    (twirl_hermitian (proj_psd _).isHermitian).smul (by simp [IsSelfAdjoint])
  have he : Kernel.anti (X - V) = 0 := by
    rw [subtract_anti,h,independent_anti,mul_one,sub_self]
  obtain ⟨R,hR,hr⟩ := (marginal_iff ha hn hm (hx.sub hw) (hh.sub hv)).mp he
  exact ⟨R,hR,V,fun _ hL => PointedCone.smul_mem _ hs (independent_tested e hL),
    by rw [hr,sub_add_cancel]⟩

end WBBoundary.Marginals
