import WBLift

/-! # Exterior outputs as a single vector per site at n−1 levels -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

def amplitude (e : Others q ≃ β) (i : ι) : Ket ι β →ₗ[ℂ] Local β where
  toFun x := WithLp.toLp 2 (fun a => average q i x (fill q e.toEmbedding a))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

omit [Fintype β] [DecidableEq β] in
theorem amplitude_apply (e : Others q ≃ β) (i : ι) (x : Ket ι β) (a : β) :
    amplitude e i x a = average q i x (fill q e.toEmbedding a) := rfl

omit [Fintype β] [DecidableEq β] in
theorem average_fix {σ : Perm ι} (hh : σ q = q) (i : ι) (x : Ket ι β) :
    act σ (average q i x) = sgn σ • average q i x := by
  rw [average_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_bij' (fun τ _ => τ*σ) (fun τ _ => τ*σ⁻¹)
  · intro τ hτ
    rw [mem_fiber,Perm.mul_apply,hh,mem_fiber.mp hτ]
  · intro τ hτ
    have h : σ⁻¹ q = q := σ.symm_apply_eq.mpr hh.symm
    rw [mem_fiber,Perm.mul_apply,h,mem_fiber.mp hτ]
  · intro τ _; simp
  · intro τ _; simp
  intro τ _
  rw [map_smul,act_comp,smul_smul,sgn_mul,mul_left_comm,sgn_sq,mul_one]

omit [Fintype β] [DecidableEq β] in
theorem average_move {σ : Perm ι} (hh : σ q = q) (i : ι) (x : Ket ι β) (u : Word ι β) :
    average q i x (move σ u) = sgn σ * average q i x u := by
  have h : σ⁻¹ q = q := σ.symm_apply_eq.mpr hh.symm
  have he := congrArg (fun y : Ket ι β => y u) (average_fix h i x)
  rw [act_apply,inv_inv,PiLp.smul_apply,smul_eq_mul,sgn_inv] at he
  exact he

omit [Fintype β] [DecidableEq β] in
theorem repeated {u : Word ι β} (h : ¬DistinctAway q u) (i : ι) (x : Ket ι β) :
    average q i x u = 0 := by
  unfold DistinctAway at h
  push Not at h
  obtain ⟨a,ha,b,hb,he,hn⟩ := h
  have hu := average_move (swap_apply_of_ne_of_ne ha.symm hb.symm) i x u
  rw [sgn_swap hn,← swap_fixes he,neg_one_mul] at hu
  have hz : 2 * average q i x u = 0 := by
    rw [two_mul,← sub_neg_eq_add,← hu,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

omit [DecidableEq β] in
theorem alignment (e : Others q ≃ β) (p : Others q ↪ β) :
    ∃ σ : Perm ι, σ q = q ∧ ∀ a, move σ (fill q e.toEmbedding a) = fill q p a := by
  let f := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨p.injective,Fintype.card_congr e⟩)
  let τ : Perm (Others q) := f.trans e.symm
  have ht : Perm.ofSubtype τ q = q :=
    Perm.ofSubtype_apply_of_not_mem _ (by simp)
  refine ⟨Perm.ofSubtype τ,ht,?_⟩
  intro a
  funext k
  by_cases hk : k = q
  · simp [move,hk,ht,fill]
  let b : Others q := ⟨k,hk⟩
  have he : Perm.ofSubtype τ k = (τ b).val := Perm.ofSubtype_apply_coe _ b
  simp only [move,Function.comp_apply,he,fill,dif_neg (τ b).property,dif_neg hk,Equiv.toEmbedding_apply]
  change e (e.symm (p b)) = p b
  exact e.apply_symm_apply _

omit [Fintype β] [DecidableEq β] in
theorem amplitude_act (e : Others q ≃ β) (i : ι) (σ : Perm ι) (x : Ket ι β) :
    amplitude e i (act σ x) = sgn σ • amplitude e (σ i) x := by
  ext a
  rw [amplitude_apply,average_act,PiLp.smul_apply,PiLp.smul_apply,amplitude_apply]

end WBBoundary.Production
