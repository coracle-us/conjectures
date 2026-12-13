import Pencils.Choose

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


omit [FiniteDimensional ℝ H] in
private theorem interpolate (A : Module.End ℝ H) (c : ℝ) (s : Finset ℝ) :
    ∃ T : Module.End ℝ H, FilterOf A T ∧ (∀ x, A x = c • x → T x = x) ∧
       ∀ d ∈ s, d ≠ c → ∀ x, A x = d • x → T x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.one,fun _ _ => rfl,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨T,ht,hfix,hkill⟩ := ih
    by_cases hbc : b = c
    · refine ⟨T,ht,hfix,?_⟩
      intro d hd hdc
      exact hkill d ((Finset.mem_insert.mp hd).resolve_left (fun e => hdc (e.trans hbc))) hdc
    · refine ⟨(c-b)⁻¹ • (T*A-b • T),.scale _ (.sub (.suc ht) (.scale _ ht)),?_,?_⟩
      · intro x hx
        simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,hx,
          map_smul,hfix x hx,← sub_smul,← mul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hbc)),
          one_smul]
      · intro d hd hdc x hx
        rcases Finset.mem_insert.mp hd with rfl | hds
        · simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,hx,
            map_smul,sub_self,smul_zero]
        · simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,hx,
            map_smul,hkill d hds hdc x hx,sub_self,smul_zero]

theorem proper_projection {A : Module.End ℝ H} (ha : A.IsSymmetric) (hm : Moving A)
    (hr : 2 ≤ finrank ℝ H) :
    ∃ T : Module.End ℝ H, FilterOf A T ∧ T * T = T ∧ T ≠ 0 ∧ T ≠ 1 := by
  classical
  let b := ha.eigenvectorBasis rfl
  let r := ha.eigenvalues rfl
  have hb (i) : A (b i) = r i • b i := by
    simpa only [b,r,RCLike.ofReal_real_eq_id,id] using ha.apply_eigenvectorBasis rfl i
  let j : Fin (finrank ℝ H) := ⟨0,by omega⟩
  have hdiff : ∃ i, r i ≠ r j := by
    by_contra! he
    apply hm
    refine ⟨r j,b.toBasis.ext ?_⟩
    intro i
    simp only [OrthonormalBasis.coe_toBasis,hb,he i,LinearMap.smul_apply,Module.End.one_apply]
  obtain ⟨i,hi⟩ := hdiff
  obtain ⟨T,ht,hfix,hkill⟩ := interpolate A (r j) (Finset.univ.image r)
  have hz (k) (hk : r k ≠ r j) : T (b k) = 0 :=
    hkill _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) hk _ (hb k)
  have hf (k) (hk : r k = r j) : T (b k) = b k :=
    hfix _ (by rw [hb,hk])
  refine ⟨T,ht,b.toBasis.ext ?_,?_,?_⟩
  · intro k
    rw [OrthonormalBasis.coe_toBasis,Module.End.mul_apply]
    by_cases h : r k = r j
    · rw [hf k h, hf k h]
    · rw [hz k h,map_zero]
  · intro h
    have hv := hf j rfl
    rw [h,LinearMap.zero_apply] at hv
    exact b.orthonormal.ne_zero j hv.symm
  · intro h
    have hv := hz i hi
    rw [h,Module.End.one_apply] at hv
    exact b.orthonormal.ne_zero i hv

def Cuts (m : ι → ℕ) (g : (ι → ℕ) → H) (T : Module.End ℝ H) : Prop :=
  T.IsSymmetric ∧ T*T = T ∧ Hankel m g T

theorem split_off (hc : Charts ι H)
    {m : ι → ℕ} {g : (ι → ℕ) → H} (hm : ∀ i, 1 ≤ m i)
    (hf : Full m g) (hg : Hankel m g 1)
    (hb : Below m (finrank ℝ H)) (hr : 2 ≤ finrank ℝ H) :
    ∃ T : Module.End ℝ H, Cuts m g T ∧ T ≠ 0 ∧ T ≠ 1 := by
  obtain ⟨f,A,hf',h,back⟩ := hc m g hm hf hg
  obtain ⟨i,hi,hgood⟩ := choose_filter h hf' hm hb hr
  obtain ⟨T,ht,he,hz,ho⟩ := proper_projection (h i).1 hi hr
  have hs := ht.symm (h i).1
  exact ⟨T,⟨hs,he,back _ hs (hgood T ht)⟩,hz,ho⟩

end Pencils
