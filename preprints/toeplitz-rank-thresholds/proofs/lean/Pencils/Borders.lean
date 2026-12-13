import Pencils.Interface

/-!
# Two coordinates for two growing lists

An elementary simultaneous choice of two functionals over any field.
No topology on the field or inner product on the ambient space is used.
-/
noncomputable section
namespace Pencils
open Module Submodule

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

def minor (F G : H →ₗ[K] K) (x y : H) : K := F x * G y - F y * G x

theorem common_coordinate {W : Submodule K H} {x y : H} (hx : x ∉ W) (hy : y ∉ W) :
    ∃ F : H →ₗ[K] K, W ≤ F.ker ∧ F x ≠ 0 ∧ F y ≠ 0 := by
  obtain ⟨F,hf,hF⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨G,hg,hG⟩ := Submodule.exists_le_ker_of_notMem hy
  by_cases he : F y = 0
  · by_cases ht : G x = 0
    · refine ⟨F+G,?_,by simp [ht,hf],by simp [he,hg]⟩
      intro u hu
      exact LinearMap.mem_ker.mpr (by
        rw [LinearMap.add_apply,LinearMap.mem_ker.mp (hF hu),LinearMap.mem_ker.mp (hG hu),add_zero])
    · exact ⟨G,hG,ht,hg⟩
  · exact ⟨F,hF,hf,he⟩

theorem remainder_outside {W : Submodule K H} {x y : H} {F : H →ₗ[K] K}
    (hx : F x ≠ 0) (hy : y ∉ W ⊔ K ∙ x) : F x • y - F y • x ∉ W := by
  intro h
  have hv : F x • y ∈ W ⊔ K ∙ x :=
    Submodule.mem_sup.mpr ⟨_,h,_,Submodule.mem_span_singleton.mpr ⟨F y,rfl⟩,sub_add_cancel _ _⟩
  exact hy ((W ⊔ K ∙ x).smul_mem_iff hx |>.mp hv)

theorem double_coordinate {W : Submodule K H} {x y u v : H}
    (hx : x ∉ W) (hy : y ∉ W ⊔ K ∙ x) (hu : u ∉ W) (hv : v ∉ W ⊔ K ∙ u) :
    ∃ F G : H →ₗ[K] K, W ≤ F.ker ∧ W ≤ G.ker ∧ minor F G x y ≠ 0 ∧ minor F G u v ≠ 0 := by
  obtain ⟨F,hF,h₁,h₂⟩ := common_coordinate hx hu
  obtain ⟨G,hG,g₁,g₂⟩ := common_coordinate (remainder_outside h₁ hy) (remainder_outside h₂ hv)
  refine ⟨F,G,hF,hG,?_,?_⟩
  · simpa only [map_sub,map_smul,smul_eq_mul,minor] using g₁
  · simpa only [map_sub,map_smul,smul_eq_mul,minor] using g₂

theorem two_points [FiniteDimensional K H] {S : Set H} {W : Submodule K H}
    (h : finrank K W + 2 ≤ finrank K (W ⊔ Submodule.span K S : Submodule K H)) :
    ∃ x ∈ S, ∃ y ∈ S, x ∉ W ∧ y ∉ W ⊔ K ∙ x := by
  have hx : ∃ x ∈ S, x ∉ W := by
    by_contra! hh
    have he : W ⊔ Submodule.span K S = W := sup_eq_left.mpr (Submodule.span_le.mpr hh)
    rw [he] at h
    omega
  obtain ⟨x,hxs,hx⟩ := hx
  refine ⟨x,hxs,?_⟩
  have hy : ∃ y ∈ S, y ∉ W ⊔ K ∙ x := by
    by_contra! hh
    have he : W ⊔ Submodule.span K S ≤ W ⊔ K ∙ x :=
      sup_le le_sup_left (Submodule.span_le.mpr hh)
    have hv := Submodule.finrank_mono he
    have hb := W.finrank_sup_add_finrank_inf_eq (K ∙ x)
    have hu : finrank K (K ∙ x) ≤ 1 :=
      (finrank_span_le_card ({x} : Set H)).trans (by simp)
    omega
  obtain ⟨y,hys,hy⟩ := hy
  exact ⟨y,hys,hx,hy⟩

theorem project_lists [FiniteDimensional K H] {S T : Set H} {W : Submodule K H}
    (hS : finrank K W + 2 ≤ finrank K (W ⊔ Submodule.span K S : Submodule K H))
    (hT : finrank K W + 2 ≤ finrank K (W ⊔ Submodule.span K T : Submodule K H)) :
    ∃ F G : H →ₗ[K] K, W ≤ F.ker ∧ W ≤ G.ker ∧
      (∃ x ∈ S, ∃ y ∈ S, minor F G x y ≠ 0) ∧
      (∃ u ∈ T, ∃ v ∈ T, minor F G u v ≠ 0) := by
  obtain ⟨x,hxs,y,hys,hx,hy⟩ := two_points hS
  obtain ⟨u,hut,v,hvt,hu,hv⟩ := two_points hT
  obtain ⟨F,G,hF,hG,h₁,h₂⟩ := double_coordinate hx hy hu hv
  exact ⟨F,G,hF,hG,⟨x,hxs,y,hys,h₁⟩,⟨u,hut,v,hvt,h₂⟩⟩

end Pencils
