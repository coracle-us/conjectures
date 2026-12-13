import Socle.Weights
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

def Live (p k h s : ℕ) (A : Grid m) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : CharP S p) (J : Ideal S) (w : S)
    (Z : Matrix (Fin m) (Fin m) S), J ^ (h+1) = ⊥ ∧ w ∈ J ^ s ∧
      kills k Z ∧ (∀ i j, Z i j ^ p ∈ J) ∧ w * value Z A ≠ 0

lemma Live.flip (ha : Live.{u} p k h s A) : Live.{u} p k h s (tr A) := by
  obtain ⟨S,ringS,charS,J,w,Z,hJ,hw,hZ,hm,hv⟩ := ha
  exact ⟨S,ringS,charS,J,w,Zᵀ,hJ,hw,hZ.transpose,fun i j => hm j i,by rwa [value_tr]⟩

lemma Live.le (ha : Live.{u} p k h s A) : s ≤ h := by
  obtain ⟨S,ringS,charS,J,w,Z,hJ,hw,_,_,hv⟩ := ha
  by_contra! hs
  have he : w ∈ J ^ (h+1) := Ideal.pow_le_pow_right hs hw
  rw [hJ,Ideal.mem_bot] at he
  exact hv (by rw [he,zero_mul])

lemma Live.absorb (ha : Live.{u} p k h s A) (hab : p ≤ A a b) :
    ∃ B : Grid m, Live.{u} p k h (s+1) B ∧ area B + p = area A := by
  have hl : point a b p ≤ A := by
    intro i j
    simp only [point,oneRow]
    split_ifs with ha hb
    · subst i j
      exact hab
    all_goals exact Nat.zero_le _
  obtain ⟨B,hB⟩ := exists_add_of_le hl
  subst A
  refine ⟨B,?_,by rw [area_add,area_point,add_comm]⟩
  obtain ⟨S,ringS,charS,J,w,Z,hJ,hw,hZ,hm,hv⟩ := ha
  rw [value_add,value_point,←mul_assoc] at hv
  exact ⟨S,ringS,charS,J,w*(Z a b)^p,Z,hJ,by rw [pow_succ]; exact Ideal.mul_mem_mul hw (hm _ _),
    hZ,hm,hv⟩

structure Extreme (p k h s : ℕ) (A : Grid m) : Prop where
  live : Live.{u} p k h s A
  small : ∀ i j, A i j ≤ p-1
  min : ∀ B : Grid m, Live.{u} p k h s B → area B = area A → first A ≤ first B
  max : ∀ B : Grid m, Live.{u} p k h s B → area B = area A → first B = first A → second B ≤ second A

lemma Extreme.flip (he : Extreme.{u} p k h s A) : Extreme.{u} p k h s (tr A) := by
  refine ⟨he.live.flip,fun i j => he.small j i,?_,?_⟩
  · intro B hB hA
    rw [area_tr] at hA
    rw [first_tr,←first_tr B]
    exact he.min _ hB.flip (by rwa [area_tr])
  · intro B hB hA hf
    rw [area_tr] at hA
    rw [first_tr] at hf
    rw [second_tr,←second_tr B]
    exact he.max _ hB.flip (by rwa [area_tr]) (by rwa [first_tr])

theorem choose (ha : Live.{u} p k h 0 A) :
    ∃ (s : ℕ) (B : Grid m), Extreme.{u} p k h s B ∧ p*s + area B = area A := by
  classical
  let S := (range (h+1)).filter (fun j =>
    ∃ B : Grid m, Live.{u} p k h j B ∧ p*j + area B = area A)
  have h0 : 0 ∈ S := mem_filter.mpr ⟨by simp, A,ha,by simp⟩
  obtain ⟨s,hs,hhi⟩ := exists_max_image S id ⟨0,h0⟩
  obtain ⟨Y,hy,hys⟩ := (mem_filter.mp hs).2
  let T := (Fintype.piFinset (fun _ : Fin m =>
    Fintype.piFinset (fun _ : Fin m => range (area Y + 1)))).filter
      (fun B => Live.{u} p k h s B ∧ area B = area Y)
  have ht (B : Grid m) : B ∈ T ↔ Live.{u} p k h s B ∧ area B = area Y := by
    refine ⟨fun hb => (mem_filter.mp hb).2,fun hb => mem_filter.mpr ⟨?_,hb⟩⟩
    simp only [Fintype.mem_piFinset,mem_range]
    intro i j
    have := cell_le B i j
    omega
  obtain ⟨Z,hz,hm⟩ := exists_min_image T first ⟨Y,(ht _).mpr ⟨hy,rfl⟩⟩
  obtain ⟨B,hb,hb'⟩ := exists_max_image (T.filter (fun b => first b = first Z))
    second ⟨Z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hB,hf⟩ := mem_filter.mp hb
  obtain ⟨hl,he⟩ := (ht _).mp hB
  refine ⟨s,B,⟨hl,?_,?_,?_⟩,by rwa [he]⟩
  · intro i j
    by_contra! hfail
    obtain ⟨C,hc,hc'⟩ := hl.absorb (a:=i) (b:=j) (by omega)
    have h1 : s+1 ∈ S := by
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hc.le; omega),C,hc,
        by rw [mul_add,mul_one]; omega⟩
    exact Nat.not_succ_le_self s (hhi _ h1)
  · intro C hC ha
    rw [hf]
    exact hm _ ((ht _).mpr ⟨hC,ha.trans he⟩)
  · intro C hC ha hf'
    exact hb' _ (mem_filter.mpr ⟨(ht _).mpr ⟨hC,ha.trans he⟩,hf'.trans hf⟩)
end Socle
