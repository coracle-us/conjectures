import Field
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# Linear representations

Use the row space convention. Each element is a linear form on a vector
space of dimension the rank. A basis selects an isomorphism to a coordinate space.
-/
open Module
noncomputable section
namespace Corr
variable {α K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def eval (v : α → V →ₗ[K] K) (A : Set α) : V →ₗ[K] (A → K) :=
  LinearMap.pi (fun i => v i)

def Full (v : α → V →ₗ[K] K) (A : Set α) : Prop :=
  ∀ x : V, (∀ i ∈ A, v i x = 0) → x = 0

def Represents (M : Matroid α) (v : α → V →ₗ[K] K) : Prop :=
  ∀ A : Set α, M.IsBase A ↔ Function.Bijective (eval v A)

lemma Represents.code {M : Matroid α} {v : α → V →ₗ[K] K} (h : Represents M v) :
    Code M (fun i => ⇑(v i)) := fun A ha => (h A).mp ha

lemma eval_inj {v : α → V →ₗ[K] K} {A : Set α} :
    Function.Injective (eval v A) ↔ Full v A := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  exact ⟨fun h x hx => h x (funext fun i => hx _ i.2),
    fun h x hx => h x (fun i hi => congrFun hx ⟨i,hi⟩)⟩

variable [Finite α] [FiniteDimensional K V]

lemma eval_iff {v : α → V →ₗ[K] K} {A : Set α} :
    Function.Bijective (eval v A) ↔ A.ncard = finrank K V ∧ Full v A := by
  classical
  let _ := Fintype.ofFinite A
  have he : finrank K (A → K) = A.ncard := by
    rw [finrank_pi,← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [← he]
  constructor
  · intro h
    exact ⟨(LinearEquiv.ofBijective _ h).finrank_eq.symm,eval_inj.mp h.1⟩
  rintro ⟨ha,hf⟩
  exact ⟨eval_inj.mpr hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ha.symm).mp (eval_inj.mpr hf)⟩

lemma Represents.basis_iff {M : Matroid α} {v : α → V →ₗ[K] K} (h : Represents M v)
    (A : Finset α) : M.IsBase (A : Set α) ↔ A.card = finrank K V ∧ Full v A := by
  rw [h, eval_iff,Set.ncard_coe_finset]

lemma rep_exchange (v : α → V →ₗ[K] K) :
    Matroid.ExchangeProperty (fun A : Set α => Function.Bijective (eval v A)) := by
  classical
  intro X Y hX hY a ha
  obtain ⟨haX,haY⟩ := ha
  obtain ⟨hc,hf⟩ := eval_iff.mp hX
  obtain ⟨w,hw⟩ := hX.2 (fun i => if i.val = a then 1 else 0)
  have hu : v a w = 1 := by simpa [eval] using congrFun hw ⟨a,haX⟩
  have h₀ (i : α) (hi : i ∈ X) (hne : i ≠ a) : v i w = 0 := by
    simpa [eval,hne] using congrFun hw ⟨i,hi⟩
  have hn : ¬∀ i ∈ Y, v i w = 0 := by
    intro h
    rw [(eval_iff.mp hY).2 w h,map_zero] at hu
    exact zero_ne_one hu
  push Not at hn
  obtain ⟨b,hb,hb'⟩ := hn
  have hbX : b ∉ X := fun h => hb' (h₀ _ h (by rintro rfl; contradiction))
  refine ⟨b,⟨hb,hbX⟩,eval_iff.mpr ⟨?_,?_⟩⟩
  · rw [Set.ncard_insert_of_notMem (by simp [hbX]),Set.ncard_sdiff_singleton_of_mem haX]
    have hpos := (Set.ncard_pos (s := X)).mpr ⟨a,haX⟩
    omega
  intro x hx
  have hx' : x - (v a x) • w = 0 := by
    apply hf
    intro i hi
    rw [map_sub,map_smul,smul_eq_mul]
    by_cases he : i = a
    · rw [he,hu,mul_one,sub_self]
    rw [h₀ i hi he,hx i (by simp [hi,he]),mul_zero,sub_zero]
  have hba : v a x = 0 := by
    have he := congrArg (v b) hx'
    rw [map_sub,map_smul,smul_eq_mul,hx b (by simp),map_zero,zero_sub,neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hb'
  simpa [hba] using hx'

def represented (v : α → V →ₗ[K] K) (h : ∃ A, Function.Bijective (eval v A)) : Matroid α :=
  Matroid.ofIsBaseOfFinite (Set.toFinite Set.univ) _ h (rep_exchange v)
    (fun _ _ => Set.subset_univ _)

lemma represented_ok (v : α → V →ₗ[K] K) (h : ∃ A, Function.Bijective (eval v A)) :
    Represents (represented v h) v := fun _ => Iff.rfl

variable [Fintype α] [DecidableEq α]

omit [Finite α] [FiniteDimensional K V] in
theorem finite_field_correlation [Fintype K] (M : Matroid α) {v : α → V →ₗ[K] K}
    (hv : Represents M v) (e f : α) (hne : e ≠ f) :
    (factor (Fintype.card K))^2 *
       ((cell M e f true true : ℝ)*cell M e f false false) ≤
      (cell M e f true false:ℝ)*cell M e f false true :=
  code_correlation M hv.code 0 (fun i => map_zero (v i)) e f hne

end Corr
#print axioms Corr.finite_field_correlation
