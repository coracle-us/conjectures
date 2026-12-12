import Representation
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Vandermonde
/-!
# A generic lift over an infinite field and a full-spark family

We will use a construction due to Divoux and Wang (ICARM). The two marked
elements will first be a free element and a loop. Appending a generic row
makes a basis from each spanning set of size one above the old rank.
-/
open Module Finset
noncomputable section
namespace Corr
variable {α K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def restriction (K : Type*) [Field K] (A : Finset α) : (α → K) →ₗ[K] (A → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

lemma restrict_onto (K : Type*) [Field K] (A : Finset α) :
    Function.Surjective (restriction K A) := by
  classical
  intro w
  refine ⟨fun i => if h : i ∈ A then w ⟨i,h⟩ else 0,?_⟩
  ext i
  simp [restriction,i.2]

variable [FiniteDimensional K V]

lemma proper_bad (v : α → V →ₗ[K] K) (A : Finset α) (h : finrank K V < A.card) :
    (LinearMap.range (eval v A)).comap (restriction K A) ≠ ⊤ := by
  intro eq
  have h' : Function.Surjective (eval v A) := by
    intro w
    obtain ⟨u,hu⟩ := restrict_onto K A w
    rw [← hu]
    have hm : u ∈ (LinearMap.range (eval v A)).comap (restriction K A) := by
      rw [eq]; exact Submodule.mem_top
    exact hm
  have hj := LinearMap.finrank_le_finrank_of_surjective h'
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset] at hj
  exact (not_le.mpr h) hj

def appendRow (v : α → V →ₗ[K] K) (w : α → K) : α → (V × K) →ₗ[K] K :=
  fun i => (v i).comp (LinearMap.fst K V K) + w i • LinearMap.snd K V K

omit [FiniteDimensional K V] in
lemma appended_full (v : α → V →ₗ[K] K) (w : α → K) (A : Finset α)
    (h : w ∉ (LinearMap.range (eval v A)).comap (restriction K A)) :
    Full (appendRow v w) A ↔ Full v A := by
  constructor
  · intro hf x hx
    have hy := hf (x,0) (fun i hi => by simp [appendRow,hx i hi])
    exact congrArg Prod.fst hy
  rintro hf ⟨x,y⟩ hxy
  have he (i) (hi : i ∈ A) : v i x + w i*y = 0 := hxy i hi
  have hy : y = 0 := by
    by_contra hne
    apply h
    change ∃ z, eval v A z = restriction K A w
    refine ⟨(-y⁻¹) • x,?_⟩
    funext i
    change v i ((-y⁻¹) • x) = w i
    rw [map_smul,smul_eq_mul,eq_neg_of_add_eq_zero_left (he i i.2)]
    field_simp
  have hx : x = 0 := hf x (fun i hi => by simpa [hy] using he i hi)
  exact Prod.ext hx hy

lemma generic_lift [Fintype α] [Infinite K] (v : α → V →ₗ[K] K) :
    ∃ u : α → V × K →ₗ[K] K, ∀ A : Finset α,
      Function.Bijective (eval u A) ↔ A.card = finrank K V + 1 ∧ Full v A := by
  classical
  let p (a : {A : Finset α // finrank K V < A.card}) :=
    (LinearMap.range (eval v a.val)).comap (restriction K a.val)
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p
    (fun a => proper_bad v _ a.2)
  refine ⟨appendRow v w,fun A => ?_⟩
  rw [eval_iff,Set.ncard_coe_finset,finrank_prod,finrank_self]
  apply and_congr_right
  intro h
  exact appended_full v w A (hw ⟨A,by omega⟩)

def moment (K : Type*) [Field K] (r : ℕ) (x : K) : (Fin r → K) →ₗ[K] K where
  toFun u := ∑ i, x^i.val * u i
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' a u := by simp [mul_sum,mul_left_comm]

lemma moment_full {r : ℕ} {t : α → K} (ht : Function.Injective t)
    (A : Finset α) : Full (fun i => moment K r (t i)) A ↔ r ≤ A.card := by
  classical
  constructor
  · intro h
    have he := LinearMap.finrank_le_finrank_of_injective (eval_inj.mpr h)
    rw [finrank_pi,Fintype.card_fin,finrank_pi,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq,Set.ncard_coe_finset] at he
    exact he
  intro h u hu
  obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hcard)).symm
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (f := fun j => t (e j : α)) (fun _ _ h => e.injective (Subtype.ext (ht h)))
  intro j
  exact hu (e j) (hB (e j).2)

end Corr
