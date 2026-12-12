import PermSigns

/-! # Counting the words surviving the sign cancellation -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Equiv Matrix
namespace WBDispersion.Permutations

variable {ι δ : Type*} [DecidableEq ι]

abbrev Others (i : ι) := {k : ι // k ≠ i}

def fill (i : ι) (p : Others i ↪ δ) (a : δ) : Word ι δ :=
  fun k => if h : k = i then a else p ⟨k,h⟩

theorem fill_distinct (i : ι) (p : Others i ↪ δ) (a : δ) : DistinctAway i (fill i p a) := by
  intro j hj k hk he
  simp only [fill,dif_neg hj,dif_neg hk] at he
  exact congrArg Subtype.val (p.injective he)

def labelEquiv (i : ι) (δ : Type*) :
    ((Others i ↪ δ) × δ) ≃ {x : Word ι δ // DistinctAway i x} where
  toFun p := ⟨fill i p.1 p.2,fill_distinct _ _ _⟩
  invFun x := (⟨fun k => x.val k.val,fun j k h =>
    Subtype.ext (x.property j.val j.property k.val k.property h)⟩,x.val i)
  left_inv p := by
    refine Prod.ext (Function.Embedding.ext ?_) ?_
    · intro k
      change fill i p.1 p.2 k.val = _
      simp [fill,k.property]
    · simp [fill]
  right_inv x := by
    apply Subtype.ext
    funext k
    by_cases hk : k = i <;> simp [fill,hk]
    rfl

variable [Fintype ι] [Fintype δ] [DecidableEq δ]

def falling (ι δ : Type*) [Fintype ι] [Fintype δ] : ℂ :=
  (Fintype.card δ).descFactorial (Fintype.card ι-1)

theorem others_card (i : ι) : Fintype.card (Others i) = Fintype.card ι-1 := by
  rw [show Fintype.card (Others i) =
    Fintype.card ι - Fintype.card {x : ι // x = i} from Fintype.card_subtype_compl (· = i),
    Fintype.card_subtype_eq]

theorem signed_fill (i j : ι) (p : Others i ↪ δ) :
    ∑ a : δ, signedWord i j (fill i p a) = if i=j then (Fintype.card δ:ℂ) else -1 := by
  by_cases h : i = j
  · subst j
    have hs : sgn (Equiv.refl ι) = 1 := sgn_one
    simp [distinct_signed (fill_distinct _ _ _),Equiv.swap_self,hs]
  · simp [distinct_signed (fill_distinct _ _ _),sgn_swap h,h,fill,Ne.symm h]

theorem all_signed (i j : ι) :
    ∑ x : Word ι δ, signedWord i j x =
      falling ι δ * (if i=j then (Fintype.card δ:ℂ) else -1) := by
  classical
  have hz : ∑ x : {x : Word ι δ // ¬DistinctAway i x}, signedWord i j x.val = 0 :=
    Finset.sum_eq_zero (fun x _ => repeated_cancels _ x.property)
  rw [← Fintype.sum_subtype_add_sum_subtype (DistinctAway i) (signedWord i j),hz,add_zero,
    ← Equiv.sum_comp (labelEquiv i δ),Fintype.sum_prod_type]
  change ∑ p : Others i ↪ δ, ∑ a : δ, signedWord i j (fill i p a) = _
  simp only [signed_fill,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_embedding_eq,others_card,falling]

theorem signed_trace (i j : ι) :
    (∑ σ : Perm ι, sgn σ * trace (P δ σ) * incidence σ i j) =
      falling ι δ * (if i=j then (Fintype.card δ:ℂ) else -1) := by
  rw [← all_signed]
  simp only [P_trace,Finset.mul_sum,Finset.sum_mul,signedWord]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro σ _
  simp only [signedTerm,incidence,Matrix.of_apply,ite_and]
  split_ifs <;> simp

end WBDispersion.Permutations
