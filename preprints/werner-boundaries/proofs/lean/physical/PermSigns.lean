import PermTensor

/-! # Cancellation of signs for repeated labels

Fix an input index i and a word x. If the labels away from i are not
distinct, a transposition preserving x and fixing i cancels the signed
sum. Otherwise there is at most one possible permutation for each
prescribed image of i.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Equiv Matrix
namespace WBDispersion.Permutations

variable {ι δ : Type*} {i j : ι} {x : Word ι δ} {σ : Perm ι}

def DistinctAway (i : ι) (x : Word ι δ) : Prop :=
  ∀ a, a ≠ i → ∀ b, b ≠ i → x a = x b → a = b

theorem fixes_site (hd : DistinctAway i x) (hi : σ i = i) (hx : x = move σ x) :
    σ = 1 := by
  apply Perm.ext
  intro a
  by_cases ha : a = i
  · subst a
    exact hi
  · have h : σ a ≠ i := fun he => ha (σ.injective (he.trans hi.symm))
    exact hd _ h _ ha (congrFun hx a).symm

theorem move_mul (σ τ : Perm ι) (x : Word ι δ) : move (σ*τ) x = move τ (move σ x) := rfl

theorem swap_fixes [DecidableEq ι] (h : x i = x j) : x = move (Equiv.swap i j) x := by
  funext a
  change x a = x (Equiv.swap i j a)
  by_cases hi : a = i
  · rw [hi,Equiv.swap_apply_left,h]
  by_cases hj : a = j
  · rw [hj,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem only_swap [DecidableEq ι] (hd : DistinctAway i x) (hi : σ i = j)
    (hx : x = move σ x) : σ = Equiv.swap i j := by
  have he : x i = x j := hi ▸ congrFun hx i
  have hs : Equiv.swap i j * σ = 1 := by
    apply fixes_site hd
    · rw [Perm.mul_apply,hi,Equiv.swap_apply_right]
    · rw [move_mul,← swap_fixes he]
      exact hx
  apply mul_left_cancel (a := Equiv.swap i j)
  rwa [Equiv.swap_mul_self]

variable [Fintype ι] [DecidableEq ι] [DecidableEq δ]

def signedTerm (i j : ι) (x : Word ι δ) (σ : Perm ι) : ℂ :=
  if σ i = j ∧ x = move σ x then sgn σ else 0

def signedWord (i j : ι) (x : Word ι δ) := ∑ σ, signedTerm i j x σ

theorem repeated_cancels (j : ι) (hd : ¬DistinctAway i x) : signedWord i j x = 0 := by
  unfold DistinctAway at hd
  push Not at hd
  obtain ⟨a,ha,b,hb,he,hn⟩ := hd
  let τ := Equiv.swap a b
  have hτ : x = move τ x := swap_fixes he
  have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
  have hτs : sgn τ = -1 := sgn_swap hn
  have hc (σ : Perm ι) : signedTerm i j x (σ*τ) = -signedTerm i j x σ := by
    have hr : x = move τ (move σ x) ↔ x = move σ x := by
      constructor
      · intro h
        calc
          x = move τ x := hτ
          _ = move τ (move τ (move σ x)) := congrArg (move τ) h
          _ = move σ x := by rw [← move_mul,show τ*τ=1 from Equiv.swap_mul_self a b]; rfl
      · intro h
        exact hτ.trans (congrArg (move τ) h)
    simp only [signedTerm,Perm.mul_apply,hτi,move_mul,hr,sgn_mul,hτs,mul_neg,mul_one]
    split <;> simp
  have h : signedWord i j x = -signedWord i j x := by
    calc
      _ = ∑ σ : Perm ι, signedTerm i j x (σ*τ) :=
        (Equiv.sum_comp (Equiv.mulRight τ) (signedTerm i j x)).symm
      _ = _ := by simp only [hc,Finset.sum_neg_distrib,signedWord]
  linear_combination (1/2:ℂ)*h

theorem distinct_signed (hd : DistinctAway i x) (j : ι) :
    signedWord i j x = if x i = x j then sgn (Equiv.swap i j) else 0 := by
  unfold signedWord
  rw [Finset.sum_eq_single (Equiv.swap i j)]
  · by_cases he : x i = x j
    · rw [signedTerm,if_pos ⟨Equiv.swap_apply_left _ _,swap_fixes he⟩,if_pos he]
    · have hn : x ≠ move (Equiv.swap i j) x := by
        intro h
        apply he
        have he' : x i = x (Equiv.swap i j i) := congrFun h i
        rwa [Equiv.swap_apply_left] at he'
      simp [signedTerm,he,hn]
  · intro σ _ hn
    exact if_neg (fun h => hn (only_swap hd h.1 h.2))
  · simp

end WBDispersion.Permutations
