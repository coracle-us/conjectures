import DispForms
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

/-! # Conditional sums over permutations

The count for a fixed entry follows by permuting the output alphabet.
With that entry fixed, permuting the remaining inputs makes their
contributions to a zero-sum row identical.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Equiv
namespace WBDispersion.Permutations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restricted (i j : ι) (f : Perm ι → ℂ) :=
  ∑ σ : Perm ι, if σ i = j then f σ else 0

def size (i j : ι) := restricted i j (fun _ => 1)

def factorial (ι : Type*) [Fintype ι] : ℂ := (Fintype.card ι).factorial

theorem factorial_ne (ι : Type*) [Fintype ι] : factorial ι ≠ 0 := by
  unfold factorial
  exact_mod_cast (Nat.factorial_pos _).ne'

theorem restricted_total (i : ι) (f : Perm ι → ℂ) :
    ∑ j, restricted i j f = ∑ σ, f σ := by
  unfold restricted
  rw [Finset.sum_comm]
  simp

theorem size_eq (i j k : ι) : size i j = size i k := by
  apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap j k))
  intro σ
  have he : Equiv.swap j k (σ i) = k ↔ σ i = j := by
    rw [← (Equiv.swap j k).injective.eq_iff (a := σ i) (b := j),Equiv.swap_apply_left]
  change (if σ i = j then (1:ℂ) else 0) =
    if Equiv.swap j k (σ i) = k then 1 else 0
  simp only [he]

theorem size_factorial (i j : ι) : (Fintype.card ι : ℂ)*size i j = factorial ι := by
  calc
    _ = ∑ _ : ι, size i j := by simp
    _ = ∑ k : ι, size i k := Finset.sum_congr rfl fun k _ => size_eq i j k
    _ = ∑ _ : Perm ι, (1:ℂ) := restricted_total i _
    _ = _ := by simp [Fintype.card_perm,factorial]

theorem restricted_sum (i j : ι) (f : ι → Perm ι → ℂ) :
    restricted i j (fun σ => ∑ k, f k σ) = ∑ k, restricted i j (f k) := by
  unfold restricted
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]

theorem restricted_fixed (i j : ι) (f : ι → ℂ) :
    restricted i j (fun σ => f (σ i)) = size i j * f j := by
  unfold size restricted
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ i = j <;> simp [h]

theorem restricted_move (i j k l : ι) (hk : k ≠ i) (hl : l ≠ i) (f : ι → ℂ) :
    restricted i j (fun σ => f (σ k)) = restricted i j (fun σ => f (σ l)) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k l))
  intro σ
  change (if σ i = j then f (σ k) else 0) =
    if σ (Equiv.swap k l i) = j then f (σ (Equiv.swap k l l)) else 0
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hk.symm hl.symm]

theorem restricted_other (i j k : ι) (hk : k ≠ i) (f : ι → ℂ) (hf : ∑ a, f a = 0) :
    ((Fintype.card ι:ℂ)-1)*restricted i j (fun σ => f (σ k)) = -size i j * f j := by
  let g := fun l : ι => restricted i j (fun σ => f (σ l))
  have hz : ∑ l, g l = 0 := by
    rw [show g = _ from rfl,← restricted_sum i j (fun l σ => f (σ l))]
    have he : ∀ σ : Perm ι, ∑ l, f (σ l) = 0 := fun σ => (Equiv.sum_comp σ f).trans hf
    simp [he,restricted]
  have hh : ∀ l, g l = g k + (if l=i then g i - g k else 0) := by
    intro l
    by_cases hl : l = i
    · subst l
      rw [if_pos rfl]
      abel
    · rw [if_neg hl,add_zero]
      exact restricted_move _ _ _ _ hl hk f
  have hc : (Fintype.card ι:ℂ)*g k + (g i-g k) = 0 := by
    calc
      _ = ∑ l, (g k + if l=i then g i-g k else 0) := by simp [Finset.sum_add_distrib]
      _ = ∑ l, g l := Finset.sum_congr rfl fun l _ => (hh l).symm
      _ = 0 := hz
  have hi : g i = size i j * f j := restricted_fixed i j f
  change ((Fintype.card ι:ℂ)-1)*g k = _
  rw [hi] at hc
  linear_combination hc

theorem restricted_entry (i j k : ι) (f : ι → ℂ) (hf : ∑ a, f a = 0) :
    ((Fintype.card ι:ℂ)-1)*restricted i j (fun σ => f (σ k)) =
    (if k=i then factorial ι * f j else 0) - size i j * f j := by
  by_cases h : k = i
  · subst k
    rw [if_pos rfl,restricted_fixed,← size_factorial i j]
    ring
  · rw [if_neg h,restricted_other i j k h f hf]
    ring

def picked (M : Mat ι) (σ : Perm ι) : ℂ := ∑ k, M k (σ k)

theorem restricted_picked {M : Mat ι} (h : Centered M) (i j : ι) :
    ((Fintype.card ι:ℂ)-1)*restricted i j (picked M) = factorial ι * M i j := by
  unfold picked
  rw [restricted_sum i j (fun k σ => M k (σ k)),Finset.mul_sum]
  simp only [restricted_entry i j _ (fun a => M _ a) (h.row _),Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,h.col]
  simp

theorem total_picked {M : Mat ι} (h : Centered M) (i : ι) :
    ((Fintype.card ι:ℂ)-1)*(∑ σ, picked M σ) = 0 := by
  rw [← restricted_total i,Finset.mul_sum]
  simp only [restricted_picked h]
  rw [← Finset.mul_sum,h.row,mul_zero]

end WBDispersion.Permutations
