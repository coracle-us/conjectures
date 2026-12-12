import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # A replacement of two positive entries keeping their product fixed -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
namespace PartitionClasses.Kober

theorem pair {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    ∃ r s : ℝ, m < r ∧ m < s ∧ r < M ∧ s < M ∧ r*s = m*M ∧ M ≤ r+s ∧ r+s < m+M := by
  have hp := hm.trans hM
  let r := min ((m+M)/2) (m+m^2/M)
  have hr : m < r := lt_min (by linarith) (lt_add_of_pos_right _ (by positivity))
  have hr' : r < M := (min_le_left _ _).trans_lt (by linarith)
  have hrp := hm.trans hr
  let s := m*M/r
  have he : r*s = m*M := mul_div_cancel₀ _ hrp.ne'
  have hs : m < s := (lt_div_iff₀ hrp).mpr (mul_lt_mul_of_pos_left hr' hm)
  have hs' : s < M := (div_lt_iff₀ hrp).mpr (by nlinarith)
  have hd : (r-m)*M ≤ m^2 := (le_div_iff₀ hp).mp (by
    have h : r ≤ m+m^2/M := min_le_right _ _
    linarith)
  refine ⟨r,s,hr,hs,hr',hs',he,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hrp
    nlinarith
  · apply lt_of_mul_lt_mul_left _ hrp.le
    nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hr')]

theorem compare {m M r s R V n : ℝ} (hn : 2 ≤ n) (hR : R ≤ (n-2)*M)
    (he : r*s = m*M) (h₀ : M ≤ r+s) (h₁ : r+s < m+M) :
    (m+M+R)^2 - (n-1)*(m^2+M^2+V) ≤ (r+s+R)^2 - (n-1)*(r^2+s^2+V) := by
  have h : 0 ≤ (n-2)*(m+M+r+s)-2*R := by
    linarith only [hR,mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ m+M+r+s-2*M by linarith)]
  apply sub_nonneg.mp
  have hh := mul_nonneg (sub_nonneg.mpr h₁.le) h
  linear_combination hh - 2*(n-1)*he

variable {ι : Type} [Fintype ι]

def S (x : ι → ℝ) := ∑ i, x i

def Q (x : ι → ℝ) := ∑ i, x i ^ 2

def T (x : ι → ℝ) := S x ^ 2 - ((Fintype.card ι:ℝ)-1)*Q x

def G (x : ι → ℝ) := ∏ i, x i ^ 2

theorem boundary (x : ι → ℝ) {i : ι} (hi : x i = 0) : T x ≤ 0 := by
  classical
  let A := univ.erase i
  have hs : S x = ∑ j ∈ A, x j := by simp [S,A,hi]
  have hq : Q x = ∑ j ∈ A, x j^2 := by
    simp [Q,hi,A]
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : (A.card:ℝ) = (Fintype.card ι:ℝ)-1 := by
    rw [show A = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub hn,
      Nat.cast_one]
  rw [T,sub_nonpos,hs,hq]
  simpa [hc] using sum_mul_sq_le_sq_mul_sq A (fun _ => 1) x

theorem T_const (a : ℝ) :
    T (fun _ : ι => a) = (Fintype.card ι:ℝ)*a^2 := by
  simp [T,S,Q]
  ring

variable [DecidableEq ι] {i j : ι}

def rest (i j : ι) := (univ.erase i).erase j

theorem rest_ne {k : ι} (h : k ∈ rest i j) : k ≠ i ∧ k ≠ j :=
  ⟨(mem_erase.mp (mem_erase.mp h).2).1,(mem_erase.mp h).1⟩

theorem split_sum (h : i ≠ j) (x : ι → ℝ) :
    ∑ k, x k = x i + x j + ∑ k ∈ rest i j, x k := by
  rw [add_assoc,rest,add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem split_prod (h : i ≠ j) (x : ι → ℝ) :
    ∏ k, x k = x i * x j * ∏ k ∈ rest i j, x k := by
  rw [mul_assoc,rest,mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ _)]

theorem rest_sum_le (h : i ≠ j) (x : ι → ℝ) (hx : ∀ k, x k ≤ x j) :
    ∑ k ∈ rest i j, x k ≤ ((Fintype.card ι:ℝ)-2)*x j := by
  have hn : 2 ≤ Fintype.card ι := by
    have hl : 1 < (univ : Finset ι).card := one_lt_card.mpr ⟨i,mem_univ _,j,mem_univ _,h⟩
    rw [card_univ] at hl
    exact hl
  have hc : ((rest i j).card:ℝ) = (Fintype.card ι:ℝ)-2 := by
    rw [rest,card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Nat.sub_sub,Nat.cast_sub hn]
    norm_num
  simpa only [nsmul_eq_mul,hc] using sum_le_card_nsmul (rest i j) x (x j) (fun k _ => hx k)

end PartitionClasses.Kober
