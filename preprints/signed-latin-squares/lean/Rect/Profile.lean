/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.TwoLevels

/-!
# A family of minor multiplicities
Use p−1 copies of each operator from size a down to 1. Leave b copies
of the full determinant. The residue b may exceed p−1 only at a=m−1.
-/

open Finset AlonTarsiConstants
open scoped Nat
namespace Rect

structure Profile (p r m a b : ℕ) : Prop where
  pos : 0 < b
  sum : r = b + a*(p-1)
  space : a < m
  last : a+1 = m ∨ b < p

def levels (p b j : ℕ) := if j = 0 then b else p-1

lemma total_levels (p b j : ℕ) : totalTo (levels p b) (j+1) = b+j*(p-1) := by
  rw [totalTo, sum_range_succ']
  simp [levels, add_comm]

variable {p r m a b : ℕ} [hp : Fact p.Prime]

lemma add_back (p j : ℕ) [Fact p.Prime] : j*(p-1)+j = p*j := by
  have hp0 := (Fact.out : p.Prime).pos
  rw [← Nat.mul_succ, show (p-1).succ = p by omega, mul_comm]

lemma levels_add (p b j : ℕ) [Fact p.Prime] : totalTo (levels p b) (j+1)+j = b+p*j := by
  rw [total_levels, add_assoc, add_back]

namespace Profile

lemma cut_eq (u : Profile p r m a b) : r+a = b+p*a := by
  rw [u.sum, add_assoc, add_back]

lemma quotient (u : Profile p r m a b) : (r+a)/p = b/p+a := by
  rw [u.cut_eq, Nat.add_mul_div_left _ _ hp.out.pos]

lemma before (u : Profile p r m a b) (j : ℕ) (hj : j ≤ a) : b+p*j ≤ r+j := by
  rw [← add_back, ← add_assoc, u.sum]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _) _

lemma nonneg (u : Profile p r m a b) (j : ℕ) (hj : j ≤ a) :
    q p r (j+1) + j = (r+j)/p := by
  have h : j ≤ (r+j)/p := by
    rw [Nat.le_div_iff_mul_le hp.out.pos, mul_comm]
    have := u.before j hj
    omega
  rw [q, show r+(j+1)-1 = r+j by omega, Nat.add_sub_cancel, Nat.sub_add_cancel h]

lemma empty (u : Profile p r m a b) (j : ℕ) (hj : a < j) (hj' : j < m) :
    q p r (j+1) = 0 := by
  have hb : b < p := u.last.resolve_left (by omega)
  have h : (r+j)/p < j+1 := by
    rw [Nat.div_lt_iff_lt_mul hp.out.pos, Nat.succ_mul, mul_comm j p, ← add_back, u.sum]
    have := Nat.mul_le_mul_right (p-1) (le_of_lt hj)
    omega
  rw [q, show r+(j+1)-1 = r+j by omega, Nat.add_sub_cancel]
  omega

lemma quota (u : Profile p r m a b) : q p r m = b/p := by
  have h := u.space
  by_cases he : a+1 = m
  · rw [← he]
    have H := u.nonneg a le_rfl
    rw [u.quotient] at H
    omega
  · have he' := u.empty (m-1) (by omega) (by omega)
    rw [show m-1+1=m by omega] at he'
    rw [he', Nat.div_eq_of_lt (u.last.resolve_left he)]

omit hp in
lemma fee_width (u : Profile p r m a b) : m*(b/p) = (a+1)*(b/p) := by
  rcases u.last with he|h
  · rw [he]
  · rw [Nat.div_eq_of_lt h]
    simp

lemma sum_q (u : Profile p r m a b) :
    (∑ j ∈ range m, q p r (j+1)) = (∑ j ∈ range a, q p r (j+1)) + b/p := by
  have hs : (∑ j ∈ range (a+1), q p r (j+1)) = (∑ j ∈ range m, q p r (j+1)) := by
    refine sum_subset (range_mono u.space) fun j hj hn =>
      u.empty j (by simp at hn; omega) (mem_range.mp hj)
  have h := u.nonneg a le_rfl
  rw [u.quotient] at h
  rw [← hs, sum_range_succ, Nat.add_right_cancel h]

lemma short (u : Profile p r m a b) (hr : r ≤ 2*p*(p-1)) : a < 2*p ∧ r+a < 2*p^2 := by
  have h : a < 2*p := by
    by_contra! he
    have := Nat.mul_le_mul_right (p-1) he
    have := u.sum
    have := u.pos
    omega
  have := deg_bound hr
  exact ⟨h, by omega⟩

lemma fees_val (u : Profile p r m a b) (hb : b < p^2) :
    padicValNat p (fees m (a+1) (levels p b)) = (a+1)*(b/p) := by
  have hp0 := hp.out.pos
  rw [val_fees, sum_range_succ']
  have hs : padicValNat p (p-1)! = 0 := fac_small (by omega)
  have hb' : padicValNat p (b !) = b/p := by
    rw [fac_two (by omega), hit]
    split
    · omega
    · simp
  simpa [levels, hs, hb'] using u.fee_width

end Profile
end Rect
