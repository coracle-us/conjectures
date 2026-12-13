import PhaseOne.Theorem

/-! # Polynomial test functions on the lattice -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

open Polynomial

def test (F : ℂ[X]) (p : ℕ → ℂ) : ℂ := F.sum (fun j a ↦ a * p j)

lemma test_sum (F : ℂ[X]) (p : ℕ → ℂ) :
    test F p = ∑ j ∈ range (F.natDegree+1), F.coeff j * p j :=
  F.sum_over_range (fun _ ↦ zero_mul _)

lemma test_add (F G : ℂ[X]) (p : ℕ → ℂ) : test (F+G) p = test F p + test G p :=
  Polynomial.sum_add_index F G (fun j a ↦ a*p j) (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

lemma test_monomial (j : ℕ) (a : ℂ) (p : ℕ → ℂ) : test ((monomial j) a) p = a*p j :=
  Polynomial.sum_monomial_index _ (fun k u ↦ u*p k) (zero_mul _)

lemma test_diff (F : ℂ[X]) (p : ℕ → ℂ) : test ((X-1)*F) p = test F (diff p) := by
  induction F using Polynomial.induction_on' with
  | add F G h1 h2 => rw [mul_add,test_add,h1,h2,test_add]
  | monomial j a =>
    rw [sub_mul,one_mul,X_mul_monomial,sub_eq_add_neg,← map_neg,test_add]
    rw [test_monomial,test_monomial,test_monomial]
    unfold diff
    ring

lemma test_zero (F : ℂ[X]) (hf : (X-1)^m ∣ F) (hp : Low m p) : test F p = 0 := by
  obtain ⟨G,rfl⟩ := hf
  induction m generalizing p with
  | zero =>
    rw [Low] at hp
    simp [test_sum,hp]
  | succ m ih =>
    rw [pow_succ',mul_assoc,test_diff]
    exact ih (p:=diff p) hp

lemma Low.prod_aux (d : ℕ)
    (r s : ℕ) (hrs : r+s=d) (hp : Low (r+1) p) (hq : Low (s+1) q) :
    Low (d+1) (p*q) := by
  induction d generalizing r s p q with
  | zero =>
    obtain rfl : r=0 := by omega
    obtain rfl : s=0 := by omega
    rw [Low,Low] at *
    intro j
    have h1 := sub_eq_zero.mp (show p (j+1)-p j = 0 from hp j)
    have h2 := sub_eq_zero.mp (show q (j+1)-q j = 0 from hq j)
    simp [diff,h1,h2]
  | succ d ih =>
    rw [Low]
    have he : diff (p*q) = diff p * (fun j ↦ q (1+j)) + p * diff q := by
      ext j; simp [diff,add_comm 1 j]; ring
    rw [he]
    apply Low.add
    · cases r with
      | zero =>
        have hz : diff p = 0 := funext hp
        rw [hz,zero_mul]
        exact zero_low _
      | succ r => exact ih r s (by omega) (p:=diff p) hp (hq.shift 1)
    · cases s with
      | zero =>
        have hz : diff q = 0 := funext hq
        rw [hz,mul_zero]
        exact zero_low _
      | succ s => exact ih r s (by omega) hp (q:=diff q) hq

lemma Low.prod (hp : Low (m+1) p) (hq : Low (n+1) q) : Low (m+n+1) (p*q) :=
  Low.prod_aux _ m n rfl hp hq

lemma constant_low (a : ℂ) : Low 1 (fun _ ↦ a) := by
  intro j
  simp [diff]

end PhaseOne
