/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Partial

/-!
# An isolated term of a product of trailing minors
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat

noncomputable section
namespace Rect

variable {m : ℕ}

def weight (d : Table m) : ℤ :=
  d.sum fun w a => a * ((w.1.val : ℤ) + w.2.val) ^ 2

lemma weight_add (a b : Table m) : weight (a + b) = weight a + weight b := by
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

def Initial (p : MatPoly m) (d : Table m) : Prop :=
  (∃ u : ℤˣ, p.coeff d = (u.val : ℂ)) ∧
  ∀ a, p.coeff a ≠ 0 → a = d ∨ weight d < weight a

lemma Initial.le {p : MatPoly m} {d : Table m} (h : Initial p d)
    {a : Table m} (ha : p.coeff a ≠ 0) : weight d ≤ weight a := by
  rcases h.2 _ ha with rfl|h'
  · exact le_rfl
  · exact h'.le

lemma Initial.one (m : ℕ) : Initial (1 : MatPoly m) 0 := by
  refine ⟨⟨1, by simp⟩, fun a ha => Or.inl ?_⟩
  by_contra h
  simp [coeff_one, Ne.symm h] at ha

lemma Initial.mul {p q : MatPoly m} {d e : Table m} (h : Initial p d) (g : Initial q e) :
    Initial (p*q) (d+e) := by
  have key : ∀ a b, p.coeff a ≠ 0 → q.coeff b ≠ 0 →
      (a = d ∧ b = e) ∨ weight (d + e) < weight (a + b) := by
    intro a b ha hb
    rw [weight_add, weight_add]
    rcases h.2 a ha with e₁ | h₁
    · rcases g.2 b hb with e₂ | h₂
      · exact Or.inl ⟨e₁,e₂⟩
      · rw [e₁]
        exact Or.inr (by omega)
    · have := g.le hb
      exact Or.inr (by omega)
  constructor
  · obtain ⟨u,hu⟩ := h.1
    obtain ⟨v,hv⟩ := g.1
    refine ⟨u*v, ?_⟩
    rw [coeff_mul, sum_eq_single_of_mem (d,e) (HasAntidiagonal.mem_antidiagonal.mpr rfl)]
    · simp [hu, hv]
    · rintro ⟨a,b⟩ hab hn
      have he : a + b = d + e := HasAntidiagonal.mem_antidiagonal.mp hab
      by_contra h₀
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h₀
      rcases key a b ha hb with ⟨rfl,rfl⟩|hlt
      · exact hn rfl
      · rw [he] at hlt
        exact lt_irrefl _ hlt
  · intro f hf
    rw [coeff_mul] at hf
    obtain ⟨⟨a,b⟩,hab,h₀⟩ := exists_ne_zero_of_sum_ne_zero hf
    have he : a + b = f := HasAntidiagonal.mem_antidiagonal.mp hab
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h₀
    rw [← he]
    rcases key a b ha hb with ⟨rfl,rfl⟩|hlt
    · exact Or.inl rfl
    · exact Or.inr hlt

lemma Initial.pow {p : MatPoly m} {d : Table m} (h : Initial p d) (a : ℕ) :
    Initial (p^a) (a • d) := by
  induction a with
  | zero => simpa using Initial.one m
  | succ a ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

lemma Initial.prod {ι : Type} (s : Finset ι) (f : ι → MatPoly m) (d : ι → Table m)
    (h : ∀ i ∈ s, Initial (f i) (d i)) :
    Initial (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Initial.one m
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma Multiple.extract {p : MatPoly m} {d : Table m} (h : Initial p d)
    {a : ℤ} {b : ℕ} (g : Multiple a (C (b : ℂ) * p)) : a ∣ (b : ℤ) * (mfact d : ℤ) := by
  obtain ⟨u,hu⟩ := h.1
  obtain ⟨z,hz⟩ := g d
  rw [coeff_C_mul, hu] at hz
  have H : (mfact d : ℤ) * ((b : ℤ) * (u : ℤ)) = a * z := by exact_mod_cast hz
  have hu' : (u : ℤ) * (u : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self]; rfl
  refine ⟨z * (u : ℤ), ?_⟩
  rw [← mul_assoc, ← H, mul_assoc, mul_assoc, hu', mul_one, mul_comm]

end Rect
end
