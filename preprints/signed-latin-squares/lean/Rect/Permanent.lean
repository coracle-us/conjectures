/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Relabel
import Rect.Lower

/-!
# A finite recurrence for every width and every degree

One branch is the full Cayley derivative in the interior. At a zero entry,
the smaller matrix is tested against a permanent. Use the stronger of the
width estimate and the appropriate minor derivative at each alternating size.
-/

open Finset Equiv AlonTarsiConstants
noncomputable section
namespace Rect

variable {p m r a b c d k : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma test_bound (hk : 0 < k) (B : Table m) (v u : Fin k → Fin m)
    (width : ∀ M : Table m, (p : ℤ)^a ∣ signed (r+1) M)
    (degree : ∀ M : Table m, (p : ℤ)^b ∣ signed r M) :
    (p : ℤ) ^ max a (b + risingVal p (r+1) k) ∣ testSum (r+1) B v u := by
  rcases le_total (b + risingVal p (r+1) k) a with ha | hb
  · rw [max_eq_left ha]
    exact dvd_sum fun _ _ => dvd_mul_of_dvd_right (width _) _
  rw [max_eq_right hb,add_comm, pow_add]
  have hh : (p : ℤ)^risingVal p (r+1) k ∣ (rising (r+1) k : ℤ) := by
    rw [rising,Nat.cast_prod]; exact dvd_rising _ _ _
  exact (mul_dvd_mul_right hh _).trans (test_any hk degree B v u)

lemma per_corner
    (width : ∀ M : Table m, (p : ℤ)^a ∣ signed (r+1) M)
    (degree : ∀ M : Table m, (p : ℤ)^b ∣ signed r M)
    (bound : ∀ k, 0 < k → k ≤ m →
      d ≤ factorialMin p (r+1) k + max a (b + risingVal p (r+1) k))
    (M : Table (m+1)) (h : M (0,0) = 0) : (p : ℤ)^d ∣ signed (r+1) M := by
  by_cases hn : (detX (m+1) ^ (r+1)).coeff M = 0
  · simp [signed,hn]
  obtain ⟨v,u,B,H⟩ := zero_routes M h hn
  have hs : (p : ℤ)^d ∣ signed (r+1) M * (-1)^(r+1) := by
    rw [H]
    apply straighten (p := p) (by omega)
    intro k hk e τ
    obtain ⟨C,hc⟩ := alt_links B v u τ e
    rw [hc]
    by_cases hkm : k ≤ m
    · refine (pow_dvd_pow _ (bound k hk hkm)).trans ?_
      rw [pow_add]
      exact mul_dvd_mul_left _ (test_bound hk C _ _ width degree)
    · have he : testSum (r+1) C (v ∘ e) (u ∘ τ ∘ e) = 0 := by
        by_contra hne
        apply hkm
        simpa using Fintype.card_le_of_injective _ (test_inj C hne).1
      rw [he,mul_zero]
      exact dvd_zero _
  have hi : ((-1 : ℤ)^(r+1)) * (-1)^(r+1) = 1 := by
    rw [←pow_add,←two_mul,pow_mul]; simp
  simpa only [mul_assoc,hi,mul_one] using hs.mul_right ((-1)^(r+1))

theorem permanent_step
    (width : ∀ M : Table m, (p : ℤ)^a ∣ signed (r+1) M)
    (degree : ∀ M : Table m, (p : ℤ)^b ∣ signed r M)
    (full : ∀ M : Table (m+1), (p : ℤ)^c ∣ signed r M)
    (corner : ∀ k, 0 < k → k ≤ m →
      d ≤ factorialMin p (r+1) k + max a (b + risingVal p (r+1) k))
    (interior : d ≤ risingVal p (r+1) (m+1) + c)
    (M : Table (m+1)) : (p : ℤ)^d ∣ signed (r+1) M := by
  refine extend_from_boundary (by omega) ?_ ?_ M
  · rintro N ⟨i,hi⟩
    let ρ := Equiv.swap 0 i
    have hN : changeLabels N ρ ρ (0,0) = 0 := by simp [ρ,hi]
    have h := per_corner width degree corner _ hN
    have he : changeLabels (changeLabels N ρ ρ) ρ.symm ρ.symm = N := by
      ext ⟨x,y⟩; simp
    rw [←he,changed]
    exact dvd_mul_of_dvd_right h _
  · intro N
    refine (pow_dvd_pow _ interior).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (dvd_rising _ _ _) (full N)

end Rect
end
