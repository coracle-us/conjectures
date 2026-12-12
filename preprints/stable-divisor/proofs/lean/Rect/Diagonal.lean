/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
Uses Nils Juenemann's Cayley identity and Fischer pairing. The expansion below
adapts the diagonal coefficient calculation in AlonTarsiConstants/Cayley.lean.
-/
import AlonTarsiConstants.Cayley

/-!
# A triangular recurrence on divided coefficients
If an integer divides all the boundary coefficients (one diagonal entry is zero)
and all coefficients after applying the Cayley operator, it divides everything.
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat

namespace Rect

abbrev Table (m : ℕ) := Fin m × Fin m →₀ ℕ

variable {m : ℕ}

/-- Coefficient of the determinant power in the divided monomial basis. -/
noncomputable def signed (r : ℕ) (d : Table m) : ℤ :=
  (mfact d : ℤ) * (detX m ^ r).coeff d

/-- Integer form of Cayley's identity on divided coefficients. -/
theorem diagonal_sum (hm : 0 < m) (r : ℕ) (d : Table m) :
    (∑ σ : Perm (Fin m), sgn σ * signed (r + 1) (d + permExp σ)) =
    (∏ i ∈ range m, ((r + 1 + i : ℕ) : ℤ)) * signed r d := by
  apply Int.cast_injective (α := ℂ)
  have h := fis_mul_detC (monomial d (1 : ℂ)) (detC m ^ (r + 1))
  rw [omega_detC_pow hm _ (by omega), Nat.add_sub_cancel, fis_C_mul_right,
    fis_monomial, coeff_detC_pow, mul_one] at h
  have hD : monomial d (1 : ℂ) * detC m =
      ∑ σ : Perm (Fin m), monomial (d + permExp σ) (sgn σ : ℂ) := by
    rw [detC_eq_sum, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [monomial_mul_monomial, one_mul]
  rw [hD, fis_sum_left] at h
  unfold signed
  push_cast at h ⊢
  refine Eq.trans ?_ h
  refine sum_congr rfl fun σ _ => ?_
  rw [fis_monomial, coeff_detC_pow]
  ring

def traceExp (d : Table m) := ∑ i, d (i, i)

lemma smaller_trace (d : Table m) {σ : Perm (Fin m)} (hs : σ ≠ 1) :
    traceExp (d + permExp σ) < traceExp (d + diagExp m) := by
  have hex : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hs (Equiv.ext h)
  obtain ⟨i, hi⟩ := hex
  unfold traceExp
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
  · simp only [Finsupp.add_apply, permExp_apply, diagExp_apply, ite_true]
    split <;> omega
  · simp [permExp_apply, diagExp_apply, hi]

/-- An integral boundary criterion. There is no reduction to a field. -/
theorem extend_from_boundary (hm : 0 < m) {r : ℕ} {a : ℤ}
    (boundary : ∀ d : Table m, (∃ i, d (i, i) = 0) → a ∣ signed (r + 1) d)
    (deriv : ∀ d : Table m, a ∣ (∏ i ∈ range m, ((r + 1 + i : ℕ) : ℤ)) * signed r d)
    (M : Table m) : a ∣ signed (r + 1) M := by
  classical
  suffices ∀ t : ℕ, ∀ N : Table m, traceExp N = t → a ∣ signed (r + 1) N from this _ M rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro N hN
    by_cases hb : ∃ i, N (i, i) = 0
    · exact boundary N hb
    push Not at hb
    have hle : diagExp m ≤ N := by
      rw [Finsupp.le_def]
      rintro ⟨i,j⟩
      rw [diagExp_apply]
      split
      · subst j
        exact Nat.one_le_iff_ne_zero.mpr (hb i)
      · exact Nat.zero_le _
    let d := N - diagExp m
    have hd : d + diagExp m = N := tsub_add_cancel_of_le hle
    let f := fun σ : Perm (Fin m) => sgn σ * signed (r + 1) (d + permExp σ)
    have hsum : a ∣ ∑ σ, f σ := (diagonal_sum hm r d).symm ▸ deriv d
    have hrest : a ∣ ∑ σ ∈ univ.erase 1, f σ := by
      apply dvd_sum
      intro σ hσ
      have hlt := smaller_trace d (mem_erase.mp hσ).1
      rw [hd, hN] at hlt
      exact dvd_mul_of_dvd_right (ih _ hlt _ rfl) _
    rw [← add_sum_erase univ f (mem_univ 1)] at hsum
    have hone := (dvd_add_left hrest).mp hsum
    change a ∣ sgn (1 : Perm (Fin m)) * signed (r + 1) (d + diagExp m) at hone
    simpa [hd, sgn] using hone

end Rect
