import Conjectures.CholletOrder10.DoubleBorder
import Conjectures.CholletOrder10.CertsN7
import Conjectures.CholletOrder10.CertsN8
import Conjectures.CholletOrder10.CertsN9
import Conjectures.CholletOrder10.CertsN10P1
import Conjectures.CholletOrder10.CertsN10P2
import Conjectures.CholletOrder10.CertsN10P3

/-!
# Main Theorem: Chollet's Permanent Conjecture Through Order `n = 10`

Assembles the unconditional, end-to-end proof over Mathlib's `Matrix.PosSemidef`,
`Matrix.permanent`, and `Matrix.hadamard`:
- Orders `n ≤ 6`: single-border induction (`SmallEntryProof.chollet_corr_le_6`).
- Order `n = 7`: unified `r = 1` edge case + double-border `CertsN7` on `[0, 1)`.
- Order `n = 8`: unified `r = 1` edge case + `2 × 2` matching Lieb on `[0, 7/20]`
  + double-border `CertsN8` on `[3/10, 1)`.
- Order `n = 9`: unified `r = 1` edge case + `2 × 2` matching Lieb on `[0, 8/25]`
  + double-border `CertsN9` on `[8/25, 1)`.
- Order `n = 10`: unified `r = 1` edge case + `3 × 3` triangle-packing Lieb & Okumura SOS
  on `[0, 9/25]` + 3-piece double-border `CertsN10P1..P3` covering `[9/25, 1)`.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace CholletOrder10

open Matrix CholletOrder10.AnalyticBase CholletOrder10.SmallEntryProof CholletOrder10.DoubleBorder
open scoped Matrix ComplexOrder

/-- Self-conjugate Chollet inequality at order `n = 7`. -/
theorem chollet_self_conj_7 (A : Matrix (Fin 7) (Fin 7) ℂ) (hA : A.PosSemidef) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  refine chollet_self_conj_of_corr (fun C hC => ?_) A hA
  obtain ⟨C', r, hC', hper, hperAA, hr, hCr, _⟩ := hC.exists_max_offdiag_normalized (by omega)
  rw [← hper, ← hperAA]
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · exact chollet_corr_r1_step (q := 5) (by omega) (chollet_corr_le_6 5 (by omega)) C' hC' (by simpa using hCr)
  · have hmu_nn : 0 ≤ CertsN7.schedN7.mu.eval r := by
      simp only [CertsN7.schedN7, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      nlinarith [hr.1]
    exact double_border_step (q := 5) CertsN7.schedN7 r hr.1 hr1 hmu_nn
      (CertsN7.params_pos r hr) (CertsN7.n7_k0_nonneg r hr)
      (fun k parity j hk1 hk5 hpar hj1 hjhi => CertsN7.minors_pos k parity j hk1 hk5 hpar hj1 hjhi r hr)
      (chollet_corr_le_6 5 (by omega)) C' hC' hCr

/-- Self-conjugate Chollet inequality at order `n = 8`. -/
theorem chollet_self_conj_8 (A : Matrix (Fin 8) (Fin 8) ℂ) (hA : A.PosSemidef) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  refine chollet_self_conj_of_corr (fun C hC => ?_) A hA
  obtain ⟨C', r, hC', hper, hperAA, hr, hCr, hmax⟩ := hC.exists_max_offdiag_normalized (by omega)
  rw [← hper, ← hperAA]
  by_cases hsm : r ≤ 7 / 20
  · exact chollet_small_n8 C' hC' (fun i j hij => le_trans (hmax i j hij) hsm)
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · exact chollet_corr_r1_step (q := 6) (by omega) (chollet_corr_le_6 6 (by omega)) C' hC' (by simpa using hCr)
    · have hrI : r ∈ Set.Icc ((3 : ℝ) / (10 : ℝ)) (1 : ℝ) := ⟨by linarith, hr.2⟩
      have hmu_nn : 0 ≤ CertsN8.schedN8.mu.eval r := by
        simp only [CertsN8.schedN8, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        nlinarith [hr.1]
      have hk0 := hk0_of_minors_pos_zero CertsN8.schedN8 r
        (CertsN8.minors_pos 0 0 1 le_rfl (by omega) (by omega) le_rfl (by simp [blockLen]) r hrI)
      exact double_border_step (q := 6) CertsN8.schedN8 r hr.1 hr1 hmu_nn
        (CertsN8.params_pos r hrI) hk0
        (fun k parity j hk1 hk6 hpar hj1 hjhi =>
          CertsN8.minors_pos k parity j (by omega) hk6 hpar hj1 hjhi r hrI)
        (chollet_corr_le_6 6 (by omega)) C' hC' hCr

/-- Self-conjugate Chollet inequality at order `n = 9`. -/
theorem chollet_self_conj_9 (A : Matrix (Fin 9) (Fin 9) ℂ) (hA : A.PosSemidef) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  refine chollet_self_conj_of_corr (fun C hC => ?_) A hA
  obtain ⟨C', r, hC', hper, hperAA, hr, hCr, hmax⟩ := hC.exists_max_offdiag_normalized (by omega)
  rw [← hper, ← hperAA]
  by_cases hsm : r ≤ 8 / 25
  · exact chollet_small_n9 C' hC' (fun i j hij => le_trans (hmax i j hij) hsm)
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · exact chollet_corr_r1_step (q := 7) (by omega) chollet_self_conj_7 C' hC' (by simpa using hCr)
    · have hrI : r ∈ Set.Icc ((8 : ℝ) / (25 : ℝ)) (1 : ℝ) := ⟨by linarith, hr.2⟩
      have hmu_nn : 0 ≤ CertsN9.schedN9.mu.eval r := by
        simp only [CertsN9.schedN9, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        nlinarith [hr.1]
      have hk0 := hk0_of_minors_pos_zero CertsN9.schedN9 r
        (CertsN9.minors_pos 0 0 1 le_rfl (by omega) (by omega) le_rfl (by simp [blockLen]) r hrI)
      exact double_border_step (q := 7) CertsN9.schedN9 r hr.1 hr1 hmu_nn
        (CertsN9.params_pos r hrI) hk0
        (fun k parity j hk1 hk7 hpar hj1 hjhi =>
          CertsN9.minors_pos k parity j (by omega) hk7 hpar hj1 hjhi r hrI)
        chollet_self_conj_7 C' hC' hCr

/-- Self-conjugate Chollet inequality at order `n = 10`. -/
theorem chollet_self_conj_10 (A : Matrix (Fin 10) (Fin 10) ℂ) (hA : A.PosSemidef) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  refine chollet_self_conj_of_corr (fun C hC => ?_) A hA
  obtain ⟨C', r, hC', hper, hperAA, hr, hCr, hmax⟩ := hC.exists_max_offdiag_normalized (by omega)
  rw [← hper, ← hperAA]
  by_cases hsm : r ≤ SmallEntry10.eps10
  · exact chollet_small_n10 C' hC' (fun i j hij => le_trans (hmax i j hij) hsm)
  · have hge925 : (9 : ℝ) / 25 ≤ r := by
      simp only [SmallEntry10.eps10] at hsm; linarith
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · exact chollet_corr_r1_step (q := 8) (by omega) chollet_self_conj_8 C' hC' (by simpa using hCr)
    · by_cases hp1 : r ≤ 1 / 2
      · have hrI : r ∈ Set.Icc ((9 : ℝ) / (25 : ℝ)) ((1 : ℝ) / (2 : ℝ)) := ⟨hge925, hp1⟩
        have hmu_nn : 0 ≤ CertsN10P1.schedN10P1.mu.eval r := by
          simp only [CertsN10P1.schedN10P1, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          linarith [hr.1]
        have hk0 := hk0_of_minors_pos_zero CertsN10P1.schedN10P1 r
          (CertsN10P1.minors_pos 0 0 1 le_rfl (by omega) (by omega) le_rfl (by simp [blockLen]) r hrI)
        exact double_border_step (q := 8) CertsN10P1.schedN10P1 r hr.1 hr1 hmu_nn
          (CertsN10P1.params_pos r hrI) hk0
          (fun k parity j hk1 hk8 hpar hj1 hjhi =>
            CertsN10P1.minors_pos k parity j (by omega) hk8 hpar hj1 hjhi r hrI)
          chollet_self_conj_8 C' hC' hCr
      · by_cases hp2 : r ≤ 7 / 10
        · have hrI : r ∈ Set.Icc ((1 : ℝ) / (2 : ℝ)) ((7 : ℝ) / (10 : ℝ)) := ⟨by linarith, hp2⟩
          have hmu_nn : 0 ≤ CertsN10P2.schedN10P2.mu.eval r := by
            simp only [CertsN10P2.schedN10P2, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
            linarith [hr.1]
          have hk0 := hk0_of_minors_pos_zero CertsN10P2.schedN10P2 r
            (CertsN10P2.minors_pos 0 0 1 le_rfl (by omega) (by omega) le_rfl (by simp [blockLen]) r hrI)
          exact double_border_step (q := 8) CertsN10P2.schedN10P2 r hr.1 hr1 hmu_nn
            (CertsN10P2.params_pos r hrI) hk0
            (fun k parity j hk1 hk8 hpar hj1 hjhi =>
              CertsN10P2.minors_pos k parity j (by omega) hk8 hpar hj1 hjhi r hrI)
            chollet_self_conj_8 C' hC' hCr
        · have hrI : r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) (1 : ℝ) := ⟨by linarith, hr.2⟩
          have hmu_nn : 0 ≤ CertsN10P3.schedN10P3.mu.eval r := by
            simp only [CertsN10P3.schedN10P3, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
            linarith [hr.1]
          have hk0 := hk0_of_minors_pos_zero CertsN10P3.schedN10P3 r
            (CertsN10P3.minors_pos 0 0 1 le_rfl (by omega) (by omega) le_rfl (by simp [blockLen]) r hrI)
          exact double_border_step (q := 8) CertsN10P3.schedN10P3 r hr.1 hr1 hmu_nn
            (CertsN10P3.params_pos r hrI) hk0
            (fun k parity j hk1 hk8 hpar hj1 hjhi =>
              CertsN10P3.minors_pos k parity j (by omega) hk8 hpar hj1 hjhi r hrI)
            chollet_self_conj_8 C' hC' hCr

/-- **Main Theorem (Chollet's Permanent Conjecture Through Order `n = 10`):**
For every integer `n ≤ 10` and all `n × n` complex Hermitian positive semidefinite matrices
`A, B : Matrix (Fin n) (Fin n) ℂ`,
`per(A ⊙ B).re ≤ per(A).re * per(B).re`. -/
theorem chollet_through_10 (n : ℕ) (hn : n ≤ 10)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.permanent (A ⊙ B)).re ≤ (Matrix.permanent A).re * (Matrix.permanent B).re := by
  refine chollet_of_self_conj ?_ A B hA hB
  rcases (show n ≤ 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 by omega) with h6 | rfl | rfl | rfl | rfl
  · exact chollet_corr_le_6 n h6
  · exact chollet_self_conj_7
  · exact chollet_self_conj_8
  · exact chollet_self_conj_9
  · exact chollet_self_conj_10

/-- Complex-order form of **Chollet's Permanent Conjecture Through Order `n = 10`**:
for every `n ≤ 10` and all complex Hermitian PSD `A, B : Matrix (Fin n) (Fin n) ℂ`,
`Matrix.permanent (A ⊙ B) ≤ Matrix.permanent A * Matrix.permanent B` (under `ComplexOrder`). -/
theorem chollet_through_10_complex (n : ℕ) (hn : n ≤ 10)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.permanent (A ⊙ B) ≤ Matrix.permanent A * Matrix.permanent B := by
  have hAB : (A ⊙ B).PosSemidef := hA.hadamard hB
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re, hA.permanent_im_eq_zero, hB.permanent_im_eq_zero, mul_zero, sub_zero]
    exact chollet_through_10 n hn A B hA hB
  · rw [hAB.permanent_im_eq_zero, Complex.mul_im, hA.permanent_im_eq_zero, hB.permanent_im_eq_zero]
    ring

end CholletOrder10
