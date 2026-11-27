import Conjectures.LiebOrder5.BlockLieb
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Order-4 Alternating Group `A_4(ω)` and `A_4(ω̄)` Permanental Dominance

This file gives a 100% self-contained, zero-axiom Lean 4 formalization of the order-4
alternating group non-real character inequalities
  `d_{χ_ω}^{A_4}(A) ≤ per(A)` and `d_{χ_{ω̄}}^{A_4}(A) ≤ per(A)`
for all `4 × 4` Hermitian positive semidefinite complex matrices `A`, following the
residual-Gram-cone proof of Zeng (2026, arXiv:2608.21749):
1. Correlation-matrix scaling reduction (`a4_corr_reduction`).
2. Exact expansion `per(A) - d_{χ_ω}^{A_4}(A) = c_0(u, v, w) + q^* K(u, v, w) q` (Lemma 6.1).
3. Residual Gram normalization `c_0 + q^* K q = |q_1 q_2 q_3|^2 * P(R)` (Lemma 6.2).
4. Rank-one boundary sum-of-squares identity `P(R_rk1) = 2 (3 R_0 + |Φ|^2) ≥ 0` (Lemma 7.1).
5. Positive-definite interior certificate: `D_0, D_1, D_2 > 0`, `N_0 ≥ 0`, `N_1, N_2, N_3 > 0`,
   including exact rational `LDL^T` factorization of the `6 × 6` Gram matrix `Q` (Section 7.2 & Appendix B).
6. Continuity closure to all PSD `3 × 3` residual matrices and all `4 × 4` correlation completions.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset

namespace LiebOrder5

/-! ## 1. Primitive Cube Root `ω = -1/2 - i √3 / 2` and Polynomial Helpers -/

/-- Primitive cube root of unity `ω = -1/2 - i √3 / 2` matching Zeng's sign convention. -/
noncomputable def omegaA4 : ℂ := ⟨-1 / 2, -(Real.sqrt 3) / 2⟩

lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma pow3_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, sq_sqrt3]
lemma pow4_sqrt3 : Real.sqrt 3 ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt3]; norm_num
lemma pow5_sqrt3 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by rw [pow_succ, pow4_sqrt3]
lemma pow6_sqrt3 : Real.sqrt 3 ^ 6 = 27 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_sqrt3]; norm_num

lemma omegaA4_sq : omegaA4 ^ 2 = -1 - omegaA4 := by
  apply Complex.ext
  · simp [omegaA4, sq, Complex.mul_re]
    nlinarith [sq_sqrt3]
  · simp [omegaA4, sq, Complex.mul_im]
    ring

lemma omegaA4_star : star omegaA4 = omegaA4 ^ 2 := by
  rw [omegaA4_sq]
  apply Complex.ext
  · simp [omegaA4]; ring
  · simp [omegaA4]

lemma omegaA4_re : omegaA4.re = -1 / 2 := rfl
lemma omegaA4_im : omegaA4.im = -(Real.sqrt 3) / 2 := rfl

private lemma nonneg_at_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ f t) : 0 ≤ f 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ge_of_tendsto (hf.continuousAt.tendsto.comp ht)
    (Filter.Eventually.of_forall fun n => hpos _ (by positivity) (by
      rw [inv_lt_one_iff₀]
      right
      linarith [Nat.cast_nonneg (α := ℝ) n]))

/-! ## 2. The Residual Geometric Polynomial `P(R)` and Rank-One SOS -/

/-- The normalized geometric polynomial `P(R)` on Hermitian `3 × 3` matrices with diagonal
`(n1, n2, n3) : ℝ × ℝ × ℝ` and upper-triangular entries `(h12, h13, h23) : ℂ × ℂ × ℂ`. -/
noncomputable def geomP (n1 n2 n3 : ℝ) (h12 h13 h23 : ℂ) : ℝ :=
  let w := omegaA4
  let w2 := omegaA4 ^ 2
  let E := n1 * n2 + Complex.normSq h12 + n1 * n3 + Complex.normSq h13 + n2 * n3 + Complex.normSq h23
  let x12_13 : ℂ := (n1 : ℂ) * h23 + h13 * star h12
  let x12_23 : ℂ := h12 * h23 + (n2 : ℂ) * h13
  let x13_23 : ℂ := (n3 : ℂ) * h12 + h13 * star h23
  let S := E + 2 * (x12_13 + x12_23 + x13_23).re
  let Sw := E + 2 * (w2 * x12_13 + w * x12_23 + w2 * x13_23).re
  let tau : ℂ := h13 * star h12 * star h23
  let Gam := n3 * Complex.normSq h12 + n2 * Complex.normSq h13 + n1 * Complex.normSq h23 +
    3 * tau.re + Real.sqrt 3 * tau.im
  24 + 6 * (n1 + n2 + n3 + 2 * (h12 + h13 + h23).re) + 2 * S - Sw + Gam

/-- Rank-one quadratic auxiliary `R_0(x, y, z)`. -/
private noncomputable def rank1R0 (x y z : ℂ) : ℝ :=
  4 + Complex.normSq (x + y + z) + Complex.normSq (x * y + x * z + y * z) -
    (Complex.normSq (x * y) + Complex.normSq (x * z) + Complex.normSq (y * z)) +
    Complex.normSq (x * y * z)

/-- Rank-one auxiliary `Φ(x, y, z) = xy + ω xz + ω^2 yz`. -/
private noncomputable def rank1Phi (x y z : ℂ) : ℂ :=
  x * y + omegaA4 * x * z + omegaA4 ^ 2 * y * z

/-- **Lemma 7.1 (Rank-one sum-of-squares identity):**
For all `x, y, z ∈ ℂ`, `geomP |x|^2 |y|^2 |z|^2 (x̄ y) (x̄ z) (ȳ z) = 2 (3 R_0 + |Φ|^2) ≥ 0`. -/
private lemma geomP_rank1_nonneg (x y z : ℂ) :
    0 ≤ geomP (Complex.normSq x) (Complex.normSq y) (Complex.normSq z)
      (star x * y) (star x * z) (star y * z) := by
  have hid' :
      geomP (Complex.normSq x) (Complex.normSq y) (Complex.normSq z)
        (star x * y) (star x * z) (star y * z) -
      2 * (3 * rank1R0 x y z + Complex.normSq (rank1Phi x y z)) = 0 := by
    dsimp only [geomP, rank1R0, rank1Phi]
    rw [omegaA4_sq]
    simp only [omegaA4,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring_nf
    simp only [sq_sqrt3]
    ring
  have hR0 : 0 ≤ rank1R0 x y z := by
    let K0 : ℝ := Complex.normSq (1 + star x * y)
    let L0 : ℂ := star (x + y) + star (x * y) * (x + y)
    let C0 : ℝ := 4 + Complex.normSq (x + y)
    have hR0_eq : rank1R0 x y z = K0 * Complex.normSq z + 2 * (L0 * z).re + C0 := by
      simp only [rank1R0, K0, L0, C0, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hdisc : C0 * K0 - Complex.normSq L0 = 4 * (1 + (star x * y).re) ^ 2 := by
      simp only [K0, L0, C0, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hK0_nn : 0 ≤ K0 := Complex.normSq_nonneg _
    have hC0_nn : 0 ≤ C0 := by dsimp [C0]; linarith [Complex.normSq_nonneg (x + y)]
    by_cases hK : K0 = 0
    · have hL0 : Complex.normSq L0 = 0 := by
        have h1 : C0 * K0 - Complex.normSq L0 ≥ 0 := by rw [hdisc]; positivity
        have h2 : 0 ≤ Complex.normSq L0 := Complex.normSq_nonneg _
        rw [hK, mul_zero, zero_sub] at h1
        linarith
      have hL0_eq : L0 = 0 := Complex.normSq_eq_zero.mp hL0
      rw [hR0_eq, hK, hL0_eq]
      simp [hC0_nn]
    · have hK_pos : 0 < K0 := lt_of_le_of_ne hK0_nn (Ne.symm hK)
      have hcomp : K0 * rank1R0 x y z =
          Complex.normSq ((K0 : ℂ) * z + star L0) + (C0 * K0 - Complex.normSq L0) := by
        rw [hR0_eq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hnn : 0 ≤ K0 * rank1R0 x y z := by
        rw [hcomp, hdisc]
        have := Complex.normSq_nonneg ((K0 : ℂ) * z + star L0)
        positivity
      exact nonneg_of_mul_nonneg_right hnn hK_pos
  have hPhi : 0 ≤ Complex.normSq (rank1Phi x y z) := Complex.normSq_nonneg _
  linarith

/-! ## 3. Exact Rational `LDL^T` Certificate for the `6 × 6` Gram Matrix `Q` -/

private def Q_mat : Fin 6 → Fin 6 → ℚ
  | 0, 0 => 8739057600   | 0, 1 => -4231634400 | 0, 2 => 478800000
  | 0, 3 => 6265576800   | 0, 4 => -1795500000 | 0, 5 => 47880000
  | 1, 0 => -4231634400  | 1, 1 => 2519799114  | 1, 2 => -385003080
  | 1, 3 => -2526627600  | 1, 4 => 807975000   | 1, 5 => 239400000
  | 2, 0 => 478800000    | 2, 1 => -385003080  | 2, 2 => 79782560
  | 2, 3 => 281630160    | 2, 4 => -81252000   | 2, 5 => -35910000
  | 3, 0 => 6265576800   | 3, 1 => -2526627600 | 3, 2 => 281630160
  | 3, 3 => 10931106942  | 3, 4 => -2359670040 | 3, 5 => 2303554680
  | 4, 0 => -1795500000  | 4, 1 => 807975000   | 4, 2 => -81252000
  | 4, 3 => -2359670040  | 4, 4 => 685371360   | 4, 5 => -243756000
  | 5, 0 => 47880000     | 5, 1 => 239400000   | 5, 2 => -35910000
  | 5, 3 => 2303554680   | 5, 4 => -243756000  | 5, 5 => 1122611040

private def D_vec : Fin 6 → ℚ
  | 0 => 8739057600
  | 1 => 79557301866 / 169
  | 2 => 1112696849800960 / 299087601
  | 3 => 2624099206828303859949 / 869294413907
  | 4 => 2531308970961028469920080 / 115380521779374043
  | 5 => 1406694633431943161674826341030 / 10547120712337618624667

/-- Upper-unitriangular matrix `U = L^T` such that `U^T * diag(D) * U = Q`. -/
private def U_mat : Fin 6 → Fin 6 → ℚ
  | 0, 0 => 1 | 0, 1 => -491 / 1014 | 0, 2 => 250 / 4563 | 0, 3 => 727 / 1014
  | 0, 4 => -625 / 3042 | 0, 5 => 25 / 4563
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -32435740 / 99695867 | 1, 3 => 107434800 / 99695867
  | 1, 4 => -13012500 / 99695867 | 1, 5 => 55610000 / 99695867
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 386554179222477 / 13908710622512
  | 2, 4 => -2682176146725 / 3477177655628 | 2, 5 => 175331786181125 / 13908710622512
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1
  | 3, 4 => -672773442101882740 / 2192229913808106817
  | 3, 5 => 495915200689391455 / 2192229913808106817
  | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 1
  | 4, 5 => 22159801298530914084895 / 10547120712337618624667
  | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 0 | 5, 3 => 0 | 5, 4 => 0 | 5, 5 => 1

private lemma Q_eq_UtDU : ∀ i j : Fin 6,
    ∑ k : Fin 6, U_mat k i * D_vec k * U_mat k j = Q_mat i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_six, U_mat, D_vec, Q_mat]

private lemma D_vec_pos : ∀ k : Fin 6, (0 : ℚ) < D_vec k := by
  intro k
  fin_cases k <;> norm_num [D_vec]

private lemma Q_quad_pos (m : Fin 6 → ℝ) (hm0 : m 0 = 1) :
    0 < ∑ i : Fin 6, ∑ j : Fin 6, m i * (Q_mat i j : ℝ) * m j := by
  let v : Fin 6 → ℝ := fun k => ∑ i : Fin 6, (U_mat k i : ℝ) * m i
  have hsum :
      ∑ i : Fin 6, ∑ j : Fin 6, m i * (Q_mat i j : ℝ) * m j =
        ∑ k : Fin 6, (D_vec k : ℝ) * (v k) ^ 2 := by
    have hq : ∀ i j : Fin 6, (Q_mat i j : ℝ) =
        ∑ k : Fin 6, (U_mat k i : ℝ) * (D_vec k : ℝ) * (U_mat k j : ℝ) := by
      intro i j
      have h := congr_arg (fun q : ℚ => (q : ℝ)) (Q_eq_UtDU i j)
      simpa [Rat.cast_sum, Rat.cast_mul] using h.symm
    simp_rw [hq]
    calc
      ∑ i : Fin 6, ∑ j : Fin 6,
          m i * (∑ k : Fin 6, (U_mat k i : ℝ) * (D_vec k : ℝ) * (U_mat k j : ℝ)) * m j
          = ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
              (D_vec k : ℝ) * (((U_mat k i : ℝ) * m i) * ((U_mat k j : ℝ) * m j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6,
              (D_vec k : ℝ) * (((U_mat k i : ℝ) * m i) * ((U_mat k j : ℝ) * m j)) := by
            trans ∑ i : Fin 6, ∑ k : Fin 6, ∑ j : Fin 6,
              (D_vec k : ℝ) * (((U_mat k i : ℝ) * m i) * ((U_mat k j : ℝ) * m j))
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ k : Fin 6, (D_vec k : ℝ) * (v k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [v, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hterm_nn : ∀ k : Fin 6, 0 ≤ (D_vec k : ℝ) * (v k) ^ 2 := fun k => by
    have hd : (0 : ℝ) < (D_vec k : ℝ) := by exact_mod_cast D_vec_pos k
    positivity
  have hge : 0 ≤ ∑ k : Fin 6, (D_vec k : ℝ) * (v k) ^ 2 := Finset.sum_nonneg fun k _ => hterm_nn k
  refine lt_of_le_of_ne hge fun h0 => ?_
  have hv0 : ∀ k : Fin 6, v k = 0 := by
    intro k
    have hle : (D_vec k : ℝ) * (v k) ^ 2 ≤ 0 := by
      have := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ k)
      linarith
    have hd : (0 : ℝ) < (D_vec k : ℝ) := by exact_mod_cast D_vec_pos k
    have hsq0 : (v k) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hd
    nlinarith
  have hm5 : m 5 = 0 := by
    have h := hv0 5
    simp [v, Fin.sum_univ_six, U_mat] at h
    exact h
  have hm4 : m 4 = 0 := by
    have h := hv0 4
    simp [v, Fin.sum_univ_six, U_mat, hm5] at h
    exact h
  have hm3 : m 3 = 0 := by
    have h := hv0 3
    simp [v, Fin.sum_univ_six, U_mat, hm5, hm4] at h
    exact h
  have hm2 : m 2 = 0 := by
    have h := hv0 2
    simp [v, Fin.sum_univ_six, U_mat, hm5, hm4, hm3] at h
    exact h
  have hm1 : m 1 = 0 := by
    have h := hv0 1
    simp [v, Fin.sum_univ_six, U_mat, hm5, hm4, hm3, hm2] at h
    exact h
  have hm0_zero : m 0 = 0 := by
    have h := hv0 0
    simp [v, Fin.sum_univ_six, U_mat, hm5, hm4, hm3, hm2, hm1] at h
    exact h
  linarith

/-! ## 4. Sign Certificates for `λ, H_0, D_0, D_1, D_2, N_0, N_1, N_2, N_3` -/

private lemma lambda_pos_of_det_nonneg {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdet : r ^ 2 + s ^ 2 ≤ a * b) :
    0 < 6 + a + b + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s := by
  let ρ : ℝ := Real.sqrt (r ^ 2 + s ^ 2)
  have hρ2 : ρ ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hab : 2 * ρ ≤ a + b := by
    have hsq : (2 * ρ) ^ 2 ≤ (a + b) ^ 2 := by
      have : (a + b) ^ 2 - 4 * (r ^ 2 + s ^ 2) = (a - b) ^ 2 + 4 * (a * b - r ^ 2 - s ^ 2) := by ring
      nlinarith [sq_nonneg (a - b)]
    nlinarith
  have hcs : -(2 * Real.sqrt 7 * ρ) ≤ 5 * r - Real.sqrt 3 * s := by
    have hsq : (5 * r - Real.sqrt 3 * s) ^ 2 ≤ (2 * Real.sqrt 7 * ρ) ^ 2 := by
      have hs3 := sq_sqrt3
      have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have hid : (2 * Real.sqrt 7 * ρ) ^ 2 - (5 * r - Real.sqrt 3 * s) ^ 2 =
          (Real.sqrt 3 * r + 5 * s) ^ 2 := by
        nlinarith [hρ2, hs3, hs7]
      nlinarith [sq_nonneg (Real.sqrt 3 * r + 5 * s)]
    have hnn : 0 ≤ 2 * Real.sqrt 7 * ρ := by positivity
    nlinarith
  have h7 : 1 < Real.sqrt 7 := by
    have : (1 : ℝ) < Real.sqrt 7 ↔ 1 ^ 2 < 7 := by
      constructor
      · intro h; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
      · intro _; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    exact this.mpr (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hlow : (ρ - (Real.sqrt 7 - 1)) ^ 2 + 2 * (Real.sqrt 7 - 1) ≤
      6 + a + b + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s := by
    nlinarith [hρ2, hsq7]
  nlinarith [sq_nonneg (ρ - (Real.sqrt 7 - 1))]

private lemma H0_pos {a r s : ℝ} (ha : 0 < a) :
    let b0 := (r ^ 2 + s ^ 2) / a
    let lam0 := 6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
    0 < 2 * lam0 - 6 + 4 * (r ^ 2 + s ^ 2) := by
  intro b0 lam0
  let ρ : ℝ := Real.sqrt (r ^ 2 + s ^ 2)
  have hρ2 : ρ ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hb0_nn : 0 ≤ b0 := by positivity
  have hab0 : a * b0 = r ^ 2 + s ^ 2 := by dsimp [b0]; field_simp
  have hab : 2 * ρ ≤ a + b0 := by
    have : (a + b0) ^ 2 - (2 * ρ) ^ 2 = (a - b0) ^ 2 := by nlinarith [hρ2, hab0]
    nlinarith [sq_nonneg (a - b0)]
  have hcs : -(2 * Real.sqrt 7 * ρ) ≤ 5 * r - Real.sqrt 3 * s := by
    have hs3 := sq_sqrt3
    have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hid : (2 * Real.sqrt 7 * ρ) ^ 2 - (5 * r - Real.sqrt 3 * s) ^ 2 =
        (Real.sqrt 3 * r + 5 * s) ^ 2 := by
      nlinarith [hρ2, hs3, hs7]
    have hnn : 0 ≤ 2 * Real.sqrt 7 * ρ := by positivity
    nlinarith [sq_nonneg (Real.sqrt 3 * r + 5 * s)]
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  let k := Real.sqrt 7 - 1
  have hlam0 : (ρ - k) ^ 2 + 2 * k ≤ lam0 := by
    dsimp [lam0, k]
    nlinarith [hρ2, hsq7]
  have hH0 : 6 * (ρ - k / 3) ^ 2 + (2 + 4 * Real.sqrt 7) / 3 ≤
      2 * lam0 - 6 + 4 * (r ^ 2 + s ^ 2) := by
    dsimp [k]
    nlinarith [hρ2, hsq7]
  nlinarith [sq_nonneg (ρ - k / 3)]

private lemma D1_pos {a r s : ℝ} (ha : 0 < a) :
    0 < a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r -
      Real.sqrt 3 * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2)) := by
  let Q := 4 + 11 * a
  let Lr := a * (20 + a)
  let Ls := -(Real.sqrt 3 * a * (4 + 3 * a))
  let C := a * (18 + 10 * a + 3 * a ^ 2)
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hid :
      4 * Q * (Q * (r ^ 2 + s ^ 2) + Lr * r + Ls * s + C) =
        (2 * Q * r + Lr) ^ 2 + (2 * Q * s + Ls) ^ 2 +
        4 * a * (72 + 126 * a + 94 * a ^ 2 + 26 * a ^ 3) := by
    dsimp only [Q, Lr, Ls, C]
    ring_nf
    simp only [sq_sqrt3]
    ring
  have hpos : 0 < Q * (r ^ 2 + s ^ 2) + Lr * r + Ls * s + C := by
    have h4pos : 0 < 4 * Q * (Q * (r ^ 2 + s ^ 2) + Lr * r + Ls * s + C) := by
      rw [hid]
      have h1 : 0 ≤ (2 * Q * r + Lr) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (2 * Q * s + Ls) ^ 2 := sq_nonneg _
      have h3 : 0 < 4 * a * (72 + 126 * a + 94 * a ^ 2 + 26 * a ^ 3) := by positivity
      linarith
    exact pos_of_mul_pos_right h4pos (by positivity)
  have hmul : 0 < a * (Q * (r ^ 2 + s ^ 2) + Lr * r + Ls * s + C) := mul_pos ha hpos
  convert hmul using 2
  dsimp [Q, Lr, Ls, C]
  ring

private lemma N2_pos {a r s : ℝ} (ha : 0 < a) :
    0 < 36 * (r ^ 2 + s ^ 2) +
      a * (120 + 84 * r - 36 * Real.sqrt 3 * s + 36 * (r ^ 2 + s ^ 2)) +
      a ^ 2 * (60 + 24 * r - 24 * Real.sqrt 3 * s + 16 * (r ^ 2 + s ^ 2)) +
      a ^ 3 * (16 + 2 * (r ^ 2 + s ^ 2)) + 2 * a ^ 4 := by
  let Q2 := 36 + 36 * a + 16 * a ^ 2 + 2 * a ^ 3
  let L2r := 84 * a + 24 * a ^ 2
  let L2s := -(Real.sqrt 3 * (36 * a + 24 * a ^ 2))
  let C2 := 120 * a + 60 * a ^ 2 + 16 * a ^ 3 + 2 * a ^ 4
  have hQ2_pos : 0 < Q2 := by dsimp [Q2]; positivity
  have hid :
      4 * Q2 * (Q2 * (r ^ 2 + s ^ 2) + L2r * r + L2s * s + C2) =
        (2 * Q2 * r + L2r) ^ 2 + (2 * Q2 * s + L2s) ^ 2 +
        16 * a * (a ^ 6 + 16 * a ^ 5 + 112 * a ^ 4 + 318 * a ^ 3 +
          588 * a ^ 2 + 936 * a + 1080) := by
    dsimp only [Q2, L2r, L2s, C2]
    ring_nf
    simp only [sq_sqrt3]
    ring
  have hpos : 0 < Q2 * (r ^ 2 + s ^ 2) + L2r * r + L2s * s + C2 := by
    have h4pos : 0 < 4 * Q2 * (Q2 * (r ^ 2 + s ^ 2) + L2r * r + L2s * s + C2) := by
      rw [hid]
      have h1 : 0 ≤ (2 * Q2 * r + L2r) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (2 * Q2 * s + L2s) ^ 2 := sq_nonneg _
      have h3 : 0 < 16 * a * (a ^ 6 + 16 * a ^ 5 + 112 * a ^ 4 + 318 * a ^ 3 +
          588 * a ^ 2 + 936 * a + 1080) := by positivity
      linarith
    exact pos_of_mul_pos_right h4pos (by positivity)
  convert hpos using 1
  dsimp [Q2, L2r, L2s, C2]
  ring

private lemma N1_pos {a r s : ℝ} (ha : 0 < a) :
    let X := r
    let Y := Real.sqrt 3 * s
    let nu := X ^ 2 + Y ^ 2 / 3
    let B1 := nu * (240 + 168 * X - 72 * Y + 54 * nu)
    let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y +
      (156 * X - 84 * Y) * nu + 38 * nu ^ 2
    let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y +
      (20 * X - 24 * Y) * nu + 6 * nu ^ 2
    let B4 := 60 + 24 * X - 24 * Y + 14 * nu
    0 < 36 * nu ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5 := by
  intro X Y nu B1 B2 B3 B4
  have hnu : 0 ≤ nu := by dsimp [nu]; positivity
  have hB1 : 0 ≤ B1 := by
    have h : 240 + 168 * X - 72 * Y + 54 * nu =
        54 * (X + 14 / 9) ^ 2 + 18 * (Y - 2) ^ 2 + 112 / 3 := by
      dsimp [nu]; ring
    have hpos : 0 ≤ 240 + 168 * X - 72 * Y + 54 * nu := by rw [h]; positivity
    exact mul_nonneg hnu hpos
  have hB2 : 0 < B2 := by
    have h : B2 =
        38 * (nu + 39 / 19 * X - 21 / 19 * Y + 3 / 2) ^ 2 +
        448 / 19 * (Y + 3 / 32 * X - 1083 / 448) ^ 2 +
        3483 / 16 * (X + 2137 / 2322) ^ 2 +
        131797 / 5418 := by
      dsimp [B2, nu]; ring
    rw [h]; positivity
  have hB3_shift : 0 < B3 + 252 := by
    have h : B3 + 252 =
        6 * (nu + 5 / 3 * X - 2 * Y - 1 / 2) ^ 2 +
        24 * (Y - 11 / 12 * X - 15 / 4) ^ 2 +
        139 / 6 * (X - 249 / 139) ^ 2 +
        1851 / 278 := by
      dsimp [B3, nu]; ring
    rw [h]; positivity
  have hB4 : 0 < B4 := by
    have h : B4 = 14 * (X + 6 / 7) ^ 2 + 14 / 3 * (Y - 18 / 7) ^ 2 + 132 / 7 := by
      dsimp [B4, nu]; ring
    rw [h]; positivity
  have hquad_pos : 0 < B2 + a * B3 + a ^ 2 * B4 := by
    by_cases hB3 : 0 ≤ B3
    · have : 0 ≤ a * B3 := mul_nonneg ha.le hB3
      have : 0 < a ^ 2 * B4 := by positivity
      linarith
    · push Not at hB3
      let m : Fin 6 → ℝ := ![1, Y, Y ^ 2, X, X * Y, X ^ 2]
      have hmQm : 0 < ∑ i : Fin 6, ∑ j : Fin 6, m i * (Q_mat i j : ℝ) * m j :=
        Q_quad_pos m rfl
      have hSigma_eq :
          4 * B2 * B4 + 252 * B3 =
            2128 * nu * (nu + 387 / 133 * X - 261 / 133 * Y + 77 / 20) ^ 2 +
            (1 / 59850 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, m i * (Q_mat i j : ℝ) * m j := by
        simp only [Fin.sum_univ_six, m, Q_mat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, B2, B3, B4, nu]
        norm_num
        ring
      have hSigma_pos : 0 < 4 * B2 * B4 + 252 * B3 := by
        rw [hSigma_eq]
        have h1 : 0 ≤ 2128 * nu * (nu + 387 / 133 * X - 261 / 133 * Y + 77 / 20) ^ 2 := by
          positivity
        linarith
      have hdisc_pos : 0 < 4 * B2 * B4 - B3 ^ 2 := by
        have hid : 4 * B2 * B4 - B3 ^ 2 = (4 * B2 * B4 + 252 * B3) + (-B3) * (B3 + 252) := by ring
        rw [hid]
        have : 0 < (-B3) * (B3 + 252) := mul_pos (by linarith) hB3_shift
        linarith
      have hcomp : 4 * B4 * (B2 + a * B3 + a ^ 2 * B4) =
          (2 * B4 * a + B3) ^ 2 + (4 * B2 * B4 - B3 ^ 2) := by ring
      have h4pos : 0 < 4 * B4 * (B2 + a * B3 + a ^ 2 * B4) := by
        rw [hcomp]
        linarith [sq_nonneg (2 * B4 * a + B3)]
      exact pos_of_mul_pos_right h4pos (by positivity)
  have h1 : 0 ≤ 36 * nu ^ 2 := by positivity
  have h2 : 0 ≤ a * B1 := mul_nonneg ha.le hB1
  have h3 : 0 < a ^ 2 * (B2 + a * B3 + a ^ 2 * B4) := mul_pos (by positivity) hquad_pos
  have h4 : 0 < 6 * a ^ 5 := by positivity
  linarith

/-! ## 5. Positivity of `geomP` on All `3 × 3` PSD Residual Matrices -/

private lemma geomP_detTh_exp (a r s δ : ℝ) (ha : a ≠ 0) :
    let b : ℝ := (r ^ 2 + s ^ 2 + δ) / a
    let b0 : ℝ := (r ^ 2 + s ^ 2) / a
    let g : ℂ := ⟨r, -s⟩
    let w := omegaA4
    let w2 := omegaA4 ^ 2
    let lam : ℝ := 6 + a + b + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
    let M11 : ℂ := (1 + b : ℝ)
    let M12 : ℂ := 2 - w + (1 - w) * g
    let M21 : ℂ := 2 - w2 + (1 - w2) * star g
    let M22 : ℂ := (1 + a : ℝ)
    let Th11 : ℂ := (lam : ℂ) + M11 * (a : ℂ) + M12 * star g
    let Th12 : ℂ := M11 * g + M12 * (b : ℂ)
    let Th21 : ℂ := M21 * (a : ℂ) + M22 * star g
    let Th22 : ℂ := (lam : ℂ) + M21 * g + M22 * (b : ℂ)
    let lam0 : ℝ := 6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
    let H0 : ℝ := 2 * lam0 - 6 + 4 * (r ^ 2 + s ^ 2)
    let D0 : ℝ := a ^ 3 * lam0 * H0
    let D1 : ℝ := a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r -
      Real.sqrt 3 * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2))
    let D2 : ℝ := a * (a + 1) * (a + 2)
    a ^ 3 * (Th11 * Th22 - Th12 * Th21).re = D0 + δ * D1 + δ ^ 2 * D2 := by
  intro b b0 g w w2 lam M11 M12 M21 M22 Th11 Th12 Th21 Th22 lam0 H0 D0 D1 D2
  have hre2 : (2 : ℂ).re = 2 := rfl
  have him2 : (2 : ℂ).im = 0 := rfl
  dsimp only [Th11, Th12, Th21, Th22, M11, M12, M21, M22, lam, D0, D1, D2, H0, lam0, b, b0, g, w, w2]
  rw [omegaA4_sq]
  simp only [omegaA4, Complex.sub_re, Complex.add_re, Complex.add_im,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hre2, him2]
  field_simp [ha]
  ring_nf
  simp only [sq_sqrt3]
  ring

private def r3Val (t : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + p.2 * t
private def r3Add (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 + q.1, p.2 + q.2)
private def r3Sub (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 - q.1, p.2 - q.2)
private def r3Mul (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 * q.1 + 3 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def r3Sc (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c * p.1, c * p.2)

private lemma r3Val_add (t : ℝ) (p q : ℝ × ℝ) :
    r3Val t (r3Add p q) = r3Val t p + r3Val t q := by dsimp [r3Val, r3Add]; ring
private lemma r3Val_sub (t : ℝ) (p q : ℝ × ℝ) :
    r3Val t (r3Sub p q) = r3Val t p - r3Val t q := by dsimp [r3Val, r3Sub]; ring
private lemma r3Val_sc (t c : ℝ) (p : ℝ × ℝ) :
    r3Val t (r3Sc c p) = c * r3Val t p := by dsimp [r3Val, r3Sc]; ring
private lemma r3Val_mul {t : ℝ} (ht : t ^ 2 = 3) (p q : ℝ × ℝ) :
    r3Val t (r3Mul p q) = r3Val t p * r3Val t q := by
  dsimp [r3Val, r3Mul]; linear_combination -p.2 * q.2 * ht

private lemma r3Sc_add (c : ℝ) (p q : ℝ × ℝ) :
    r3Sc c (r3Add p q) = r3Add (r3Sc c p) (r3Sc c q) :=
  Prod.ext (by dsimp only [r3Sc, r3Add]; ring) (by dsimp only [r3Sc, r3Add]; ring)

private def gp_q1r (a r s δ : ℝ) : ℝ × ℝ :=
  (20 * δ^2 + 40 * s^2 * δ + 20 * s^4 + 40 * r^2 * δ + 40 * r^2 * s^2 + 20 * r^4 +
   48 * a * δ + 10 * a * δ^2 + 48 * a * s^2 + 14 * a * s^2 * δ + 4 * a * s^4 +
   4 * a * r * δ + 4 * a * r * s^2 + 48 * a * r^2 + 14 * a * r^2 * δ + 8 * a * r^2 * s^2 +
   4 * a * r^3 + 4 * a * r^4 + 144 * a^2 + 12 * a^2 * δ + 28 * a^2 * s^2 + 216 * a^2 * r -
   12 * a^2 * r * δ + 16 * a^2 * r * s^2 + 140 * a^2 * r^2 + 16 * a^2 * r^3 + 24 * a^3,
   -28 * a * s * δ - 28 * a * s^3 - 28 * a * r^2 * s - 24 * a^2 * s -
   8 * a^2 * s * δ - 8 * a^2 * s^3 - 8 * a^2 * r^2 * s)

private def gp_q1i (a r s δ : ℝ) : ℝ × ℝ :=
  (-4 * a * s * δ - 4 * a * s^3 - 4 * a * r^2 * s - 96 * a^2 * s + 12 * a^2 * s * δ -
   16 * a^2 * s^3 - 112 * a^2 * r * s - 16 * a^2 * r^2 * s,
   -4 * δ^2 - 8 * s^2 * δ - 4 * s^4 - 8 * r^2 * δ - 8 * r^2 * s^2 - 4 * r^4 -
   24 * a * δ - 2 * a * δ^2 - 24 * a * s^2 - 14 * a * s^2 * δ - 12 * a * s^4 -
   28 * a * r * δ - 28 * a * r * s^2 - 24 * a * r^2 - 14 * a * r^2 * δ -
   24 * a * r^2 * s^2 - 28 * a * r^3 - 12 * a * r^4 - 12 * a^2 * δ - 12 * a^2 * s^2 -
   8 * a^2 * r * δ - 8 * a^2 * r * s^2 - 12 * a^2 * r^2 - 8 * a^2 * r^3)

private def gp_q2r (a r s δ : ℝ) : ℝ × ℝ :=
  (24 * δ + 24 * s^2 + 24 * r^2 + 144 * a + 12 * a * δ + 28 * a * s^2 + 216 * a * r -
   12 * a * r * δ + 16 * a * r * s^2 + 140 * a * r^2 + 16 * a * r^3 + 48 * a^2 +
   10 * a^2 * δ + 4 * a^2 * s^2 + 4 * a^2 * r + 4 * a^2 * r^2 + 20 * a^3,
   -24 * a * s - 8 * a * s * δ - 8 * a * s^3 - 8 * a * r^2 * s - 28 * a^2 * s)

private def gp_q2i (a r s δ : ℝ) : ℝ × ℝ :=
  (96 * a * s - 12 * a * s * δ + 16 * a * s^3 + 112 * a * r * s + 16 * a * r^2 * s + 4 * a^2 * s,
   12 * a * δ + 12 * a * s^2 + 8 * a * r * δ + 8 * a * r * s^2 + 12 * a * r^2 + 8 * a * r^3 +
   24 * a^2 + 2 * a^2 * δ + 12 * a^2 * s^2 + 28 * a^2 * r + 12 * a^2 * r^2 + 4 * a^3)

private lemma r3Sc_mul (c1 c2 : ℝ) (p : ℝ × ℝ) :
    r3Sc (c1 * c2) p = r3Sc c1 (r3Sc c2 p) :=
  Prod.ext (by dsimp only [r3Sc]; ring) (by dsimp only [r3Sc]; ring)

private structure PolyA where
  c0 : ℝ := 0
  c1 : ℝ := 0
  c2 : ℝ := 0
  c3 : ℝ := 0
  c4 : ℝ := 0
  c5 : ℝ := 0
  c6 : ℝ := 0
  c7 : ℝ := 0

private lemma PolyA.ext {p q : PolyA}
    (h0 : p.c0 = q.c0) (h1 : p.c1 = q.c1) (h2 : p.c2 = q.c2) (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4) (h5 : p.c5 = q.c5) (h6 : p.c6 = q.c6) (h7 : p.c7 = q.c7) :
    p = q := by
  cases p; cases q; simp_all

private def PolyA.eval (a : ℝ) (p : PolyA) : ℝ :=
  p.c0 + a * (p.c1 + a * (p.c2 + a * (p.c3 + a * (p.c4 + a * (p.c5 + a * (p.c6 + a * p.c7))))))

private def PolyA.add (p q : PolyA) : PolyA :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3,
   p.c4 + q.c4, p.c5 + q.c5, p.c6 + q.c6, p.c7 + q.c7⟩

private def PolyA.sub (p q : PolyA) : PolyA :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3,
   p.c4 - q.c4, p.c5 - q.c5, p.c6 - q.c6, p.c7 - q.c7⟩

private def PolyA.sc (k : ℝ) (p : PolyA) : PolyA :=
  ⟨k * p.c0, k * p.c1, k * p.c2, k * p.c3, k * p.c4, k * p.c5, k * p.c6, k * p.c7⟩

private def PolyA.shift (p : PolyA) : PolyA :=
  ⟨0, p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6⟩

private def PolyA.mul1 (x0 x1 : ℝ) (p : PolyA) : PolyA :=
  ⟨x0 * p.c0, x0 * p.c1 + x1 * p.c0, x0 * p.c2 + x1 * p.c1, x0 * p.c3 + x1 * p.c2,
   x0 * p.c4 + x1 * p.c3, x0 * p.c5 + x1 * p.c4, x0 * p.c6 + x1 * p.c5, x0 * p.c7 + x1 * p.c6⟩

private def PolyA.mul2 (x0 x1 x2 : ℝ) (p : PolyA) : PolyA :=
  ⟨x0 * p.c0, x0 * p.c1 + x1 * p.c0, x0 * p.c2 + x1 * p.c1 + x2 * p.c0,
   x0 * p.c3 + x1 * p.c2 + x2 * p.c1, x0 * p.c4 + x1 * p.c3 + x2 * p.c2,
   x0 * p.c5 + x1 * p.c4 + x2 * p.c3, x0 * p.c6 + x1 * p.c5 + x2 * p.c4,
   x0 * p.c7 + x1 * p.c6 + x2 * p.c5⟩

private lemma PolyA.eval_add (a : ℝ) (p q : PolyA) :
    (p.add q).eval a = p.eval a + q.eval a := by dsimp only [PolyA.eval, PolyA.add]; ring

private lemma PolyA.eval_sub (a : ℝ) (p q : PolyA) :
    (p.sub q).eval a = p.eval a - q.eval a := by dsimp only [PolyA.eval, PolyA.sub]; ring

private lemma PolyA.eval_sc (a k : ℝ) (p : PolyA) :
    (p.sc k).eval a = k * p.eval a := by dsimp only [PolyA.eval, PolyA.sc]; ring

private lemma PolyA.eval_shift (a : ℝ) (p : PolyA) (h7 : p.c7 = 0) :
    p.shift.eval a = a * p.eval a := by
  dsimp only [PolyA.eval, PolyA.shift]; linear_combination -a ^ 8 * h7

private lemma PolyA.eval_mul1 (a x0 x1 : ℝ) (p : PolyA) (h7 : p.c7 = 0) :
    (p.mul1 x0 x1).eval a = (x0 + a * x1) * p.eval a := by
  dsimp only [PolyA.eval, PolyA.mul1]; linear_combination -a ^ 8 * x1 * h7

private lemma PolyA.eval_mul2 (a x0 x1 x2 : ℝ) (p : PolyA) (h6 : p.c6 = 0) (h7 : p.c7 = 0) :
    (p.mul2 x0 x1 x2).eval a = (x0 + a * x1 + a ^ 2 * x2) * p.eval a := by
  dsimp only [PolyA.eval, PolyA.mul2]
  linear_combination -a ^ 8 * x2 * h6 - (a ^ 8 * x1 + a ^ 9 * x2) * h7

private def r3pEval (a : ℝ) (p : PolyA × PolyA) : ℝ × ℝ := (p.1.eval a, p.2.eval a)
private def r3pAdd (p q : PolyA × PolyA) : PolyA × PolyA := (p.1.add q.1, p.2.add q.2)
private def r3pSub (p q : PolyA × PolyA) : PolyA × PolyA := (p.1.sub q.1, p.2.sub q.2)
private def r3pSc (k : ℝ) (p : PolyA × PolyA) : PolyA × PolyA := (p.1.sc k, p.2.sc k)
private def r3pSc2 (x0 x1 x2 : ℝ) (p : PolyA × PolyA) : PolyA × PolyA :=
  (p.1.mul2 x0 x1 x2, p.2.mul2 x0 x1 x2)
private def r3pShift (p : PolyA × PolyA) : PolyA × PolyA := (p.1.shift, p.2.shift)
private def r3pMul1 (x00 x01 x10 x11 : ℝ) (p : PolyA × PolyA) : PolyA × PolyA :=
  ((p.1.mul1 x00 x01).add ((p.2.mul1 x10 x11).sc 3),
   (p.1.mul1 x10 x11).add (p.2.mul1 x00 x01))
private def r3pMul2 (x00 x01 x02 x10 x11 x12 : ℝ) (p : PolyA × PolyA) : PolyA × PolyA :=
  ((p.1.mul2 x00 x01 x02).add ((p.2.mul2 x10 x11 x12).sc 3),
   (p.1.mul2 x10 x11 x12).add (p.2.mul2 x00 x01 x02))

private lemma r3pEval_add (a : ℝ) (p q : PolyA × PolyA) :
    r3pEval a (r3pAdd p q) = r3Add (r3pEval a p) (r3pEval a q) :=
  Prod.ext (PolyA.eval_add a p.1 q.1) (PolyA.eval_add a p.2 q.2)

private lemma r3pEval_sub (a : ℝ) (p q : PolyA × PolyA) :
    r3pEval a (r3pSub p q) = r3Sub (r3pEval a p) (r3pEval a q) :=
  Prod.ext (PolyA.eval_sub a p.1 q.1) (PolyA.eval_sub a p.2 q.2)

private lemma r3pEval_sc (a k : ℝ) (p : PolyA × PolyA) :
    r3pEval a (r3pSc k p) = r3Sc k (r3pEval a p) :=
  Prod.ext (PolyA.eval_sc a k p.1) (PolyA.eval_sc a k p.2)

private lemma r3pEval_sc2 (a x0 x1 x2 : ℝ) (p : PolyA × PolyA)
    (h16 : p.1.c6 = 0) (h17 : p.1.c7 = 0) (h26 : p.2.c6 = 0) (h27 : p.2.c7 = 0) :
    r3pEval a (r3pSc2 x0 x1 x2 p) = r3Sc (x0 + a * x1 + a ^ 2 * x2) (r3pEval a p) :=
  Prod.ext (PolyA.eval_mul2 a x0 x1 x2 p.1 h16 h17) (PolyA.eval_mul2 a x0 x1 x2 p.2 h26 h27)

private lemma r3pEval_shift (a : ℝ) (p : PolyA × PolyA) (h17 : p.1.c7 = 0) (h27 : p.2.c7 = 0) :
    r3pEval a (r3pShift p) = r3Sc a (r3pEval a p) :=
  Prod.ext (PolyA.eval_shift a p.1 h17) (PolyA.eval_shift a p.2 h27)

private lemma r3pEval_mul1 (a x00 x01 x10 x11 : ℝ) (p : PolyA × PolyA)
    (h17 : p.1.c7 = 0) (h27 : p.2.c7 = 0) :
    r3pEval a (r3pMul1 x00 x01 x10 x11 p) =
    r3Mul (x00 + a * x01, x10 + a * x11) (r3pEval a p) := by
  apply Prod.ext
  · dsimp only [r3pEval, r3pMul1, r3Mul]
    rw [PolyA.eval_add, PolyA.eval_sc, PolyA.eval_mul1 a x00 x01 p.1 h17,
      PolyA.eval_mul1 a x10 x11 p.2 h27]
    ring
  · dsimp only [r3pEval, r3pMul1, r3Mul]
    rw [PolyA.eval_add, PolyA.eval_mul1 a x10 x11 p.1 h17, PolyA.eval_mul1 a x00 x01 p.2 h27]
    ring

private lemma r3pEval_mul2 (a x00 x01 x02 x10 x11 x12 : ℝ) (p : PolyA × PolyA)
    (h16 : p.1.c6 = 0) (h17 : p.1.c7 = 0) (h26 : p.2.c6 = 0) (h27 : p.2.c7 = 0) :
    r3pEval a (r3pMul2 x00 x01 x02 x10 x11 x12 p) =
    r3Mul (x00 + a * x01 + a ^ 2 * x02, x10 + a * x11 + a ^ 2 * x12) (r3pEval a p) := by
  apply Prod.ext
  · dsimp only [r3pEval, r3pMul2, r3Mul]
    rw [PolyA.eval_add, PolyA.eval_sc, PolyA.eval_mul2 a x00 x01 x02 p.1 h16 h17,
      PolyA.eval_mul2 a x10 x11 x12 p.2 h26 h27]
    ring
  · dsimp only [r3pEval, r3pMul2, r3Mul]
    rw [PolyA.eval_add, PolyA.eval_mul2 a x10 x11 x12 p.1 h16 h17,
      PolyA.eval_mul2 a x00 x01 x02 p.2 h26 h27]
    ring

private def gpa_q1r (r s δ : ℝ) : PolyA × PolyA :=
  ({ c0 := 20 * δ^2 + 40 * s^2 * δ + 20 * s^4 + 40 * r^2 * δ + 40 * r^2 * s^2 + 20 * r^4,
     c1 := 48 * δ + 10 * δ^2 + 48 * s^2 + 14 * s^2 * δ + 4 * s^4 + 4 * r * δ + 4 * r * s^2 +
           48 * r^2 + 14 * r^2 * δ + 8 * r^2 * s^2 + 4 * r^3 + 4 * r^4,
     c2 := 144 + 12 * δ + 28 * s^2 + 216 * r - 12 * r * δ + 16 * r * s^2 + 140 * r^2 + 16 * r^3,
     c3 := 24 },
   { c1 := -28 * s * δ - 28 * s^3 - 28 * r^2 * s,
     c2 := -24 * s - 8 * s * δ - 8 * s^3 - 8 * r^2 * s })

private def gpa_q1i (r s δ : ℝ) : PolyA × PolyA :=
  ({ c1 := -4 * s * δ - 4 * s^3 - 4 * r^2 * s,
     c2 := -96 * s + 12 * s * δ - 16 * s^3 - 112 * r * s - 16 * r^2 * s },
   { c0 := -4 * δ^2 - 8 * s^2 * δ - 4 * s^4 - 8 * r^2 * δ - 8 * r^2 * s^2 - 4 * r^4,
     c1 := -24 * δ - 2 * δ^2 - 24 * s^2 - 14 * s^2 * δ - 12 * s^4 - 28 * r * δ - 28 * r * s^2 -
           24 * r^2 - 14 * r^2 * δ - 24 * r^2 * s^2 - 28 * r^3 - 12 * r^4,
     c2 := -12 * δ - 12 * s^2 - 8 * r * δ - 8 * r * s^2 - 12 * r^2 - 8 * r^3 })

private def gpa_q2r (r s δ : ℝ) : PolyA × PolyA :=
  ({ c0 := 24 * δ + 24 * s^2 + 24 * r^2,
     c1 := 144 + 12 * δ + 28 * s^2 + 216 * r - 12 * r * δ + 16 * r * s^2 + 140 * r^2 + 16 * r^3,
     c2 := 48 + 10 * δ + 4 * s^2 + 4 * r + 4 * r^2,
     c3 := 20 },
   { c1 := -24 * s - 8 * s * δ - 8 * s^3 - 8 * r^2 * s,
     c2 := -28 * s })

private def gpa_q2i (r s δ : ℝ) : PolyA × PolyA :=
  ({ c1 := 96 * s - 12 * s * δ + 16 * s^3 + 112 * r * s + 16 * r^2 * s,
     c2 := 4 * s },
   { c1 := 12 * δ + 12 * s^2 + 8 * r * δ + 8 * r * s^2 + 12 * r^2 + 8 * r^3,
     c2 := 24 + 2 * δ + 12 * s^2 + 28 * r + 12 * r^2,
     c3 := 4 })

private def gpa_t1 (r s δ : ℝ) : PolyA × PolyA :=
  r3pAdd (r3pShift (gpa_q1r r s δ)) (r3pShift (r3pAdd (r3pSc r (gpa_q2r r s δ)) (r3pSc s (gpa_q2i r s δ))))

private def gpa_t2 (r s δ : ℝ) : PolyA × PolyA :=
  r3pAdd (r3pShift (gpa_q1i r s δ)) (r3pShift (r3pSub (r3pSc r (gpa_q2i r s δ)) (r3pSc s (gpa_q2r r s δ))))

private def gpa_t3 (r s δ : ℝ) : PolyA × PolyA :=
  r3pAdd (r3pShift (r3pSub (r3pSc r (gpa_q1r r s δ)) (r3pSc s (gpa_q1i r s δ))))
    (r3pSc (r ^ 2 + s ^ 2 + δ) (r3pShift (gpa_q2r r s δ)))

private def gpa_t4 (r s δ : ℝ) : PolyA × PolyA :=
  r3pAdd (r3pShift (r3pAdd (r3pSc r (gpa_q1i r s δ)) (r3pSc s (gpa_q1r r s δ))))
    (r3pSc (r ^ 2 + s ^ 2 + δ) (r3pShift (gpa_q2i r s δ)))

private def gpa_quad (r s δ : ℝ) : PolyA × PolyA :=
  let B : ℝ := r ^ 2 + s ^ 2 + δ
  r3pShift (r3pAdd
    (r3pAdd (r3pMul1 (5 * B) (12 + 5 * r) 0 s (gpa_t1 r s δ))
            (r3pMul1 0 (-5 * s) (-B) r (gpa_t2 r s δ)))
    (r3pAdd (r3pMul1 (12 + 5 * r) 5 s 0 (gpa_t3 r s δ))
            (r3pMul1 (5 * s) 0 (-r) 1 (gpa_t4 r s δ))))

private def gpa_aH0 (r s : ℝ) : PolyA × PolyA :=
  let B0 : ℝ := r ^ 2 + s ^ 2
  ({ c0 := 2 * B0, c1 := 6 + 6 * B0 + 10 * r, c2 := 2 }, { c1 := -2 * s })

private def gpa_D1 (r s : ℝ) : PolyA × PolyA :=
  let B0 : ℝ := r ^ 2 + s ^ 2
  ({ c1 := 4 * B0, c2 := 11 * B0 + 20 * r + 18, c3 := r + 10, c4 := 3 },
   { c2 := -4 * s, c3 := -3 * s })

private def gpa_D2 (δ : ℝ) : PolyA × PolyA :=
  ({ c1 := 2 * δ ^ 2, c2 := 3 * δ ^ 2, c3 := δ ^ 2 }, {})

private def gpa_lhs1 (r s δ : ℝ) : PolyA × PolyA :=
  let B0 : ℝ := r ^ 2 + s ^ 2
  let B : ℝ := B0 + δ
  r3pSc2 (48 * B) (8 * (24 + 12 * r + B + B0)) 48
    (r3pAdd
      (r3pAdd (r3pShift (r3pMul2 B0 (6 + B0 + 5 * r) 1 0 (-s) 0 (gpa_aH0 r s)))
              (r3pSc δ (gpa_D1 r s)))
      (gpa_D2 δ))

private def gpa_z1 (r s : ℝ) : PolyA × PolyA :=
  ({ c0 := 10 * (r ^ 2 + s ^ 2) + 12 * r, c1 := 12 + 10 * r }, { c1 := 2 * s })

private def gpa_z2 (r s : ℝ) : PolyA × PolyA :=
  ({ c0 := -12 * s, c1 := -10 * s }, { c0 := -2 * (r ^ 2 + s ^ 2), c1 := 2 * r })

private def gpa_ns (r s : ℝ) : PolyA × PolyA :=
  let B0 : ℝ := r ^ 2 + s ^ 2
  r3pAdd (r3pMul1 (10 * B0 + 12 * r) (12 + 10 * r) 0 (2 * s) (gpa_z1 r s))
         (r3pMul1 (-12 * s) (-10 * s) (-2 * B0) (2 * r) (gpa_z2 r s))

private def gpa_rhs1 (r s : ℝ) : PolyA × PolyA :=
  let B0 : ℝ := r ^ 2 + s ^ 2
  r3pSc 2 (r3pShift (r3pMul2 B0 (6 + B0 + 5 * r) 1 0 (-s) 0
    (r3pSub (r3pSc2 (24 * B0) (4 * (24 + 12 * r + 2 * B0)) 24 (gpa_aH0 r s))
            (r3pShift (gpa_ns r s)))))

private def gpa_N1 (r s : ℝ) : PolyA × PolyA :=
  let nu : ℝ := r ^ 2 + s ^ 2
  ({ c0 := 36 * nu ^ 2,
     c1 := nu * (240 + 168 * r + 54 * nu),
     c2 := 432 + 624 * r + 492 * r ^ 2 + 324 * s ^ 2 + 156 * r * nu + 38 * nu ^ 2,
     c3 := 168 + 72 * r + 54 * r ^ 2 + 138 * s ^ 2 + 20 * r * nu + 6 * nu ^ 2,
     c4 := 60 + 24 * r + 14 * nu,
     c5 := 6 },
   { c1 := nu * (-72 * s),
     c2 := -240 * s - 168 * r * s - 84 * s * nu,
     c3 := -168 * s - 84 * r * s - 24 * s * nu,
     c4 := -24 * s })

private def gpa_N2 (r s : ℝ) : PolyA × PolyA :=
  let nu : ℝ := r ^ 2 + s ^ 2
  ({ c0 := 36 * nu, c1 := 120 + 84 * r + 36 * nu, c2 := 60 + 24 * r + 16 * nu,
     c3 := 16 + 2 * nu, c4 := 2 },
   { c1 := -36 * s, c2 := -24 * s })

private def gpa_N3 : PolyA × PolyA := ({ c0 := 12, c1 := 6, c2 := 2, c3 := 1 }, {})

private def gpa_rest (r s δ : ℝ) : PolyA × PolyA :=
  r3pSc 8 (r3pShift (r3pAdd (r3pSc δ (gpa_N1 r s))
    (r3pAdd (r3pSc (δ ^ 2) (gpa_N2 r s)) (r3pSc (δ ^ 3) gpa_N3))))

private def gpa_rhs (r s δ : ℝ) : PolyA × PolyA :=
  r3pAdd (gpa_rhs1 r s) (gpa_rest r s δ)

private lemma geomP_sl0_0 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c0 = (gpa_rhs r s δ).1.c0 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_1 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c1 = (gpa_rhs r s δ).1.c1 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_2 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c2 = (gpa_rhs r s δ).1.c2 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_3 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c3 = (gpa_rhs r s δ).1.c3 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_4 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c4 = (gpa_rhs r s δ).1.c4 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_5 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c5 = (gpa_rhs r s δ).1.c5 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_6 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c6 = (gpa_rhs r s δ).1.c6 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl0_7 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).1.c7 = (gpa_rhs r s δ).1.c7 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_0 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c0 = (gpa_rhs r s δ).2.c0 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_1 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c1 = (gpa_rhs r s δ).2.c1 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_2 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c2 = (gpa_rhs r s δ).2.c2 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_3 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c3 = (gpa_rhs r s δ).2.c3 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_4 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c4 = (gpa_rhs r s δ).2.c4 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_5 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c5 = (gpa_rhs r s δ).2.c5 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_6 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c6 = (gpa_rhs r s δ).2.c6 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma geomP_sl1_7 (r s δ : ℝ) :
    (r3pSub (gpa_lhs1 r s δ) (gpa_quad r s δ)).2.c7 = (gpa_rhs r s δ).2.c7 := by
  dsimp only [r3pSub, PolyA.sub, gpa_lhs1, gpa_quad, gpa_rhs, gpa_rhs1, gpa_rest, gpa_t1, gpa_t2,
    gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i, gpa_aH0, gpa_D1, gpa_D2, gpa_z1, gpa_z2,
    gpa_ns, gpa_N1, gpa_N2, gpa_N3, r3pAdd, r3pSc, r3pSc2, r3pShift, r3pMul1, r3pMul2,
    PolyA.add, PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2]; ring

private lemma gpa_q1r_eval (a r s δ : ℝ) : r3pEval a (gpa_q1r r s δ) = gp_q1r a r s δ :=
  Prod.ext (by dsimp only [r3pEval, PolyA.eval, gpa_q1r, gp_q1r]; ring)
           (by dsimp only [r3pEval, PolyA.eval, gpa_q1r, gp_q1r]; ring)

private lemma gpa_q1i_eval (a r s δ : ℝ) : r3pEval a (gpa_q1i r s δ) = gp_q1i a r s δ :=
  Prod.ext (by dsimp only [r3pEval, PolyA.eval, gpa_q1i, gp_q1i]; ring)
           (by dsimp only [r3pEval, PolyA.eval, gpa_q1i, gp_q1i]; ring)

private lemma gpa_q2r_eval (a r s δ : ℝ) : r3pEval a (gpa_q2r r s δ) = gp_q2r a r s δ :=
  Prod.ext (by dsimp only [r3pEval, PolyA.eval, gpa_q2r, gp_q2r]; ring)
           (by dsimp only [r3pEval, PolyA.eval, gpa_q2r, gp_q2r]; ring)

private lemma gpa_q2i_eval (a r s δ : ℝ) : r3pEval a (gpa_q2i r s δ) = gp_q2i a r s δ :=
  Prod.ext (by dsimp only [r3pEval, PolyA.eval, gpa_q2i, gp_q2i]; ring)
           (by dsimp only [r3pEval, PolyA.eval, gpa_q2i, gp_q2i]; ring)

private lemma geomP_N_poly_pair (a r s δ : ℝ) :
    let B : ℝ := r ^ 2 + s ^ 2 + δ
    let B0 : ℝ := r ^ 2 + s ^ 2
    let aLam0 : ℝ × ℝ := (6 * a + a ^ 2 + B0 + a * (r ^ 2 + s ^ 2 + 5 * r), -a * s)
    let aP0 : ℝ := 24 * a + 6 * (a ^ 2 + B + 2 * a * r) + a * B + a * (r ^ 2 + s ^ 2)
    let aP0_0 : ℝ := 24 * a + 6 * (a ^ 2 + B0 + 2 * a * r) + a * B0 + a * (r ^ 2 + s ^ 2)
    let aH0 : ℝ × ℝ := (2 * aLam0.1 - 6 * a + 4 * a * (r ^ 2 + s ^ 2), 2 * aLam0.2)
    let D1 : ℝ × ℝ := (a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r +
      a * (18 + 10 * a + 3 * a ^ 2)), -a * a * (4 + 3 * a) * s)
    let D2 : ℝ := a * (a + 1) * (a + 2)
    let u1r : ℝ × ℝ := (12 * a + 5 * a * r + 5 * B, a * s)
    let u1i : ℝ × ℝ := (-5 * a * s, a * r - B)
    let u10r : ℝ × ℝ := (12 * a + 5 * a * r + 5 * B0, a * s)
    let u10i : ℝ × ℝ := (-5 * a * s, a * r - B0)
    let u2r : ℝ × ℝ := (12 + 5 * a + 5 * r, s)
    let u2i : ℝ × ℝ := (5 * s, a - r)
    let q1r : ℝ × ℝ := gp_q1r a r s δ
    let q1i : ℝ × ℝ := gp_q1i a r s δ
    let q2r : ℝ × ℝ := gp_q2r a r s δ
    let q2i : ℝ × ℝ := gp_q2i a r s δ
    let t1 := r3Add (r3Sc a q1r) (r3Sc a (r3Add (r3Sc r q2r) (r3Sc s q2i)))
    let t2 := r3Add (r3Sc a q1i) (r3Sc a (r3Sub (r3Sc r q2i) (r3Sc s q2r)))
    let t3 := r3Add (r3Sc a (r3Sub (r3Sc r q1r) (r3Sc s q1i))) (r3Sc (a * B) q2r)
    let t4 := r3Add (r3Sc a (r3Add (r3Sc r q1i) (r3Sc s q1r))) (r3Sc (a * B) q2i)
    let quad := r3Sc a (r3Add (r3Add (r3Mul u1r t1) (r3Mul u1i t2)) (r3Add (r3Mul u2r t3) (r3Mul u2i t4)))
    let lhs1 := r3Sc (8 * aP0) (r3Add (r3Add (r3Sc a (r3Mul aLam0 aH0)) (r3Sc δ D1)) (δ ^ 2 * D2, 0))
    let z1 := r3Add u10r (r3Add (r3Sc r u2r) (r3Sc s u2i))
    let z2 := r3Add u10i (r3Sub (r3Sc r u2i) (r3Sc s u2r))
    let ns := r3Add (r3Mul z1 z1) (r3Mul z2 z2)
    let rhs1 := r3Sc (2 * a) (r3Mul aLam0 (r3Sub (4 * aP0_0 * aH0.1, 4 * aP0_0 * aH0.2) (r3Sc a ns)))
    let nu : ℝ := r ^ 2 + s ^ 2
    let B1 : ℝ × ℝ := (nu * (240 + 168 * r + 54 * nu), nu * (-72 * s))
    let B2 : ℝ × ℝ := (432 + 624 * r + 492 * r ^ 2 + 324 * s ^ 2 + 156 * r * nu + 38 * nu ^ 2,
      -240 * s - 168 * r * s - 84 * s * nu)
    let B3 : ℝ × ℝ := (168 + 72 * r + 54 * r ^ 2 + 138 * s ^ 2 + 20 * r * nu + 6 * nu ^ 2,
      -168 * s - 84 * r * s - 24 * s * nu)
    let B4 : ℝ × ℝ := (60 + 24 * r + 14 * nu, -24 * s)
    let N1 : ℝ × ℝ := (36 * nu ^ 2 + a * B1.1 + a ^ 2 * B2.1 + a ^ 3 * B3.1 + a ^ 4 * B4.1 + 6 * a ^ 5,
      a * B1.2 + a ^ 2 * B2.2 + a ^ 3 * B3.2 + a ^ 4 * B4.2)
    let N2 : ℝ × ℝ := (36 * (r ^ 2 + s ^ 2) +
      a * (120 + 84 * r + 36 * (r ^ 2 + s ^ 2)) +
      a ^ 2 * (60 + 24 * r + 16 * (r ^ 2 + s ^ 2)) +
      a ^ 3 * (16 + 2 * (r ^ 2 + s ^ 2)) + 2 * a ^ 4, -36 * a * s - 24 * a ^ 2 * s)
    let N3 : ℝ × ℝ := ((a + 2) * (a ^ 2 + 6), 0)
    let rhs := r3Add rhs1 (r3Sc (8 * a) (r3Add (r3Sc δ N1) (r3Add (r3Sc (δ ^ 2) N2) (r3Sc (δ ^ 3) N3))))
    r3Sub lhs1 quad = rhs := by
  intro B B0 aLam0 aP0 aP0_0 aH0 D1 D2 u1r u1i u10r u10i u2r u2i q1r q1i q2r q2i
    t1 t2 t3 t4 quad lhs1 z1 z2 ns rhs1 nu B1 B2 B3 B4 N1 N2 N3 rhs
  have ht1 : t1 = r3pEval a (gpa_t1 r s δ) := by
    dsimp only [t1, q1r, q2r, q2i, gpa_t1]
    rw [r3pEval_add, r3pEval_shift _ _ rfl rfl,
      r3pEval_shift _ _ (by dsimp only [r3pAdd, r3pSc, PolyA.add, PolyA.sc, gpa_q2r, gpa_q2i]; ring)
        (by dsimp only [r3pAdd, r3pSc, PolyA.add, PolyA.sc, gpa_q2r, gpa_q2i]; ring),
      r3pEval_add, r3pEval_sc, r3pEval_sc, gpa_q1r_eval, gpa_q2r_eval, gpa_q2i_eval]
  have ht2 : t2 = r3pEval a (gpa_t2 r s δ) := by
    dsimp only [t2, q1i, q2r, q2i, gpa_t2]
    rw [r3pEval_add, r3pEval_shift _ _ rfl rfl,
      r3pEval_shift _ _ (by dsimp only [r3pSub, r3pSc, PolyA.sub, PolyA.sc, gpa_q2r, gpa_q2i]; ring)
        (by dsimp only [r3pSub, r3pSc, PolyA.sub, PolyA.sc, gpa_q2r, gpa_q2i]; ring),
      r3pEval_sub, r3pEval_sc, r3pEval_sc, gpa_q1i_eval, gpa_q2r_eval, gpa_q2i_eval]
  have ht3 : t3 = r3pEval a (gpa_t3 r s δ) := by
    dsimp only [t3, q1r, q1i, q2r, gpa_t3, B]
    rw [r3pEval_add,
      r3pEval_shift _ _ (by dsimp only [r3pSub, r3pSc, PolyA.sub, PolyA.sc, gpa_q1r, gpa_q1i]; ring)
        (by dsimp only [r3pSub, r3pSc, PolyA.sub, PolyA.sc, gpa_q1r, gpa_q1i]; ring),
      r3pEval_sub, r3pEval_sc, r3pEval_sc, r3pEval_sc, r3pEval_shift _ _ rfl rfl,
      gpa_q1r_eval, gpa_q1i_eval, gpa_q2r_eval, mul_comm a (r ^ 2 + s ^ 2 + δ), r3Sc_mul]
  have ht4 : t4 = r3pEval a (gpa_t4 r s δ) := by
    dsimp only [t4, q1r, q1i, q2i, gpa_t4, B]
    rw [r3pEval_add,
      r3pEval_shift _ _ (by dsimp only [r3pAdd, r3pSc, PolyA.add, PolyA.sc, gpa_q1r, gpa_q1i]; ring)
        (by dsimp only [r3pAdd, r3pSc, PolyA.add, PolyA.sc, gpa_q1r, gpa_q1i]; ring),
      r3pEval_add, r3pEval_sc, r3pEval_sc, r3pEval_sc, r3pEval_shift _ _ rfl rfl,
      gpa_q1r_eval, gpa_q1i_eval, gpa_q2i_eval, mul_comm a (r ^ 2 + s ^ 2 + δ), r3Sc_mul]
  have hquad : quad = r3pEval a (gpa_quad r s δ) := by
    have hu1r : u1r = (5 * (r ^ 2 + s ^ 2 + δ) + a * (12 + 5 * r), 0 + a * s) :=
      Prod.ext (by dsimp only [u1r, B]; ring) (by dsimp only [u1r]; ring)
    have hu1i : u1i = (0 + a * (-5 * s), -(r ^ 2 + s ^ 2 + δ) + a * r) :=
      Prod.ext (by dsimp only [u1i]; ring) (by dsimp only [u1i, B]; ring)
    have hu2r : u2r = ((12 + 5 * r) + a * 5, s + a * 0) :=
      Prod.ext (by dsimp only [u2r]; ring) (by dsimp only [u2r]; ring)
    have hu2i : u2i = (5 * s + a * 0, -r + a * 1) :=
      Prod.ext (by dsimp only [u2i]; ring) (by dsimp only [u2i]; ring)
    dsimp only [quad, gpa_quad]
    rw [r3pEval_shift _ _
      (by dsimp only [r3pAdd, r3pMul1, r3pShift, r3pSc, r3pSub, PolyA.add, PolyA.mul1, PolyA.shift,
        PolyA.sc, PolyA.sub, gpa_t1, gpa_t2, gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i]; ring)
      (by dsimp only [r3pAdd, r3pMul1, r3pShift, r3pSc, r3pSub, PolyA.add, PolyA.mul1, PolyA.shift,
        PolyA.sc, PolyA.sub, gpa_t1, gpa_t2, gpa_t3, gpa_t4, gpa_q1r, gpa_q1i, gpa_q2r, gpa_q2i]; ring)]
    rw [r3pEval_add, r3pEval_add, r3pEval_add,
      r3pEval_mul1 _ _ _ _ _ _
        (by dsimp only [gpa_t1, r3pAdd, r3pShift, r3pSc, PolyA.add, PolyA.shift, PolyA.sc, gpa_q1r, gpa_q2r, gpa_q2i]; ring)
        (by dsimp only [gpa_t1, r3pAdd, r3pShift, r3pSc, PolyA.add, PolyA.shift, PolyA.sc, gpa_q1r, gpa_q2r, gpa_q2i]; ring),
      r3pEval_mul1 _ _ _ _ _ _
        (by dsimp only [gpa_t2, r3pAdd, r3pSub, r3pShift, r3pSc, PolyA.add, PolyA.sub, PolyA.shift, PolyA.sc, gpa_q1i, gpa_q2r, gpa_q2i]; ring)
        (by dsimp only [gpa_t2, r3pAdd, r3pSub, r3pShift, r3pSc, PolyA.add, PolyA.sub, PolyA.shift, PolyA.sc, gpa_q1i, gpa_q2r, gpa_q2i]; ring),
      r3pEval_mul1 _ _ _ _ _ _
        (by dsimp only [gpa_t3, r3pAdd, r3pSub, r3pShift, r3pSc, PolyA.add, PolyA.sub, PolyA.shift, PolyA.sc, gpa_q1r, gpa_q1i, gpa_q2r]; ring)
        (by dsimp only [gpa_t3, r3pAdd, r3pSub, r3pShift, r3pSc, PolyA.add, PolyA.sub, PolyA.shift, PolyA.sc, gpa_q1r, gpa_q1i, gpa_q2r]; ring),
      r3pEval_mul1 _ _ _ _ _ _
        (by dsimp only [gpa_t4, r3pAdd, r3pShift, r3pSc, PolyA.add, PolyA.shift, PolyA.sc, gpa_q1r, gpa_q1i, gpa_q2i]; ring)
        (by dsimp only [gpa_t4, r3pAdd, r3pShift, r3pSc, PolyA.add, PolyA.shift, PolyA.sc, gpa_q1r, gpa_q1i, gpa_q2i]; ring)]
    rw [← ht1, ← ht2, ← ht3, ← ht4, hu1r, hu1i, hu2r, hu2i]
  have haLam0_eq : aLam0 = (r ^ 2 + s ^ 2 + a * (6 + (r ^ 2 + s ^ 2) + 5 * r) + a ^ 2 * 1, 0 + a * (-s) + a ^ 2 * 0) :=
    Prod.ext (by dsimp only [aLam0, B0]; ring) (by dsimp only [aLam0]; ring)
  have haH0_eq : aH0 = r3pEval a (gpa_aH0 r s) :=
    Prod.ext (by dsimp only [aH0, aLam0, r3pEval, PolyA.eval, gpa_aH0, B0]; ring)
             (by dsimp only [aH0, aLam0, r3pEval, PolyA.eval, gpa_aH0]; ring)
  have hlhs1 : lhs1 = r3pEval a (gpa_lhs1 r s δ) := by
    have hD1_eq : D1 = r3pEval a (gpa_D1 r s) :=
      Prod.ext (by dsimp only [D1, r3pEval, PolyA.eval, gpa_D1]; ring)
               (by dsimp only [D1, r3pEval, PolyA.eval, gpa_D1]; ring)
    have hD2_eq : (δ ^ 2 * D2, (0 : ℝ)) = r3pEval a (gpa_D2 δ) :=
      Prod.ext (by dsimp only [D2, r3pEval, PolyA.eval, gpa_D2]; ring)
               (by dsimp only [r3pEval, PolyA.eval, gpa_D2]; ring)
    have h8aP0 : 8 * aP0 = 48 * (r ^ 2 + s ^ 2 + δ) +
        a * (8 * (24 + 12 * r + (r ^ 2 + s ^ 2 + δ) + (r ^ 2 + s ^ 2))) + a ^ 2 * 48 := by
      dsimp only [aP0, B, B0]; ring
    dsimp only [lhs1, gpa_lhs1]
    rw [r3pEval_sc2 _ _ _ _ _
      (by dsimp only [r3pAdd, r3pShift, r3pMul2, r3pSc, PolyA.add, PolyA.shift, PolyA.mul2, PolyA.sc, gpa_aH0, gpa_D1, gpa_D2]; ring)
      (by dsimp only [r3pAdd, r3pShift, r3pMul2, r3pSc, PolyA.add, PolyA.shift, PolyA.mul2, PolyA.sc, gpa_aH0, gpa_D1, gpa_D2]; ring)
      (by dsimp only [r3pAdd, r3pShift, r3pMul2, r3pSc, PolyA.add, PolyA.shift, PolyA.mul2, PolyA.sc, gpa_aH0, gpa_D1, gpa_D2]; ring)
      (by dsimp only [r3pAdd, r3pShift, r3pMul2, r3pSc, PolyA.add, PolyA.shift, PolyA.mul2, PolyA.sc, gpa_aH0, gpa_D1, gpa_D2]; ring)]
    rw [r3pEval_add, r3pEval_add,
      r3pEval_shift _ _
        (by dsimp only [r3pMul2, PolyA.add, PolyA.sc, PolyA.mul2, gpa_aH0]; ring)
        (by dsimp only [r3pMul2, PolyA.add, PolyA.sc, PolyA.mul2, gpa_aH0]; ring),
      r3pEval_mul2 _ _ _ _ _ _ _ _ rfl rfl rfl rfl,
      r3pEval_sc, ← haLam0_eq, ← haH0_eq, ← hD1_eq, ← hD2_eq, ← h8aP0]
  have hrhs1 : rhs1 = r3pEval a (gpa_rhs1 r s) := by
    have hz1 : z1 = r3pEval a (gpa_z1 r s) :=
      Prod.ext (by dsimp only [z1, u10r, u2r, u2i, r3Add, r3Sc, r3pEval, PolyA.eval, gpa_z1, B0]; ring)
               (by dsimp only [z1, u10r, u2r, u2i, r3Add, r3Sc, r3pEval, PolyA.eval, gpa_z1]; ring)
    have hz2 : z2 = r3pEval a (gpa_z2 r s) :=
      Prod.ext (by dsimp only [z2, u10i, u2r, u2i, r3Add, r3Sub, r3Sc, r3pEval, PolyA.eval, gpa_z2]; ring)
               (by dsimp only [z2, u10i, u2r, u2i, r3Add, r3Sub, r3Sc, r3pEval, PolyA.eval, gpa_z2, B0]; ring)
    have hns : ns = r3pEval a (gpa_ns r s) := by
      have hz1' : z1 = (10 * (r ^ 2 + s ^ 2) + 12 * r + a * (12 + 10 * r), 0 + a * (2 * s)) := by
        rw [hz1]; exact Prod.ext (by dsimp only [r3pEval, PolyA.eval, gpa_z1]; ring)
          (by dsimp only [r3pEval, PolyA.eval, gpa_z1]; ring)
      have hz2' : z2 = (-12 * s + a * (-10 * s), -2 * (r ^ 2 + s ^ 2) + a * (2 * r)) := by
        rw [hz2]; exact Prod.ext (by dsimp only [r3pEval, PolyA.eval, gpa_z2]; ring)
          (by dsimp only [r3pEval, PolyA.eval, gpa_z2]; ring)
      dsimp only [ns, gpa_ns]
      rw [r3pEval_add, r3pEval_mul1 _ _ _ _ _ _ rfl rfl, r3pEval_mul1 _ _ _ _ _ _ rfl rfl,
        ← hz1, ← hz2, ← hz1', ← hz2']
    have h4aP0 : 4 * aP0_0 = 24 * (r ^ 2 + s ^ 2) +
        a * (4 * (24 + 12 * r + 2 * (r ^ 2 + s ^ 2))) + a ^ 2 * 24 := by
      dsimp only [aP0_0, B0]; ring
    dsimp only [rhs1, gpa_rhs1]
    rw [r3pEval_sc,
      r3pEval_shift _ _
        (by dsimp only [r3pMul2, r3pSub, r3pSc2, r3pShift, r3pAdd, r3pMul1, PolyA.add, PolyA.sub,
          PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2, gpa_aH0, gpa_ns, gpa_z1, gpa_z2]; ring)
        (by dsimp only [r3pMul2, r3pSub, r3pSc2, r3pShift, r3pAdd, r3pMul1, PolyA.add, PolyA.sub,
          PolyA.sc, PolyA.shift, PolyA.mul1, PolyA.mul2, gpa_aH0, gpa_ns, gpa_z1, gpa_z2]; ring),
      r3pEval_mul2 _ _ _ _ _ _ _ _
        (by dsimp only [r3pSub, r3pSc2, r3pShift, r3pAdd, r3pMul1, PolyA.add, PolyA.sub, PolyA.sc,
          PolyA.shift, PolyA.mul1, PolyA.mul2, gpa_aH0, gpa_ns, gpa_z1, gpa_z2]; ring)
        (by dsimp only [r3pSub, r3pSc2, r3pShift, r3pAdd, r3pMul1, PolyA.add, PolyA.sub, PolyA.sc,
          PolyA.shift, PolyA.mul1, PolyA.mul2, gpa_aH0, gpa_ns, gpa_z1, gpa_z2]; ring)
        (by dsimp only [r3pSub, r3pSc2, r3pShift, r3pAdd, r3pMul1, PolyA.add, PolyA.sub, PolyA.sc,
          PolyA.shift, PolyA.mul1, PolyA.mul2, gpa_aH0, gpa_ns, gpa_z1, gpa_z2]; ring)
        (by dsimp only [r3pSub, r3pSc2, r3pShift, r3pAdd, r3pMul1, PolyA.add, PolyA.sub, PolyA.sc,
          PolyA.shift, PolyA.mul1, PolyA.mul2, gpa_aH0, gpa_ns, gpa_z1, gpa_z2]; ring),
      r3pEval_sub, r3pEval_sc2 _ _ _ _ _ rfl rfl rfl rfl,
      r3pEval_shift _ _
        (by dsimp only [gpa_ns, r3pAdd, r3pMul1, PolyA.add, PolyA.sc, PolyA.mul1, gpa_z1, gpa_z2]; ring)
        (by dsimp only [gpa_ns, r3pAdd, r3pMul1, PolyA.add, PolyA.sc, PolyA.mul1, gpa_z1, gpa_z2]; ring),
      ← haLam0_eq, ← haH0_eq, ← hns, ← h4aP0, r3Sc_mul]
    rfl
  have hrhs : rhs = r3pEval a (gpa_rhs r s δ) := by
    have hN1 : N1 = r3pEval a (gpa_N1 r s) :=
      Prod.ext (by dsimp only [N1, B1, B2, B3, B4, nu, r3pEval, PolyA.eval, gpa_N1]; ring)
               (by dsimp only [N1, B1, B2, B3, B4, nu, r3pEval, PolyA.eval, gpa_N1]; ring)
    have hN2 : N2 = r3pEval a (gpa_N2 r s) :=
      Prod.ext (by dsimp only [N2, r3pEval, PolyA.eval, gpa_N2]; ring)
               (by dsimp only [N2, r3pEval, PolyA.eval, gpa_N2]; ring)
    have hN3 : N3 = r3pEval a gpa_N3 :=
      Prod.ext (by dsimp only [N3, r3pEval, PolyA.eval, gpa_N3]; ring)
               (by dsimp only [N3, r3pEval, PolyA.eval, gpa_N3]; ring)
    dsimp only [rhs, gpa_rhs, gpa_rest]
    rw [r3pEval_add, r3pEval_sc,
      r3pEval_shift _ _
        (by dsimp only [r3pAdd, r3pSc, PolyA.add, PolyA.sc, gpa_N1, gpa_N2, gpa_N3]; ring)
        (by dsimp only [r3pAdd, r3pSc, PolyA.add, PolyA.sc, gpa_N1, gpa_N2, gpa_N3]; ring),
      r3pEval_add, r3pEval_add, r3pEval_sc, r3pEval_sc, r3pEval_sc,
      ← hrhs1, ← hN1, ← hN2, ← hN3, r3Sc_mul]
  rw [hlhs1, hquad, hrhs, ← r3pEval_sub]
  congr 1
  exact Prod.ext
    (PolyA.ext (geomP_sl0_0 r s δ) (geomP_sl0_1 r s δ) (geomP_sl0_2 r s δ) (geomP_sl0_3 r s δ)
      (geomP_sl0_4 r s δ) (geomP_sl0_5 r s δ) (geomP_sl0_6 r s δ) (geomP_sl0_7 r s δ))
    (PolyA.ext (geomP_sl1_0 r s δ) (geomP_sl1_1 r s δ) (geomP_sl1_2 r s δ) (geomP_sl1_3 r s δ)
      (geomP_sl1_4 r s δ) (geomP_sl1_5 r s δ) (geomP_sl1_6 r s δ) (geomP_sl1_7 r s δ))

private lemma geomP_N_poly (a r s δ t : ℝ) (ht : t ^ 2 = 3) :
    let B : ℝ := r ^ 2 + s ^ 2 + δ
    let B0 : ℝ := r ^ 2 + s ^ 2
    let aLam : ℝ := 6 * a + a ^ 2 + B + a * (r ^ 2 + s ^ 2 + 5 * r - t * s)
    let aLam0 : ℝ := 6 * a + a ^ 2 + B0 + a * (r ^ 2 + s ^ 2 + 5 * r - t * s)
    let aP0 : ℝ := 24 * a + 6 * (a ^ 2 + B + 2 * a * r) + a * B + a * (r ^ 2 + s ^ 2)
    let aP0_0 : ℝ := 24 * a + 6 * (a ^ 2 + B0 + 2 * a * r) + a * B0 + a * (r ^ 2 + s ^ 2)
    let aH0 : ℝ := 2 * aLam0 - 6 * a + 4 * a * (r ^ 2 + s ^ 2)
    let D1 : ℝ := a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r -
      t * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2))
    let D2 : ℝ := a * (a + 1) * (a + 2)
    let u1r : ℝ := 12 * a + 5 * a * r + t * a * s + 5 * B
    let u1i : ℝ := t * a * r - 5 * a * s - t * B
    let u10r : ℝ := 12 * a + 5 * a * r + t * a * s + 5 * B0
    let u10i : ℝ := t * a * r - 5 * a * s - t * B0
    let u2r : ℝ := 12 + 5 * a + 5 * r + t * s
    let u2i : ℝ := t * a + 5 * s - t * r
    let m12r : ℝ := 5 + 3 * r + t * s
    let m12i : ℝ := t + t * r - 3 * s
    let w11r : ℝ := 2 * aLam + 2 * a * (a + B) + a * (m12r * r - m12i * s)
    let w11i : ℝ := a * (m12r * s + m12i * r)
    let w12r : ℝ := 2 * (a + B) * r + m12r * B
    let w12i : ℝ := -2 * (a + B) * s + m12i * B
    let w21r : ℝ := m12r * a + 2 * (1 + a) * r
    let w21i : ℝ := -m12i * a + 2 * (1 + a) * s
    let w22r : ℝ := 2 * aLam + a * (m12r * r - m12i * s) + 2 * (1 + a) * B
    let w22i : ℝ := a * (-m12r * s - m12i * r)
    let q1r : ℝ := (w22r * u1r - w22i * u1i) - a * (w12r * u2r - w12i * u2i)
    let q1i : ℝ := (w22r * u1i + w22i * u1r) - a * (w12r * u2i + w12i * u2r)
    let q2r : ℝ := -(w21r * u1r - w21i * u1i) + (w11r * u2r - w11i * u2i)
    let q2i : ℝ := -(w21r * u1i + w21i * u1r) + (w11r * u2i + w11i * u2r)
    let quad : ℝ :=
      a * ((u1r * (a * q1r + a * (r * q2r + s * q2i)) + u1i * (a * q1i + a * (r * q2i - s * q2r))) +
           (u2r * (a * (r * q1r - s * q1i) + a * B * q2r) + u2i * (a * (r * q1i + s * q1r) + a * B * q2i)))
    let nu : ℝ := r ^ 2 + s ^ 2
    let Y : ℝ := t * s
    let B1 := nu * (240 + 168 * r - 72 * Y + 54 * nu)
    let B2 := 432 + 624 * r - 240 * Y + 492 * r ^ 2 + 108 * Y ^ 2 - 168 * r * Y +
      (156 * r - 84 * Y) * nu + 38 * nu ^ 2
    let B3 := 168 + 72 * r - 168 * Y + 54 * r ^ 2 + 46 * Y ^ 2 - 84 * r * Y +
      (20 * r - 24 * Y) * nu + 6 * nu ^ 2
    let B4 := 60 + 24 * r - 24 * Y + 14 * nu
    let N1 : ℝ := 36 * nu ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5
    let N2 : ℝ := 36 * (r ^ 2 + s ^ 2) +
      a * (120 + 84 * r - 36 * t * s + 36 * (r ^ 2 + s ^ 2)) +
      a ^ 2 * (60 + 24 * r - 24 * t * s + 16 * (r ^ 2 + s ^ 2)) +
      a ^ 3 * (16 + 2 * (r ^ 2 + s ^ 2)) + 2 * a ^ 4
    let N3 : ℝ := (a + 2) * (a ^ 2 + 6)
    8 * aP0 * (a * aLam0 * aH0 + δ * D1 + δ ^ 2 * D2) - quad =
      2 * a * aLam0 * (4 * aP0_0 * aH0 -
        a * ((u10r + r * u2r + s * u2i) ^ 2 + (u10i + r * u2i - s * u2r) ^ 2)) +
      8 * a * (δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3) := by
  intro B B0 aLam aLam0 aP0 aP0_0 aH0 D1 D2 u1r u1i u10r u10i u2r u2i m12r m12i
    w11r w11i w12r w12i w21r w21i w22r w22i q1r q1i q2r q2i quad nu Y B1 B2 B3 B4 N1 N2 N3
  let pLam : ℝ × ℝ := (6 * a + a ^ 2 + B + a * (r ^ 2 + s ^ 2 + 5 * r), -a * s)
  let pLam0 : ℝ × ℝ := (6 * a + a ^ 2 + B0 + a * (r ^ 2 + s ^ 2 + 5 * r), -a * s)
  let pH0 : ℝ × ℝ := (2 * pLam0.1 - 6 * a + 4 * a * (r ^ 2 + s ^ 2), 2 * pLam0.2)
  let pD1 : ℝ × ℝ := (a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r +
    a * (18 + 10 * a + 3 * a ^ 2)), -a * a * (4 + 3 * a) * s)
  let pu1r : ℝ × ℝ := (12 * a + 5 * a * r + 5 * B, a * s)
  let pu1i : ℝ × ℝ := (-5 * a * s, a * r - B)
  let pu10r : ℝ × ℝ := (12 * a + 5 * a * r + 5 * B0, a * s)
  let pu10i : ℝ × ℝ := (-5 * a * s, a * r - B0)
  let pu2r : ℝ × ℝ := (12 + 5 * a + 5 * r, s)
  let pu2i : ℝ × ℝ := (5 * s, a - r)
  let pm12r : ℝ × ℝ := (5 + 3 * r, s)
  let pm12i : ℝ × ℝ := (-3 * s, 1 + r)
  let pw11r : ℝ × ℝ := (2 * pLam.1 + 2 * a * (a + B) + a * (pm12r.1 * r - pm12i.1 * s),
    2 * pLam.2 + a * (pm12r.2 * r - pm12i.2 * s))
  let pw11i : ℝ × ℝ := (a * (pm12r.1 * s + pm12i.1 * r), a * (pm12r.2 * s + pm12i.2 * r))
  let pw12r : ℝ × ℝ := (2 * (a + B) * r + pm12r.1 * B, pm12r.2 * B)
  let pw12i : ℝ × ℝ := (-2 * (a + B) * s + pm12i.1 * B, pm12i.2 * B)
  let pw21r : ℝ × ℝ := (pm12r.1 * a + 2 * (1 + a) * r, pm12r.2 * a)
  let pw21i : ℝ × ℝ := (-pm12i.1 * a + 2 * (1 + a) * s, -pm12i.2 * a)
  let pw22r : ℝ × ℝ := (2 * pLam.1 + a * (pm12r.1 * r - pm12i.1 * s) + 2 * (1 + a) * B,
    2 * pLam.2 + a * (pm12r.2 * r - pm12i.2 * s))
  let pw22i : ℝ × ℝ := (a * (-pm12r.1 * s - pm12i.1 * r), a * (-pm12r.2 * s - pm12i.2 * r))
  let pq1r : ℝ × ℝ := gp_q1r a r s δ
  let pq1i : ℝ × ℝ := gp_q1i a r s δ
  let pq2r : ℝ × ℝ := gp_q2r a r s δ
  let pq2i : ℝ × ℝ := gp_q2i a r s δ
  have hu1r : u1r = r3Val t pu1r := by dsimp only [u1r, pu1r, r3Val]; ring
  have hu1i : u1i = r3Val t pu1i := by dsimp only [u1i, pu1i, r3Val]; ring
  have hu10r : u10r = r3Val t pu10r := by dsimp only [u10r, pu10r, r3Val]; ring
  have hu10i : u10i = r3Val t pu10i := by dsimp only [u10i, pu10i, r3Val]; ring
  have hu2r : u2r = r3Val t pu2r := by dsimp only [u2r, pu2r, r3Val]; ring
  have hu2i : u2i = r3Val t pu2i := by dsimp only [u2i, pu2i, r3Val]; ring
  have hw11r : w11r = r3Val t pw11r := by dsimp only [w11r, pw11r, pLam, pm12r, pm12i, aLam, m12r, m12i, r3Val]; ring
  have hw11i : w11i = r3Val t pw11i := by dsimp only [w11i, pw11i, pm12r, pm12i, m12r, m12i, r3Val]; ring
  have hw12r : w12r = r3Val t pw12r := by dsimp only [w12r, pw12r, pm12r, m12r, r3Val]; ring
  have hw12i : w12i = r3Val t pw12i := by dsimp only [w12i, pw12i, pm12i, m12i, r3Val]; ring
  have hw21r : w21r = r3Val t pw21r := by dsimp only [w21r, pw21r, pm12r, m12r, r3Val]; ring
  have hw21i : w21i = r3Val t pw21i := by dsimp only [w21i, pw21i, pm12i, m12i, r3Val]; ring
  have hw22r : w22r = r3Val t pw22r := by dsimp only [w22r, pw22r, pLam, pm12r, pm12i, aLam, m12r, m12i, r3Val]; ring
  have hw22i : w22i = r3Val t pw22i := by dsimp only [w22i, pw22i, pm12r, pm12i, m12r, m12i, r3Val]; ring
  have hq1r : q1r = r3Val t pq1r := by
    have h1 : q1r = r3Val t (r3Sub (r3Sub (r3Mul pw22r pu1r) (r3Mul pw22i pu1i))
        (r3Sc a (r3Sub (r3Mul pw12r pu2r) (r3Mul pw12i pu2i)))) := by
      simp only [r3Val_sub, r3Val_sc, r3Val_mul ht, ← hw22r, ← hw22i, ← hw12r, ← hw12i, ← hu1r, ← hu1i, ← hu2r, ← hu2i]
      rfl
    rw [h1]; congr 1; apply Prod.ext <;>
    · dsimp only [r3Sub, r3Mul, r3Sc, pw22r, pw22i, pw12r, pw12i, pm12r, pm12i, pLam, pu1r, pu1i, pu2r, pu2i, pq1r, gp_q1r, B]; ring
  have hq1i : q1i = r3Val t pq1i := by
    have h1 : q1i = r3Val t (r3Sub (r3Add (r3Mul pw22r pu1i) (r3Mul pw22i pu1r))
        (r3Sc a (r3Add (r3Mul pw12r pu2i) (r3Mul pw12i pu2r)))) := by
      simp only [r3Val_add, r3Val_sub, r3Val_sc, r3Val_mul ht, ← hw22r, ← hw22i, ← hw12r, ← hw12i, ← hu1r, ← hu1i, ← hu2r, ← hu2i]
      rfl
    rw [h1]; congr 1; apply Prod.ext <;>
    · dsimp only [r3Add, r3Sub, r3Mul, r3Sc, pw22r, pw22i, pw12r, pw12i, pm12r, pm12i, pLam, pu1r, pu1i, pu2r, pu2i, pq1i, gp_q1i, B]; ring
  have hq2r : q2r = r3Val t pq2r := by
    have h1 : q2r = r3Val t (r3Sub (r3Sub (r3Mul pw11r pu2r) (r3Mul pw11i pu2i))
        (r3Sub (r3Mul pw21r pu1r) (r3Mul pw21i pu1i))) := by
      simp only [r3Val_sub, r3Val_mul ht, ← hw21r, ← hw21i, ← hw11r, ← hw11i, ← hu1r, ← hu1i, ← hu2r, ← hu2i]
      dsimp only [q2r]; ring
    rw [h1]; congr 1; apply Prod.ext <;>
    · dsimp only [r3Sub, r3Mul, pw21r, pw21i, pw11r, pw11i, pm12r, pm12i, pLam, pu1r, pu1i, pu2r, pu2i, pq2r, gp_q2r, B]; ring
  have hq2i : q2i = r3Val t pq2i := by
    have h1 : q2i = r3Val t (r3Sub (r3Add (r3Mul pw11r pu2i) (r3Mul pw11i pu2r))
        (r3Add (r3Mul pw21r pu1i) (r3Mul pw21i pu1r))) := by
      simp only [r3Val_add, r3Val_sub, r3Val_mul ht, ← hw21r, ← hw21i, ← hw11r, ← hw11i, ← hu1r, ← hu1i, ← hu2r, ← hu2i]
      dsimp only [q2i]; ring
    rw [h1]; congr 1; apply Prod.ext <;>
    · dsimp only [r3Add, r3Sub, r3Mul, pw21r, pw21i, pw11r, pw11i, pm12r, pm12i, pLam, pu1r, pu1i, pu2r, pu2i, pq2i, gp_q2i, B]; ring
  let pt1 := r3Add (r3Sc a pq1r) (r3Sc a (r3Add (r3Sc r pq2r) (r3Sc s pq2i)))
  let pt2 := r3Add (r3Sc a pq1i) (r3Sc a (r3Sub (r3Sc r pq2i) (r3Sc s pq2r)))
  let pt3 := r3Add (r3Sc a (r3Sub (r3Sc r pq1r) (r3Sc s pq1i))) (r3Sc (a * B) pq2r)
  let pt4 := r3Add (r3Sc a (r3Add (r3Sc r pq1i) (r3Sc s pq1r))) (r3Sc (a * B) pq2i)
  let pquad := r3Sc a (r3Add (r3Add (r3Mul pu1r pt1) (r3Mul pu1i pt2)) (r3Add (r3Mul pu2r pt3) (r3Mul pu2i pt4)))
  let plhs1 := r3Sc (8 * aP0) (r3Add (r3Add (r3Sc a (r3Mul pLam0 pH0)) (r3Sc δ pD1)) (δ ^ 2 * D2, 0))
  let pz1 := r3Add pu10r (r3Add (r3Sc r pu2r) (r3Sc s pu2i))
  let pz2 := r3Add pu10i (r3Sub (r3Sc r pu2i) (r3Sc s pu2r))
  let pns := r3Add (r3Mul pz1 pz1) (r3Mul pz2 pz2)
  let prhs1 := r3Sc (2 * a) (r3Mul pLam0 (r3Sub (4 * aP0_0 * pH0.1, 4 * aP0_0 * pH0.2) (r3Sc a pns)))
  let pB1 : ℝ × ℝ := (nu * (240 + 168 * r + 54 * nu), nu * (-72 * s))
  let pB2 : ℝ × ℝ := (432 + 624 * r + 492 * r ^ 2 + 324 * s ^ 2 + 156 * r * nu + 38 * nu ^ 2,
    -240 * s - 168 * r * s - 84 * s * nu)
  let pB3 : ℝ × ℝ := (168 + 72 * r + 54 * r ^ 2 + 138 * s ^ 2 + 20 * r * nu + 6 * nu ^ 2,
    -168 * s - 84 * r * s - 24 * s * nu)
  let pB4 : ℝ × ℝ := (60 + 24 * r + 14 * nu, -24 * s)
  let pN1 : ℝ × ℝ := (36 * nu ^ 2 + a * pB1.1 + a ^ 2 * pB2.1 + a ^ 3 * pB3.1 + a ^ 4 * pB4.1 + 6 * a ^ 5,
    a * pB1.2 + a ^ 2 * pB2.2 + a ^ 3 * pB3.2 + a ^ 4 * pB4.2)
  let pN2 : ℝ × ℝ := (36 * (r ^ 2 + s ^ 2) +
    a * (120 + 84 * r + 36 * (r ^ 2 + s ^ 2)) +
    a ^ 2 * (60 + 24 * r + 16 * (r ^ 2 + s ^ 2)) +
    a ^ 3 * (16 + 2 * (r ^ 2 + s ^ 2)) + 2 * a ^ 4, -36 * a * s - 24 * a ^ 2 * s)
  let pN3 : ℝ × ℝ := ((a + 2) * (a ^ 2 + 6), 0)
  let prhs := r3Add prhs1 (r3Sc (8 * a) (r3Add (r3Sc δ pN1) (r3Add (r3Sc (δ ^ 2) pN2) (r3Sc (δ ^ 3) pN3))))
  have haLam0 : aLam0 = r3Val t pLam0 := by dsimp only [aLam0, pLam0, r3Val]; ring
  have haH0 : aH0 = r3Val t pH0 := by dsimp only [aH0, pH0, aLam0, pLam0, r3Val]; ring
  have hD1 : D1 = r3Val t pD1 := by dsimp only [D1, pD1, r3Val]; ring
  have hN1 : N1 = r3Val t pN1 := by
    dsimp only [N1, B1, B2, B3, B4, Y, pN1, pB1, pB2, pB3, pB4, r3Val]
    linear_combination (108 * a ^ 2 * s ^ 2 + 46 * a ^ 3 * s ^ 2) * ht
  have hN2 : N2 = r3Val t pN2 := by dsimp only [N2, pN2, r3Val]; ring
  have hN3 : N3 = r3Val t pN3 := by dsimp only [N3, pN3, r3Val]; ring
  have hLHS : 8 * aP0 * (a * aLam0 * aH0 + δ * D1 + δ ^ 2 * D2) - quad = r3Val t (r3Sub plhs1 pquad) := by
    dsimp only [plhs1, pquad, pt1, pt2, pt3, pt4, quad]
    simp only [r3Val_sub, r3Val_add, r3Val_sc, r3Val_mul ht, ← haLam0, ← haH0, ← hD1,
      ← hu1r, ← hu1i, ← hu2r, ← hu2i, ← hq1r, ← hq1i, ← hq2r, ← hq2i]
    dsimp only [r3Val]; ring
  have hRHS : 2 * a * aLam0 * (4 * aP0_0 * aH0 -
        a * ((u10r + r * u2r + s * u2i) ^ 2 + (u10i + r * u2i - s * u2r) ^ 2)) +
      8 * a * (δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3) = r3Val t prhs := by
    dsimp only [prhs, prhs1, pns, pz1, pz2]
    have h4H : r3Val t (4 * aP0_0 * pH0.1, 4 * aP0_0 * pH0.2) = 4 * aP0_0 * aH0 := by
      rw [haH0]; dsimp only [r3Val]; ring
    simp only [r3Val_add, r3Val_sub, r3Val_sc, r3Val_mul ht, h4H, ← haLam0, ← hu10r, ← hu10i,
      ← hu2r, ← hu2i, ← hN1, ← hN2, ← hN3]
    ring
  rw [hLHS, hRHS]
  congr 1
  exact geomP_N_poly_pair a r s δ

private lemma geomP_N_exp (a r s δ : ℝ) (ha : a ≠ 0) :
    let b : ℝ := (r ^ 2 + s ^ 2 + δ) / a
    let b0 : ℝ := (r ^ 2 + s ^ 2) / a
    let g : ℂ := ⟨r, -s⟩
    let w := omegaA4
    let w2 := omegaA4 ^ 2
    let lam : ℝ := 6 + a + b + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
    let P0 : ℝ := 24 + 6 * (a + b + 2 * r) + a * b + r ^ 2 + s ^ 2
    let l1 : ℂ := 6 + (2 - w) * g + (2 - w2) * (b : ℂ)
    let l2 : ℂ := 6 + (2 - w) * (a : ℂ) + (2 - w2) * star g
    let M11 : ℂ := (1 + b : ℝ)
    let M12 : ℂ := 2 - w + (1 - w) * g
    let M21 : ℂ := 2 - w2 + (1 - w2) * star g
    let M22 : ℂ := (1 + a : ℝ)
    let Th11 : ℂ := (lam : ℂ) + M11 * (a : ℂ) + M12 * star g
    let Th12 : ℂ := M11 * g + M12 * (b : ℂ)
    let Th21 : ℂ := M21 * (a : ℂ) + M22 * star g
    let Th22 : ℂ := (lam : ℂ) + M21 * g + M22 * (b : ℂ)
    let adjG_l1 : ℂ := (a : ℂ) * (Th22 * l1 - Th12 * l2) + g * (-Th21 * l1 + Th11 * l2)
    let adjG_l2 : ℂ := star g * (Th22 * l1 - Th12 * l2) + (b : ℂ) * (-Th21 * l1 + Th11 * l2)
    let lam0 : ℝ := 6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
    let H0 : ℝ := 2 * lam0 - 6 + 4 * (r ^ 2 + s ^ 2)
    let P0_0 : ℝ := 24 + 6 * (a + b0 + 2 * r) + a * b0 + r ^ 2 + s ^ 2
    let l1_0 : ℂ := 6 + (2 - w) * g + (2 - w2) * (b0 : ℂ)
    let D0 : ℝ := a ^ 3 * lam0 * H0
    let D1 : ℝ := a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r -
      Real.sqrt 3 * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2))
    let D2 : ℝ := a * (a + 1) * (a + 2)
    let X := r
    let Y := Real.sqrt 3 * s
    let nu := X ^ 2 + Y ^ 2 / 3
    let B1 := nu * (240 + 168 * X - 72 * Y + 54 * nu)
    let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y +
      (156 * X - 84 * Y) * nu + 38 * nu ^ 2
    let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y +
      (20 * X - 24 * Y) * nu + 6 * nu ^ 2
    let B4 := 60 + 24 * X - 24 * Y + 14 * nu
    let N1 : ℝ := 36 * nu ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5
    let N2 : ℝ := 36 * (r ^ 2 + s ^ 2) +
      a * (120 + 84 * r - 36 * Real.sqrt 3 * s + 36 * (r ^ 2 + s ^ 2)) +
      a ^ 2 * (60 + 24 * r - 24 * Real.sqrt 3 * s + 16 * (r ^ 2 + s ^ 2)) +
      a ^ 3 * (16 + 2 * (r ^ 2 + s ^ 2)) + 2 * a ^ 4
    let N3 : ℝ := (a + 2) * (a ^ 2 + 6)
    P0 * (D0 + δ * D1 + δ ^ 2 * D2) - a ^ 3 * (star l1 * adjG_l1 + star l2 * adjG_l2).re =
      a ^ 2 * lam0 * (a * P0_0 * H0 - Complex.normSq ((a : ℂ) * l1_0 + g * l2)) +
        δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3 := by
  intro b b0 g w w2 lam P0 l1 l2 M11 M12 M21 M22 Th11 Th12 Th21 Th22 adjG_l1 adjG_l2
    lam0 H0 P0_0 l1_0 D0 D1 D2 X Y nu B1 B2 B3 B4 N1 N2 N3
  have hre2 : (2 : ℂ).re = 2 := rfl
  have him2 : (2 : ℂ).im = 0 := rfl
  have hre6 : (6 : ℂ).re = 6 := rfl
  have him6 : (6 : ℂ).im = 0 := rfl
  have hnu : nu = r ^ 2 + s ^ 2 := by dsimp only [nu, X, Y]; rw [mul_pow, sq_sqrt3]; ring
  have hl1_re : l1.re = 6 + 5 / 2 * r + Real.sqrt 3 / 2 * s + 5 / 2 * b := by
    dsimp only [l1, w, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, hre2, him2, hre6]; ring
  have hl1_im : l1.im = Real.sqrt 3 / 2 * r - 5 / 2 * s - Real.sqrt 3 / 2 * b := by
    dsimp only [l1, w, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, hre2, him2, him6]; ring
  have hl1_0_re : l1_0.re = 6 + 5 / 2 * r + Real.sqrt 3 / 2 * s + 5 / 2 * b0 := by
    dsimp only [l1_0, w, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, hre2, him2, hre6]; ring
  have hl1_0_im : l1_0.im = Real.sqrt 3 / 2 * r - 5 / 2 * s - Real.sqrt 3 / 2 * b0 := by
    dsimp only [l1_0, w, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, hre2, him2, him6]; ring
  have hl2_re : l2.re = 6 + 5 / 2 * a + 5 / 2 * r + Real.sqrt 3 / 2 * s := by
    dsimp only [l2, w, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hre2, him2, hre6]; ring
  have hl2_im : l2.im = Real.sqrt 3 / 2 * a + 5 / 2 * s - Real.sqrt 3 / 2 * r := by
    dsimp only [l2, w, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hre2, him2, him6]; ring
  have hM12_re : M12.re = 5 / 2 + 3 / 2 * r + Real.sqrt 3 / 2 * s := by
    dsimp only [M12, w, g]
    simp only [omegaA4, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.one_re, Complex.one_im, hre2]; ring
  have hM12_im : M12.im = Real.sqrt 3 / 2 + Real.sqrt 3 / 2 * r - 3 / 2 * s := by
    dsimp only [M12, w, g]
    simp only [omegaA4, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.one_re, Complex.one_im, him2]; ring
  have hM21_re : M21.re = 5 / 2 + 3 / 2 * r + Real.sqrt 3 / 2 * s := by
    dsimp only [M21, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, hre2]; ring
  have hM21_im : M21.im = -(Real.sqrt 3 / 2 + Real.sqrt 3 / 2 * r - 3 / 2 * s) := by
    dsimp only [M21, w2, g]; rw [omegaA4_sq]
    simp only [omegaA4, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, him2]; ring
  have hgre : g.re = r := rfl
  have hgim : g.im = -s := rfl
  have h8a_ne : (8 : ℝ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  apply mul_left_cancel₀ h8a_ne
  have hpoly := geomP_N_poly a r s δ (Real.sqrt 3) sq_sqrt3
  -- Rewrite both sides to match `hpoly` using only local algebraic identities (zero giant `field_simp`)
  have hab : a * b = r ^ 2 + s ^ 2 + δ := by dsimp only [b]; field_simp [ha]
  have hab0 : a * b0 = r ^ 2 + s ^ 2 := by dsimp only [b0]; field_simp [ha]
  have hLHS1 : 8 * a * (P0 * (D0 + δ * D1 + δ ^ 2 * D2)) =
      8 * (24 * a + 6 * (a ^ 2 + (r ^ 2 + s ^ 2 + δ) + 2 * a * r) + a * (r ^ 2 + s ^ 2 + δ) + a * (r ^ 2 + s ^ 2)) *
        (a * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) *
          (2 * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) -
            6 * a + 4 * a * (r ^ 2 + s ^ 2)) + δ * D1 + δ ^ 2 * D2) := by
    dsimp only [P0, D0, H0, lam0]
    linear_combination
      8 * (6 + a) * (a ^ 3 * (6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) *
        (2 * (6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) - 6 + 4 * (r ^ 2 + s ^ 2)) +
        δ * D1 + δ ^ 2 * D2) * hab +
      8 * (24 * a + 6 * (a ^ 2 + (r ^ 2 + s ^ 2 + δ) + 2 * a * r) + a * (r ^ 2 + s ^ 2 + δ) + a * (r ^ 2 + s ^ 2)) *
        (a * (a * (2 * (6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) - 6 + 4 * (r ^ 2 + s ^ 2)) +
          2 * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)))) * hab0
  have hRHS1 :
      8 * a * (a ^ 2 * lam0 * (a * P0_0 * H0 - Complex.normSq ((a : ℂ) * l1_0 + g * l2))) =
        2 * a * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) *
          (4 * (24 * a + 6 * (a ^ 2 + (r ^ 2 + s ^ 2) + 2 * a * r) + a * (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2)) *
            (2 * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) -
              6 * a + 4 * a * (r ^ 2 + s ^ 2)) -
           a * ((12 * a + 5 * a * r + Real.sqrt 3 * a * s + 5 * (r ^ 2 + s ^ 2) +
                 r * (12 + 5 * a + 5 * r + Real.sqrt 3 * s) + s * (Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r)) ^ 2 +
                (Real.sqrt 3 * a * r - 5 * a * s - Real.sqrt 3 * (r ^ 2 + s ^ 2) +
                 r * (Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r) - s * (12 + 5 * a + 5 * r + Real.sqrt 3 * s)) ^ 2)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hl1_0_re, hl1_0_im, hl2_re, hl2_im, hgre, hgim]
    dsimp only [P0_0, H0, lam0]
    have hb0_re : 2 * a * (6 + 5 / 2 * r + Real.sqrt 3 / 2 * s + 5 / 2 * b0) =
        12 * a + 5 * a * r + Real.sqrt 3 * a * s + 5 * (r ^ 2 + s ^ 2) := by linear_combination 5 * hab0
    have hb0_im : 2 * a * (Real.sqrt 3 / 2 * r - 5 / 2 * s - Real.sqrt 3 / 2 * b0) =
        Real.sqrt 3 * a * r - 5 * a * s - Real.sqrt 3 * (r ^ 2 + s ^ 2) := by linear_combination -Real.sqrt 3 * hab0
    have hlam0_a : a * (6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) =
        6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) := by linear_combination hab0
    have hP0_0_a : a * (24 + 6 * (a + b0 + 2 * r) + a * b0 + r ^ 2 + s ^ 2) =
        24 * a + 6 * (a ^ 2 + (r ^ 2 + s ^ 2) + 2 * a * r) + a * (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2) := by
      linear_combination (6 + a) * hab0
    linear_combination
      2 * a * (a * (24 + 6 * (a + b0 + 2 * r) + a * b0 + r ^ 2 + s ^ 2) *
        (2 * a * (6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) - 6 * a + 4 * a * (r ^ 2 + s ^ 2)) * 4 -
        a * ((2 * a * (6 + 5 / 2 * r + Real.sqrt 3 / 2 * s + 5 / 2 * b0) +
          r * (12 + 5 * a + 5 * r + Real.sqrt 3 * s) + s * (Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r)) ^ 2 +
          (2 * a * (Real.sqrt 3 / 2 * r - 5 / 2 * s - Real.sqrt 3 / 2 * b0) +
          r * (Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r) - s * (12 + 5 * a + 5 * r + Real.sqrt 3 * s)) ^ 2)) * hlam0_a +
      8 * a * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) *
        (2 * a * (6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s) - 6 * a + 4 * a * (r ^ 2 + s ^ 2)) * hP0_0_a +
      16 * a * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) *
        (24 * a + 6 * (a ^ 2 + (r ^ 2 + s ^ 2) + 2 * a * r) + a * (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2)) * hlam0_a -
      2 * a ^ 2 * (6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)) *
        ((2 * a * (6 + 5 / 2 * r + Real.sqrt 3 / 2 * s + 5 / 2 * b0) +
          (12 * a + 5 * a * r + Real.sqrt 3 * a * s + 5 * (r ^ 2 + s ^ 2)) +
          2 * r * (12 + 5 * a + 5 * r + Real.sqrt 3 * s) + 2 * s * (Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r)) * hb0_re +
         (2 * a * (Real.sqrt 3 / 2 * r - 5 / 2 * s - Real.sqrt 3 / 2 * b0) +
          (Real.sqrt 3 * a * r - 5 * a * s - Real.sqrt 3 * (r ^ 2 + s ^ 2)) +
          2 * r * (Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r) - 2 * s * (12 + 5 * a + 5 * r + Real.sqrt 3 * s)) * hb0_im)
  let B_p : ℝ := r ^ 2 + s ^ 2 + δ
  let aLam_p : ℝ := 6 * a + a ^ 2 + B_p + a * (r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s)
  let u1r_p : ℝ := 12 * a + 5 * a * r + Real.sqrt 3 * a * s + 5 * B_p
  let u1i_p : ℝ := Real.sqrt 3 * a * r - 5 * a * s - Real.sqrt 3 * B_p
  let u2r_p : ℝ := 12 + 5 * a + 5 * r + Real.sqrt 3 * s
  let u2i_p : ℝ := Real.sqrt 3 * a + 5 * s - Real.sqrt 3 * r
  let m12r_p : ℝ := 5 + 3 * r + Real.sqrt 3 * s
  let m12i_p : ℝ := Real.sqrt 3 + Real.sqrt 3 * r - 3 * s
  let w11r_p : ℝ := 2 * aLam_p + 2 * a * (a + B_p) + a * (m12r_p * r - m12i_p * s)
  let w11i_p : ℝ := a * (m12r_p * s + m12i_p * r)
  let w12r_p : ℝ := 2 * (a + B_p) * r + m12r_p * B_p
  let w12i_p : ℝ := -2 * (a + B_p) * s + m12i_p * B_p
  let w21r_p : ℝ := m12r_p * a + 2 * (1 + a) * r
  let w21i_p : ℝ := -m12i_p * a + 2 * (1 + a) * s
  let w22r_p : ℝ := 2 * aLam_p + a * (m12r_p * r - m12i_p * s) + 2 * (1 + a) * B_p
  let w22i_p : ℝ := a * (-m12r_p * s - m12i_p * r)
  let q1r_p : ℝ := (w22r_p * u1r_p - w22i_p * u1i_p) - a * (w12r_p * u2r_p - w12i_p * u2i_p)
  let q1i_p : ℝ := (w22r_p * u1i_p + w22i_p * u1r_p) - a * (w12r_p * u2i_p + w12i_p * u2r_p)
  let q2r_p : ℝ := -(w21r_p * u1r_p - w21i_p * u1i_p) + (w11r_p * u2r_p - w11i_p * u2i_p)
  let q2i_p : ℝ := -(w21r_p * u1i_p + w21i_p * u1r_p) + (w11r_p * u2i_p + w11i_p * u2r_p)
  have hLHS2 :
      8 * a * (a ^ 3 * (star l1 * adjG_l1 + star l2 * adjG_l2).re) =
        a * ((u1r_p * (a * q1r_p + a * (r * q2r_p + s * q2i_p)) + u1i_p * (a * q1i_p + a * (r * q2i_p - s * q2r_p))) +
             (u2r_p * (a * (r * q1r_p - s * q1i_p) + a * B_p * q2r_p) + u2i_p * (a * (r * q1i_p + s * q1r_p) + a * B_p * q2i_p))) := by
    have hu1r : 2 * a * l1.re = u1r_p := by rw [hl1_re]; dsimp only [u1r_p, B_p]; linear_combination 5 * hab
    have hu1i : 2 * a * l1.im = u1i_p := by rw [hl1_im]; dsimp only [u1i_p, B_p]; linear_combination -Real.sqrt 3 * hab
    have hu2r : 2 * l2.re = u2r_p := by rw [hl2_re]; dsimp only [u2r_p]; ring
    have hu2i : 2 * l2.im = u2i_p := by rw [hl2_im]; dsimp only [u2i_p]; ring
    have hw11r : 2 * a * Th11.re = w11r_p := by
      dsimp only [Th11, M11, lam, w11r_p, aLam_p, m12r_p, m12i_p, B_p]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hM12_re, hM12_im, hgre, hgim]
      linear_combination (2 + 2 * a) * hab
    have hw11i : 2 * a * Th11.im = w11i_p := by
      dsimp only [Th11, M11, w11i_p, m12r_p, m12i_p]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hM12_re, hM12_im, hgre, hgim]; ring
    have hw12r : 2 * a * Th12.re = w12r_p := by
      dsimp only [Th12, M11, w12r_p, m12r_p, B_p]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hM12_re, hM12_im, hgre, hgim]
      linear_combination (2 * r + (5 + 3 * r + Real.sqrt 3 * s)) * hab
    have hw12i : 2 * a * Th12.im = w12i_p := by
      dsimp only [Th12, M11, w12i_p, m12i_p, B_p]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hM12_re, hM12_im, hgre, hgim]
      linear_combination (-2 * s + (Real.sqrt 3 + Real.sqrt 3 * r - 3 * s)) * hab
    have hw21r : 2 * Th21.re = w21r_p := by
      dsimp only [Th21, M22, w21r_p, m12r_p]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hM21_re, hM21_im, hgre, hgim]; ring
    have hw21i : 2 * Th21.im = w21i_p := by
      dsimp only [Th21, M22, w21i_p, m12i_p]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hM21_re, hM21_im, hgre, hgim]; ring
    have hw22r : 2 * a * Th22.re = w22r_p := by
      dsimp only [Th22, M22, lam, w22r_p, aLam_p, m12r_p, m12i_p, B_p]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hM21_re, hM21_im, hgre, hgim]
      linear_combination (2 + 2 * (1 + a)) * hab
    have hw22i : 2 * a * Th22.im = w22i_p := by
      dsimp only [Th22, M22, w22i_p, m12r_p, m12i_p]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hM21_re, hM21_im, hgre, hgim]; ring
    obtain ⟨Q1, hQ1⟩ : ∃ Q1 : ℂ, Q1 = Th22 * l1 - Th12 * l2 := ⟨_, rfl⟩
    obtain ⟨Q2, hQ2⟩ : ∃ Q2 : ℂ, Q2 = -Th21 * l1 + Th11 * l2 := ⟨_, rfl⟩
    have hq1r : 4 * a ^ 2 * Q1.re = q1r_p := by
      rw [hQ1]; dsimp only [q1r_p]
      simp only [Complex.sub_re, Complex.mul_re]
      rw [← hu1r, ← hu1i, ← hu2r, ← hu2i, ← hw22r, ← hw22i, ← hw12r, ← hw12i]; ring
    have hq1i : 4 * a ^ 2 * Q1.im = q1i_p := by
      rw [hQ1]; dsimp only [q1i_p]
      simp only [Complex.sub_im, Complex.mul_im]
      rw [← hu1r, ← hu1i, ← hu2r, ← hu2i, ← hw22r, ← hw22i, ← hw12r, ← hw12i]; ring
    have hq2r : 4 * a * Q2.re = q2r_p := by
      rw [hQ2]; dsimp only [q2r_p]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im]
      rw [← hu1r, ← hu1i, ← hu2r, ← hu2i, ← hw21r, ← hw21i, ← hw11r, ← hw11i]; ring
    have hq2i : 4 * a * Q2.im = q2i_p := by
      rw [hQ2]; dsimp only [q2i_p]
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im]
      rw [← hu1r, ← hu1i, ← hu2r, ← hu2i, ← hw21r, ← hw21i, ← hw11r, ← hw11i]; ring
    have hadj1 : adjG_l1 = (a : ℂ) * Q1 + g * Q2 := by dsimp only [adjG_l1]; rw [hQ1, hQ2]
    have hadj2 : adjG_l2 = star g * Q1 + (b : ℂ) * Q2 := by dsimp only [adjG_l2]; rw [hQ1, hQ2]
    rw [hadj1, hadj2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hgre, hgim]
    rw [← hu1r, ← hu1i, ← hu2r, ← hu2i, ← hq1r, ← hq1i, ← hq2r, ← hq2i]
    dsimp only [B_p]; rw [← hab]; ring
  have hRHS_split :
      8 * a * (a ^ 2 * lam0 * (a * P0_0 * H0 - Complex.normSq ((a : ℂ) * l1_0 + g * l2)) +
        δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3) =
      8 * a * (a ^ 2 * lam0 * (a * P0_0 * H0 - Complex.normSq ((a : ℂ) * l1_0 + g * l2))) +
        8 * a * (δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3) := by ring
  rw [mul_sub, hLHS1, hLHS2, hRHS_split, hRHS1]
  have hN1_eq : N1 =
      let nu' := r ^ 2 + s ^ 2
      let Y' := Real.sqrt 3 * s
      let B1' := nu' * (240 + 168 * r - 72 * Y' + 54 * nu')
      let B2' := 432 + 624 * r - 240 * Y' + 492 * r ^ 2 + 108 * Y' ^ 2 - 168 * r * Y' +
        (156 * r - 84 * Y') * nu' + 38 * nu' ^ 2
      let B3' := 168 + 72 * r - 168 * Y' + 54 * r ^ 2 + 46 * Y' ^ 2 - 84 * r * Y' +
        (20 * r - 24 * Y') * nu' + 6 * nu' ^ 2
      let B4' := 60 + 24 * r - 24 * Y' + 14 * nu'
      36 * nu' ^ 2 + a * B1' + a ^ 2 * B2' + a ^ 3 * B3' + a ^ 4 * B4' + 6 * a ^ 5 := by
    dsimp only [N1, B1, B2, B3, B4, X]; rw [hnu]
  rw [hN1_eq]
  exact hpoly

private lemma geomP_hermitian_quad_pos {a b δ P0 detRe : ℝ}
    {g l1 l2 Th11 Th12 Th21 Th22 z1 z2 : ℂ}
    (hδ_pos : 0 < δ) (hdetRe_pos : 0 < detRe)
    (hdetTh_c : Th11 * Th22 - Th12 * Th21 = (detRe : ℂ))
    (hH11_pos : 0 < ((a : ℂ) * Th11 + g * Th21).re)
    (hH11_im : ((a : ℂ) * Th11 + g * Th21).im = 0)
    (hH_herm : star g * Th11 + (b : ℂ) * Th21 = star ((a : ℂ) * Th12 + g * Th22))
    (hH22_im : (star g * Th12 + (b : ℂ) * Th22).im = 0)
    (hdet_eq : ((a : ℂ) * Th11 + g * Th21) * (star g * Th12 + (b : ℂ) * Th22) -
      ((a : ℂ) * Th12 + g * Th22) * (star g * Th11 + (b : ℂ) * Th21) = (δ : ℂ) * (detRe : ℂ))
    (hN_pos : 0 < P0 * detRe -
      (star l1 * ((a : ℂ) * (Th22 * l1 - Th12 * l2) + g * (-Th21 * l1 + Th11 * l2)) +
       star l2 * (star g * (Th22 * l1 - Th12 * l2) + (b : ℂ) * (-Th21 * l1 + Th11 * l2))).re) :
    0 < P0 +
      2 * (star ((a : ℂ) * l1 + g * l2) * z1 + star (star g * l1 + (b : ℂ) * l2) * z2).re +
      (star z1 * (((a : ℂ) * Th11 + g * Th21) * z1 + ((a : ℂ) * Th12 + g * Th22) * z2) +
       star z2 * ((star g * Th11 + (b : ℂ) * Th21) * z1 + (star g * Th12 + (b : ℂ) * Th22) * z2)).re := by
  let H11 : ℂ := (a : ℂ) * Th11 + g * Th21
  let H12 : ℂ := (a : ℂ) * Th12 + g * Th22
  let H21 : ℂ := star g * Th11 + (b : ℂ) * Th21
  let H22 : ℂ := star g * Th12 + (b : ℂ) * Th22
  have hH11_im' : H11.im = 0 := hH11_im
  have hH22_im' : H22.im = 0 := hH22_im
  have hH_herm' : H21 = star H12 := hH_herm
  have hdet_eq' : H11 * H22 - H12 * H21 = (δ : ℂ) * (detRe : ℂ) := hdet_eq
  let Gl1 : ℂ := (a : ℂ) * l1 + g * l2
  let Gl2 : ℂ := star g * l1 + (b : ℂ) * l2
  let adjG_l1 : ℂ := (a : ℂ) * (Th22 * l1 - Th12 * l2) + g * (-Th21 * l1 + Th11 * l2)
  let adjG_l2 : ℂ := star g * (Th22 * l1 - Th12 * l2) + (b : ℂ) * (-Th21 * l1 + Th11 * l2)
  let Nval : ℝ := P0 * detRe - (star l1 * adjG_l1 + star l2 * adjG_l2).re
  let z01 : ℂ := -(Th22 * l1 - Th12 * l2) / (detRe : ℂ)
  let z02 : ℂ := -(-Th21 * l1 + Th11 * l2) / (detRe : ℂ)
  let d1 : ℂ := z1 - z01
  let d2 : ℂ := z2 - z02
  have hdetTh_ne : (detRe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdetRe_pos.ne'
  have hHz01 : H11 * z01 + H12 * z02 = -Gl1 := by
    dsimp only [z01, z02, H11, H12, Gl1]
    field_simp [hdetTh_ne]
    linear_combination -((a : ℂ) * l1 + g * l2) * hdetTh_c
  have hHz02 : H21 * z01 + H22 * z02 = -Gl2 := by
    dsimp only [z01, z02, H21, H22, Gl2]
    field_simp [hdetTh_ne]
    linear_combination -(star g * l1 + (b : ℂ) * l2) * hdetTh_c
  have hQz_min :
      P0 + 2 * (star Gl1 * z1 + star Gl2 * z2).re +
        (star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2)).re =
      Nval / detRe +
        (star d1 * (H11 * d1 + H12 * d2) + star d2 * (H21 * d1 + H22 * d2)).re := by
    have hre_sym : (star z1 * Gl1 + star z2 * Gl2).re = (star Gl1 * z1 + star Gl2 * z2).re := by
      have : star z1 * Gl1 + star z2 * Gl2 = star (star Gl1 * z1 + star Gl2 * z2) := by
        simp [star_add, star_mul', mul_comm]
      rw [this]; simp
    have hquad_re :
        (star d1 * (H11 * d1 + H12 * d2) + star d2 * (H21 * d1 + H22 * d2)).re =
          (star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2)).re +
          2 * (star Gl1 * z1 + star Gl2 * z2).re +
          (star l1 * adjG_l1 + star l2 * adjG_l2).re / detRe := by
      have h1 :
          (star d1 * (H11 * d1 + H12 * d2) + star d2 * (H21 * d1 + H22 * d2)) =
            (star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2)) +
            (star Gl1 * z1 + star Gl2 * z2) + (star z1 * Gl1 + star z2 * Gl2) +
            (star z01 * (-Gl1) + star z02 * (-Gl2)) := by
        have hsH11 : star H11 = H11 := Complex.conj_eq_iff_im.mpr hH11_im'
        have hsH22 : star H22 = H22 := Complex.conj_eq_iff_im.mpr hH22_im'
        have hconj_z0 : star z01 * H11 + star z02 * H21 = -star Gl1 := by
          have := congr_arg star hHz01
          simp only [star_add, star_mul', star_neg, hsH11, ← hH_herm'] at this
          linear_combination this
        have hconj_z02 : star z01 * H12 + star z02 * H22 = -star Gl2 := by
          have := congr_arg star hHz02
          simp only [star_add, star_mul', star_neg, hsH22, hH_herm', star_star] at this
          linear_combination this
        dsimp only [d1, d2]
        rw [star_sub, star_sub]
        calc (star z1 - star z01) * (H11 * (z1 - z01) + H12 * (z2 - z02)) +
              (star z2 - star z02) * (H21 * (z1 - z01) + H22 * (z2 - z02))
            = (star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2)) -
              (star z1 * (H11 * z01 + H12 * z02) + star z2 * (H21 * z01 + H22 * z02)) -
              ((star z01 * H11 + star z02 * H21) * z1 + (star z01 * H12 + star z02 * H22) * z2) +
              (star z01 * (H11 * z01 + H12 * z02) + star z02 * (H21 * z01 + H22 * z02)) := by ring
          _ = _ := by rw [hHz01, hHz02, hconj_z0, hconj_z02]; ring
      have hdirect :
          star Gl1 * z01 + star Gl2 * z02 =
            -(star l1 * adjG_l1 + star l2 * adjG_l2) / (detRe : ℂ) := by
        dsimp only [z01, z02, Gl1, Gl2, adjG_l1, adjG_l2]
        simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        field_simp [hdetTh_ne]
        ring
      have hflip :
          (star z01 * (-Gl1) + star z02 * (-Gl2)).re =
            (star l1 * adjG_l1 + star l2 * adjG_l2).re / detRe := by
        have : star z01 * (-Gl1) + star z02 * (-Gl2) = -star (star Gl1 * z01 + star Gl2 * z02) := by
          simp only [star_add, star_mul', star_star]; ring
        have hs : ∀ w : ℂ, (star w).re = w.re := fun w => by rw [Complex.star_def, Complex.conj_re]
        rw [this, Complex.neg_re, hs, hdirect, Complex.div_ofReal_re, Complex.neg_re]
        ring
      rw [h1, Complex.add_re, Complex.add_re, Complex.add_re, hre_sym, hflip]
      ring
    rw [hquad_re]
    dsimp only [Nval]
    have hne : detRe ≠ 0 := hdetRe_pos.ne'
    field_simp [hne]
    ring
  have hdHd_nn : 0 ≤ (star d1 * (H11 * d1 + H12 * d2) + star d2 * (H21 * d1 + H22 * d2)).re := by
    have hcomp :
        H11.re * (star d1 * (H11 * d1 + H12 * d2) + star d2 * (H21 * d1 + H22 * d2)).re =
          Complex.normSq (H11 * d1 + H12 * d2) + (δ * detRe) * Complex.normSq d2 := by
      have hdet_re : H11.re * H22.re - Complex.normSq H12 = δ * detRe := by
        have h := congr_arg Complex.re hdet_eq'
        rw [hH_herm'] at h
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          hH11_im', hH22_im', Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply] at h ⊢
        linarith
      rw [hH_herm', ← hdet_re]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, hH11_im', hH22_im', Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hnn : 0 ≤ H11.re * (star d1 * (H11 * d1 + H12 * d2) + star d2 * (H21 * d1 + H22 * d2)).re := by
      rw [hcomp]
      have := Complex.normSq_nonneg (H11 * d1 + H12 * d2)
      have := Complex.normSq_nonneg d2
      positivity
    exact nonneg_of_mul_nonneg_right hnn hH11_pos
  change 0 < P0 + 2 * (star Gl1 * z1 + star Gl2 * z2).re +
    (star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2)).re
  rw [hQz_min]
  have hmin_pos : 0 < Nval / detRe := div_pos hN_pos hdetRe_pos
  linarith

/-- **Proposition 7.5 (Positive-definite residual Gram matrices):**
If `R` is a `3 × 3` positive-definite Hermitian matrix, then `0 < geomP n1 n2 n3 h12 h13 h23`. -/
private lemma geomP_pos_of_posDef {a b c : ℝ} {g p q : ℂ}
    (ha : 0 < a) (hdelta : 0 < a * b - Complex.normSq g)
    (hschur : (b * Complex.normSq p + a * Complex.normSq q -
      2 * (g * q * star p).re) / (a * b - Complex.normSq g) ≤ c) :
    0 < geomP a b c g p q := by
  let r : ℝ := g.re
  let s : ℝ := -g.im
  have hg_eq : g = ⟨r, -s⟩ := by apply Complex.ext <;> simp [r, s]
  have hgnorm : Complex.normSq g = r ^ 2 + s ^ 2 := by
    simp [Complex.normSq_apply, r, s]; ring
  let δ : ℝ := a * b - r ^ 2 - s ^ 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hgnorm]
  have hb_eq : b = (r ^ 2 + s ^ 2 + δ) / a := by
    dsimp [δ]; field_simp; ring
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hre2 : (2 : ℂ).re = 2 := rfl
  have him2 : (2 : ℂ).im = 0 := rfl
  have hre6 : (6 : ℂ).re = 6 := rfl
  have him6 : (6 : ℂ).im = 0 := rfl
  -- Define `λ, P0, ℓ, M, G, Θ`
  let w := omegaA4
  let w2 := omegaA4 ^ 2
  let lam : ℝ := 6 + a + b + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
  let P0 : ℝ := 24 + 6 * (a + b + 2 * r) + a * b + r ^ 2 + s ^ 2
  let l1 : ℂ := 6 + (2 - w) * g + (2 - w2) * (b : ℂ)
  let l2 : ℂ := 6 + (2 - w) * (a : ℂ) + (2 - w2) * star g
  let M11 : ℂ := (1 + b : ℝ)
  let M12 : ℂ := 2 - w + (1 - w) * g
  let M21 : ℂ := 2 - w2 + (1 - w2) * star g
  let M22 : ℂ := (1 + a : ℝ)
  have hM21_star : M21 = star M12 := by
    dsimp only [M12, M21, w, w2]
    simp only [Complex.star_def, map_add, map_sub, map_mul, map_ofNat, map_one]
    rw [← Complex.star_def, omegaA4_star]
  -- `G = [[a, g], [ḡ, b]]`, `Θ = λ I + M G`
  let Th11 : ℂ := (lam : ℂ) + M11 * (a : ℂ) + M12 * star g
  let Th12 : ℂ := M11 * g + M12 * (b : ℂ)
  let Th21 : ℂ := M21 * (a : ℂ) + M22 * star g
  let Th22 : ℂ := (lam : ℂ) + M21 * g + M22 * (b : ℂ)
  -- `H = G Θ` (Hermitian `2 × 2`)
  let H11 : ℂ := (a : ℂ) * Th11 + g * Th21
  let H12 : ℂ := (a : ℂ) * Th12 + g * Th22
  let H21 : ℂ := star g * Th11 + (b : ℂ) * Th21
  let H22 : ℂ := star g * Th12 + (b : ℂ) * Th22
  -- `b0`, `lam0`, `H0` at `δ = 0`
  let b0 : ℝ := (r ^ 2 + s ^ 2) / a
  let lam0 : ℝ := 6 + a + b0 + r ^ 2 + s ^ 2 + 5 * r - Real.sqrt 3 * s
  let H0 : ℝ := 2 * lam0 - 6 + 4 * (r ^ 2 + s ^ 2)
  have hlam_pos : 0 < lam := lambda_pos_of_det_nonneg ha.le hb_pos.le (by linarith)
  have hlam0_pos : 0 < lam0 := lambda_pos_of_det_nonneg ha.le (by positivity)
    (by
      have : a * b0 = r ^ 2 + s ^ 2 := by dsimp only [b0]; field_simp [ha.ne']
      linarith)
  have hH0_pos : 0 < H0 := H0_pos ha
  -- Step 1: Quadratic decomposition `geomP a b c g p q = Q(ζ) + λ (c - ζ^* G ζ)`
  -- where `ζ = G⁻¹ h = (1/δ) * (b p - g q, -ḡ p + a q)`
  let z1 : ℂ := ((b : ℂ) * p - g * q) / (δ : ℂ)
  let z2 : ℂ := (-(star g) * p + (a : ℂ) * q) / (δ : ℂ)
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  have hgmul : g * (starRingEnd ℂ) g = ((r ^ 2 + s ^ 2 : ℝ) : ℂ) := by
    rw [← hgnorm]; exact Complex.mul_conj g
  have hδc : (a : ℂ) * (b : ℂ) - g * (starRingEnd ℂ) g = (δ : ℂ) := by
    rw [hgmul]; dsimp only [δ]; push_cast; ring
  have hGz1 : (a : ℂ) * z1 + g * z2 = p := by
    dsimp only [z1, z2]
    field_simp [hδ_ne]
    simp only [Complex.star_def]
    linear_combination p * hδc
  have hGz2 : star g * z1 + (b : ℂ) * z2 = q := by
    dsimp only [z1, z2]
    field_simp [hδ_ne]
    simp only [Complex.star_def]
    linear_combination q * hδc
  have hzGz : (star z1 * p + star z2 * q).re =
      (b * Complex.normSq p + a * Complex.normSq q - 2 * (g * q * star p).re) / δ := by
    dsimp only [z1, z2]
    simp only [Complex.star_def, map_div₀, map_add, map_sub, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_conj, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    field_simp [hδ_pos.ne']
    ring
  have hslack : 0 ≤ c - (star z1 * p + star z2 * q).re := by
    rw [hzGz]
    have : δ = a * b - Complex.normSq g := by dsimp only [δ]; linarith [hgnorm]
    rw [this]
    linarith [hschur]
  -- `Gl = G * ℓ`
  let Gl1 : ℂ := (a : ℂ) * l1 + g * l2
  let Gl2 : ℂ := star g * l1 + (b : ℂ) * l2
  let Qz : ℝ := P0 + 2 * (star Gl1 * z1 + star Gl2 * z2).re +
    (star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2)).re
  have hP_decomp : geomP a b c g p q = Qz + lam * (c - (star z1 * p + star z2 * q).re) := by
    have hP_quad :
        geomP a b c g p q =
          P0 + 2 * (star l1 * p + star l2 * q).re + lam * c +
          (star p * (M11 * p + M12 * q) + star q * (M21 * p + M22 * q)).re := by
      dsimp only [geomP, P0, lam, l1, l2, M11, M12, M21, M22, w, w2]
      rw [omegaA4_sq]
      simp only [omegaA4, hg_eq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hre2, him2, hre6, him6]
      ring
    have hQz_eq :
        Qz + lam * (c - (star z1 * p + star z2 * q).re) =
          P0 + 2 * (star l1 * p + star l2 * q).re + lam * c +
          (star p * (M11 * p + M12 * q) + star q * (M21 * p + M22 * q)).re := by
      have hlin : star Gl1 * z1 + star Gl2 * z2 = star l1 * p + star l2 * q := by
        rw [← hGz1, ← hGz2]
        dsimp only [Gl1, Gl2]
        simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        ring
      have hquad :
          star z1 * (H11 * z1 + H12 * z2) + star z2 * (H21 * z1 + H22 * z2) =
            (lam : ℂ) * (star z1 * p + star z2 * q) +
            (star p * (M11 * p + M12 * q) + star q * (M21 * p + M22 * q)) := by
        have hp_star : star p = (a : ℂ) * star z1 + star g * star z2 := by
          rw [← hGz1]; simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
        have hq_star : star q = g * star z1 + (b : ℂ) * star z2 := by
          rw [← hGz2]
          simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        rw [hp_star, hq_star, ← hGz1, ← hGz2]
        dsimp only [H11, H12, H21, H22, Th11, Th12, Th21, Th22]
        ring
      dsimp only [Qz]
      rw [hlin, hquad]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      ring
    linarith
  -- Step 2: `H11 = a H0 + δ (a + 1) > 0`, `det(Θ) > 0`, `N > 0`
  have hH11_eq : H11 = ((a * H0 + δ * (a + 1) : ℝ) : ℂ) := by
    have ha_ne : a ≠ 0 := ha.ne'
    apply Complex.ext
    · dsimp only [H11, Th11, Th21, M11, M12, M21, M22, lam, H0, lam0, b0, w, w2]
      rw [omegaA4_sq]
      simp only [omegaA4, hg_eq, hb_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, hre2, him2]
      field_simp [ha_ne]
      ring
    · dsimp only [H11, Th11, Th21, M11, M12, M21, M22, lam, w, w2]
      rw [omegaA4_sq]
      simp only [omegaA4, hg_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, hre2, him2]
      ring
  have hH11_pos : 0 < H11.re := by
    rw [hH11_eq, Complex.ofReal_re]
    positivity
  have hH_herm : H21 = star H12 := by
    dsimp only [H12, H21, Th11, Th12, Th21, Th22, M11, M22]
    rw [hM21_star]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hH22_im : H22.im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    change star H22 = H22
    dsimp only [H22, Th12, Th22, M11, M22]
    rw [hM21_star]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  let detTh : ℂ := Th11 * Th22 - Th12 * Th21
  have hdet_eq : H11 * H22 - H12 * H21 = (δ : ℂ) * detTh := by
    dsimp only [H11, H12, H21, H22, detTh]
    simp only [Complex.star_def]
    linear_combination (Th11 * Th22 - Th12 * Th21) * hδc
  have hdetTh_im : detTh.im = 0 := by
    have him : (H11 * H22 - H12 * H21).im = 0 := by
      rw [hH11_eq, hH_herm]
      simp [Complex.sub_im, Complex.mul_im, hH22_im]
      ring
    rw [hdet_eq, Complex.im_ofReal_mul] at him
    exact (mul_eq_zero.mp him).resolve_left hδ_pos.ne'
  -- Expand `a^3 * detTh.re = D0 + δ D1 + δ^2 D2 > 0`
  let D0 : ℝ := a ^ 3 * lam0 * H0
  let D1 : ℝ := a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r -
    Real.sqrt 3 * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2))
  let D2 : ℝ := a * (a + 1) * (a + 2)
  have hdetTh_exp : a ^ 3 * detTh.re = D0 + δ * D1 + δ ^ 2 * D2 := by
    have h := geomP_detTh_exp a r s δ ha.ne'
    dsimp only [detTh, Th11, Th12, Th21, Th22, M11, M12, M21, M22, lam, D0, D1, D2, H0, lam0, b0,
      w, w2]
    rw [hg_eq, hb_eq]
    exact h
  have hdetTh_pos : 0 < detTh.re := by
    have hD0 : 0 < D0 := by dsimp only [D0]; positivity
    have hD1 : 0 < D1 := D1_pos ha
    have hD2 : 0 < D2 := by dsimp only [D2]; positivity
    have hprod : 0 < a ^ 3 * detTh.re := by rw [hdetTh_exp]; positivity
    exact pos_of_mul_pos_right hprod (by positivity)
  -- Step 3: `N = Re(P0 det(Θ) - ℓ^* G adj(Θ) ℓ) > 0`
  let adjG_l1 : ℂ := (a : ℂ) * (Th22 * l1 - Th12 * l2) + g * (-Th21 * l1 + Th11 * l2)
  let adjG_l2 : ℂ := star g * (Th22 * l1 - Th12 * l2) + (b : ℂ) * (-Th21 * l1 + Th11 * l2)
  let Nval : ℝ := P0 * detTh.re - (star l1 * adjG_l1 + star l2 * adjG_l2).re
  -- Bound `N0 ≥ 0` using `geomP_rank1_nonneg`
  let P0_0 : ℝ := 24 + 6 * (a + b0 + 2 * r) + a * b0 + r ^ 2 + s ^ 2
  let l1_0 : ℂ := 6 + (2 - w) * g + (2 - w2) * (b0 : ℂ)
  let l2_0 : ℂ := 6 + (2 - w) * (a : ℂ) + (2 - w2) * star g
  let x0 : ℂ := (Real.sqrt a : ℂ)
  let y0 : ℂ := g / (Real.sqrt a : ℂ)
  let L0p : ℂ := x0 * l1_0 + y0 * l2_0
  have hN0_nn : 0 ≤ P0_0 * H0 - Complex.normSq L0p := by
    let z_opt : ℂ := -L0p / (H0 : ℂ)
    have hge := geomP_rank1_nonneg x0 y0 z_opt
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hx0n : Complex.normSq x0 = a := by
      simp only [x0, Complex.normSq_ofReal]
      exact Real.mul_self_sqrt ha.le
    have hy0n : Complex.normSq y0 = b0 := by
      simp only [y0, b0, Complex.normSq_div, Complex.normSq_ofReal, hgnorm]
      rw [Real.mul_self_sqrt ha.le]
    have hxy0 : star x0 * y0 = g := by
      have hc_ne : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqa_ne
      simp only [x0, y0, Complex.star_def, Complex.conj_ofReal]
      exact mul_div_cancel₀ g hc_ne
    have hbridge :
        geomP (Complex.normSq x0) (Complex.normSq y0) (Complex.normSq z_opt)
          (star x0 * y0) (star x0 * z_opt) (star y0 * z_opt) =
        P0_0 + 2 * (star L0p * z_opt).re + H0 * Complex.normSq z_opt := by
      rw [hx0n, hy0n, hxy0]
      dsimp only [geomP, P0_0, H0, lam0, b0, L0p, l1_0, l2_0, x0, y0, w, w2]
      rw [omegaA4_sq]
      simp only [omegaA4, hg_eq, Complex.star_def, map_div₀, map_add, map_sub, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_conj, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.conj_re,
        Complex.conj_im, hre2, him2, hre6, him6]
      generalize hsa : Real.sqrt a = sa at hsqa hsqa_ne ⊢
      rw [show a = sa ^ 2 from hsqa.symm]
      field_simp [hsqa_ne]
      ring
    rw [hbridge] at hge
    have hval : P0_0 + 2 * (star L0p * z_opt).re + H0 * Complex.normSq z_opt =
        (P0_0 * H0 - Complex.normSq L0p) / H0 := by
      dsimp only [z_opt]
      rw [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal]
      simp only [Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re,
        Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      field_simp [hH0_pos.ne']
      ring
    rw [hval] at hge
    exact (div_nonneg_iff.mp hge).elim (fun h => h.1) (fun h => by linarith)
  let N0 : ℝ := a ^ 3 * lam0 * (P0_0 * H0 - Complex.normSq L0p)
  let X := r
  let Y := Real.sqrt 3 * s
  let nu := X ^ 2 + Y ^ 2 / 3
  let B1 := nu * (240 + 168 * X - 72 * Y + 54 * nu)
  let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y +
    (156 * X - 84 * Y) * nu + 38 * nu ^ 2
  let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y +
    (20 * X - 24 * Y) * nu + 6 * nu ^ 2
  let B4 := 60 + 24 * X - 24 * Y + 14 * nu
  let N1 : ℝ := 36 * nu ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5
  let N2 : ℝ := 36 * (r ^ 2 + s ^ 2) +
    a * (120 + 84 * r - 36 * Real.sqrt 3 * s + 36 * (r ^ 2 + s ^ 2)) +
    a ^ 2 * (60 + 24 * r - 24 * Real.sqrt 3 * s + 16 * (r ^ 2 + s ^ 2)) +
    a ^ 3 * (16 + 2 * (r ^ 2 + s ^ 2)) + 2 * a ^ 4
  let N3 : ℝ := (a + 2) * (a ^ 2 + 6)
  have hN_exp : a ^ 3 * Nval = N0 + δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3 := by
    have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hL0p_norm : a * Complex.normSq L0p = Complex.normSq ((a : ℂ) * l1_0 + g * l2_0) := by
      have hfac : (Real.sqrt a : ℂ) * L0p = (a : ℂ) * l1_0 + g * l2_0 := by
        dsimp only [L0p, x0, y0]
        have hc_ne : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqa_ne
        have hsqc : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt ha.le
        field_simp [hc_ne]
        linear_combination l1_0 * hsqc
      rw [← hfac, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt ha.le]
    have hN0_eq : N0 = a ^ 2 * lam0 * (a * P0_0 * H0 - Complex.normSq ((a : ℂ) * l1_0 + g * l2_0)) := by
      have h1 : a ^ 3 * lam0 * (P0_0 * H0 - Complex.normSq L0p) =
          a ^ 2 * lam0 * (a * P0_0 * H0 - a * Complex.normSq L0p) := by ring
      dsimp only [N0]
      rw [h1, hL0p_norm]
    have hN_split : a ^ 3 * Nval = P0 * (D0 + δ * D1 + δ ^ 2 * D2) -
        a ^ 3 * (star l1 * adjG_l1 + star l2 * adjG_l2).re := by
      dsimp only [Nval]
      rw [mul_sub, ← mul_assoc, mul_comm (a ^ 3) P0, mul_assoc, hdetTh_exp]
    rw [hN_split, hN0_eq]
    have h := geomP_N_exp a r s δ ha.ne'
    dsimp only [P0, D0, D1, D2, adjG_l1, adjG_l2, Th11, Th12, Th21, Th22, M11, M12, M21, M22,
      l1, l2, lam, N1, N2, N3, B1, B2, B3, B4, nu, X, Y, P0_0, H0, lam0, l1_0, l2_0, b0, w, w2]
    rw [hg_eq, hb_eq]
    exact h
  have hN_pos : 0 < Nval := by
    have hN0_ge : 0 ≤ N0 := by dsimp only [N0]; positivity
    have hN1_p : 0 < N1 := N1_pos ha
    have hN2_p : 0 < N2 := N2_pos ha
    have hN3_p : 0 < N3 := by dsimp only [N3]; positivity
    have hprod : 0 < a ^ 3 * Nval := by rw [hN_exp]; positivity
    exact pos_of_mul_pos_right hprod (by positivity)
  -- Step 4 & 5: Complete the `2 × 2` Hermitian square via `geomP_hermitian_quad_pos`
  have hdetTh_c : Th11 * Th22 - Th12 * Th21 = (detTh.re : ℂ) := by
    change detTh = (detTh.re : ℂ); apply Complex.ext <;> simp [hdetTh_im]
  have hH11_im : H11.im = 0 := by rw [hH11_eq]; simp
  have hdet_eq' : H11 * H22 - H12 * H21 = (δ : ℂ) * (detTh.re : ℂ) := by
    rw [hdet_eq]; exact congr_arg ((δ : ℂ) * ·) hdetTh_c
  have hQz_pos : 0 < Qz :=
    geomP_hermitian_quad_pos hδ_pos hdetTh_pos hdetTh_c hH11_pos hH11_im hH_herm hH22_im hdet_eq' hN_pos
  rw [hP_decomp]
  have hslack_nn : 0 ≤ lam * (c - (star z1 * p + star z2 * q).re) := mul_nonneg hlam_pos.le hslack
  linarith

/-- **Theorem 6.3 (Positivity on the entire `3 × 3` PSD cone):**
If `R : Matrix (Fin 3) (Fin 3) ℂ` is PSD, then `0 ≤ geomP (R 0 0).re (R 1 1).re (R 2 2).re (R 0 1) (R 0 2) (R 1 2)`. -/
private lemma geomP_nonneg_of_posSemidef {R : Matrix (Fin 3) (Fin 3) ℂ} (hR : R.PosSemidef) :
    0 ≤ geomP (R 0 0).re (R 1 1).re (R 2 2).re (R 0 1) (R 0 2) (R 1 2) := by
  let f : ℝ → ℝ := fun t =>
    geomP ((R 0 0).re + t) ((R 1 1).re + t) ((R 2 2).re + t) (R 0 1) (R 0 2) (R 1 2)
  have hf_cont : Continuous f := by
    dsimp [f, geomP]
    fun_prop
  have hf_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ f t := by
    intro t ht _
    let Rt : Matrix (Fin 3) (Fin 3) ℂ := R + (t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    have hRt_psd : Rt.PosSemidef := by
      refine hR.add ?_
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosSemidef := Matrix.PosSemidef.one
      have ht_nn : (0 : ℂ) ≤ (t : ℂ) := by
        rw [Complex.le_def]; exact ⟨by simp [ht.le], by simp⟩
      exact h1.smul ht_nn
    have ha0 : 0 ≤ (R 0 0).re := psd_diag_re_nonneg hR 0
    have hb0 : 0 ≤ (R 1 1).re := psd_diag_re_nonneg hR 1
    have h01 : Complex.normSq (R 0 1) ≤ (R 0 0).re * (R 1 1).re := psd_2x2_det_re_nonneg hR 0 1
    have ha : 0 < (R 0 0).re + t := by linarith
    have hdelta : 0 < ((R 0 0).re + t) * ((R 1 1).re + t) - Complex.normSq (R 0 1) := by
      nlinarith
    have hschur :
        (((R 1 1).re + t) * Complex.normSq (R 0 2) + ((R 0 0).re + t) * Complex.normSq (R 1 2) -
          2 * (R 0 1 * R 1 2 * star (R 0 2)).re) /
          (((R 0 0).re + t) * ((R 1 1).re + t) - Complex.normSq (R 0 1)) ≤
        (R 2 2).re + t := by
      let δ := ((R 0 0).re + t) * ((R 1 1).re + t) - Complex.normSq (R 0 1)
      let x0 : ℂ := -((((R 1 1).re + t : ℝ) : ℂ) * R 0 2 - R 0 1 * R 1 2) / (δ : ℂ)
      let x1 : ℂ := -(-star (R 0 1) * R 0 2 + (((R 0 0).re + t : ℝ) : ℂ) * R 1 2) / (δ : ℂ)
      let v : Fin 3 → ℂ := ![x0, x1, 1]
      have hv := hRt_psd.re_dotProduct_nonneg v
      have h10 : R 1 0 = star (R 0 1) := (hR.isHermitian.apply 1 0).symm
      have h20 : R 2 0 = star (R 0 2) := (hR.isHermitian.apply 2 0).symm
      have h21 : R 2 1 = star (R 1 2) := (hR.isHermitian.apply 2 1).symm
      have hi0 : (R 0 0).im = 0 := psd_diag_im_eq_zero hR 0
      have hi1 : (R 1 1).im = 0 := psd_diag_im_eq_zero hR 1
      have hi2 : (R 2 2).im = 0 := psd_diag_im_eq_zero hR 2
      have hRt_eval :
          (star v ⬝ᵥ Rt *ᵥ v).re =
            ((R 2 2).re + t) -
            (((R 1 1).re + t) * Complex.normSq (R 0 2) +
              ((R 0 0).re + t) * Complex.normSq (R 1 2) -
              2 * (R 0 1 * R 1 2 * star (R 0 2)).re) / δ := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, v, Rt, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, h10, h20, h21, x0, x1]
        have hδ_ne : δ ≠ 0 := hdelta.ne'
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
          Complex.div_ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply, hi0, hi1, hi2, ite_true, ite_false, show (0 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
        field_simp [hδ_ne]
        dsimp [δ]
        simp only [Complex.normSq_apply]
        ring
      have hge0 : 0 ≤ (star v ⬝ᵥ Rt *ᵥ v).re := by
        simpa [dotProduct_mulVec] using hv
      rw [hRt_eval] at hge0
      dsimp only [δ] at hge0
      exact sub_nonneg.mp hge0
    exact (geomP_pos_of_posDef ha hdelta hschur).le
  simpa [f] using nonneg_at_zero_of_continuous hf_cont hf_pos

/-! ## 6. Four-Vector Theorem, Correlation Reduction, and `A_4(ω)` / `A_4(ω̄)` Dominance -/

/-- The `A_4` gap function `c_0(u, v, w) + q^* K(u, v, w) q` for a `4 × 4` correlation matrix. -/
private noncomputable def a4Gap (u v w_ c e f : ℂ) : ℝ :=
  let w := omegaA4
  let w2 := omegaA4 ^ 2
  let c0 := Complex.normSq u + Complex.normSq v + Complex.normSq w_ +
    2 * ((1 - w) * u * w_ * star v).re
  let K01 : ℂ := (1 - w2) * u + v * star w_
  let K02 : ℂ := u * w_ + (1 - w) * v
  let K12 : ℂ := (1 - w2) * w_ + v * star u
  c0 + Complex.normSq c + Complex.normSq e + Complex.normSq f +
    2 * (star c * K01 * e + star c * K02 * f + star e * K12 * f).re

private lemma a4Gap_poly_id (n1 n2 n3 : ℝ) (h12 h13 h23 : ℂ) :
    ((1 + n3) * Complex.normSq (1 + h12) + (1 + n2) * Complex.normSq (1 + h13) +
     (1 + n1) * Complex.normSq (1 + h23) +
     2 * ((1 - omegaA4) * (1 + h12) * (1 + h23) * star (1 + h13)).re) +
    ((1 + n2) * (1 + n3) + (1 + n1) * (1 + n3) + (1 + n1) * (1 + n2) +
     2 * ((1 - omegaA4 ^ 2) * ((1 + n3 : ℝ) : ℂ) * (1 + h12) +
          (1 + h13) * star (1 + h23) +
          (1 + h12) * (1 + h23) +
          (1 - omegaA4) * ((1 + n2 : ℝ) : ℂ) * (1 + h13) +
          (1 - omegaA4 ^ 2) * ((1 + n1 : ℝ) : ℂ) * (1 + h23) +
          (1 + h13) * star (1 + h12)).re) =
    geomP n1 n2 n3 h12 h13 h23 := by
  dsimp only [geomP]
  rw [omegaA4_sq]
  simp only [omegaA4, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma a4Gap_c0_part {u v w_ q1 q2 q3 : ℂ} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    let n1 : ℝ := (1 - Complex.normSq q1) / Complex.normSq q1
    let n2 : ℝ := (1 - Complex.normSq q2) / Complex.normSq q2
    let n3 : ℝ := (1 - Complex.normSq q3) / Complex.normSq q3
    let h12 : ℂ := u / (q1 * star q2) - 1
    let h13 : ℂ := v / (q1 * star q3) - 1
    let h23 : ℂ := w_ / (q2 * star q3) - 1
    Complex.normSq u + Complex.normSq v + Complex.normSq w_ +
      2 * ((1 - omegaA4) * u * w_ * star v).re =
    (Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3) *
      ((1 + n3) * Complex.normSq (1 + h12) + (1 + n2) * Complex.normSq (1 + h13) +
       (1 + n1) * Complex.normSq (1 + h23) +
       2 * ((1 - omegaA4) * (1 + h12) * (1 + h23) * star (1 + h13)).re) := by
  intro n1 n2 n3 h12 h13 h23
  have hq2s : star q2 ≠ 0 := star_ne_zero.mpr hq2
  have hq3s : star q3 ≠ 0 := star_ne_zero.mpr hq3
  have hnq1 : Complex.normSq q1 ≠ 0 := (Complex.normSq_pos.mpr hq1).ne'
  have hnq2 : Complex.normSq q2 ≠ 0 := (Complex.normSq_pos.mpr hq2).ne'
  have hnq3 : Complex.normSq q3 ≠ 0 := (Complex.normSq_pos.mpr hq3).ne'
  have hu_eq : u = q1 * star q2 * (1 + h12) := by
    dsimp only [h12]; rw [add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero hq1 hq2s)]
  have hv_eq : v = q1 * star q3 * (1 + h13) := by
    dsimp only [h13]; rw [add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero hq1 hq3s)]
  have hw_eq : w_ = q2 * star q3 * (1 + h23) := by
    dsimp only [h23]; rw [add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero hq2 hq3s)]
  have h1n1 : Complex.normSq q1 * (1 + n1) = 1 := by dsimp only [n1]; field_simp [hnq1]; ring
  have h1n2 : Complex.normSq q2 * (1 + n2) = 1 := by dsimp only [n2]; field_simp [hnq2]; ring
  have h1n3 : Complex.normSq q3 * (1 + n3) = 1 := by dsimp only [n3]; field_simp [hnq3]; ring
  rw [hu_eq, hv_eq, hw_eq]
  have hm1 : (1 - omegaA4) * (q1 * star q2 * (1 + h12)) * (q2 * star q3 * (1 + h23)) *
      star (q1 * star q3 * (1 + h13)) =
      ((Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3 : ℝ) : ℂ) *
        ((1 - omegaA4) * (1 + h12) * (1 + h23) * star (1 + h13)) := by
    have hns1 : (Complex.normSq q1 : ℂ) = q1 * star q1 := (Complex.mul_conj q1).symm
    have hns2 : (Complex.normSq q2 : ℂ) = q2 * star q2 := (Complex.mul_conj q2).symm
    have hns3 : (Complex.normSq q3 : ℂ) = q3 * star q3 := (Complex.mul_conj q3).symm
    simp only [Complex.ofReal_mul, hns1, hns2, hns3, star_mul', star_star]
    ring
  rw [hm1, Complex.re_ofReal_mul]
  simp only [map_mul, Complex.star_def, Complex.normSq_conj]
  linear_combination
    Complex.normSq q1 * Complex.normSq q2 * Complex.normSq (1 + h12) * h1n3.symm +
    Complex.normSq q1 * Complex.normSq q3 * Complex.normSq (1 + h13) * h1n2.symm +
    Complex.normSq q2 * Complex.normSq q3 * Complex.normSq (1 + h23) * h1n1.symm

private lemma a4Gap_K_part {u v w_ q1 q2 q3 : ℂ} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    let n1 : ℝ := (1 - Complex.normSq q1) / Complex.normSq q1
    let n2 : ℝ := (1 - Complex.normSq q2) / Complex.normSq q2
    let n3 : ℝ := (1 - Complex.normSq q3) / Complex.normSq q3
    let h12 : ℂ := u / (q1 * star q2) - 1
    let h13 : ℂ := v / (q1 * star q3) - 1
    let h23 : ℂ := w_ / (q2 * star q3) - 1
    Complex.normSq q1 + Complex.normSq q2 + Complex.normSq q3 +
      2 * (star q1 * ((1 - omegaA4 ^ 2) * u + v * star w_) * q2 +
           star q1 * (u * w_ + (1 - omegaA4) * v) * q3 +
           star q2 * ((1 - omegaA4 ^ 2) * w_ + v * star u) * q3).re =
    (Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3) *
      ((1 + n2) * (1 + n3) + (1 + n1) * (1 + n3) + (1 + n1) * (1 + n2) +
       2 * ((1 - omegaA4 ^ 2) * ((1 + n3 : ℝ) : ℂ) * (1 + h12) +
            (1 + h13) * star (1 + h23) +
            (1 + h12) * (1 + h23) +
            (1 - omegaA4) * ((1 + n2 : ℝ) : ℂ) * (1 + h13) +
            (1 - omegaA4 ^ 2) * ((1 + n1 : ℝ) : ℂ) * (1 + h23) +
            (1 + h13) * star (1 + h12)).re) := by
  intro n1 n2 n3 h12 h13 h23
  have hq2s : star q2 ≠ 0 := star_ne_zero.mpr hq2
  have hq3s : star q3 ≠ 0 := star_ne_zero.mpr hq3
  have hnq1 : Complex.normSq q1 ≠ 0 := (Complex.normSq_pos.mpr hq1).ne'
  have hnq2 : Complex.normSq q2 ≠ 0 := (Complex.normSq_pos.mpr hq2).ne'
  have hnq3 : Complex.normSq q3 ≠ 0 := (Complex.normSq_pos.mpr hq3).ne'
  have hu_eq : u = q1 * star q2 * (1 + h12) := by
    dsimp only [h12]; rw [add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero hq1 hq2s)]
  have hv_eq : v = q1 * star q3 * (1 + h13) := by
    dsimp only [h13]; rw [add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero hq1 hq3s)]
  have hw_eq : w_ = q2 * star q3 * (1 + h23) := by
    dsimp only [h23]; rw [add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero hq2 hq3s)]
  have h1n1 : Complex.normSq q1 * (1 + n1) = 1 := by dsimp only [n1]; field_simp [hnq1]; ring
  have h1n2 : Complex.normSq q2 * (1 + n2) = 1 := by dsimp only [n2]; field_simp [hnq2]; ring
  have h1n3 : Complex.normSq q3 * (1 + n3) = 1 := by dsimp only [n3]; field_simp [hnq3]; ring
  rw [hu_eq, hv_eq, hw_eq]
  have hns1 : (Complex.normSq q1 : ℂ) = q1 * star q1 := (Complex.mul_conj q1).symm
  have hns2 : (Complex.normSq q2 : ℂ) = q2 * star q2 := (Complex.mul_conj q2).symm
  have hns3 : (Complex.normSq q3 : ℂ) = q3 * star q3 := (Complex.mul_conj q3).symm
  have h1n1c : q1 * star q1 * ((1 + n1 : ℝ) : ℂ) = 1 := by rw [← hns1]; exact_mod_cast h1n1
  have h1n2c : q2 * star q2 * ((1 + n2 : ℝ) : ℂ) = 1 := by rw [← hns2]; exact_mod_cast h1n2
  have h1n3c : q3 * star q3 * ((1 + n3 : ℝ) : ℂ) = 1 := by rw [← hns3]; exact_mod_cast h1n3
  set Q : ℂ := ((Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3 : ℝ) : ℂ)
  have hQ : Q = (q1 * star q1) * (q2 * star q2) * (q3 * star q3) := by
    dsimp only [Q]; simp only [Complex.ofReal_mul, hns1, hns2, hns3]
  have hm1 :
      star q1 * ((1 - omegaA4 ^ 2) * (q1 * star q2 * (1 + h12)) +
          (q1 * star q3 * (1 + h13)) * star (q2 * star q3 * (1 + h23))) * q2 =
      Q * ((1 - omegaA4 ^ 2) * ((1 + n3 : ℝ) : ℂ) * (1 + h12) + (1 + h13) * star (1 + h23)) := by
    rw [hQ]; simp only [star_mul', star_star]
    linear_combination -(q1 * star q1 * (q2 * star q2) * (1 - omegaA4 ^ 2) * (1 + h12)) * h1n3c
  have hm2 :
      star q1 * ((q1 * star q2 * (1 + h12)) * (q2 * star q3 * (1 + h23)) +
          (1 - omegaA4) * (q1 * star q3 * (1 + h13))) * q3 =
      Q * ((1 + h12) * (1 + h23) + (1 - omegaA4) * ((1 + n2 : ℝ) : ℂ) * (1 + h13)) := by
    rw [hQ]
    linear_combination -(q1 * star q1 * (q3 * star q3) * (1 - omegaA4) * (1 + h13)) * h1n2c
  have hm3 :
      star q2 * ((1 - omegaA4 ^ 2) * (q2 * star q3 * (1 + h23)) +
          (q1 * star q3 * (1 + h13)) * star (q1 * star q2 * (1 + h12))) * q3 =
      Q * ((1 - omegaA4 ^ 2) * ((1 + n1 : ℝ) : ℂ) * (1 + h23) + (1 + h13) * star (1 + h12)) := by
    rw [hQ]; simp only [star_mul', star_star]
    linear_combination -(q2 * star q2 * (q3 * star q3) * (1 - omegaA4 ^ 2) * (1 + h23)) * h1n1c
  have hmid :
      star q1 * ((1 - omegaA4 ^ 2) * (q1 * star q2 * (1 + h12)) +
          (q1 * star q3 * (1 + h13)) * star (q2 * star q3 * (1 + h23))) * q2 +
      star q1 * ((q1 * star q2 * (1 + h12)) * (q2 * star q3 * (1 + h23)) +
          (1 - omegaA4) * (q1 * star q3 * (1 + h13))) * q3 +
      star q2 * ((1 - omegaA4 ^ 2) * (q2 * star q3 * (1 + h23)) +
          (q1 * star q3 * (1 + h13)) * star (q1 * star q2 * (1 + h12))) * q3 =
      Q * ((1 - omegaA4 ^ 2) * ((1 + n3 : ℝ) : ℂ) * (1 + h12) +
           (1 + h13) * star (1 + h23) +
           (1 + h12) * (1 + h23) +
           (1 - omegaA4) * ((1 + n2 : ℝ) : ℂ) * (1 + h13) +
           (1 - omegaA4 ^ 2) * ((1 + n1 : ℝ) : ℂ) * (1 + h23) +
           (1 + h13) * star (1 + h12)) := by
    rw [hm1, hm2, hm3]; ring
  have hdiag_sum :
      Complex.normSq q1 + Complex.normSq q2 + Complex.normSq q3 =
        (Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3) *
          ((1 + n2) * (1 + n3) + (1 + n1) * (1 + n3) + (1 + n1) * (1 + n2)) := by
    linear_combination
      -(Complex.normSq q1 * Complex.normSq q3 * (1 + n3)) * h1n2 - Complex.normSq q1 * h1n3 -
      (Complex.normSq q2 * Complex.normSq q3 * (1 + n3)) * h1n1 - Complex.normSq q2 * h1n3 -
      (Complex.normSq q3 * Complex.normSq q2 * (1 + n2)) * h1n1 - Complex.normSq q3 * h1n2
  rw [hmid, Complex.re_ofReal_mul, hdiag_sum]
  ring

private lemma a4Gap_norm_id {u v w_ q1 q2 q3 : ℂ} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    let n1 : ℝ := (1 - Complex.normSq q1) / Complex.normSq q1
    let n2 : ℝ := (1 - Complex.normSq q2) / Complex.normSq q2
    let n3 : ℝ := (1 - Complex.normSq q3) / Complex.normSq q3
    let h12 : ℂ := u / (q1 * star q2) - 1
    let h13 : ℂ := v / (q1 * star q3) - 1
    let h23 : ℂ := w_ / (q2 * star q3) - 1
    a4Gap u v w_ q1 q2 q3 =
      (Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3) *
        geomP n1 n2 n3 h12 h13 h23 := by
  intro n1 n2 n3 h12 h13 h23
  have hgap_split :
      a4Gap u v w_ q1 q2 q3 =
        (Complex.normSq u + Complex.normSq v + Complex.normSq w_ +
          2 * ((1 - omegaA4) * u * w_ * star v).re) +
        (Complex.normSq q1 + Complex.normSq q2 + Complex.normSq q3 +
          2 * (star q1 * ((1 - omegaA4 ^ 2) * u + v * star w_) * q2 +
               star q1 * (u * w_ + (1 - omegaA4) * v) * q3 +
               star q2 * ((1 - omegaA4 ^ 2) * w_ + v * star u) * q3).re) := by
    dsimp only [a4Gap]; ring
  rw [hgap_split, a4Gap_c0_part hq1 hq2 hq3, a4Gap_K_part hq1 hq2 hq3, ← mul_add, a4Gap_poly_id]

private lemma a4Gap_nonneg_of_corr_nonzero {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef)
    (hBdiag : ∀ i : Fin 4, B i i = 1) (hq1 : B 0 3 ≠ 0) (hq2 : B 1 3 ≠ 0) (hq3 : B 2 3 ≠ 0) :
    0 ≤ a4Gap (B 0 1) (B 0 2) (B 1 2) (B 0 3) (B 1 3) (B 2 3) := by
  let q1 := B 0 3; let q2 := B 1 3; let q3 := B 2 3
  let u := B 0 1; let v := B 0 2; let w_ := B 1 2
  have hq1' : q1 ≠ 0 := hq1
  have hq2' : q2 ≠ 0 := hq2
  have hq3' : q3 ≠ 0 := hq3
  let n1 : ℝ := (1 - Complex.normSq q1) / Complex.normSq q1
  let n2 : ℝ := (1 - Complex.normSq q2) / Complex.normSq q2
  let n3 : ℝ := (1 - Complex.normSq q3) / Complex.normSq q3
  let h12 : ℂ := u / (q1 * star q2) - 1
  let h13 : ℂ := v / (q1 * star q3) - 1
  let h23 : ℂ := w_ / (q2 * star q3) - 1
  let R : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![(n1 : ℂ), h12, h13], ![star h12, (n2 : ℂ), h23], ![star h13, star h23, (n3 : ℂ)]]
  have hq1s : star q1 ≠ 0 := star_ne_zero.mpr hq1'
  have hq2s : star q2 ≠ 0 := star_ne_zero.mpr hq2'
  have hq3s : star q3 ≠ 0 := star_ne_zero.mpr hq3'
  have hR_psd : R.PosSemidef := by
    have hRh : R.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hRh fun y => ?_
    let x : Fin 4 → ℂ := ![y 0 / star q1, y 1 / star q2, y 2 / star q3, -(y 0 + y 1 + y 2)]
    have hx := hB.dotProduct_mulVec_nonneg x
    have hB10 : B 1 0 = star u := (hB.isHermitian.apply 1 0).symm
    have hB20 : B 2 0 = star v := (hB.isHermitian.apply 2 0).symm
    have hB21 : B 2 1 = star w_ := (hB.isHermitian.apply 2 1).symm
    have hB30 : B 3 0 = star q1 := (hB.isHermitian.apply 3 0).symm
    have hB31 : B 3 1 = star q2 := (hB.isHermitian.apply 3 1).symm
    have hB32 : B 3 2 = star q3 := (hB.isHermitian.apply 3 2).symm
    have hns1 : (Complex.normSq q1 : ℂ) = q1 * star q1 := (Complex.mul_conj q1).symm
    have hns2 : (Complex.normSq q2 : ℂ) = q2 * star q2 := (Complex.mul_conj q2).symm
    have hns3 : (Complex.normSq q3 : ℂ) = q3 * star q3 := (Complex.mul_conj q3).symm
    have heq : star y ⬝ᵥ R *ᵥ y = star x ⬝ᵥ B *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_four,
        Pi.star_apply, R, x, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hBdiag 0, hBdiag 1, hBdiag 2, hBdiag 3, hB10, hB20, hB21, hB30, hB31,
        hB32, n1, n2, n3, h12, h13, h23, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
        hns1, hns2, hns3]
      simp only [star_div₀, star_neg, star_add, star_sub, star_mul', star_one, star_star]
      field_simp [hq1', hq2', hq3', hq1s, hq2s, hq3s]
      ring
    rwa [heq]
  have hP_nn := geomP_nonneg_of_posSemidef hR_psd
  have hR_entries :
      geomP (R 0 0).re (R 1 1).re (R 2 2).re (R 0 1) (R 0 2) (R 1 2) =
        geomP n1 n2 n3 h12 h13 h23 := by
    simp [R]
  rw [hR_entries] at hP_nn
  change 0 ≤ a4Gap u v w_ q1 q2 q3
  rw [a4Gap_norm_id hq1' hq2' hq3']
  have hQnn : 0 ≤ Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3 :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg q1) (Complex.normSq_nonneg q2))
      (Complex.normSq_nonneg q3)
  exact mul_nonneg hQnn hP_nn

open scoped Classical in
/-- **Theorem 6.1 (Four-vector inequality):**
For any `4 × 4` PSD correlation matrix `A` (`A i i = 1`), `0 ≤ a4Gap (A 0 1) (A 0 2) (A 1 2) (A 0 3) (A 1 3) (A 2 3)`. -/
private lemma a4Gap_nonneg_of_corr {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i : Fin 4, A i i = 1) :
    0 ≤ a4Gap (A 0 1) (A 0 2) (A 1 2) (A 0 3) (A 1 3) (A 2 3) := by
  -- Convex interpolation to handle any zero coordinates in `q = (A 0 3, A 1 3, A 2 3)`
  let p_vec : Fin 4 → ℂ := fun i =>
    if i = 3 then 1
    else if A i 3 = 0 then 1
    else A i 3 / (‖A i 3‖ : ℂ)
  have hp_norm : ∀ i : Fin 4, p_vec i * star (p_vec i) = 1 := by
    intro i
    dsimp only [p_vec]
    split_ifs with h1 h2
    · simp
    · simp
    · have hne : (‖A i 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2)
      simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
      field_simp [hne]
      have : A i 3 * (starRingEnd ℂ) (A i 3) = (Complex.normSq (A i 3) : ℂ) := Complex.mul_conj _
      rw [this, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  let P_rank1 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => p_vec i * star (p_vec j)
  have hP1_psd : P_rank1.PosSemidef := by
    let U : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r j => if r = 0 then star (p_vec j) else 0
    have hPU : P_rank1 = Uᴴ * U := by
      ext i j
      simp [P_rank1, U, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hPU]
    exact Matrix.posSemidef_conjTranspose_mul_self U
  let At : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun t =>
    ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • P_rank1
  let f : ℝ → ℝ := fun t =>
    a4Gap (At t 0 1) (At t 0 2) (At t 1 2) (At t 0 3) (At t 1 3) (At t 2 3)
  have hf_cont : Continuous f := by
    dsimp only [f, a4Gap, At]
    fun_prop
  have hf_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ f t := by
    intro t ht0 ht1
    have hAt_psd : (At t).PosSemidef := by
      have h1 : (((1 - t : ℝ) : ℂ) • A).PosSemidef :=
        hA.smul (by rw [Complex.le_def]; exact ⟨by simp; linarith, by simp⟩)
      have h2 : ((t : ℂ) • P_rank1).PosSemidef :=
        hP1_psd.smul (by rw [Complex.le_def]; exact ⟨by simp [ht0.le], by simp⟩)
      exact h1.add h2
    have hAt_diag : ∀ i : Fin 4, At t i i = 1 := by
      intro i
      simp only [At, P_rank1, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        hdiag i, hp_norm i]
      push_cast
      ring
    have hAt_ne : ∀ i : Fin 4, i ≠ 3 → At t i 3 ≠ 0 := by
      intro i hi
      simp only [At, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P_rank1, Matrix.of_apply,
        p_vec, hi, ↓reduceIte, star_one, mul_one]
      split_ifs with h0
      · rw [h0, mul_zero, zero_add, mul_one]
        exact Complex.ofReal_ne_zero.mpr ht0.ne'
      · have hnorm_pos : 0 < ‖A i 3‖ := norm_pos_iff.mpr h0
        have hfactor : ((1 - t : ℝ) : ℂ) * A i 3 + (t : ℂ) * (A i 3 / (‖A i 3‖ : ℂ)) =
            (((1 - t) + t / ‖A i 3‖ : ℝ) : ℂ) * A i 3 := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hnorm_pos.ne']
        rw [hfactor]
        refine mul_ne_zero ?_ h0
        exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact a4Gap_nonneg_of_corr_nonzero hAt_psd hAt_diag (hAt_ne 0 (by decide)) (hAt_ne 1 (by decide))
      (hAt_ne 2 (by decide))
  have h0 := nonneg_at_zero_of_continuous hf_cont hf_pos
  have hf0 : f 0 = a4Gap (A 0 1) (A 0 2) (A 1 2) (A 0 3) (A 1 3) (A 2 3) := by
    simp [f, At]
  rwa [hf0] at h0

/-! ## 7. Bridging `a4Gap` to `d_chi_H (alternatingGroup (Fin 4))` -/

/-- The four `3`-cycles forming the `A_4` conjugacy class `C_+` of `(0 1 2)`. -/
def a4CPlus : Finset (Equiv.Perm (Fin 4)) :=
  { mkPerm4 ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide),
    mkPerm4 ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide),
    mkPerm4 ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide),
    mkPerm4 ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide) }

/-- The non-real 1D character `χ_ω` of `A_4` taking value `ω = -1/2 - i √3/2` on `C_+`. -/
noncomputable def chiA4Omega (σ : alternatingGroup (Fin 4)) : ℂ :=
  if σ.1 ∈ a4CPlus then omegaA4
  else if σ.1⁻¹ ∈ a4CPlus then omegaA4 ^ 2
  else 1

/-- Explicit 24-element enumeration of `Equiv.Perm (Fin 4)` for clean expansion. -/
private def s4Elem : Fin 24 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩  => mkPerm4 ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)
  | ⟨1, _⟩  => mkPerm4 ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)
  | ⟨2, _⟩  => mkPerm4 ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)
  | ⟨3, _⟩  => mkPerm4 ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)
  | ⟨4, _⟩  => mkPerm4 ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)
  | ⟨5, _⟩  => mkPerm4 ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)
  | ⟨6, _⟩  => mkPerm4 ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)
  | ⟨7, _⟩  => mkPerm4 ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)
  | ⟨8, _⟩  => mkPerm4 ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)
  | ⟨9, _⟩  => mkPerm4 ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)
  | ⟨10, _⟩ => mkPerm4 ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)
  | ⟨11, _⟩ => mkPerm4 ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)
  | ⟨12, _⟩ => mkPerm4 ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)
  | ⟨13, _⟩ => mkPerm4 ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)
  | ⟨14, _⟩ => mkPerm4 ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)
  | ⟨15, _⟩ => mkPerm4 ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)
  | ⟨16, _⟩ => mkPerm4 ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)
  | ⟨17, _⟩ => mkPerm4 ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)
  | ⟨18, _⟩ => mkPerm4 ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)
  | ⟨19, _⟩ => mkPerm4 ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)
  | ⟨20, _⟩ => mkPerm4 ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)
  | ⟨21, _⟩ => mkPerm4 ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)
  | ⟨22, _⟩ => mkPerm4 ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)
  | ⟨23, _⟩ => mkPerm4 ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)
  | ⟨_ + 24, h⟩ => absurd h (by omega)

private def s4Idx (σ : Equiv.Perm (Fin 4)) : Fin 24 :=
  let a := (σ 0).1
  let b := (σ 1).1
  let c := (σ 2).1
  let b' := if b < a then b else b - 1
  let c' := (if c < a then 0 else 1) + (if c < b then 0 else 1)
  let c'' := c - c'
  ⟨(6 * a + 2 * b' + c'') % 24, Nat.mod_lt _ (by decide)⟩

private def s4Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  ⟨s4Elem, s4Idx, by decide, by decide⟩

private lemma s4Elem_sign_eq : ∀ k : Fin 24,
    (Equiv.Perm.sign (s4Elem k) = 1) ↔
      k.1 ∈ ([0, 3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23] : List ℕ) := by
  decide

private lemma s4Elem_mem_a4CPlus : ∀ k : Fin 24,
    (s4Elem k ∈ a4CPlus) ↔ k.1 ∈ ([4, 8, 15, 19] : List ℕ) := by
  decide

private lemma s4Elem_inv_mem_a4CPlus : ∀ k : Fin 24,
    ((s4Elem k)⁻¹ ∈ a4CPlus) ↔ k.1 ∈ ([3, 11, 12, 20] : List ℕ) := by
  decide

private lemma one_not_mem_a4CPlus : (1 : Equiv.Perm (Fin 4)) ∉ a4CPlus := by decide

private lemma sum_fin24 (f : Fin 24 → ℂ) :
    ∑ k : Fin 24, f k =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ +
      f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ +
    (f ⟨12, by decide⟩ + (f ⟨13, by decide⟩ + (f ⟨14, by decide⟩ + (f ⟨15, by decide⟩ +
    (f ⟨16, by decide⟩ + (f ⟨17, by decide⟩ + (f ⟨18, by decide⟩ + (f ⟨19, by decide⟩ +
    (f ⟨20, by decide⟩ + (f ⟨21, by decide⟩ + (f ⟨22, by decide⟩ + f ⟨23, by decide⟩)))))))))))))))))))))) = _
  ring

/-- **Lemma 6.1 (Character expansion):**
For any `4 × 4` Hermitian correlation matrix `A`, `(A.permanent - d_chi_H A_4 chiA4Omega A).re = a4Gap ...`. -/
private lemma a4_gap_eq_of_corr {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsHermitian)
    (hdiag : ∀ i : Fin 4, A i i = 1) :
    (A.permanent - d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A).re =
      a4Gap (A 0 1) (A 0 2) (A 1 2) (A 0 3) (A 1 3) (A 2 3) := by
  have h10 : A 1 0 = star (A 0 1) := (hA.apply 1 0).symm
  have h20 : A 2 0 = star (A 0 2) := (hA.apply 2 0).symm
  have h21 : A 2 1 = star (A 1 2) := (hA.apply 2 1).symm
  have h30 : A 3 0 = star (A 0 3) := (hA.apply 3 0).symm
  have h31 : A 3 1 = star (A 1 3) := (hA.apply 3 1).symm
  have h32 : A 3 2 = star (A 2 3) := (hA.apply 3 2).symm
  have hchi1 : chiA4Omega 1 = 1 := by
    simp [chiA4Omega, one_not_mem_a4CPlus]
  -- Rewrite `d_chi_H` as sum over `Equiv.Perm (Fin 4)` filtered by `sign = 1`
  have hd_eq :
      d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A =
        ∑ σ : Equiv.Perm (Fin 4),
          (if Equiv.Perm.sign σ = 1 then
            (if σ ∈ a4CPlus then omegaA4 else if σ⁻¹ ∈ a4CPlus then omegaA4 ^ 2 else 1) *
              permProd A σ
           else 0) := by
    unfold d_chi_H
    rw [hchi1, inv_one, one_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun σ _ => σ.1) ?_ ?_ ?_ ?_
    · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.mem_alternatingGroup.mp σ.2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro σ hσ
      exact ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.mpr (Finset.mem_filter.mp hσ).2⟩, by simp, rfl⟩
    · intro σ _; rfl
  rw [permanent_eq_sum_permProd, hd_eq, ← Finset.sum_sub_distrib,
    ← Fintype.sum_equiv s4Equiv
      (fun k : Fin 24 => permProd A (s4Elem k) -
        if Equiv.Perm.sign (s4Elem k) = 1 then
          (if s4Elem k ∈ a4CPlus then omegaA4 else if (s4Elem k)⁻¹ ∈ a4CPlus then omegaA4 ^ 2 else 1) *
            permProd A (s4Elem k)
        else 0)
      _ (fun _ => rfl)]
  -- Evaluate each of the 24 terms
  have hmem : ∀ k : Fin 24,
      (if Equiv.Perm.sign (s4Elem k) = 1 then
        (if s4Elem k ∈ a4CPlus then omegaA4 else if (s4Elem k)⁻¹ ∈ a4CPlus then omegaA4 ^ 2 else 1)
       else 0) =
      (match k.1 with
       | 0 | 7 | 16 | 23 => 1
       | 4 | 8 | 15 | 19 => omegaA4
       | 3 | 11 | 12 | 20 => omegaA4 ^ 2
       | _ => 0) := by
    intro k
    have h1 := s4Elem_sign_eq k
    have h2 := s4Elem_mem_a4CPlus k
    have h3 := s4Elem_inv_mem_a4CPlus k
    simp only [h1, h2, h3]
    fin_cases k <;> simp
  have hsum24 :
      ∑ k : Fin 24, (permProd A (s4Elem k) -
        if Equiv.Perm.sign (s4Elem k) = 1 then
          (if s4Elem k ∈ a4CPlus then omegaA4 else if (s4Elem k)⁻¹ ∈ a4CPlus then omegaA4 ^ 2 else 1) *
            permProd A (s4Elem k)
        else 0) =
      ∑ k : Fin 24, (1 - (match k.1 with
        | 0 | 7 | 16 | 23 => 1
        | 4 | 8 | 15 | 19 => omegaA4
        | 3 | 11 | 12 | 20 => omegaA4 ^ 2
        | _ => 0)) * permProd A (s4Elem k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hmem k
    split_ifs at hk ⊢ <;> rw [← hk] <;> ring
  rw [hsum24, sum_fin24]
  dsimp only [a4Gap]
  simp only [s4Elem, mkPerm4, Equiv.coe_fn_mk, permProd, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hdiag 0, hdiag 1, hdiag 2, hdiag 3, h10, h20, h21, h30, h31, h32,
    sub_self, sub_zero, zero_mul, one_mul, mul_one, add_zero, zero_add]
  rw [omegaA4_sq]
  simp only [omegaA4, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Order-4 `A_4(ω)` Permanental Dominance Theorem (All `4 × 4` PSD Matrices):**
For every `4 × 4` Hermitian PSD matrix `A`,
`(d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A).re ≤ A.permanent.re`. -/
theorem a4_omega_dominance {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A).re ≤ A.permanent.re := by
  by_cases hzero : ∃ i : Fin 4, (A i i).re = 0
  · rcases hzero with ⟨i0, hi0⟩
    have hrow : ∀ j : Fin 4, A i0 j = 0 := by
      intro j
      have h2 := psd_2x2_det_re_nonneg hA i0 j
      rw [hi0, zero_mul] at h2
      exact Complex.normSq_eq_zero.mp (le_antisymm h2 (Complex.normSq_nonneg _))
    have hpp0 : ∀ σ : Equiv.Perm (Fin 4), permProd A σ = 0 := fun σ =>
      Finset.prod_eq_zero (Finset.mem_univ i0) (hrow (σ i0))
    have hperm0 : A.permanent = 0 := by
      rw [permanent_eq_sum_permProd]; exact Finset.sum_eq_zero fun σ _ => hpp0 σ
    have hd0 : d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A = 0 := by
      unfold d_chi_H
      rw [Finset.sum_eq_zero (fun σ _ => by rw [hpp0 σ.1, mul_zero]), mul_zero]
    rw [hperm0, hd0]
  · push Not at hzero
    have hdiag_pos : ∀ i : Fin 4, 0 < (A i i).re := fun i =>
      lt_of_le_of_ne (psd_diag_re_nonneg hA i) (Ne.symm (hzero i))
    let d : Fin 4 → ℝ := fun i => Real.sqrt (A i i).re
    have hd_pos : ∀ i : Fin 4, 0 < d i := fun i => Real.sqrt_pos.mpr (hdiag_pos i)
    let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => ((d i)⁻¹ : ℂ)
    let B : Matrix (Fin 4) (Fin 4) ℂ := Dᴴ * A * D
    have hB_psd : B.PosSemidef := hA.conjTranspose_mul_mul_same D
    have hBentry : ∀ i j : Fin 4, B i j = ((d i)⁻¹ : ℂ) * A i j * ((d j)⁻¹ : ℂ) := by
      intro i j
      simp only [B, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        apply_ite star, star_zero, zero_mul, ite_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hB_diag : ∀ i : Fin 4, B i i = 1 := by
      intro i
      have hAi : A i i = ((A i i).re : ℂ) := by
        apply Complex.ext <;> simp [psd_diag_im_eq_zero hA i]
      have hd_ne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
      have hsq : (d i : ℂ) * (d i : ℂ) = ((A i i).re : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (hdiag_pos i).le
      rw [hBentry i i, hAi]
      field_simp [hd_ne]
      rw [sq]
      exact hsq.symm
    have hpp_scale : ∀ σ : Equiv.Perm (Fin 4),
        permProd A σ = ((∏ i : Fin 4, (A i i).re : ℝ) : ℂ) * permProd B σ := by
      intro σ
      have hprod_d : ∏ i : Fin 4, (d i : ℂ) * (d (σ i) : ℂ) = ((∏ i : Fin 4, (A i i).re : ℝ) : ℂ) := by
        rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _ (fun i => (d i : ℂ)) (fun _ => rfl),
          ← Finset.prod_mul_distrib, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        norm_cast
        exact Real.mul_self_sqrt (hdiag_pos i).le
      rw [← hprod_d]
      unfold permProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hBentry]
      have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
      have hdσi : (d (σ i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos (σ i)).ne'
      field_simp [hdi, hdσi]
    have hperm_scale : A.permanent = ((∏ i : Fin 4, (A i i).re : ℝ) : ℂ) * B.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => hpp_scale σ
    have hd_scale : d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A =
        ((∏ i : Fin 4, (A i i).re : ℝ) : ℂ) * d_chi_H (alternatingGroup (Fin 4)) chiA4Omega B := by
      unfold d_chi_H
      rw [← mul_assoc, mul_comm ((∏ i : Fin 4, (A i i).re : ℝ) : ℂ), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hpp_scale σ.1]; ring
    have hB_gap : 0 ≤ (B.permanent - d_chi_H (alternatingGroup (Fin 4)) chiA4Omega B).re := by
      rw [a4_gap_eq_of_corr hB_psd.isHermitian hB_diag]
      exact a4Gap_nonneg_of_corr hB_psd hB_diag
    have hprod_pos : 0 ≤ ∏ i : Fin 4, (A i i).re := Finset.prod_nonneg fun i _ => (hdiag_pos i).le
    have hdiff_re :
        (A.permanent - d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A).re =
          (∏ i : Fin 4, (A i i).re) *
            (B.permanent - d_chi_H (alternatingGroup (Fin 4)) chiA4Omega B).re := by
      rw [hperm_scale, hd_scale, ← mul_sub, Complex.re_ofReal_mul]
    have hnn : 0 ≤ (A.permanent - d_chi_H (alternatingGroup (Fin 4)) chiA4Omega A).re := by
      rw [hdiff_re]
      exact mul_nonneg hprod_pos hB_gap
    rw [Complex.sub_re] at hnn
    linarith

/-- **Order-4 `A_4(ω̄)` Permanental Dominance Theorem** (by transposition from `a4_omega_dominance`). -/
theorem a4_omega_bar_dominance {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 4)) (fun σ => chiA4Omega σ⁻¹) A).re ≤ A.permanent.re := by
  rw [d_chi_H_transpose, ← Matrix.permanent_transpose A]
  exact a4_omega_dominance hA.transpose

end LiebOrder5
