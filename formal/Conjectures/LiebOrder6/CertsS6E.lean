import Conjectures.LiebOrder6.Defs6

/-!
# Exact Order-6 Permanental Dominance for Transitive `C_6` (`canonC42`, All 6 Irreps)

Self-contained elementary proof (Proposition 4.1(2) via pure-polynomial Lemma 2.3 and
`defs6_lieb_block_3_3` + `defs6_lieb_block_2_2_2`) proving permanental dominance for
**every** unit-modulus character of `canonC42` (all 6 irreducible characters of `C_6`,
including the two master Eisenstein characters `C6_zeta6` = `#42 ch2` and
`C6_omega` = `#42 ch4`), and exporting the exact same `cert_C6_zeta6_nonneg` /
`cert_C6_omega_nonneg` interfaces as `CertsS6A/B/C/D`.

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO floating-point arithmetic.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ### Section 1: Exact Membership & Equivalence for `canonC42` (`C_6`) -/

/-- Boolean membership indicator for `canonC42 = ⟨perm6OfFin 197⟩` on `Fin 720`. -/
def inC42 (k : Fin 720) : Bool :=
  k.1 == 0 || k.1 == 197 || k.1 == 262 || k.1 == 475 || k.1 == 561 || k.1 == 662

/-- Exact powers `g^0, g^1, g^2, g^3, g^4, g^5` of `g = perm6OfFin 197` in `Fin 720`. -/
def c42Pow : Fin 6 → Fin 720
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 197
  | ⟨2, _⟩ => 561
  | ⟨3, _⟩ => 475
  | ⟨4, _⟩ => 662
  | ⟨5, _⟩ => 262

private lemma c42Pow_eq : ∀ m : Fin 6, perm6OfFin (c42Pow m) = perm6OfFin 197 ^ m.1 := by decide
private lemma c42_gen_pow6 : perm6OfFin 197 ^ 6 = 1 := by decide

private lemma c42_pow_mod6 (n : ℕ) : perm6OfFin 197 ^ n = perm6OfFin 197 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, c42_gen_pow6, one_pow, one_mul]

private lemma mem_canonC42_iff_exists (σ : Equiv.Perm (Fin 6)) :
    σ ∈ canonC42 ↔ ∃ m : Fin 6, σ = perm6OfFin (c42Pow m) := by
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {τ | ∃ m : Fin 6, τ = perm6OfFin (c42Pow m)}
      one_mem' := ⟨0, by decide⟩
      mul_mem' := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        refine ⟨⟨(m.1 + n.1) % 6, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [c42Pow_eq, c42Pow_eq, c42Pow_eq, ← pow_add, c42_pow_mod6]
      inv_mem' := by
        rintro _ ⟨m, rfl⟩
        refine ⟨⟨(6 - m.1) % 6, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [c42Pow_eq, c42Pow_eq]
        apply inv_eq_of_mul_eq_one_left
        rw [← pow_add, c42_pow_mod6]
        have hsum : ((6 - m.1) % 6 + m.1) % 6 = 0 := by omega
        rw [hsum, pow_zero] }
  have hle1 : canonC42 ≤ S := by
    rw [canonC42, Subgroup.closure_le]
    intro τ hτ
    rcases Set.mem_singleton_iff.mp hτ with rfl
    exact ⟨1, rfl⟩
  have hle2 : S ≤ canonC42 := by
    rintro τ ⟨m, rfl⟩
    rw [c42Pow_eq]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) m.1
  constructor
  · intro h; exact hle1 h
  · intro h; exact hle2 h

lemma mem_canonC42_iff : ∀ k : Fin 720, perm6OfFin k ∈ canonC42 ↔ inC42 k = true := by
  intro k
  rw [mem_canonC42_iff_exists]
  have hfin : (∃ m : Fin 6, perm6OfFin k = perm6OfFin (c42Pow m)) ↔ ∃ m : Fin 6, k = c42Pow m := by
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, perm6Equiv.injective hm⟩
    · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
  rw [hfin]
  have hdec : ∀ x : Fin 720, (∃ m : Fin 6, x = c42Pow m) ↔ inC42 x = true :=
    forall_fin720 (by decide)
  exact hdec k

/-- Exact bijection `Fin 6 ≃ canonC42` sending `m ↦ g^m` (`g = perm6OfFin 197`). -/
noncomputable def equivC42 : Fin 6 ≃ canonC42 :=
  Equiv.ofBijective
    (fun m => ⟨perm6OfFin (c42Pow m), (mem_canonC42_iff_exists _).mpr ⟨m, rfl⟩⟩)
    ⟨fun a b h => by
       have h1 : c42Pow a = c42Pow b := perm6Equiv.injective (congr_arg Subtype.val h)
       have hinj : ∀ x y : Fin 6, c42Pow x = c42Pow y → x = y := by decide
       exact hinj a b h1,
     fun σ => by
       obtain ⟨m, hm⟩ := (mem_canonC42_iff_exists σ.1).mp σ.2
       exact ⟨m, Subtype.ext hm.symm⟩⟩

private lemma equivC42_coe (m : Fin 6) : (equivC42 m).1 = perm6OfFin (c42Pow m) := rfl

private lemma finOfPerm6_one : finOfPerm6 (1 : Equiv.Perm (Fin 6)) = 0 := by
  apply perm6Equiv.injective
  change perm6OfFin (finOfPerm6 1) = perm6OfFin 0
  rw [perm6OfFin_finOfPerm6]
  decide

/-! ### Section 2: Pure-Polynomial Lemma 2.3 & `(2, 2, 2)` Unit-Diagonal Bounds -/

private lemma re_le_sqrt_normSq (z : ℂ) : z.re ≤ Real.sqrt (Complex.normSq z) := by
  have hsq : z.re ^ 2 ≤ Complex.normSq z := by
    simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
  have hs : Real.sqrt (Complex.normSq z) ^ 2 = Complex.normSq z :=
    Real.sq_sqrt (Complex.normSq_nonneg z)
  have hnn : 0 ≤ Real.sqrt (Complex.normSq z) := Real.sqrt_nonneg _
  nlinarith

private lemma neg_sqrt_normSq_le_re (z : ℂ) : -Real.sqrt (Complex.normSq z) ≤ z.re := by
  have h := re_le_sqrt_normSq (-z)
  rw [Complex.normSq_neg] at h
  simp only [Complex.neg_re] at h
  linarith

private lemma re_mul_le_of_normSq_le_one (w z : ℂ) (hw : Complex.normSq w ≤ 1) :
    (w * z).re ≤ Real.sqrt (Complex.normSq z) := by
  have h1 : (w * z).re ≤ Real.sqrt (Complex.normSq (w * z)) := re_le_sqrt_normSq (w * z)
  have h2 : Complex.normSq (w * z) ≤ Complex.normSq z := by
    rw [map_mul]
    nlinarith [Complex.normSq_nonneg z]
  exact le_trans h1 (Real.sqrt_le_sqrt h2)

private lemma perm_fin3_explicit (N : Matrix (Fin 3) (Fin 3) ℂ) :
    N.permanent =
      N 0 0 * N 1 1 * N 2 2 + N 0 0 * N 1 2 * N 2 1 +
      N 0 1 * N 1 0 * N 2 2 + N 0 1 * N 1 2 * N 2 0 +
      N 0 2 * N 1 0 * N 2 1 + N 0 2 * N 1 1 * N 2 0 := by
  rw [permanent_eq_sum_permProd]
  let p3 : Fin 6 → Equiv.Perm (Fin 3)
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Equiv.swap 1 2
    | ⟨2, _⟩ => Equiv.swap 0 1
    | ⟨3, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
    | ⟨4, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1
    | ⟨5, _⟩ => Equiv.swap 0 2
  have hbij : Function.Bijective p3 := by decide
  let e3 : Fin 6 ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective p3 hbij
  rw [← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fin.sum_univ_six]
  simp only [e3, Equiv.ofBijective_apply, permProd, Fin.prod_univ_three]
  have hp0 : ∀ i : Fin 3, p3 0 i = ![0, 1, 2] i := by decide
  have hp1 : ∀ i : Fin 3, p3 1 i = ![0, 2, 1] i := by decide
  have hp2 : ∀ i : Fin 3, p3 2 i = ![1, 0, 2] i := by decide
  have hp3 : ∀ i : Fin 3, p3 3 i = ![1, 2, 0] i := by decide
  have hp4 : ∀ i : Fin 3, p3 4 i = ![2, 0, 1] i := by decide
  have hp5 : ∀ i : Fin 3, p3 5 i = ![2, 1, 0] i := by decide
  simp only [hp0, hp1, hp2, hp3, hp4, hp5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- **Lemma 2.3 (Pure-Polynomial Sharp `3 × 3` Cycle-Modulus Bound):**
For every `3 × 3` Hermitian PSD matrix `N` with unit diagonals (`N i i = 1`),
`1 + 4 * √(normSq (N 0 1 * N 1 2 * N 2 0)) ≤ N.permanent.re`. -/
lemma unit_fin3_perm_ge_one_add_four_cycle {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : N.PosSemidef) (hunit : ∀ i : Fin 3, N i i = 1) :
    1 + 4 * Real.sqrt (Complex.normSq (N 0 1 * N 1 2 * N 2 0)) ≤ N.permanent.re := by
  let x0 : ℝ := Complex.normSq (N 0 1)
  let x1 : ℝ := Complex.normSq (N 1 2)
  let x2 : ℝ := Complex.normSq (N 2 0)
  let s : ℝ := x0 + x1 + x2
  let z : ℂ := N 0 1 * N 1 2 * N 2 0
  let p : ℝ := Real.sqrt (Complex.normSq z)
  have hx0_nn : 0 ≤ x0 := Complex.normSq_nonneg _
  have hx1_nn : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2_nn : 0 ≤ x2 := Complex.normSq_nonneg _
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hx0_le : x0 ≤ 1 := by
    have h := psd_2x2_det_re_nonneg hN 0 1
    simpa [x0, hunit 0, hunit 1] using h
  have hx1_le : x1 ≤ 1 := by
    have h := psd_2x2_det_re_nonneg hN 1 2
    simpa [x1, hunit 1, hunit 2] using h
  have hx2_le : x2 ≤ 1 := by
    have h := psd_2x2_det_re_nonneg hN 2 0
    simpa [x2, hunit 2, hunit 0] using h
  have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
  have hp_sq : p ^ 2 = x0 * x1 * x2 := by
    dsimp [p, z, x0, x1, x2]
    rw [Real.sq_sqrt (Complex.normSq_nonneg _), map_mul, map_mul]
  have hp_le_one : p ≤ 1 := by
    have h12 : x0 * x1 ≤ 1 := mul_le_one₀ hx0_le hx1_nn hx1_le
    have h123 : x0 * x1 * x2 ≤ 1 := mul_le_one₀ h12 hx2_nn hx2_le
    nlinarith [hp_sq]
  have h10 : N 1 0 = star (N 0 1) := (hN.isHermitian.apply 1 0).symm
  have h21 : N 2 1 = star (N 1 2) := (hN.isHermitian.apply 2 1).symm
  have h02 : N 0 2 = star (N 2 0) := (hN.isHermitian.apply 0 2).symm
  have hbar_z : N 0 2 * N 1 0 * N 2 1 = star z := by
    dsimp [z]; rw [h02, h10, h21]; simp only [Complex.star_def, map_mul]; ring
  have hperm_re : N.permanent.re = 1 + s + 2 * z.re := by
    rw [perm_fin3_explicit, hunit 0, hunit 1, hunit 2]
    have ha : (1 * N 1 2 * N 2 1).re = x1 := by
      rw [h21]; simp [x1, Complex.mul_re, Complex.normSq_apply]
    have hb : (N 0 1 * N 1 0 * 1).re = x0 := by
      rw [h10]; simp [x0, Complex.mul_re, Complex.normSq_apply]
    have hc : (N 0 2 * 1 * N 2 0).re = x2 := by
      rw [h02]; simp [x2, Complex.mul_re, Complex.normSq_apply]
    have hd : (N 0 2 * N 1 0 * N 2 1).re = z.re := by
      rw [hbar_z]; simp
    simp only [Complex.add_re, ha, hb, hc, hd]
    have h1 : (1 * 1 * 1 : ℂ).re = 1 := by norm_num
    rw [h1]; dsimp [s, z]; ring
  have hdet_nn : 0 ≤ N.det.re := (Complex.le_def.mp hN.det_nonneg).1
  have hdet_re : N.det.re = 1 - s + 2 * z.re := by
    rw [Matrix.det_fin_three, hunit 0, hunit 1, hunit 2]
    have ha : (1 * N 1 2 * N 2 1).re = x1 := by
      rw [h21]; simp [x1, Complex.mul_re, Complex.normSq_apply]
    have hb : (N 0 1 * N 1 0 * 1).re = x0 := by
      rw [h10]; simp [x0, Complex.mul_re, Complex.normSq_apply]
    have hc : (N 0 2 * 1 * N 2 0).re = x2 := by
      rw [h02]; simp [x2, Complex.mul_re, Complex.normSq_apply]
    have hd : (N 0 2 * N 1 0 * N 2 1).re = z.re := by
      rw [hbar_z]; simp
    simp only [Complex.add_re, Complex.sub_re, ha, hb, hc, hd]
    have h1 : (1 * 1 * 1 : ℂ).re = 1 := by norm_num
    rw [h1]; dsimp [s, z]; ring
  have hz_ge : -p ≤ z.re := neg_sqrt_normSq_le_re z
  have hlb1 : 1 + s - 2 * p ≤ N.permanent.re := by linarith
  have hlb2 : 2 * s ≤ N.permanent.re := by linarith
  have hamgm : 27 * p ^ 2 ≤ s ^ 3 := by
    rw [hp_sq]
    have hid : s ^ 3 - 27 * (x0 * x1 * x2) =
        s * ((x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2) / 2 +
        3 * x0 * (x1 - x2) ^ 2 + 3 * x1 * (x2 - x0) ^ 2 + 3 * x2 * (x0 - x1) ^ 2 := by
      dsimp [s]; ring
    have hnn : 0 ≤ s ^ 3 - 27 * (x0 * x1 * x2) := by
      rw [hid]
      have hsq1 : 0 ≤ (x0 - x1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (x1 - x2) ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ (x2 - x0) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  change 1 + 4 * p ≤ N.permanent.re
  by_contra hlt
  push Not at hlt
  have hs1 : s < 6 * p := by linarith
  have hs2 : 2 * s < 1 + 4 * p := by linarith
  by_cases hp8 : p ≤ 1 / 8
  · have hcube : s ^ 3 < (6 * p) ^ 3 := pow_lt_pow_left₀ hs1 hs_nn (by decide)
    have h216 : (6 * p) ^ 3 ≤ 27 * p ^ 2 := by nlinarith [sq_nonneg p]
    linarith
  · push Not at hp8
    have hcube : (2 * s) ^ 3 < (1 + 4 * p) ^ 3 := pow_lt_pow_left₀ hs2 (by linarith) (by decide)
    have h8s : 216 * p ^ 2 ≤ (2 * s) ^ 3 := by linarith
    have hfac : (1 + 4 * p) ^ 3 - 216 * p ^ 2 = (8 * p - 1) * (8 * p * (p - 1) - 12 * p - 1) := by ring
    have hneg : (1 + 4 * p) ^ 3 - 216 * p ^ 2 < 0 := by
      rw [hfac]
      have ha : 0 < 8 * p - 1 := by linarith
      have hb : 8 * p * (p - 1) - 12 * p - 1 < 0 := by nlinarith
      nlinarith
    linarith

private lemma unit_fin2_perm_re {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosSemidef)
    (h0 : B 0 0 = 1) (h1 : B 1 1 = 1) :
    B.permanent.re = 1 + Complex.normSq (B 0 1) := by
  have h10 : B 1 0 = star (B 0 1) := (hB.isHermitian.apply 1 0).symm
  rw [permanent_eq_sum_permProd]
  let e2 : Fin 2 ≃ Equiv.Perm (Fin 2) :=
    Equiv.ofBijective (fun i : Fin 2 => if i = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) (by decide)
  rw [← Fintype.sum_equiv e2 _ _ (fun _ => rfl), Fin.sum_univ_two]
  simp only [e2, Equiv.ofBijective_apply, permProd, Fin.prod_univ_two, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, h0, h1, h10]
  simp [Complex.mul_re, Complex.normSq_apply]

/-- Unit-diagonal `(2, 2, 2)` matching lower bound `1 + 7 x0 x1 x2 ≤ M.permanent.re`. -/
private lemma unit_matching_222_bound {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) (π : Equiv.Perm (Fin 6)) :
    1 + 7 * (Complex.normSq (M (π 0) (π 1)) * Complex.normSq (M (π 2) (π 3)) *
      Complex.normSq (M (π 4) (π 5))) ≤ M.permanent.re := by
  let M' := M.submatrix π π
  have hM' : M'.PosSemidef := hM.submatrix π
  have h222 := defs6_lieb_block_2_2_2 hM'
  rw [permanent_submatrix_perm M π] at h222
  let B0 := M'.submatrix ![0, 1] ![0, 1]
  let B1 := M'.submatrix ![2, 3] ![2, 3]
  let B2 := M'.submatrix ![4, 5] ![4, 5]
  have hB0 : B0.PosSemidef := hM'.submatrix ![0, 1]
  have hB1 : B1.PosSemidef := hM'.submatrix ![2, 3]
  have hB2 : B2.PosSemidef := hM'.submatrix ![4, 5]
  have hr0 : B0.permanent.re = 1 + Complex.normSq (M (π 0) (π 1)) :=
    unit_fin2_perm_re hB0 (hunit (π 0)) (hunit (π 1))
  have hr1 : B1.permanent.re = 1 + Complex.normSq (M (π 2) (π 3)) :=
    unit_fin2_perm_re hB1 (hunit (π 2)) (hunit (π 3))
  have hr2 : B2.permanent.re = 1 + Complex.normSq (M (π 4) (π 5)) :=
    unit_fin2_perm_re hB2 (hunit (π 4)) (hunit (π 5))
  have hi0 := permanent_im_eq_zero hB0.isHermitian
  have hi1 := permanent_im_eq_zero hB1.isHermitian
  have hi2 := permanent_im_eq_zero hB2.isHermitian
  have hprod : (B0.permanent * B1.permanent * B2.permanent).re =
      B0.permanent.re * B1.permanent.re * B2.permanent.re := by
    simp [Complex.mul_re, hi0, hi1, hi2]
  rw [hprod, hr0, hr1, hr2] at h222
  set x0 := Complex.normSq (M (π 0) (π 1))
  set x1 := Complex.normSq (M (π 2) (π 3))
  set x2 := Complex.normSq (M (π 4) (π 5))
  have hx0_nn : 0 ≤ x0 := Complex.normSq_nonneg _
  have hx1_nn : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2_nn : 0 ≤ x2 := Complex.normSq_nonneg _
  have hx0_le : x0 ≤ 1 := by simpa [x0, hunit (π 0), hunit (π 1)] using psd_2x2_det_re_nonneg hM (π 0) (π 1)
  have hx1_le : x1 ≤ 1 := by simpa [x1, hunit (π 2), hunit (π 3)] using psd_2x2_det_re_nonneg hM (π 2) (π 3)
  have hx2_le : x2 ≤ 1 := by simpa [x2, hunit (π 4), hunit (π 5)] using psd_2x2_det_re_nonneg hM (π 4) (π 5)
  have h7 : 1 + 7 * (x0 * x1 * x2) ≤ (1 + x0) * (1 + x1) * (1 + x2) := by
    have hdiff : (1 + x0) * (1 + x1) * (1 + x2) - (1 + 7 * (x0 * x1 * x2)) =
        x0 * (1 - x1 * x2) + x1 * (1 - x0 * x2) + x2 * (1 - x0 * x1) +
        x0 * x1 * (1 - x2) + x1 * x2 * (1 - x0) + x2 * x0 * (1 - x1) := by ring
    have h01 : x0 * x1 ≤ 1 := mul_le_one₀ hx0_le hx1_nn hx1_le
    have h12 : x1 * x2 ≤ 1 := mul_le_one₀ hx1_le hx2_nn hx2_le
    have h20 : x2 * x0 ≤ 1 := mul_le_one₀ hx2_le hx0_nn hx0_le
    have hnn : 0 ≤ (1 + x0) * (1 + x1) * (1 + x2) - (1 + 7 * (x0 * x1 * x2)) := by
      rw [hdiff]
      linarith [mul_nonneg hx0_nn (sub_nonneg.mpr h12),
        mul_nonneg hx1_nn (sub_nonneg.mpr h20),
        mul_nonneg hx2_nn (sub_nonneg.mpr h01),
        mul_nonneg (mul_nonneg hx0_nn hx1_nn) (sub_nonneg.mpr hx2_le),
        mul_nonneg (mul_nonneg hx1_nn hx2_nn) (sub_nonneg.mpr hx0_le),
        mul_nonneg (mul_nonneg hx2_nn hx0_nn) (sub_nonneg.mpr hx1_le)]
    linarith
  exact le_trans h7 h222

/-! ### Section 3: Standard 6-Cycle Unit-Diagonal Bound & Diagonal Normalization -/

private def stdC6 : Fin 6 → Fin 720
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 153
  | ⟨2, _⟩ => 304
  | ⟨3, _⟩ => 450
  | ⟨4, _⟩ => 576
  | ⟨5, _⟩ => 600

private lemma stdC6_conj_c42Pow :
    ∀ m : Fin 6, perm6OfFin 15 * perm6OfFin (stdC6 m) * (perm6OfFin 15)⁻¹ = perm6OfFin (c42Pow m) := by
  decide

private lemma unit_stdC6_bound {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1)
    (w : Fin 6 → ℂ) (hw0 : w 0 = 1) (hwn : ∀ m : Fin 6, Complex.normSq (w m) ≤ 1) :
    (∑ m : Fin 6, w m * permProd M (perm6OfFin (stdC6 m))).re ≤ M.permanent.re := by
  -- Evaluate the 6 permutation products explicitly
  have hp0 : permProd M (perm6OfFin (stdC6 0)) = 1 := by
    have h1 : perm6OfFin (stdC6 0) = 1 := by decide
    rw [h1]; unfold permProd; simp [hunit]
  have hp1 : permProd M (perm6OfFin (stdC6 1)) =
      M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0 := by
    unfold permProd; rw [Fin.prod_univ_six]
    simp only [show perm6OfFin (stdC6 1) 0 = 1 by decide, show perm6OfFin (stdC6 1) 1 = 2 by decide, show perm6OfFin (stdC6 1) 2 = 3 by decide, show perm6OfFin (stdC6 1) 3 = 4 by decide, show perm6OfFin (stdC6 1) 4 = 5 by decide, show perm6OfFin (stdC6 1) 5 = 0 by decide]
  have hp2 : permProd M (perm6OfFin (stdC6 2)) =
      (M 0 2 * M 2 4 * M 4 0) * (M 1 3 * M 3 5 * M 5 1) := by
    unfold permProd; rw [Fin.prod_univ_six]
    simp only [show perm6OfFin (stdC6 2) 0 = 2 by decide, show perm6OfFin (stdC6 2) 1 = 3 by decide, show perm6OfFin (stdC6 2) 2 = 4 by decide, show perm6OfFin (stdC6 2) 3 = 5 by decide, show perm6OfFin (stdC6 2) 4 = 0 by decide, show perm6OfFin (stdC6 2) 5 = 1 by decide]; ring
  have hp3 : permProd M (perm6OfFin (stdC6 3)) =
      (M 0 3 * M 3 0) * (M 1 4 * M 4 1) * (M 2 5 * M 5 2) := by
    unfold permProd; rw [Fin.prod_univ_six]
    simp only [show perm6OfFin (stdC6 3) 0 = 3 by decide, show perm6OfFin (stdC6 3) 1 = 4 by decide, show perm6OfFin (stdC6 3) 2 = 5 by decide, show perm6OfFin (stdC6 3) 3 = 0 by decide, show perm6OfFin (stdC6 3) 4 = 1 by decide, show perm6OfFin (stdC6 3) 5 = 2 by decide]; ring
  have hp4 : permProd M (perm6OfFin (stdC6 4)) =
      star ((M 0 2 * M 2 4 * M 4 0) * (M 1 3 * M 3 5 * M 5 1)) := by
    unfold permProd; rw [Fin.prod_univ_six]
    simp only [show perm6OfFin (stdC6 4) 0 = 4 by decide, show perm6OfFin (stdC6 4) 1 = 5 by decide, show perm6OfFin (stdC6 4) 2 = 0 by decide, show perm6OfFin (stdC6 4) 3 = 1 by decide, show perm6OfFin (stdC6 4) 4 = 2 by decide, show perm6OfFin (stdC6 4) 5 = 3 by decide]
    have hH : ∀ i j : Fin 6, M j i = star (M i j) := fun i j => (hM.isHermitian.apply j i).symm
    rw [hH 4 0, hH 5 1, hH 0 2, hH 1 3, hH 2 4, hH 3 5]
    simp only [star_mul']; ring
  have hp5 : permProd M (perm6OfFin (stdC6 5)) =
      star (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0) := by
    unfold permProd; rw [Fin.prod_univ_six]
    simp only [show perm6OfFin (stdC6 5) 0 = 5 by decide, show perm6OfFin (stdC6 5) 1 = 0 by decide, show perm6OfFin (stdC6 5) 2 = 1 by decide, show perm6OfFin (stdC6 5) 3 = 2 by decide, show perm6OfFin (stdC6 5) 4 = 3 by decide, show perm6OfFin (stdC6 5) 5 = 4 by decide]
    have hH : ∀ i j : Fin 6, M j i = star (M i j) := fun i j => (hM.isHermitian.apply j i).symm
    rw [hH 5 0, hH 0 1, hH 1 2, hH 2 3, hH 3 4, hH 4 5]
    simp only [star_mul']; ring
  -- Define the cycle and matching quantities
  let z1 : ℂ := M 0 2 * M 2 4 * M 4 0
  let z2 : ℂ := M 1 3 * M 3 5 * M 5 1
  let p1 : ℝ := Real.sqrt (Complex.normSq z1)
  let p2 : ℝ := Real.sqrt (Complex.normSq z2)
  let P1 : ℝ := Complex.normSq (M 0 1) * Complex.normSq (M 2 3) * Complex.normSq (M 4 5)
  let P2 : ℝ := Complex.normSq (M 1 2) * Complex.normSq (M 3 4) * Complex.normSq (M 5 0)
  let Pdiag : ℝ := Complex.normSq (M 0 3) * Complex.normSq (M 1 4) * Complex.normSq (M 2 5)
  have hP1_nn : 0 ≤ P1 :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hP2_nn : 0 ≤ P2 :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hPd_nn : 0 ≤ Pdiag :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  -- Bound #1: Lieb (3,3) on {0,2,4} ⊔ {1,3,5} + Lemma 2.3 -> per(M) ≥ 1 + 24 p1 p2
  have hB33 : 1 + 24 * (p1 * p2) ≤ M.permanent.re := by
    let π33 : Equiv.Perm (Fin 6) := perm6OfFin 36
    let M33 := M.submatrix π33 π33
    have hM33 : M33.PosSemidef := hM.submatrix π33
    have h33 := defs6_lieb_block_3_3 hM33
    rw [permanent_submatrix_perm M π33] at h33
    let N1 := M33.submatrix ![0, 1, 2] ![0, 1, 2]
    let N2 := M33.submatrix ![3, 4, 5] ![3, 4, 5]
    have hN1 : N1.PosSemidef := hM33.submatrix ![0, 1, 2]
    have hN2 : N2.PosSemidef := hM33.submatrix ![3, 4, 5]
    have hπ33 : π33 0 = 0 ∧ π33 1 = 2 ∧ π33 2 = 4 ∧ π33 3 = 1 ∧ π33 4 = 3 ∧ π33 5 = 5 := by decide
    have hu1 : ∀ i : Fin 3, N1 i i = 1 := fun i => hunit _
    have hu2 : ∀ i : Fin 3, N2 i i = 1 := fun i => hunit _
    have hl1 := unit_fin3_perm_ge_one_add_four_cycle hN1 hu1
    have hl2 := unit_fin3_perm_ge_one_add_four_cycle hN2 hu2
    have hz1_eq : N1 0 1 * N1 1 2 * N1 2 0 = z1 := by
      simp [N1, M33, z1, Matrix.submatrix_apply, hπ33]
    have hz2_eq : N2 0 1 * N2 1 2 * N2 2 0 = z2 := by
      simp [N2, M33, z2, Matrix.submatrix_apply, hπ33]
    rw [hz1_eq] at hl1; rw [hz2_eq] at hl2
    have hi1 := permanent_im_eq_zero hN1.isHermitian
    have hi2 := permanent_im_eq_zero hN2.isHermitian
    have hprod_re : (N1.permanent * N2.permanent).re = N1.permanent.re * N2.permanent.re := by
      simp [Complex.mul_re, hi1, hi2]
    rw [hprod_re] at h33
    have hp1_nn : 0 ≤ p1 := Real.sqrt_nonneg _
    have hp2_nn : 0 ≤ p2 := Real.sqrt_nonneg _
    have hns_le1 : ∀ i j : Fin 6, Complex.normSq (M i j) ≤ 1 := fun i j => by
      simpa [hunit i, hunit j] using psd_2x2_det_re_nonneg hM i j
    have hp1_le : p1 ≤ 1 := by
      have hsq : p1 ^ 2 = Complex.normSq (M 0 2) * Complex.normSq (M 2 4) * Complex.normSq (M 4 0) := by
        dsimp [p1, z1]; rw [Real.sq_sqrt (Complex.normSq_nonneg _), map_mul, map_mul]
      have hle : Complex.normSq (M 0 2) * Complex.normSq (M 2 4) * Complex.normSq (M 4 0) ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (hns_le1 0 2) (Complex.normSq_nonneg _) (hns_le1 2 4))
          (Complex.normSq_nonneg _) (hns_le1 4 0)
      nlinarith
    have hp2_le : p2 ≤ 1 := by
      have hsq : p2 ^ 2 = Complex.normSq (M 1 3) * Complex.normSq (M 3 5) * Complex.normSq (M 5 1) := by
        dsimp [p2, z2]; rw [Real.sq_sqrt (Complex.normSq_nonneg _), map_mul, map_mul]
      have hle : Complex.normSq (M 1 3) * Complex.normSq (M 3 5) * Complex.normSq (M 5 1) ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (hns_le1 1 3) (Complex.normSq_nonneg _) (hns_le1 3 5))
          (Complex.normSq_nonneg _) (hns_le1 5 1)
      nlinarith
    have hmul : (1 + 4 * p1) * (1 + 4 * p2) ≤ N1.permanent.re * N2.permanent.re :=
      mul_le_mul hl1 hl2 (by linarith) (by linarith)
    have h24 : 1 + 24 * (p1 * p2) ≤ (1 + 4 * p1) * (1 + 4 * p2) := by
      have hdiff : (1 + 4 * p1) * (1 + 4 * p2) - (1 + 24 * (p1 * p2)) =
          4 * (p1 * (1 - p2) + p2 * (1 - p1)) := by ring
      nlinarith
    exact le_trans h24 (le_trans hmul h33)
  -- Bounds #2, #3, #4: (2, 2, 2) matching bounds on M_diag, M_1, M_2
  have hBdiag : 1 + 7 * Pdiag ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 50)
    simpa [Pdiag, show perm6OfFin 50 0 = 0 by decide, show perm6OfFin 50 1 = 3 by decide, show perm6OfFin 50 2 = 1 by decide, show perm6OfFin 50 3 = 4 by decide, show perm6OfFin 50 4 = 2 by decide, show perm6OfFin 50 5 = 5 by decide] using h
  have hBM1 : 1 + 7 * P1 ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit 1
    simpa [P1] using h
  have hBM2 : 1 + 7 * P2 ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 153)
    simpa [P2, show perm6OfFin 153 0 = 1 by decide, show perm6OfFin 153 1 = 2 by decide, show perm6OfFin 153 2 = 3 by decide, show perm6OfFin 153 3 = 4 by decide, show perm6OfFin 153 4 = 5 by decide, show perm6OfFin 153 5 = 0 by decide] using h
  -- Upper-bound each of the 6 terms on the LHS
  have ht0 : (w 0 * permProd M (perm6OfFin (stdC6 0))).re = 1 := by
    rw [hw0, hp0, one_mul]; norm_num
  have ht2 : (w 2 * permProd M (perm6OfFin (stdC6 2))).re ≤ p1 * p2 := by
    rw [hp2]
    have h := re_mul_le_of_normSq_le_one (w 2) (z1 * z2) (hwn 2)
    have hsq : Real.sqrt (Complex.normSq (z1 * z2)) = p1 * p2 := by
      rw [map_mul, Real.sqrt_mul (Complex.normSq_nonneg z1)]
    rwa [hsq] at h
  have ht4 : (w 4 * permProd M (perm6OfFin (stdC6 4))).re ≤ p1 * p2 := by
    rw [hp4]
    have h := re_mul_le_of_normSq_le_one (w 4) (star (z1 * z2)) (hwn 4)
    have hsq : Real.sqrt (Complex.normSq (star (z1 * z2))) = p1 * p2 := by
      rw [Complex.star_def, Complex.normSq_conj, map_mul, Real.sqrt_mul (Complex.normSq_nonneg z1)]
    rwa [hsq] at h
  have ht3 : (w 3 * permProd M (perm6OfFin (stdC6 3))).re ≤ Pdiag := by
    rw [hp3]
    have hH : ∀ i j : Fin 6, M j i = star (M i j) := fun i j => (hM.isHermitian.apply j i).symm
    have hprod_eq : (M 0 3 * M 3 0) * (M 1 4 * M 4 1) * (M 2 5 * M 5 2) = (Pdiag : ℂ) := by
      rw [hH 0 3, hH 1 4, hH 2 5]
      simp only [Complex.star_def, Complex.mul_conj]
      dsimp [Pdiag]; push_cast; rfl
    rw [hprod_eq, mul_comm, Complex.re_ofReal_mul]
    have hw3 : (w 3).re ≤ 1 := by
      have hsq : (w 3).re ^ 2 ≤ Complex.normSq (w 3) := by
        simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
      nlinarith [hwn 3]
    nlinarith
  have h15_bound : ∀ (u : ℂ) (hu : Complex.normSq u ≤ 1) (z : ℂ) (hz : Complex.normSq z = P1 * P2),
      2 * (u * z).re ≤ P1 + P2 := by
    intro u hu z hz
    have hsq : ((u * z).re) ^ 2 ≤ Complex.normSq (u * z) := by
      simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
    have hmul : Complex.normSq (u * z) ≤ P1 * P2 := by
      rw [map_mul, hz]; nlinarith [mul_nonneg hP1_nn hP2_nn]
    nlinarith [sq_nonneg (P1 - P2)]
  have hns_z6 : Complex.normSq (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0) = P1 * P2 := by
    simp only [map_mul, P1, P2]; ring
  have ht1 : 2 * (w 1 * permProd M (perm6OfFin (stdC6 1))).re ≤ P1 + P2 := by
    rw [hp1]; exact h15_bound (w 1) (hwn 1) _ hns_z6
  have ht5 : 2 * (w 5 * permProd M (perm6OfFin (stdC6 5))).re ≤ P1 + P2 := by
    rw [hp5]; exact h15_bound (w 5) (hwn 5) _ (by rw [Complex.star_def, Complex.normSq_conj, hns_z6])
  -- Combine all 4 lower bounds with weights 1/4 each
  rw [Fin.sum_univ_six]
  simp only [Complex.add_re]
  linarith [mul_nonneg (Real.sqrt_nonneg (Complex.normSq z1)) (Real.sqrt_nonneg (Complex.normSq z2))]

open scoped Classical in
/-- **Universal `canonC42` (`C_6`) Permanental Dominance (All 6 Irreducible Characters):**
For EVERY function `χ : canonC42 → ℂ` with `χ 1 = 1` and `Complex.normSq (χ σ) ≤ 1` for all `σ`,
`(d_chi_H canonC42 χ A).re ≤ A.permanent.re` holds for every `6 × 6` Hermitian PSD matrix `A`. -/
theorem dominance_canonC42_of_normSq_le_one (χ : canonC42 → ℂ)
    (h1 : χ 1 = 1) (hnorm : ∀ σ : canonC42, Complex.normSq (χ σ) ≤ 1)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 χ A).re ≤ A.permanent.re := by
  let π : Equiv.Perm (Fin 6) := perm6OfFin 15
  let B : Matrix (Fin 6) (Fin 6) ℂ := A.submatrix π π
  have hB : B.PosSemidef := hA.submatrix π
  have hBperm : B.permanent = A.permanent := permanent_submatrix_perm A π
  let w : Fin 6 → ℂ := fun m => χ (equivC42 m)
  have hw0 : w 0 = 1 := by
    have heq : equivC42 0 = 1 := by apply Subtype.ext; change perm6OfFin 0 = 1; decide
    dsimp [w]; rw [heq, h1]
  have hwn : ∀ m : Fin 6, Complex.normSq (w m) ≤ 1 := fun m => hnorm (equivC42 m)
  have hd_eq : d_chi_H canonC42 χ A = ∑ m : Fin 6, w m * permProd B (perm6OfFin (stdC6 m)) := by
    unfold d_chi_H
    rw [h1, inv_one, one_mul, ← Fintype.sum_equiv equivC42 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [w, B]
    rw [equivC42_coe, permProd_submatrix, stdC6_conj_c42Pow m]
  rw [hd_eq, ← hBperm]
  by_cases hzero : ∃ i : Fin 6, (B i i).re = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hrow : ∀ j : Fin 6, B i₀ j = 0 := fun j => by
      have h2 := psd_2x2_det_re_nonneg hB i₀ j
      rw [hi₀, zero_mul] at h2
      exact Complex.normSq_eq_zero.mp (le_antisymm h2 (Complex.normSq_nonneg _))
    have hpp0 : ∀ σ : Equiv.Perm (Fin 6), permProd B σ = 0 := fun σ => by
      unfold permProd
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hrow (σ i₀))
    have hP0 : B.permanent = 0 := by
      rw [permanent_eq_sum_permProd]; simp [hpp0]
    simp [hpp0, hP0]
  · push Not at hzero
    have hpos : ∀ i : Fin 6, 0 < (B i i).re := fun i =>
      lt_of_le_of_ne (psd_diag_re_nonneg hB i) (Ne.symm (hzero i))
    let d : Fin 6 → ℝ := fun i => (Real.sqrt (B i i).re)⁻¹
    have hd_pos : ∀ i : Fin 6, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
    let D : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
    let M : Matrix (Fin 6) (Fin 6) ℂ := Dᴴ * B * D
    have hM_psd : M.PosSemidef := by
      obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
      have hMeq : M = (U * D)ᴴ * (U * D) := by
        dsimp only [M]
        rw [hU, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hMeq]
      exact Matrix.posSemidef_conjTranspose_mul_self (U * D)
    have hM_entry : ∀ i j : Fin 6, M i j = ((d i * d j : ℝ) : ℂ) * B i j := by
      intro i j
      simp only [M, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hM_unit : ∀ i : Fin 6, M i i = 1 := by
      intro i
      rw [hM_entry i i]
      have hBii : B i i = ((B i i).re : ℂ) := Complex.ext rfl (psd_diag_im_eq_zero hB i)
      rw [hBii]
      have hsr : d i * d i * (B i i).re = 1 := by
        dsimp [d]
        have hsq : Real.sqrt (B i i).re * Real.sqrt (B i i).re = (B i i).re :=
          Real.mul_self_sqrt (hpos i).le
        have hne : Real.sqrt (B i i).re ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp [hne]; linarith
      rw [← Complex.ofReal_mul]
      exact_mod_cast hsr
    let cscale : ℝ := ∏ i : Fin 6, d i ^ 2
    have hcscale_pos : 0 < cscale := Finset.prod_pos fun i _ => pow_pos (hd_pos i) 2
    have hpp_scale : ∀ σ : Equiv.Perm (Fin 6), permProd M σ = (cscale : ℂ) * permProd B σ := by
      intro σ
      unfold permProd
      simp_rw [hM_entry, Finset.prod_mul_distrib]
      congr 1
      have hprod_d : (∏ i : Fin 6, d i * d (σ i)) = cscale := by
        rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _ _ (fun _ => rfl)]
        dsimp [cscale]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by ring
      rw [← hprod_d]
      push_cast; rfl
    have hM_perm : M.permanent = (cscale : ℂ) * B.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => hpp_scale σ
    have hM_lhs : ∑ m : Fin 6, w m * permProd M (perm6OfFin (stdC6 m)) =
        (cscale : ℂ) * ∑ m : Fin 6, w m * permProd B (perm6OfFin (stdC6 m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [hpp_scale]; ring
    have hbound := unit_stdC6_bound hM_psd hM_unit w hw0 hwn
    rw [hM_lhs, hM_perm, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hbound
    exact le_of_mul_le_mul_left hbound hcscale_pos

/-! ### Section 4: Master Exports for `C6_zeta6` (`#42 ch2`) and `C6_omega` (`#42 ch4`) -/

/-- Exact Eisenstein values of `#42 ch2` (`C6_zeta6`) on `Fin 720` (`0` outside `canonC42`). -/
def chiZOmega_C42_ch2 (k : Fin 720) : ZOmega :=
  if k.1 == 0 then ⟨1, 0⟩
  else if k.1 == 197 then ⟨1, 1⟩
  else if k.1 == 262 then ⟨0, -1⟩
  else if k.1 == 475 then ⟨-1, 0⟩
  else if k.1 == 561 then ⟨0, 1⟩
  else if k.1 == 662 then ⟨-1, -1⟩
  else ⟨0, 0⟩

/-- Exact Eisenstein values of `#42 ch4` (`C6_omega`) on `Fin 720` (`0` outside `canonC42`). -/
def chiZOmega_C42_ch4 (k : Fin 720) : ZOmega :=
  if k.1 == 0 then ⟨1, 0⟩
  else if k.1 == 197 then ⟨0, 1⟩
  else if k.1 == 262 then ⟨-1, -1⟩
  else if k.1 == 475 then ⟨1, 0⟩
  else if k.1 == 561 then ⟨-1, -1⟩
  else if k.1 == 662 then ⟨0, 1⟩
  else ⟨0, 0⟩

noncomputable def chi_C42_ch2 (σ : canonC42) : ℂ := (chiZOmega_C42_ch2 (finOfPerm6 σ.1)).toC
noncomputable def chi_C42_ch4 (σ : canonC42) : ℂ := (chiZOmega_C42_ch4 (finOfPerm6 σ.1)).toC

private lemma zomega_unit_normSq (x : ZOmega)
    (h : x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ ∨ x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩) :
    Complex.normSq x.toC = 1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [ZOmega.toC, omega3, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, Complex.neg_re, Complex.neg_im, Int.cast_one, Int.cast_neg, Int.cast_zero]
    nlinarith [hsq3]

theorem dominance_C42_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 chi_C42_ch2 A).re ≤ A.permanent.re := by
  refine dominance_canonC42_of_normSq_le_one chi_C42_ch2 ?_ ?_ hA
  · simp [chi_C42_ch2, finOfPerm6_one, chiZOmega_C42_ch2, ZOmega.toC]
  · intro σ
    obtain ⟨m, hm⟩ := (mem_canonC42_iff_exists σ.1).mp σ.2
    have hfin : finOfPerm6 σ.1 = c42Pow m := by rw [hm, finOfPerm6_perm6OfFin]
    rw [chi_C42_ch2, hfin]
    have hcases : chiZOmega_C42_ch2 (c42Pow m) = ⟨1, 0⟩ ∨ chiZOmega_C42_ch2 (c42Pow m) = ⟨-1, 0⟩ ∨
        chiZOmega_C42_ch2 (c42Pow m) = ⟨0, 1⟩ ∨ chiZOmega_C42_ch2 (c42Pow m) = ⟨0, -1⟩ ∨
        chiZOmega_C42_ch2 (c42Pow m) = ⟨1, 1⟩ ∨ chiZOmega_C42_ch2 (c42Pow m) = ⟨-1, -1⟩ := by
      fin_cases m <;> decide
    rw [zomega_unit_normSq _ hcases]

theorem dominance_C42_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 chi_C42_ch4 A).re ≤ A.permanent.re := by
  refine dominance_canonC42_of_normSq_le_one chi_C42_ch4 ?_ ?_ hA
  · simp [chi_C42_ch4, finOfPerm6_one, chiZOmega_C42_ch4, ZOmega.toC]
  · intro σ
    obtain ⟨m, hm⟩ := (mem_canonC42_iff_exists σ.1).mp σ.2
    have hfin : finOfPerm6 σ.1 = c42Pow m := by rw [hm, finOfPerm6_perm6OfFin]
    rw [chi_C42_ch4, hfin]
    have hcases : chiZOmega_C42_ch4 (c42Pow m) = ⟨1, 0⟩ ∨ chiZOmega_C42_ch4 (c42Pow m) = ⟨-1, 0⟩ ∨
        chiZOmega_C42_ch4 (c42Pow m) = ⟨0, 1⟩ ∨ chiZOmega_C42_ch4 (c42Pow m) = ⟨0, -1⟩ ∨
        chiZOmega_C42_ch4 (c42Pow m) = ⟨1, 1⟩ ∨ chiZOmega_C42_ch4 (c42Pow m) = ⟨-1, -1⟩ := by
      fin_cases m <;> decide
    rw [zomega_unit_normSq _ hcases]

/-- Matching `CertsS6` certificate-sum interface for `C6_zeta6` (`#42 ch2`, `scale = 1`). -/
def cert_C6_zeta6_scale : ℕ := 1

def cert_C6_zeta6_target (k : Fin 720) : ZOmega :=
  ZOmega.add ⟨1, 0⟩ ⟨-(chiZOmega_C42_ch2 k).a, -(chiZOmega_C42_ch2 k).b⟩

/-- Matching `CertsS6` certificate-sum interface for `C6_omega` (`#42 ch4`, `scale = 1`). -/
def cert_C6_omega_scale : ℕ := 1

def cert_C6_omega_target (k : Fin 720) : ZOmega :=
  ZOmega.add ⟨1, 0⟩ ⟨-(chiZOmega_C42_ch4 k).a, -(chiZOmega_C42_ch4 k).b⟩

open scoped Classical in
private lemma cert_C42_sum_eq (f : Fin 720 → ZOmega)
    (hout : ∀ k : Fin 720, inC42 k = false → f k = ⟨0, 0⟩)
    (hf0 : (f 0).toC = 1) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    ∑ k : Fin 720, (ZOmega.add ⟨1, 0⟩ ⟨-(f k).a, -(f k).b⟩).toC * permProd A (perm6OfFin k) =
      A.permanent - d_chi_H canonC42 (fun σ => (f (finOfPerm6 σ.1)).toC) A := by
  have hterm : ∀ k : Fin 720,
      (ZOmega.add ⟨1, 0⟩ ⟨-(f k).a, -(f k).b⟩).toC = 1 - (f k).toC := fun k => by
    simp only [ZOmega.add, ZOmega.toC, Int.cast_add, Int.cast_neg, Int.cast_one]
    ring
  simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, one_mul]
  apply congrArg₂ (· - ·)
  · rw [permanent_eq_sum_permProd]
    exact Fintype.sum_equiv perm6Equiv _ _ (fun _ => rfl)
  · unfold d_chi_H
    dsimp only
    rw [Subgroup.coe_one, finOfPerm6_one, hf0, inv_one, one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 720 => inC42 k = true)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 720 => ¬ inC42 k = true),
        (f k).toC * permProd A (perm6OfFin k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hf : inC42 k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
      rw [hout k hf]; simp [ZOmega.toC]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k hk =>
        (⟨perm6OfFin k, (mem_canonC42_iff k).mpr (Finset.mem_filter.mp hk).2⟩ : canonC42))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact perm6Equiv.injective (congr_arg Subtype.val hab)
    · intro σ _
      refine ⟨finOfPerm6 σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← mem_canonC42_iff, perm6OfFin_finOfPerm6]; exact σ.2
      · apply Subtype.ext; exact perm6OfFin_finOfPerm6 σ.1
    · intro k _; simp [finOfPerm6_perm6OfFin]

theorem cert_C6_zeta6_nonneg {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, (cert_C6_zeta6_target k).toC * permProd A (perm6OfFin k)).re := by
  have heq := cert_C42_sum_eq chiZOmega_C42_ch2
    (forall_fin720 (by decide)) (by simp [chiZOmega_C42_ch2, ZOmega.toC]) A
  change 0 ≤ (∑ k : Fin 720, (ZOmega.add ⟨1, 0⟩ ⟨-(chiZOmega_C42_ch2 k).a, -(chiZOmega_C42_ch2 k).b⟩).toC *
    permProd A (perm6OfFin k)).re
  rw [heq, Complex.sub_re]
  have h := dominance_C42_ch2 hA
  unfold chi_C42_ch2 at h
  linarith

theorem cert_C6_omega_nonneg {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, (cert_C6_omega_target k).toC * permProd A (perm6OfFin k)).re := by
  have heq := cert_C42_sum_eq chiZOmega_C42_ch4
    (forall_fin720 (by decide)) (by simp [chiZOmega_C42_ch4, ZOmega.toC]) A
  change 0 ≤ (∑ k : Fin 720, (ZOmega.add ⟨1, 0⟩ ⟨-(chiZOmega_C42_ch4 k).a, -(chiZOmega_C42_ch4 k).b⟩).toC *
    permProd A (perm6OfFin k)).re
  rw [heq, Complex.sub_re]
  have h := dominance_C42_ch4 hA
  unfold chi_C42_ch4 at h
  linarith

/-! ### Section 5: Elementary Dominance for `canonC44` (`D_6` — `D6_+-`, `D6_-+`, `D6_--`) -/

/-- **Lemma 2.2 Step 3 (Pure-Polynomial `3 × 3` Bound):**
For every unit-diagonal `3 × 3` Hermitian PSD matrix `N`,
`1 + (2 / 3) * (normSq (N 0 1) + normSq (N 1 2) + normSq (N 2 0)) ≤ N.permanent.re`. -/
lemma unit_fin3_perm_ge_one_add_two_thirds_s {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : N.PosSemidef) (hunit : ∀ i : Fin 3, N i i = 1) :
    1 + (2 / 3 : ℝ) * (Complex.normSq (N 0 1) + Complex.normSq (N 1 2) + Complex.normSq (N 2 0)) ≤
      N.permanent.re := by
  let x0 : ℝ := Complex.normSq (N 0 1)
  let x1 : ℝ := Complex.normSq (N 1 2)
  let x2 : ℝ := Complex.normSq (N 2 0)
  let s : ℝ := x0 + x1 + x2
  let z : ℂ := N 0 1 * N 1 2 * N 2 0
  let p : ℝ := Real.sqrt (Complex.normSq z)
  have hx0_nn : 0 ≤ x0 := Complex.normSq_nonneg _
  have hx1_nn : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2_nn : 0 ≤ x2 := Complex.normSq_nonneg _
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
  have hp_sq : p ^ 2 = x0 * x1 * x2 := by
    dsimp [p, z, x0, x1, x2]
    rw [Real.sq_sqrt (Complex.normSq_nonneg _), map_mul, map_mul]
  have h10 : N 1 0 = star (N 0 1) := (hN.isHermitian.apply 1 0).symm
  have h21 : N 2 1 = star (N 1 2) := (hN.isHermitian.apply 2 1).symm
  have h02 : N 0 2 = star (N 2 0) := (hN.isHermitian.apply 0 2).symm
  have hbar_z : N 0 2 * N 1 0 * N 2 1 = star z := by
    dsimp [z]; rw [h02, h10, h21]; simp only [Complex.star_def, map_mul]; ring
  have hperm_re : N.permanent.re = 1 + s + 2 * z.re := by
    rw [perm_fin3_explicit, hunit 0, hunit 1, hunit 2]
    have ha : (1 * N 1 2 * N 2 1).re = x1 := by rw [h21]; simp [x1, Complex.mul_re, Complex.normSq_apply]
    have hb : (N 0 1 * N 1 0 * 1).re = x0 := by rw [h10]; simp [x0, Complex.mul_re, Complex.normSq_apply]
    have hc : (N 0 2 * 1 * N 2 0).re = x2 := by rw [h02]; simp [x2, Complex.mul_re, Complex.normSq_apply]
    have hd : (N 0 2 * N 1 0 * N 2 1).re = z.re := by rw [hbar_z]; simp
    simp only [Complex.add_re, ha, hb, hc, hd]
    have h1 : (1 * 1 * 1 : ℂ).re = 1 := by norm_num
    rw [h1]; dsimp [s, z]; ring
  have hdet_nn : 0 ≤ N.det.re := (Complex.le_def.mp hN.det_nonneg).1
  have hdet_re : N.det.re = 1 - s + 2 * z.re := by
    rw [Matrix.det_fin_three, hunit 0, hunit 1, hunit 2]
    have ha : (1 * N 1 2 * N 2 1).re = x1 := by rw [h21]; simp [x1, Complex.mul_re, Complex.normSq_apply]
    have hb : (N 0 1 * N 1 0 * 1).re = x0 := by rw [h10]; simp [x0, Complex.mul_re, Complex.normSq_apply]
    have hc : (N 0 2 * 1 * N 2 0).re = x2 := by rw [h02]; simp [x2, Complex.mul_re, Complex.normSq_apply]
    have hd : (N 0 2 * N 1 0 * N 2 1).re = z.re := by rw [hbar_z]; simp
    simp only [Complex.add_re, Complex.sub_re, ha, hb, hc, hd]
    have h1 : (1 * 1 * 1 : ℂ).re = 1 := by norm_num
    rw [h1]; dsimp [s, z]; ring
  have hz_ge : -p ≤ z.re := neg_sqrt_normSq_le_re z
  have hlb1 : 1 + s - 2 * p ≤ N.permanent.re := by linarith
  have hlb2 : 2 * s ≤ N.permanent.re := by linarith
  have hamgm : 27 * p ^ 2 ≤ s ^ 3 := by
    rw [hp_sq]
    have hid : s ^ 3 - 27 * (x0 * x1 * x2) =
        s * ((x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2) / 2 +
        3 * x0 * (x1 - x2) ^ 2 + 3 * x1 * (x2 - x0) ^ 2 + 3 * x2 * (x0 - x1) ^ 2 := by
      dsimp [s]; ring
    have hnn : 0 ≤ s ^ 3 - 27 * (x0 * x1 * x2) := by
      rw [hid]
      have hsq1 : 0 ≤ (x0 - x1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (x1 - x2) ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ (x2 - x0) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  change 1 + (2 / 3 : ℝ) * s ≤ N.permanent.re
  by_cases hs : (3 / 4 : ℝ) ≤ s
  · linarith
  · push Not at hs
    have h36 : 36 * p ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    have h6p : 6 * p ≤ s := by nlinarith
    linarith

private def c44Idx : Fin 12 → Fin 720
  | ⟨0, _⟩ => 0   | ⟨1, _⟩ => 228 | ⟨2, _⟩ => 697 | ⟨3, _⟩ => 538
  | ⟨4, _⟩ => 311 | ⟨5, _⟩ => 375 | ⟨6, _⟩ => 67  | ⟨7, _⟩ => 314
  | ⟨8, _⟩ => 635 | ⟨9, _⟩ => 136 | ⟨10, _⟩ => 598 | ⟨11, _⟩ => 415

private def stdD6 : Fin 12 → Fin 720
  | ⟨0, _⟩ => 0   | ⟨1, _⟩ => 153 | ⟨2, _⟩ => 304 | ⟨3, _⟩ => 450
  | ⟨4, _⟩ => 576 | ⟨5, _⟩ => 600 | ⟨6, _⟩ => 119 | ⟨7, _⟩ => 566
  | ⟨8, _⟩ => 269 | ⟨9, _⟩ => 143 | ⟨10, _⟩ => 415 | ⟨11, _⟩ => 719

private lemma stdD6_conj_c44Idx :
    ∀ m : Fin 12, perm6OfFin 22 * perm6OfFin (stdD6 m) * (perm6OfFin 22)⁻¹ = perm6OfFin (c44Idx m) := by
  decide

private def inC44_elem (k : Fin 720) : Bool :=
  k.1 == 0 || k.1 == 67 || k.1 == 136 || k.1 == 228 || k.1 == 311 || k.1 == 314 ||
  k.1 == 375 || k.1 == 415 || k.1 == 538 || k.1 == 598 || k.1 == 635 || k.1 == 697

private lemma mem_canonC44_iff_exists (σ : Equiv.Perm (Fin 6)) :
    σ ∈ canonC44 ↔ ∃ m : Fin 12, σ = perm6OfFin (c44Idx m) := by
  have hmul_cl : ∀ m n : Fin 12, ∃ k : Fin 12,
      perm6OfFin (c44Idx m) * perm6OfFin (c44Idx n) = perm6OfFin (c44Idx k) := by decide
  have hinv_cl : ∀ m : Fin 12, ∃ k : Fin 12,
      (perm6OfFin (c44Idx m))⁻¹ = perm6OfFin (c44Idx k) := by decide
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {τ | ∃ m : Fin 12, τ = perm6OfFin (c44Idx m)}
      one_mem' := ⟨0, by decide⟩
      mul_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; obtain ⟨k, hk⟩ := hmul_cl m n; exact ⟨k, hk⟩
      inv_mem' := by rintro _ ⟨m, rfl⟩; obtain ⟨k, hk⟩ := hinv_cl m; exact ⟨k, hk⟩ }
  have hle1 : canonC44 ≤ S := by
    rw [canonC44, Subgroup.closure_le]
    intro τ hτ
    rcases hτ with rfl | rfl
    · exact ⟨6, rfl⟩
    · exact ⟨9, rfl⟩
  have hle2 : S ≤ canonC44 := by
    rintro τ ⟨m, rfl⟩
    let g1 := perm6OfFin 67
    let g2 := perm6OfFin 136
    have hg1 : g1 ∈ canonC44 := Subgroup.subset_closure (by simp [g1])
    have hg2 : g2 ∈ canonC44 := Subgroup.subset_closure (by simp [g2])
    have hr : perm6OfFin 228 ∈ canonC44 := by
      have hw : perm6OfFin 228 = g2 * g1 := by decide
      rw [hw]; exact Subgroup.mul_mem _ hg2 hg1
    have hpow : ∀ n : ℕ, perm6OfFin 228 ^ n ∈ canonC44 := fun n => Subgroup.pow_mem _ hr n
    fin_cases m <;> dsimp only [c44Idx]
    · have : perm6OfFin 0 = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hr
    · have : perm6OfFin 697 = perm6OfFin 228 ^ 2 := by decide
      rw [this]; exact hpow 2
    · have : perm6OfFin 538 = perm6OfFin 228 ^ 3 := by decide
      rw [this]; exact hpow 3
    · have : perm6OfFin 311 = perm6OfFin 228 ^ 4 := by decide
      rw [this]; exact hpow 4
    · have : perm6OfFin 375 = perm6OfFin 228 ^ 5 := by decide
      rw [this]; exact hpow 5
    · exact hg1
    · have : perm6OfFin 314 = perm6OfFin 228 ^ 4 * g1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (hpow 4) hg1
    · have : perm6OfFin 635 = perm6OfFin 228 ^ 2 * g1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (hpow 2) hg1
    · exact hg2
    · have : perm6OfFin 598 = perm6OfFin 228 ^ 3 * g1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (hpow 3) hg1
    · have : perm6OfFin 415 = perm6OfFin 228 ^ 5 * g1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (hpow 5) hg1
  exact ⟨fun h => hle1 h, fun h => hle2 h⟩

private lemma mem_canonC44_elem_iff : ∀ k : Fin 720, perm6OfFin k ∈ canonC44 ↔ inC44_elem k = true := by
  intro k
  rw [mem_canonC44_iff_exists]
  have hfin : (∃ m : Fin 12, perm6OfFin k = perm6OfFin (c44Idx m)) ↔ ∃ m : Fin 12, k = c44Idx m :=
    ⟨fun ⟨m, hm⟩ => ⟨m, perm6Equiv.injective hm⟩, fun ⟨m, hm⟩ => ⟨m, congr_arg perm6OfFin hm⟩⟩
  rw [hfin]
  exact (forall_fin720 (by decide) : ∀ x : Fin 720, (∃ m : Fin 12, x = c44Idx m) ↔ inC44_elem x = true) k

private noncomputable def equivC44 : Fin 12 ≃ canonC44 :=
  Equiv.ofBijective
    (fun m => ⟨perm6OfFin (c44Idx m), (mem_canonC44_iff_exists _).mpr ⟨m, rfl⟩⟩)
    ⟨fun a b h => by
       have h1 : c44Idx a = c44Idx b := perm6Equiv.injective (congr_arg Subtype.val h)
       have hinj : ∀ x y : Fin 12, c44Idx x = c44Idx y → x = y := by decide
       exact hinj a b h1,
     fun σ => by
       obtain ⟨m, hm⟩ := (mem_canonC44_iff_exists σ.1).mp σ.2
       exact ⟨m, Subtype.ext hm.symm⟩⟩

private lemma equivC44_coe (m : Fin 12) : (equivC44 m).1 = perm6OfFin (c44Idx m) := rfl

private lemma unit_mul_conj_eq {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) (i j : Fin 6) :
    M i j * M j i = (Complex.normSq (M i j) : ℂ) := by
  have hH : M j i = star (M i j) := (hM.isHermitian.apply j i).symm
  rw [hH, Complex.star_def, Complex.mul_conj]

private lemma sum_fin12_split (f : Fin 12 → ℂ) :
    ∑ m : Fin 12, f m =
      (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) + (f 6 + f 7 + f 8 + f 9 + f 10 + f 11) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_six]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7 + f 8 + f 9 + f 10 + f 11)))))) = _
  ring

private def stdD6SignInt : Fin 3 → Fin 12 → ℤ
  | ⟨0, _⟩, m => if m.1 == 0 || m.1 == 2 || m.1 == 4 || m.1 == 6 || m.1 == 7 || m.1 == 8 then 1 else -1
  | ⟨1, _⟩, m => if m.1 == 0 || m.1 == 2 || m.1 == 4 || m.1 == 9 || m.1 == 10 || m.1 == 11 then 1 else -1
  | ⟨2, _⟩, m => if m.1 < 6 then 1 else -1

private lemma unit_stdD6_hp0 {M : Matrix (Fin 6) (Fin 6) ℂ} (hunit : ∀ i : Fin 6, M i i = 1) :
    permProd M (perm6OfFin (stdD6 0)) = 1 := by
  have h1 : perm6OfFin (stdD6 0) = 1 := by decide
  rw [h1]; unfold permProd; simp [hunit]

private lemma unit_stdD6_hp1 (M : Matrix (Fin 6) (Fin 6) ℂ) :
    permProd M (perm6OfFin (stdD6 1)) = M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0 := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 1) 0 = 1 by decide, show perm6OfFin (stdD6 1) 1 = 2 by decide,
    show perm6OfFin (stdD6 1) 2 = 3 by decide, show perm6OfFin (stdD6 1) 3 = 4 by decide,
    show perm6OfFin (stdD6 1) 4 = 5 by decide, show perm6OfFin (stdD6 1) 5 = 0 by decide]

private lemma unit_stdD6_hp2 (M : Matrix (Fin 6) (Fin 6) ℂ) :
    permProd M (perm6OfFin (stdD6 2)) = (M 0 2 * M 2 4 * M 4 0) * (M 1 3 * M 3 5 * M 5 1) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 2) 0 = 2 by decide, show perm6OfFin (stdD6 2) 1 = 3 by decide,
    show perm6OfFin (stdD6 2) 2 = 4 by decide, show perm6OfFin (stdD6 2) 3 = 5 by decide,
    show perm6OfFin (stdD6 2) 4 = 0 by decide, show perm6OfFin (stdD6 2) 5 = 1 by decide]
  ring

private lemma unit_stdD6_hp3 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) :
    permProd M (perm6OfFin (stdD6 3)) =
      ((Complex.normSq (M 0 3) * Complex.normSq (M 1 4) * Complex.normSq (M 2 5) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 3) 0 = 3 by decide, show perm6OfFin (stdD6 3) 1 = 4 by decide,
    show perm6OfFin (stdD6 3) 2 = 5 by decide, show perm6OfFin (stdD6 3) 3 = 0 by decide,
    show perm6OfFin (stdD6 3) 4 = 1 by decide, show perm6OfFin (stdD6 3) 5 = 2 by decide]
  have : M 0 3 * M 1 4 * M 2 5 * M 3 0 * M 4 1 * M 5 2 =
      (M 0 3 * M 3 0) * (M 1 4 * M 4 1) * (M 2 5 * M 5 2) := by ring
  rw [this, unit_mul_conj_eq hM 0 3, unit_mul_conj_eq hM 1 4, unit_mul_conj_eq hM 2 5]
  push_cast; rfl

private lemma unit_stdD6_hp4 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) :
    permProd M (perm6OfFin (stdD6 4)) =
      star ((M 0 2 * M 2 4 * M 4 0) * (M 1 3 * M 3 5 * M 5 1)) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 4) 0 = 4 by decide, show perm6OfFin (stdD6 4) 1 = 5 by decide,
    show perm6OfFin (stdD6 4) 2 = 0 by decide, show perm6OfFin (stdD6 4) 3 = 1 by decide,
    show perm6OfFin (stdD6 4) 4 = 2 by decide, show perm6OfFin (stdD6 4) 5 = 3 by decide]
  have hH : ∀ i j : Fin 6, M j i = star (M i j) := fun i j => (hM.isHermitian.apply j i).symm
  rw [hH 4 0, hH 5 1, hH 0 2, hH 1 3, hH 2 4, hH 3 5]
  simp only [Complex.star_def, map_mul]; ring

private lemma unit_stdD6_hp5 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) :
    permProd M (perm6OfFin (stdD6 5)) =
      star (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 5) 0 = 5 by decide, show perm6OfFin (stdD6 5) 1 = 0 by decide,
    show perm6OfFin (stdD6 5) 2 = 1 by decide, show perm6OfFin (stdD6 5) 3 = 2 by decide,
    show perm6OfFin (stdD6 5) 4 = 3 by decide, show perm6OfFin (stdD6 5) 5 = 4 by decide]
  have hH : ∀ i j : Fin 6, M j i = star (M i j) := fun i j => (hM.isHermitian.apply j i).symm
  rw [hH 5 0, hH 0 1, hH 1 2, hH 2 3, hH 3 4, hH 4 5]
  simp only [Complex.star_def, map_mul]; ring

private lemma unit_stdD6_hp6 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef)
    (hunit : ∀ i : Fin 6, M i i = 1) :
    permProd M (perm6OfFin (stdD6 6)) =
      ((Complex.normSq (M 2 4) * Complex.normSq (M 5 1) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 6) 0 = 0 by decide, show perm6OfFin (stdD6 6) 1 = 5 by decide,
    show perm6OfFin (stdD6 6) 2 = 4 by decide, show perm6OfFin (stdD6 6) 3 = 3 by decide,
    show perm6OfFin (stdD6 6) 4 = 2 by decide, show perm6OfFin (stdD6 6) 5 = 1 by decide,
    hunit 0, hunit 3]
  have : 1 * M 1 5 * M 2 4 * 1 * M 4 2 * M 5 1 = (M 2 4 * M 4 2) * (M 5 1 * M 1 5) := by ring
  rw [this, unit_mul_conj_eq hM 2 4, unit_mul_conj_eq hM 5 1]; push_cast; rfl

private lemma unit_stdD6_hp7 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef)
    (hunit : ∀ i : Fin 6, M i i = 1) :
    permProd M (perm6OfFin (stdD6 7)) =
      ((Complex.normSq (M 4 0) * Complex.normSq (M 1 3) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 7) 0 = 4 by decide, show perm6OfFin (stdD6 7) 1 = 3 by decide,
    show perm6OfFin (stdD6 7) 2 = 2 by decide, show perm6OfFin (stdD6 7) 3 = 1 by decide,
    show perm6OfFin (stdD6 7) 4 = 0 by decide, show perm6OfFin (stdD6 7) 5 = 5 by decide,
    hunit 2, hunit 5]
  have : M 0 4 * M 1 3 * 1 * M 3 1 * M 4 0 * 1 = (M 4 0 * M 0 4) * (M 1 3 * M 3 1) := by ring
  rw [this, unit_mul_conj_eq hM 4 0, unit_mul_conj_eq hM 1 3]; push_cast; rfl

private lemma unit_stdD6_hp8 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef)
    (hunit : ∀ i : Fin 6, M i i = 1) :
    permProd M (perm6OfFin (stdD6 8)) =
      ((Complex.normSq (M 0 2) * Complex.normSq (M 3 5) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 8) 0 = 2 by decide, show perm6OfFin (stdD6 8) 1 = 1 by decide,
    show perm6OfFin (stdD6 8) 2 = 0 by decide, show perm6OfFin (stdD6 8) 3 = 5 by decide,
    show perm6OfFin (stdD6 8) 4 = 4 by decide, show perm6OfFin (stdD6 8) 5 = 3 by decide,
    hunit 1, hunit 4]
  have : M 0 2 * 1 * M 2 0 * M 3 5 * 1 * M 5 3 = (M 0 2 * M 2 0) * (M 3 5 * M 5 3) := by ring
  rw [this, unit_mul_conj_eq hM 0 2, unit_mul_conj_eq hM 3 5]; push_cast; rfl

private lemma unit_stdD6_hp9 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) :
    permProd M (perm6OfFin (stdD6 9)) =
      ((Complex.normSq (M 0 1) * Complex.normSq (M 2 5) * Complex.normSq (M 3 4) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 9) 0 = 1 by decide, show perm6OfFin (stdD6 9) 1 = 0 by decide,
    show perm6OfFin (stdD6 9) 2 = 5 by decide, show perm6OfFin (stdD6 9) 3 = 4 by decide,
    show perm6OfFin (stdD6 9) 4 = 3 by decide, show perm6OfFin (stdD6 9) 5 = 2 by decide]
  have : M 0 1 * M 1 0 * M 2 5 * M 3 4 * M 4 3 * M 5 2 =
      (M 0 1 * M 1 0) * (M 2 5 * M 5 2) * (M 3 4 * M 4 3) := by ring
  rw [this, unit_mul_conj_eq hM 0 1, unit_mul_conj_eq hM 2 5, unit_mul_conj_eq hM 3 4]
  push_cast; rfl

private lemma unit_stdD6_hp10 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) :
    permProd M (perm6OfFin (stdD6 10)) =
      ((Complex.normSq (M 0 3) * Complex.normSq (M 1 2) * Complex.normSq (M 4 5) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 10) 0 = 3 by decide, show perm6OfFin (stdD6 10) 1 = 2 by decide,
    show perm6OfFin (stdD6 10) 2 = 1 by decide, show perm6OfFin (stdD6 10) 3 = 0 by decide,
    show perm6OfFin (stdD6 10) 4 = 5 by decide, show perm6OfFin (stdD6 10) 5 = 4 by decide]
  have : M 0 3 * M 1 2 * M 2 1 * M 3 0 * M 4 5 * M 5 4 =
      (M 0 3 * M 3 0) * (M 1 2 * M 2 1) * (M 4 5 * M 5 4) := by ring
  rw [this, unit_mul_conj_eq hM 0 3, unit_mul_conj_eq hM 1 2, unit_mul_conj_eq hM 4 5]
  push_cast; rfl

private lemma unit_stdD6_hp11 {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.PosSemidef) :
    permProd M (perm6OfFin (stdD6 11)) =
      ((Complex.normSq (M 0 5) * Complex.normSq (M 1 4) * Complex.normSq (M 2 3) : ℝ) : ℂ) := by
  unfold permProd; rw [Fin.prod_univ_six]
  simp only [show perm6OfFin (stdD6 11) 0 = 5 by decide, show perm6OfFin (stdD6 11) 1 = 4 by decide,
    show perm6OfFin (stdD6 11) 2 = 3 by decide, show perm6OfFin (stdD6 11) 3 = 2 by decide,
    show perm6OfFin (stdD6 11) 4 = 1 by decide, show perm6OfFin (stdD6 11) 5 = 0 by decide]
  have : M 0 5 * M 1 4 * M 2 3 * M 3 2 * M 4 1 * M 5 0 =
      (M 0 5 * M 5 0) * (M 1 4 * M 4 1) * (M 2 3 * M 3 2) := by ring
  rw [this, unit_mul_conj_eq hM 0 5, unit_mul_conj_eq hM 1 4, unit_mul_conj_eq hM 2 3]
  push_cast; rfl

private lemma unit_stdD6_B33_24 {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) :
    1 + 24 * (Real.sqrt (Complex.normSq (M 0 2 * M 2 4 * M 4 0)) *
      Real.sqrt (Complex.normSq (M 1 3 * M 3 5 * M 5 1))) ≤ M.permanent.re := by
  let z1 : ℂ := M 0 2 * M 2 4 * M 4 0
  let z2 : ℂ := M 1 3 * M 3 5 * M 5 1
  let p1 : ℝ := Real.sqrt (Complex.normSq z1)
  let p2 : ℝ := Real.sqrt (Complex.normSq z2)
  have hns_le1 : ∀ i j : Fin 6, Complex.normSq (M i j) ≤ 1 := fun i j => by
    simpa [hunit i, hunit j] using psd_2x2_det_re_nonneg hM i j
  let π33 : Equiv.Perm (Fin 6) := perm6OfFin 36
  let M33 := M.submatrix π33 π33
  have hM33 : M33.PosSemidef := hM.submatrix π33
  have h33 := defs6_lieb_block_3_3 hM33
  rw [permanent_submatrix_perm M π33] at h33
  let N1 := M33.submatrix ![0, 1, 2] ![0, 1, 2]
  let N2 := M33.submatrix ![3, 4, 5] ![3, 4, 5]
  have hN1 : N1.PosSemidef := hM33.submatrix ![0, 1, 2]
  have hN2 : N2.PosSemidef := hM33.submatrix ![3, 4, 5]
  have hπ33 : π33 0 = 0 ∧ π33 1 = 2 ∧ π33 2 = 4 ∧ π33 3 = 1 ∧ π33 4 = 3 ∧ π33 5 = 5 := by decide
  have hl1 := unit_fin3_perm_ge_one_add_four_cycle hN1 (fun _ => hunit _)
  have hl2 := unit_fin3_perm_ge_one_add_four_cycle hN2 (fun _ => hunit _)
  have hz1_eq : N1 0 1 * N1 1 2 * N1 2 0 = z1 := by simp [N1, M33, z1, Matrix.submatrix_apply, hπ33]
  have hz2_eq : N2 0 1 * N2 1 2 * N2 2 0 = z2 := by simp [N2, M33, z2, Matrix.submatrix_apply, hπ33]
  rw [hz1_eq] at hl1; rw [hz2_eq] at hl2
  have hi1 := permanent_im_eq_zero hN1.isHermitian
  have hi2 := permanent_im_eq_zero hN2.isHermitian
  have hprod_re : (N1.permanent * N2.permanent).re = N1.permanent.re * N2.permanent.re := by
    simp [Complex.mul_re, hi1, hi2]
  rw [hprod_re] at h33
  have hp1_nn : 0 ≤ p1 := Real.sqrt_nonneg _
  have hp2_nn : 0 ≤ p2 := Real.sqrt_nonneg _
  have hp1_le : p1 ≤ 1 := by
    have hsq : p1 ^ 2 = Complex.normSq (M 0 2) * Complex.normSq (M 2 4) * Complex.normSq (M 4 0) := by
      dsimp [p1, z1]; rw [Real.sq_sqrt (Complex.normSq_nonneg _), map_mul, map_mul]
    have hle : Complex.normSq (M 0 2) * Complex.normSq (M 2 4) * Complex.normSq (M 4 0) ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (hns_le1 0 2) (Complex.normSq_nonneg _) (hns_le1 2 4))
        (Complex.normSq_nonneg _) (hns_le1 4 0)
    nlinarith
  have hp2_le : p2 ≤ 1 := by
    have hsq : p2 ^ 2 = Complex.normSq (M 1 3) * Complex.normSq (M 3 5) * Complex.normSq (M 5 1) := by
      dsimp [p2, z2]; rw [Real.sq_sqrt (Complex.normSq_nonneg _), map_mul, map_mul]
    have hle : Complex.normSq (M 1 3) * Complex.normSq (M 3 5) * Complex.normSq (M 5 1) ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (hns_le1 1 3) (Complex.normSq_nonneg _) (hns_le1 3 5))
        (Complex.normSq_nonneg _) (hns_le1 5 1)
    nlinarith
  have hmul : (1 + 4 * p1) * (1 + 4 * p2) ≤ N1.permanent.re * N2.permanent.re :=
    mul_le_mul hl1 hl2 (by linarith) (by linarith)
  have h24 : 1 + 24 * (p1 * p2) ≤ (1 + 4 * p1) * (1 + 4 * p2) := by
    have : (1 + 4 * p1) * (1 + 4 * p2) - (1 + 24 * (p1 * p2)) =
        4 * (p1 * (1 - p2) + p2 * (1 - p1)) := by ring
    nlinarith
  exact le_trans h24 (le_trans hmul h33)

private lemma unit_stdD6_B33_169 {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) :
    1 + (16 / 9 : ℝ) * (Complex.normSq (M 0 2) * Complex.normSq (M 3 5) +
      Complex.normSq (M 2 4) * Complex.normSq (M 5 1) +
      Complex.normSq (M 4 0) * Complex.normSq (M 1 3)) ≤ M.permanent.re := by
  let a0 : ℝ := Complex.normSq (M 0 2)
  let a1 : ℝ := Complex.normSq (M 2 4)
  let a2 : ℝ := Complex.normSq (M 4 0)
  let b0 : ℝ := Complex.normSq (M 3 5)
  let b1 : ℝ := Complex.normSq (M 5 1)
  let b2 : ℝ := Complex.normSq (M 1 3)
  have hns_le1 : ∀ i j : Fin 6, Complex.normSq (M i j) ≤ 1 := fun i j => by
    simpa [hunit i, hunit j] using psd_2x2_det_re_nonneg hM i j
  let π33 : Equiv.Perm (Fin 6) := perm6OfFin 36
  let M33 := M.submatrix π33 π33
  have hM33 : M33.PosSemidef := hM.submatrix π33
  have h33 := defs6_lieb_block_3_3 hM33
  rw [permanent_submatrix_perm M π33] at h33
  let N1 := M33.submatrix ![0, 1, 2] ![0, 1, 2]
  let N2 := M33.submatrix ![3, 4, 5] ![3, 4, 5]
  have hN1 : N1.PosSemidef := hM33.submatrix ![0, 1, 2]
  have hN2 : N2.PosSemidef := hM33.submatrix ![3, 4, 5]
  have hπ33 : π33 0 = 0 ∧ π33 1 = 2 ∧ π33 2 = 4 ∧ π33 3 = 1 ∧ π33 4 = 3 ∧ π33 5 = 5 := by decide
  have hi1 := permanent_im_eq_zero hN1.isHermitian
  have hi2 := permanent_im_eq_zero hN2.isHermitian
  have hprod_re : (N1.permanent * N2.permanent).re = N1.permanent.re * N2.permanent.re := by
    simp [Complex.mul_re, hi1, hi2]
  rw [hprod_re] at h33
  have hs1 := unit_fin3_perm_ge_one_add_two_thirds_s hN1 (fun _ => hunit _)
  have hs2 := unit_fin3_perm_ge_one_add_two_thirds_s hN2 (fun _ => hunit _)
  have hq1 : Complex.normSq (N1 0 1) + Complex.normSq (N1 1 2) + Complex.normSq (N1 2 0) = a0 + a1 + a2 := by
    simp [N1, M33, a0, a1, a2, Matrix.submatrix_apply, hπ33]
  have hq2 : Complex.normSq (N2 0 1) + Complex.normSq (N2 1 2) + Complex.normSq (N2 2 0) = b2 + b0 + b1 := by
    simp [N2, M33, b0, b1, b2, Matrix.submatrix_apply, hπ33]
  rw [hq1] at hs1; rw [hq2] at hs2
  have ha0_nn : 0 ≤ a0 := Complex.normSq_nonneg _
  have ha1_nn : 0 ≤ a1 := Complex.normSq_nonneg _
  have ha2_nn : 0 ≤ a2 := Complex.normSq_nonneg _
  have hb0_nn : 0 ≤ b0 := Complex.normSq_nonneg _
  have hb1_nn : 0 ≤ b1 := Complex.normSq_nonneg _
  have hb2_nn : 0 ≤ b2 := Complex.normSq_nonneg _
  have hmul : (1 + (2 / 3 : ℝ) * (a0 + a1 + a2)) * (1 + (2 / 3 : ℝ) * (b2 + b0 + b1)) ≤
      N1.permanent.re * N2.permanent.re :=
    mul_le_mul hs1 hs2 (by linarith) (by linarith)
  have hab_lin : 2 * (a0 * b0 + a1 * b1 + a2 * b2) ≤ (a0 + a1 + a2) + (b2 + b0 + b1) := by
    have hdiff : ((a0 + a1 + a2) + (b2 + b0 + b1)) - 2 * (a0 * b0 + a1 * b1 + a2 * b2) =
        a0 * (1 - b0) + b0 * (1 - a0) + a1 * (1 - b1) + b1 * (1 - a1) +
        a2 * (1 - b2) + b2 * (1 - a2) := by ring
    linarith [mul_nonneg ha0_nn (sub_nonneg.mpr (hns_le1 3 5)),
      mul_nonneg hb0_nn (sub_nonneg.mpr (hns_le1 0 2)),
      mul_nonneg ha1_nn (sub_nonneg.mpr (hns_le1 5 1)),
      mul_nonneg hb1_nn (sub_nonneg.mpr (hns_le1 2 4)),
      mul_nonneg ha2_nn (sub_nonneg.mpr (hns_le1 1 3)),
      mul_nonneg hb2_nn (sub_nonneg.mpr (hns_le1 4 0))]
  have hab_prod : a0 * b0 + a1 * b1 + a2 * b2 ≤ (a0 + a1 + a2) * (b2 + b0 + b1) := by
    have hdiff : (a0 + a1 + a2) * (b2 + b0 + b1) - (a0 * b0 + a1 * b1 + a2 * b2) =
        a0 * b1 + a0 * b2 + a1 * b0 + a1 * b2 + a2 * b0 + a2 * b1 := by ring
    linarith [mul_nonneg ha0_nn hb1_nn, mul_nonneg ha0_nn hb2_nn,
      mul_nonneg ha1_nn hb0_nn, mul_nonneg ha1_nn hb2_nn,
      mul_nonneg ha2_nn hb0_nn, mul_nonneg ha2_nn hb1_nn]
  have hexp : (1 + (2 / 3 : ℝ) * (a0 + a1 + a2)) * (1 + (2 / 3 : ℝ) * (b2 + b0 + b1)) =
      1 + (2 / 3 : ℝ) * ((a0 + a1 + a2) + (b2 + b0 + b1)) +
      (4 / 9 : ℝ) * ((a0 + a1 + a2) * (b2 + b0 + b1)) := by ring
  have h169 : 1 + (16 / 9 : ℝ) * (a0 * b0 + a1 * b1 + a2 * b2) ≤
      (1 + (2 / 3 : ℝ) * (a0 + a1 + a2)) * (1 + (2 / 3 : ℝ) * (b2 + b0 + b1)) := by
    rw [hexp]; linarith
  exact le_trans h169 (le_trans hmul h33)

private lemma unit_stdD6_ch1_bound {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) :
    (∑ m : Fin 12, (stdD6SignInt 0 m : ℂ) * permProd M (perm6OfFin (stdD6 m))).re ≤ M.permanent.re := by
  let z1 : ℂ := M 0 2 * M 2 4 * M 4 0
  let z2 : ℂ := M 1 3 * M 3 5 * M 5 1
  let p1 : ℝ := Real.sqrt (Complex.normSq z1)
  let p2 : ℝ := Real.sqrt (Complex.normSq z2)
  let P1 : ℝ := Complex.normSq (M 0 1) * Complex.normSq (M 2 3) * Complex.normSq (M 4 5)
  let P2 : ℝ := Complex.normSq (M 1 2) * Complex.normSq (M 3 4) * Complex.normSq (M 5 0)
  have hB33_24 : 1 + 24 * (p1 * p2) ≤ M.permanent.re := unit_stdD6_B33_24 hM hunit
  have hB33_169 : 1 + (16 / 9 : ℝ) * (Complex.normSq (M 0 2) * Complex.normSq (M 3 5) +
      Complex.normSq (M 2 4) * Complex.normSq (M 5 1) +
      Complex.normSq (M 4 0) * Complex.normSq (M 1 3)) ≤ M.permanent.re :=
    unit_stdD6_B33_169 hM hunit
  have hBM1 : 1 + 7 * P1 ≤ M.permanent.re := by simpa [P1] using unit_matching_222_bound hM hunit 1
  have hBM2 : 1 + 7 * P2 ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 153)
    simpa [P2, show perm6OfFin 153 0 = 1 by decide, show perm6OfFin 153 1 = 2 by decide,
      show perm6OfFin 153 2 = 3 by decide, show perm6OfFin 153 3 = 4 by decide,
      show perm6OfFin 153 4 = 5 by decide, show perm6OfFin 153 5 = 0 by decide] using h
  have hns_z6 : Complex.normSq (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0) = P1 * P2 := by
    simp only [map_mul, P1, P2]; ring
  have hneg_z6 : 2 * (-(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0).re) ≤ P1 + P2 := by
    have hP1_nn : 0 ≤ P1 :=
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    have hP2_nn : 0 ≤ P2 :=
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    have hsq : ((-(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)).re) ^ 2 ≤
        Complex.normSq (-(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)) := by
      simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
    rw [Complex.normSq_neg, hns_z6, Complex.neg_re] at hsq
    nlinarith [sq_nonneg (P1 - P2), hP1_nn, hP2_nn]
  have hneg_sz6 : 2 * (-(star (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)).re) ≤ P1 + P2 := by
    simpa only [Complex.star_def, Complex.conj_re] using hneg_z6
  have hz12_le : (z1 * z2).re ≤ p1 * p2 := by
    have h := re_le_sqrt_normSq (z1 * z2)
    rwa [map_mul, Real.sqrt_mul (Complex.normSq_nonneg z1)] at h
  have hsz12_le : (star (z1 * z2)).re ≤ p1 * p2 := by
    simpa only [Complex.star_def, Complex.conj_re] using hz12_le
  rw [sum_fin12_split]
  simp only [show stdD6SignInt 0 0 = 1 by decide, show stdD6SignInt 0 1 = -1 by decide,
    show stdD6SignInt 0 2 = 1 by decide, show stdD6SignInt 0 3 = -1 by decide,
    show stdD6SignInt 0 4 = 1 by decide, show stdD6SignInt 0 5 = -1 by decide,
    show stdD6SignInt 0 6 = 1 by decide, show stdD6SignInt 0 7 = 1 by decide,
    show stdD6SignInt 0 8 = 1 by decide, show stdD6SignInt 0 9 = -1 by decide,
    show stdD6SignInt 0 10 = -1 by decide, show stdD6SignInt 0 11 = -1 by decide,
    Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    unit_stdD6_hp0 hunit, unit_stdD6_hp1 M, unit_stdD6_hp2 M, unit_stdD6_hp3 hM,
    unit_stdD6_hp4 hM, unit_stdD6_hp5 hM, unit_stdD6_hp6 hM hunit, unit_stdD6_hp7 hM hunit,
    unit_stdD6_hp8 hM hunit, unit_stdD6_hp9 hM, unit_stdD6_hp10 hM, unit_stdD6_hp11 hM,
    Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re]
  have hnn3 : 0 ≤ Complex.normSq (M 0 3) * Complex.normSq (M 1 4) * Complex.normSq (M 2 5) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hnn9 : 0 ≤ Complex.normSq (M 0 1) * Complex.normSq (M 2 5) * Complex.normSq (M 3 4) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hnn10 : 0 ≤ Complex.normSq (M 0 3) * Complex.normSq (M 1 2) * Complex.normSq (M 4 5) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hnn11 : 0 ≤ Complex.normSq (M 0 5) * Complex.normSq (M 1 4) * Complex.normSq (M 2 3) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hpp_nn : 0 ≤ p1 * p2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change 1 + -(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0).re + (z1 * z2).re +
      -(Complex.normSq (M 0 3) * Complex.normSq (M 1 4) * Complex.normSq (M 2 5)) +
      (star (z1 * z2)).re + -(star (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)).re +
      (Complex.normSq (M 2 4) * Complex.normSq (M 5 1) +
      Complex.normSq (M 4 0) * Complex.normSq (M 1 3) +
      Complex.normSq (M 0 2) * Complex.normSq (M 3 5) +
      -(Complex.normSq (M 0 1) * Complex.normSq (M 2 5) * Complex.normSq (M 3 4)) +
      -(Complex.normSq (M 0 3) * Complex.normSq (M 1 2) * Complex.normSq (M 4 5)) +
      -(Complex.normSq (M 0 5) * Complex.normSq (M 1 4) * Complex.normSq (M 2 3))) ≤ M.permanent.re
  linarith

private lemma unit_stdD6_ch2_bound {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) :
    (∑ m : Fin 12, (stdD6SignInt 1 m : ℂ) * permProd M (perm6OfFin (stdD6 m))).re ≤ M.permanent.re := by
  let z1 : ℂ := M 0 2 * M 2 4 * M 4 0
  let z2 : ℂ := M 1 3 * M 3 5 * M 5 1
  let p1 : ℝ := Real.sqrt (Complex.normSq z1)
  let p2 : ℝ := Real.sqrt (Complex.normSq z2)
  let P1 : ℝ := Complex.normSq (M 0 1) * Complex.normSq (M 2 3) * Complex.normSq (M 4 5)
  let P2 : ℝ := Complex.normSq (M 1 2) * Complex.normSq (M 3 4) * Complex.normSq (M 5 0)
  have hB33_24 : 1 + 24 * (p1 * p2) ≤ M.permanent.re := unit_stdD6_B33_24 hM hunit
  have hBM1 : 1 + 7 * P1 ≤ M.permanent.re := by simpa [P1] using unit_matching_222_bound hM hunit 1
  have hBM2 : 1 + 7 * P2 ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 153)
    simpa [P2, show perm6OfFin 153 0 = 1 by decide, show perm6OfFin 153 1 = 2 by decide,
      show perm6OfFin 153 2 = 3 by decide, show perm6OfFin 153 3 = 4 by decide,
      show perm6OfFin 153 4 = 5 by decide, show perm6OfFin 153 5 = 0 by decide] using h
  have hB9 : 1 + 7 * (Complex.normSq (M 0 1) * Complex.normSq (M 2 5) * Complex.normSq (M 3 4)) ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 4)
    simpa [show perm6OfFin 4 0 = 0 by decide, show perm6OfFin 4 1 = 1 by decide,
      show perm6OfFin 4 2 = 2 by decide, show perm6OfFin 4 3 = 5 by decide,
      show perm6OfFin 4 4 = 3 by decide, show perm6OfFin 4 5 = 4 by decide] using h
  have hB10 : 1 + 7 * (Complex.normSq (M 0 3) * Complex.normSq (M 1 2) * Complex.normSq (M 4 5)) ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 48)
    simpa [show perm6OfFin 48 0 = 0 by decide, show perm6OfFin 48 1 = 3 by decide,
      show perm6OfFin 48 2 = 1 by decide, show perm6OfFin 48 3 = 2 by decide,
      show perm6OfFin 48 4 = 4 by decide, show perm6OfFin 48 5 = 5 by decide] using h
  have hB11 : 1 + 7 * (Complex.normSq (M 0 5) * Complex.normSq (M 1 4) * Complex.normSq (M 2 3)) ≤ M.permanent.re := by
    have h := unit_matching_222_bound hM hunit (perm6OfFin 100)
    simpa [show perm6OfFin 100 0 = 0 by decide, show perm6OfFin 100 1 = 5 by decide,
      show perm6OfFin 100 2 = 1 by decide, show perm6OfFin 100 3 = 4 by decide,
      show perm6OfFin 100 4 = 2 by decide, show perm6OfFin 100 5 = 3 by decide] using h
  have hns_z6 : Complex.normSq (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0) = P1 * P2 := by
    simp only [map_mul, P1, P2]; ring
  have hneg_z6 : 2 * (-(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0).re) ≤ P1 + P2 := by
    have hP1_nn : 0 ≤ P1 :=
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    have hP2_nn : 0 ≤ P2 :=
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    have hsq : ((-(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)).re) ^ 2 ≤
        Complex.normSq (-(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)) := by
      simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
    rw [Complex.normSq_neg, hns_z6, Complex.neg_re] at hsq
    nlinarith [sq_nonneg (P1 - P2), hP1_nn, hP2_nn]
  have hneg_sz6 : 2 * (-(star (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)).re) ≤ P1 + P2 := by
    simpa only [Complex.star_def, Complex.conj_re] using hneg_z6
  have hz12_le : (z1 * z2).re ≤ p1 * p2 := by
    have h := re_le_sqrt_normSq (z1 * z2)
    rwa [map_mul, Real.sqrt_mul (Complex.normSq_nonneg z1)] at h
  have hsz12_le : (star (z1 * z2)).re ≤ p1 * p2 := by
    simpa only [Complex.star_def, Complex.conj_re] using hz12_le
  rw [sum_fin12_split]
  simp only [show stdD6SignInt 1 0 = 1 by decide, show stdD6SignInt 1 1 = -1 by decide,
    show stdD6SignInt 1 2 = 1 by decide, show stdD6SignInt 1 3 = -1 by decide,
    show stdD6SignInt 1 4 = 1 by decide, show stdD6SignInt 1 5 = -1 by decide,
    show stdD6SignInt 1 6 = -1 by decide, show stdD6SignInt 1 7 = -1 by decide,
    show stdD6SignInt 1 8 = -1 by decide, show stdD6SignInt 1 9 = 1 by decide,
    show stdD6SignInt 1 10 = 1 by decide, show stdD6SignInt 1 11 = 1 by decide,
    Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    unit_stdD6_hp0 hunit, unit_stdD6_hp1 M, unit_stdD6_hp2 M, unit_stdD6_hp3 hM,
    unit_stdD6_hp4 hM, unit_stdD6_hp5 hM, unit_stdD6_hp6 hM hunit, unit_stdD6_hp7 hM hunit,
    unit_stdD6_hp8 hM hunit, unit_stdD6_hp9 hM, unit_stdD6_hp10 hM, unit_stdD6_hp11 hM,
    Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re]
  have hnn3 : 0 ≤ Complex.normSq (M 0 3) * Complex.normSq (M 1 4) * Complex.normSq (M 2 5) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hnn6 : 0 ≤ Complex.normSq (M 2 4) * Complex.normSq (M 5 1) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hnn7 : 0 ≤ Complex.normSq (M 4 0) * Complex.normSq (M 1 3) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hnn8 : 0 ≤ Complex.normSq (M 0 2) * Complex.normSq (M 3 5) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hpp_nn : 0 ≤ p1 * p2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change 1 + -(M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0).re + (z1 * z2).re +
      -(Complex.normSq (M 0 3) * Complex.normSq (M 1 4) * Complex.normSq (M 2 5)) +
      (star (z1 * z2)).re + -(star (M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0)).re +
      (-(Complex.normSq (M 2 4) * Complex.normSq (M 5 1)) +
      -(Complex.normSq (M 4 0) * Complex.normSq (M 1 3)) +
      -(Complex.normSq (M 0 2) * Complex.normSq (M 3 5)) +
      Complex.normSq (M 0 1) * Complex.normSq (M 2 5) * Complex.normSq (M 3 4) +
      Complex.normSq (M 0 3) * Complex.normSq (M 1 2) * Complex.normSq (M 4 5) +
      Complex.normSq (M 0 5) * Complex.normSq (M 1 4) * Complex.normSq (M 2 3)) ≤ M.permanent.re
  linarith

private lemma unit_stdD6_ch3_bound {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) :
    (∑ m : Fin 12, (stdD6SignInt 2 m : ℂ) * permProd M (perm6OfFin (stdD6 m))).re ≤ M.permanent.re := by
  have hc6 := unit_stdC6_bound hM hunit (fun _ => 1) rfl (fun _ => by simp)
  rw [Fin.sum_univ_six] at hc6
  rw [sum_fin12_split]
  simp only [show stdD6SignInt 2 0 = 1 by decide, show stdD6SignInt 2 1 = 1 by decide,
    show stdD6SignInt 2 2 = 1 by decide, show stdD6SignInt 2 3 = 1 by decide,
    show stdD6SignInt 2 4 = 1 by decide, show stdD6SignInt 2 5 = 1 by decide,
    show stdD6SignInt 2 6 = -1 by decide, show stdD6SignInt 2 7 = -1 by decide,
    show stdD6SignInt 2 8 = -1 by decide, show stdD6SignInt 2 9 = -1 by decide,
    show stdD6SignInt 2 10 = -1 by decide, show stdD6SignInt 2 11 = -1 by decide,
    Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    unit_stdD6_hp6 hM hunit, unit_stdD6_hp7 hM hunit, unit_stdD6_hp8 hM hunit,
    unit_stdD6_hp9 hM, unit_stdD6_hp10 hM, unit_stdD6_hp11 hM,
    Complex.add_re, Complex.ofReal_re, Complex.neg_re]
  simp only [show stdC6 0 = stdD6 0 by decide, show stdC6 1 = stdD6 1 by decide,
    show stdC6 2 = stdD6 2 by decide, show stdC6 3 = stdD6 3 by decide,
    show stdC6 4 = stdD6 4 by decide, show stdC6 5 = stdD6 5 by decide,
    one_mul, Complex.add_re] at hc6
  have hnn6 : 0 ≤ Complex.normSq (M 2 4) * Complex.normSq (M 5 1) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hnn7 : 0 ≤ Complex.normSq (M 4 0) * Complex.normSq (M 1 3) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hnn8 : 0 ≤ Complex.normSq (M 0 2) * Complex.normSq (M 3 5) :=
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hnn9 : 0 ≤ Complex.normSq (M 0 1) * Complex.normSq (M 2 5) * Complex.normSq (M 3 4) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hnn10 : 0 ≤ Complex.normSq (M 0 3) * Complex.normSq (M 1 2) * Complex.normSq (M 4 5) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hnn11 : 0 ≤ Complex.normSq (M 0 5) * Complex.normSq (M 1 4) * Complex.normSq (M 2 3) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  linarith

private lemma unit_stdD6_ch123_bound {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M.PosSemidef) (hunit : ∀ i : Fin 6, M i i = 1) (which : Fin 3) :
    (∑ m : Fin 12, (stdD6SignInt which m : ℂ) * permProd M (perm6OfFin (stdD6 m))).re ≤ M.permanent.re := by
  fin_cases which
  · exact unit_stdD6_ch1_bound hM hunit
  · exact unit_stdD6_ch2_bound hM hunit
  · exact unit_stdD6_ch3_bound hM hunit

open scoped Classical in
private lemma dominance_canonC44_of_which (which : Fin 3) (χ : canonC44 → ℂ) (h1 : χ 1 = 1)
    (hmatch : ∀ m : Fin 12, χ (equivC44 m) = (stdD6SignInt which m : ℂ))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 χ A).re ≤ A.permanent.re := by
  let π : Equiv.Perm (Fin 6) := perm6OfFin 22
  let B : Matrix (Fin 6) (Fin 6) ℂ := A.submatrix π π
  have hB : B.PosSemidef := hA.submatrix π
  have hBperm : B.permanent = A.permanent := permanent_submatrix_perm A π
  let w : Fin 12 → ℂ := fun m => (stdD6SignInt which m : ℂ)
  have hd_eq : d_chi_H canonC44 χ A = ∑ m : Fin 12, w m * permProd B (perm6OfFin (stdD6 m)) := by
    unfold d_chi_H
    rw [h1, inv_one, one_mul, ← Fintype.sum_equiv equivC44 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [B, w]
    rw [hmatch m, equivC44_coe, permProd_submatrix, stdD6_conj_c44Idx m]
  rw [hd_eq, ← hBperm]
  by_cases hzero : ∃ i : Fin 6, (B i i).re = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hrow : ∀ j : Fin 6, B i₀ j = 0 := fun j => by
      have h2 := psd_2x2_det_re_nonneg hB i₀ j
      rw [hi₀, zero_mul] at h2
      exact Complex.normSq_eq_zero.mp (le_antisymm h2 (Complex.normSq_nonneg _))
    have hpp0 : ∀ σ : Equiv.Perm (Fin 6), permProd B σ = 0 := fun σ => by
      unfold permProd; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hrow (σ i₀))
    have hP0 : B.permanent = 0 := by rw [permanent_eq_sum_permProd]; simp [hpp0]
    simp [hpp0, hP0]
  · push Not at hzero
    have hpos : ∀ i : Fin 6, 0 < (B i i).re := fun i =>
      lt_of_le_of_ne (psd_diag_re_nonneg hB i) (Ne.symm (hzero i))
    let d : Fin 6 → ℝ := fun i => (Real.sqrt (B i i).re)⁻¹
    have hd_pos : ∀ i : Fin 6, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
    let D : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
    let M : Matrix (Fin 6) (Fin 6) ℂ := Dᴴ * B * D
    have hM_psd : M.PosSemidef := by
      obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
      have hMeq : M = (U * D)ᴴ * (U * D) := by
        dsimp only [M]
        rw [hU, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hMeq]; exact Matrix.posSemidef_conjTranspose_mul_self (U * D)
    have hM_entry : ∀ i j : Fin 6, M i j = ((d i * d j : ℝ) : ℂ) * B i j := by
      intro i j
      simp only [M, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hM_unit : ∀ i : Fin 6, M i i = 1 := by
      intro i
      rw [hM_entry i i]
      have hBii : B i i = ((B i i).re : ℂ) := Complex.ext rfl (psd_diag_im_eq_zero hB i)
      rw [hBii]
      have hsr : d i * d i * (B i i).re = 1 := by
        dsimp [d]
        have hsq : Real.sqrt (B i i).re * Real.sqrt (B i i).re = (B i i).re :=
          Real.mul_self_sqrt (hpos i).le
        have hne : Real.sqrt (B i i).re ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp [hne]; linarith
      rw [← Complex.ofReal_mul]; exact_mod_cast hsr
    let cscale : ℝ := ∏ i : Fin 6, d i ^ 2
    have hcscale_pos : 0 < cscale := Finset.prod_pos fun i _ => pow_pos (hd_pos i) 2
    have hpp_scale : ∀ σ : Equiv.Perm (Fin 6), permProd M σ = (cscale : ℂ) * permProd B σ := by
      intro σ; unfold permProd
      simp_rw [hM_entry, Finset.prod_mul_distrib]; congr 1
      have hprod_d : (∏ i : Fin 6, d i * d (σ i)) = cscale := by
        rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _ _ (fun _ => rfl)]
        dsimp [cscale]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by ring
      rw [← hprod_d]; push_cast; rfl
    have hM_perm : M.permanent = (cscale : ℂ) * B.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => hpp_scale σ
    have hM_lhs : ∑ m : Fin 12, w m * permProd M (perm6OfFin (stdD6 m)) =
        (cscale : ℂ) * ∑ m : Fin 12, w m * permProd B (perm6OfFin (stdD6 m)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hpp_scale]; ring
    have hbound := unit_stdD6_ch123_bound hM_psd hM_unit which
    rw [hM_lhs, hM_perm, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hbound
    exact le_of_mul_le_mul_left hbound hcscale_pos

/-- Exact integer values of `D6_+-` (`#44 ch1`), `D6_-+` (`#44 ch2`), `D6_--` (`#44 ch3`) on `Fin 720`. -/
def chiInt_C44_ch1 (k : Fin 720) : ℤ :=
  if k.1 == 0 || k.1 == 67 || k.1 == 311 || k.1 == 314 || k.1 == 635 || k.1 == 697 then 1
  else if k.1 == 136 || k.1 == 228 || k.1 == 375 || k.1 == 415 || k.1 == 538 || k.1 == 598 then -1
  else 0

def chiInt_C44_ch2 (k : Fin 720) : ℤ :=
  if k.1 == 0 || k.1 == 136 || k.1 == 311 || k.1 == 415 || k.1 == 598 || k.1 == 697 then 1
  else if k.1 == 67 || k.1 == 228 || k.1 == 314 || k.1 == 375 || k.1 == 538 || k.1 == 635 then -1
  else 0

def chiInt_C44_ch3 (k : Fin 720) : ℤ :=
  if k.1 == 0 || k.1 == 228 || k.1 == 311 || k.1 == 375 || k.1 == 538 || k.1 == 697 then 1
  else if k.1 == 67 || k.1 == 136 || k.1 == 314 || k.1 == 415 || k.1 == 598 || k.1 == 635 then -1
  else 0

noncomputable def chi_C44_ch1 (σ : canonC44) : ℂ := (chiInt_C44_ch1 (finOfPerm6 σ.1) : ℂ)
noncomputable def chi_C44_ch2 (σ : canonC44) : ℂ := (chiInt_C44_ch2 (finOfPerm6 σ.1) : ℂ)
noncomputable def chi_C44_ch3 (σ : canonC44) : ℂ := (chiInt_C44_ch3 (finOfPerm6 σ.1) : ℂ)

theorem dominance_C44_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 chi_C44_ch1 A).re ≤ A.permanent.re := by
  refine dominance_canonC44_of_which 0 chi_C44_ch1 ?_ ?_ hA
  · simp [chi_C44_ch1, finOfPerm6_one, chiInt_C44_ch1]
  · intro m
    dsimp only [chi_C44_ch1]
    rw [equivC44_coe, finOfPerm6_perm6OfFin]
    have h : ∀ x : Fin 12, chiInt_C44_ch1 (c44Idx x) = stdD6SignInt 0 x := by decide
    rw [h m]

theorem dominance_C44_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 chi_C44_ch2 A).re ≤ A.permanent.re := by
  refine dominance_canonC44_of_which 1 chi_C44_ch2 ?_ ?_ hA
  · simp [chi_C44_ch2, finOfPerm6_one, chiInt_C44_ch2]
  · intro m
    dsimp only [chi_C44_ch2]
    rw [equivC44_coe, finOfPerm6_perm6OfFin]
    have h : ∀ x : Fin 12, chiInt_C44_ch2 (c44Idx x) = stdD6SignInt 1 x := by decide
    rw [h m]

theorem dominance_C44_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 chi_C44_ch3 A).re ≤ A.permanent.re := by
  refine dominance_canonC44_of_which 2 chi_C44_ch3 ?_ ?_ hA
  · simp [chi_C44_ch3, finOfPerm6_one, chiInt_C44_ch3]
  · intro m
    dsimp only [chi_C44_ch3]
    rw [equivC44_coe, finOfPerm6_perm6OfFin]
    have h : ∀ x : Fin 12, chiInt_C44_ch3 (c44Idx x) = stdD6SignInt 2 x := by decide
    rw [h m]

/-- Matching `CertsS6` certificate-sum interfaces for `D6_+-`, `D6_-+`, `D6_--` (`scale = 1`). -/
def cert_D6_pm_scale : ℕ := 1
def cert_D6_pm_target (k : Fin 720) : ℤ := 1 - chiInt_C44_ch1 k
def cert_D6_mp_scale : ℕ := 1
def cert_D6_mp_target (k : Fin 720) : ℤ := 1 - chiInt_C44_ch2 k
def cert_D6_mm_scale : ℕ := 1
def cert_D6_mm_target (k : Fin 720) : ℤ := 1 - chiInt_C44_ch3 k

open scoped Classical in
private lemma cert_C44_sum_eq (f : Fin 720 → ℤ)
    (hout : ∀ k : Fin 720, inC44_elem k = false → f k = 0)
    (hf0 : f 0 = 1) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    ∑ k : Fin 720, ((1 - f k : ℤ) : ℂ) * permProd A (perm6OfFin k) =
      A.permanent - d_chi_H canonC44 (fun σ => (f (finOfPerm6 σ.1) : ℂ)) A := by
  have hterm : ∀ k : Fin 720, ((1 - f k : ℤ) : ℂ) = 1 - (f k : ℂ) := fun k => by push_cast; ring
  simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, one_mul]
  apply congrArg₂ (· - ·)
  · rw [permanent_eq_sum_permProd]
    exact Fintype.sum_equiv perm6Equiv _ _ (fun _ => rfl)
  · unfold d_chi_H
    dsimp only
    rw [Subgroup.coe_one, finOfPerm6_one, hf0, Int.cast_one, inv_one, one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 720 => inC44_elem k = true)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 720 => ¬ inC44_elem k = true),
        (f k : ℂ) * permProd A (perm6OfFin k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hf : inC44_elem k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
      rw [hout k hf]; simp
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k hk =>
        (⟨perm6OfFin k, (mem_canonC44_elem_iff k).mpr (Finset.mem_filter.mp hk).2⟩ : canonC44))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact perm6Equiv.injective (congr_arg Subtype.val hab)
    · intro σ _
      refine ⟨finOfPerm6 σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← mem_canonC44_elem_iff, perm6OfFin_finOfPerm6]; exact σ.2
      · apply Subtype.ext; exact perm6OfFin_finOfPerm6 σ.1
    · intro k _; simp [finOfPerm6_perm6OfFin]

theorem cert_D6_pm_nonneg {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, (cert_D6_pm_target k : ℂ) * permProd A (perm6OfFin k)).re := by
  have heq := cert_C44_sum_eq chiInt_C44_ch1 (forall_fin720 (by decide)) (by decide) A
  change 0 ≤ (∑ k : Fin 720, ((1 - chiInt_C44_ch1 k : ℤ) : ℂ) * permProd A (perm6OfFin k)).re
  rw [heq, Complex.sub_re]
  have h := dominance_C44_ch1 hA
  unfold chi_C44_ch1 at h
  linarith

theorem cert_D6_mp_nonneg {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, (cert_D6_mp_target k : ℂ) * permProd A (perm6OfFin k)).re := by
  have heq := cert_C44_sum_eq chiInt_C44_ch2 (forall_fin720 (by decide)) (by decide) A
  change 0 ≤ (∑ k : Fin 720, ((1 - chiInt_C44_ch2 k : ℤ) : ℂ) * permProd A (perm6OfFin k)).re
  rw [heq, Complex.sub_re]
  have h := dominance_C44_ch2 hA
  unfold chi_C44_ch2 at h
  linarith

theorem cert_D6_mm_nonneg {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, (cert_D6_mm_target k : ℂ) * permProd A (perm6OfFin k)).re := by
  have heq := cert_C44_sum_eq chiInt_C44_ch3 (forall_fin720 (by decide)) (by decide) A
  change 0 ≤ (∑ k : Fin 720, ((1 - chiInt_C44_ch3 k : ℤ) : ℂ) * permProd A (perm6OfFin k)).re
  rw [heq, Complex.sub_re]
  have h := dominance_C44_ch3 hA
  unfold chi_C44_ch3 at h
  linarith

end LiebOrder6
