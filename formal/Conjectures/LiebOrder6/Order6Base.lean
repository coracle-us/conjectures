import Conjectures.LiebOrder6.Defs6
import Conjectures.LiebOrder6.Intransitive
import Conjectures.LiebOrder6.TransitiveClassify
import Conjectures.LiebOrder6.CharTableEngine
import Conjectures.LiebOrder6.CharTableSmall
import Conjectures.LiebOrder6.CharTableBig
import Conjectures.LiebOrder6.Core1
import Conjectures.LiebOrder6.Core2
import Conjectures.LiebOrder6.Cores34

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): Certificate-Independent Base & DAG Infrastructure

Contains all certificate-independent proof machinery for `Conjectures.LiebOrder6`:
- Universal subgroup, character, certificate, and downward/upward averaging bridge helpers,
- All 6 analytic CORE / reduction bridges (`C45 ch2/3`, `C51 ch0`, `C54 ch0/1`, `C52 ch0`),
- All 4 Hadamard+Lieb bridges (`C51 ch1/3`, `C53 ch1/3`), `C48 ch2`, and `C56 ch0`,
- All 7 intransitive 1D induction base subgroups (`subK3, subK20, subK24, subK25, subK26, subK37, subK38`)
  and their 14 dominance theorems,
- All 43 transitive irreducible character dominance lemmas independent of `CertsS6`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

private lemma d_chi_H_congr_subgroup {H₁ H₂ : Subgroup (Equiv.Perm (Fin 6))} (hH : H₁ = H₂)
    {χ₁ : H₁ → ℂ} {χ₂ : H₂ → ℂ}
    (hχ : ∀ g : H₁, χ₁ g = χ₂ ⟨g.1, hH ▸ g.2⟩) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    d_chi_H H₁ χ₁ A = d_chi_H H₂ χ₂ A := by
  subst hH
  classical
  unfold d_chi_H
  rw [hχ 1]
  congr 1
  refine Finset.sum_congr rfl fun g _ => by rw [hχ g]


lemma dominance_of_eq_char_H {H : Subgroup (Equiv.Perm (Fin 6))}
    {χ₁ χ₂ : H → ℂ} (hχ : ∀ g : H, χ₁ g = χ₂ g)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hdom : (d_chi_H H χ₁ A).re ≤ A.permanent.re) :
    (d_chi_H H χ₂ A).re ≤ A.permanent.re := by
  have heq : χ₁ = χ₂ := funext hχ
  rwa [← heq]


/-- Helper for `ZOmega` powers of `ω = omega3`. -/
private def zomegaPow (n : ℕ) : ZOmega :=
  match n % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩


private lemma zomegaPow_toC (n : ℕ) : ZOmega.toC (zomegaPow n) = omega3 ^ n := by
  have hmod : omega3 ^ n = omega3 ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
  rw [hmod]
  unfold zomegaPow
  have hlt : n % 3 < 3 := Nat.mod_lt n (by omega)
  interval_cases h : n % 3
  · simp [ZOmega.toC]
  · simp [ZOmega.toC]
  · simp [ZOmega.toC, omega3_sq]; ring


private lemma omega_one_eq_omega3 : omega 1 = omega3 := by
  apply Complex.ext <;> simp [omega, omega3]


private lemma normSq_omega3 : Complex.normSq omega3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [Complex.normSq_apply, omega3]
  nlinarith [hsq]


lemma normSq_zomega_unit (x : ZOmega)
    (h : x.a * x.a - x.a * x.b + x.b * x.b = 1) :
    Complex.normSq (ZOmega.toC x) = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR : (x.a : ℝ) * (x.a : ℝ) - (x.a : ℝ) * (x.b : ℝ) + (x.b : ℝ) * (x.b : ℝ) = 1 := by
    exact_mod_cast h
  simp [ZOmega.toC, Complex.normSq_apply, omega3]
  nlinarith [hsq, hR]


lemma toC_int_add (x y : ℤ) : ((x + y : ℤ) : ℂ) = (x : ℂ) + (y : ℂ) := Int.cast_add x y


lemma toC_int_smulNat (n : ℕ) (x : ℤ) : (((n : ℤ) * x : ℤ) : ℂ) = (n : ℂ) * (x : ℂ) := by
  push_cast; rfl


lemma toC_zomega_smulNat (n : ℕ) (x : ZOmega) :
    ZOmega.toC (ZOmega.smulInt (n : ℤ) x) = (n : ℂ) * ZOmega.toC x := by
  rw [ZOmega.toC_smulInt]; simp


lemma toC_zgauss_smulNat (n : ℕ) (x : ZGauss) :
    ZGauss.toC (ZGauss.smulInt (n : ℤ) x) = (n : ℂ) * ZGauss.toC x := by
  rw [ZGauss.toC_smulInt]; simp


lemma finOfPerm6_inv_conj {x xi : Fin 720} (hxi : p6InvFin x = xi) (k : Fin 720) :
    finOfPerm6 ((perm6OfFin x)⁻¹ * perm6OfFin k * perm6OfFin x) = p6ConjFin xi k := by
  have h1 : (perm6OfFin x)⁻¹ = perm6OfFin xi := by
    rw [← perm6OfFin_finOfPerm6 (perm6OfFin x)⁻¹, finOfPerm6_inv, hxi]
  have h2 : perm6OfFin x = (perm6OfFin xi)⁻¹ := by rw [← h1, inv_inv]
  rw [← finOfPerm6_conj xi k]
  exact congrArg finOfPerm6 (congrArg₂ (· * ·) (congrArg (· * perm6OfFin k) h1) h2)


/-- Generic `normChar720` expansion for any character defined via `toC ∘ tbl` on `inH`. -/
lemma normChar720_of_ring {R : Type} (zR : R) (toC : R → ℂ) (hz : toC zR = 0)
    (H : Subgroup (Equiv.Perm (Fin 6))) (inH : Fin 720 → Bool)
    (hmem : ∀ p : Fin 720, perm6OfFin p ∈ H ↔ inH p = true)
    (fR : Fin 720 → R) (d : ℂ) (h1 : toC (fR 0) = d) (k : Fin 720) :
    normChar720 H (fun g : H => toC (fR (finOfPerm6 g.1))) k =
      d⁻¹ * toC (if inH k then fR k else zR) := by
  classical
  unfold normChar720
  have hone : (fun g : H => toC (fR (finOfPerm6 g.1))) 1 = d := by
    change toC (fR (finOfPerm6 1)) = d
    rw [finOfPerm6_one, h1]
  rw [hone]
  by_cases hin : inH k = true
  · have hm : perm6OfFin k ∈ H := (hmem k).mpr hin
    simp only [dif_pos hm, hin, ↓reduceIte, finOfPerm6_perm6OfFin]
  · have hm : perm6OfFin k ∉ H := fun h => hin ((hmem k).mp h)
    simp only [dif_neg hm, hin, Bool.false_eq_true, ↓reduceIte, hz, mul_zero]


/-- Bridge for integer-valued WB certificates (`CertsS6A/B/C/D`). -/
lemma dominance_of_cert_int
    (H : Subgroup (Equiv.Perm (Fin 6))) (inH : Fin 720 → Bool)
    (hmem : ∀ p : Fin 720, perm6OfFin p ∈ H ↔ inH p = true)
    (fZ : Fin 720 → ℤ) (deg scale q : ℕ) (hdeg : 0 < deg) (hscale : 0 < scale)
    (hsq : scale = deg * q) (h1 : fZ 0 = (deg : ℤ))
    (target : Fin 720 → ℤ)
    (heq : ∀ k : Fin 720, target k = (scale : ℤ) - if inH k then (q : ℤ) * fZ k else 0)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 720, (target k : ℂ) * permProd A (perm6OfFin k)).re) :
    (d_chi_H H (fun g : H => (fZ (finOfPerm6 g.1) : ℂ)) A).re ≤ A.permanent.re := by
  refine dominance_of_cert6_C H (fun g : H => (fZ (finOfPerm6 g.1) : ℂ))
    (fun k => (target k : ℂ)) scale hscale (fun k => ?_) hcert
  have hd_ne : (deg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have h1c : (fZ 0 : ℂ) = (deg : ℂ) := by exact_mod_cast h1
  have hscaleC : (scale : ℂ) = (deg : ℂ) * (q : ℂ) := by exact_mod_cast hsq
  have hone : (fZ (finOfPerm6 (1 : H).1) : ℂ) = (deg : ℂ) := by
    rw [Subgroup.coe_one, finOfPerm6_one, h1c]
  rw [heq k, hone]
  by_cases hin : inH k = true
  · have hm : perm6OfFin k ∈ H := (hmem k).mpr hin
    simp only [hin, ↓reduceIte, dif_pos hm, finOfPerm6_perm6OfFin]
    push_cast
    rw [hscaleC]
    field_simp [hd_ne]
  · have hm : perm6OfFin k ∉ H := fun h => hin ((hmem k).mp h)
    simp only [hin, Bool.false_eq_true, ↓reduceIte, dif_neg hm, sub_zero, mul_one]
    push_cast; rfl


/-- Bridge for integer-valued WB certificates on a `ZOmega`-tabled group (`C48 ch0` = `C2wrA3_triv`). -/
lemma dominance_of_cert_zomega_int
    (H : Subgroup (Equiv.Perm (Fin 6))) (inH : Fin 720 → Bool)
    (hmem : ∀ p : Fin 720, perm6OfFin p ∈ H ↔ inH p = true)
    (fO : Fin 720 → ZOmega) (deg scale q : ℕ) (hdeg : 0 < deg) (hscale : 0 < scale)
    (hsq : scale = deg * q) (h1 : fO 0 = ⟨(deg : ℤ), 0⟩)
    (hb0 : ∀ k : Fin 720, inH k = true → (fO k).b = 0)
    (target : Fin 720 → ℤ)
    (heq : ∀ k : Fin 720, target k = (scale : ℤ) - if inH k then (q : ℤ) * (fO k).a else 0)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 720, (target k : ℂ) * permProd A (perm6OfFin k)).re) :
    (d_chi_H H (fun g : H => (fO (finOfPerm6 g.1)).toC) A).re ≤ A.permanent.re := by
  refine dominance_of_cert6_C H (fun g : H => (fO (finOfPerm6 g.1)).toC)
    (fun k => (target k : ℂ)) scale hscale (fun k => ?_) hcert
  have hd_ne : (deg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hscaleC : (scale : ℂ) = (deg : ℂ) * (q : ℂ) := by exact_mod_cast hsq
  have hone : (fO (finOfPerm6 (1 : H).1)).toC = (deg : ℂ) := by
    rw [Subgroup.coe_one, finOfPerm6_one, h1]; simp [ZOmega.toC]
  rw [heq k, hone]
  by_cases hin : inH k = true
  · have hm : perm6OfFin k ∈ H := (hmem k).mpr hin
    have hbk : (fO k).b = 0 := hb0 k hin
    simp only [hin, ↓reduceIte, dif_pos hm, finOfPerm6_perm6OfFin, ZOmega.toC, hbk]
    push_cast
    rw [hscaleC]
    field_simp [hd_ne]; ring
  · have hm : perm6OfFin k ∉ H := fun h => hin ((hmem k).mp h)
    simp only [hin, Bool.false_eq_true, ↓reduceIte, dif_neg hm, sub_zero, mul_one]
    push_cast; rfl


/-- Bridge for `ZGauss`-valued WB certificate (`C32C4_i`, deg 1). -/
lemma dominance_of_cert_zgauss
    (H : Subgroup (Equiv.Perm (Fin 6))) (inH : Fin 720 → Bool)
    (hmem : ∀ p : Fin 720, perm6OfFin p ∈ H ↔ inH p = true)
    (fG : Fin 720 → ZGauss) (scale : ℕ) (hscale : 0 < scale)
    (h1 : fG 0 = ⟨1, 0⟩) (target : Fin 720 → ZGauss)
    (heq : ∀ k : Fin 720, target k =
      if inH k then ⟨(scale : ℤ) - (scale : ℤ) * (fG k).re, -(scale : ℤ) * (fG k).im⟩
      else ⟨(scale : ℤ), 0⟩)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 720, (target k).toC * permProd A (perm6OfFin k)).re) :
    (d_chi_H H (fun g : H => (fG (finOfPerm6 g.1)).toC) A).re ≤ A.permanent.re := by
  refine dominance_of_cert6_C H (fun g : H => (fG (finOfPerm6 g.1)).toC)
    (fun k => (target k).toC) scale hscale (fun k => ?_) hcert
  have hone : (fG (finOfPerm6 (1 : H).1)).toC = 1 := by
    rw [Subgroup.coe_one, finOfPerm6_one, h1]; simp [ZGauss.toC]
  rw [heq k, hone, inv_one]
  by_cases hin : inH k = true
  · have hm : perm6OfFin k ∈ H := (hmem k).mpr hin
    simp only [hin, ↓reduceIte, dif_pos hm, finOfPerm6_perm6OfFin, ZGauss.toC, one_mul]
    push_cast; ring
  · have hm : perm6OfFin k ∉ H := fun h => hin ((hmem k).mp h)
    simp only [hin, Bool.false_eq_true, ↓reduceIte, dif_neg hm, sub_zero, mul_one, ZGauss.toC]
    simp


/-- Bridge for `ZPhi` characters certified by `ZSqrt5` WB certificates (`A6_phi+`, `PSL25_phi+`). -/
lemma dominance_of_cert_zphi_zsqrt5
    (H : Subgroup (Equiv.Perm (Fin 6))) (inH : Fin 720 → Bool)
    (hmem : ∀ p : Fin 720, perm6OfFin p ∈ H ↔ inH p = true)
    (fP : Fin 720 → ZPhi) (deg scale q : ℕ) (hdeg : 0 < deg) (hscale : 0 < scale)
    (hsq : scale = 2 * deg * q) (h1 : fP 0 = ⟨(deg : ℤ), 0⟩)
    (target : Fin 720 → ZSqrt5)
    (heq : ∀ k : Fin 720, target k =
      if inH k then
        ⟨(scale : ℤ) - (q : ℤ) * (2 * (fP k).a + (fP k).b), -(q : ℤ) * (fP k).b⟩
      else ⟨(scale : ℤ), 0⟩)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 720, (target k).toC * permProd A (perm6OfFin k)).re) :
    (d_chi_H H (fun g : H => (fP (finOfPerm6 g.1)).toC) A).re ≤ A.permanent.re := by
  refine dominance_of_cert6_C H (fun g : H => (fP (finOfPerm6 g.1)).toC)
    (fun k => (target k).toC) scale hscale (fun k => ?_) hcert
  have hd_ne : (deg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hone : (fP (finOfPerm6 (1 : H).1)).toC = (deg : ℂ) := by
    rw [Subgroup.coe_one, finOfPerm6_one, h1]; simp [ZPhi.toC]
  have hscaleC : (scale : ℂ) = 2 * (deg : ℂ) * (q : ℂ) := by exact_mod_cast hsq
  rw [heq k, hone]
  by_cases hin : inH k = true
  · have hm : perm6OfFin k ∈ H := (hmem k).mpr hin
    simp only [hin, ↓reduceIte, dif_pos hm, finOfPerm6_perm6OfFin]
    have h2 : (2 : ℂ) * (fP k).toC = ZSqrt5.toC ⟨2 * (fP k).a + (fP k).b, (fP k).b⟩ :=
      ZPhi.two_mul_toC_eq_zsqrt5 (fP k)
    have hsub : (ZSqrt5.toC ⟨(scale : ℤ) - (q : ℤ) * (2 * (fP k).a + (fP k).b), -(q : ℤ) * (fP k).b⟩) =
        (scale : ℂ) - (q : ℂ) * ((2 : ℂ) * (fP k).toC) := by
      rw [h2]
      dsimp [ZSqrt5.toC, ZSqrt5.toR]
      push_cast; ring
    rw [hsub, hscaleC]
    field_simp [hd_ne]
  · have hm : perm6OfFin k ∉ H := fun h => hin ((hmem k).mp h)
    simp only [hin, Bool.false_eq_true, ↓reduceIte, dif_neg hm, sub_zero, mul_one, ZSqrt5.toC, ZSqrt5.toR]
    simp


/-- Downward 2-term averaging with optional `S_6` conjugator `g`. -/
lemma dominance_of_downward_2 {H G : Subgroup (Equiv.Perm (Fin 6))}
    (χ : H → ℂ) (φ₁ φ₂ : G → ℂ) (g : Equiv.Perm (Fin 6))
    (h1 : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H G φ₁ B).re ≤ B.permanent.re)
    (h2 : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H G φ₂ B).re ≤ B.permanent.re)
    (hmatch : ∀ k : Fin 720,
      (2 : ℂ) * normChar720 H χ k =
        normChar720 G φ₁ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
        normChar720 G φ₂ (finOfPerm6 (g * perm6OfFin k * g⁻¹)))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  let gi : Equiv.Perm (Fin 6) := g⁻¹
  have hshift : ∀ (φ : G → ℂ),
      ∑ k : Fin 720, normChar720 G φ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) * permProd A (perm6OfFin k) =
        d_chi_H G φ (A.submatrix gi gi) := fun φ => by
    rw [d_chi_H_eq_sum_normChar720]
    let e : Fin 720 ≃ Fin 720 :=
      perm6Equiv.trans ((Equiv.mulLeft g).trans ((Equiv.mulRight g⁻¹).trans perm6Equiv.symm))
    refine Fintype.sum_equiv e _ _ fun k => ?_
    change normChar720 G φ (e k) * permProd A (perm6OfFin k) =
      normChar720 G φ (e k) * permProd (A.submatrix gi gi) (perm6OfFin (e k))
    congr 1; rw [permProd_submatrix]; congr 1
    have hek : perm6OfFin (e k) = g * perm6OfFin k * g⁻¹ := perm6OfFin_finOfPerm6 _
    rw [hek]; dsimp only [gi]; group
  have heq : (2 : ℂ) * d_chi_H H χ A =
      d_chi_H G φ₁ (A.submatrix gi gi) + d_chi_H G φ₂ (A.submatrix gi gi) := by
    rw [d_chi_H_eq_sum_normChar720, Finset.mul_sum]
    calc ∑ k : Fin 720, (2 : ℂ) * (normChar720 H χ k * permProd A (perm6OfFin k))
        = ∑ k : Fin 720, ((2 : ℂ) * normChar720 H χ k) * permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin 720, (normChar720 G φ₁ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
            normChar720 G φ₂ (finOfPerm6 (g * perm6OfFin k * g⁻¹))) * permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun k _ => by rw [hmatch k]
      _ = (∑ k : Fin 720, normChar720 G φ₁ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) * permProd A (perm6OfFin k)) +
          (∑ k : Fin 720, normChar720 G φ₂ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) * permProd A (perm6OfFin k)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ = d_chi_H G φ₁ (A.submatrix gi gi) + d_chi_H G φ₂ (A.submatrix gi gi) := by
          rw [hshift φ₁, hshift φ₂]
  have hre := congrArg Complex.re heq
  have h2re : ((2 : ℂ) * d_chi_H H χ A).re = 2 * (d_chi_H H χ A).re := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h2re, Complex.add_re] at hre
  have hb1 := h1 (A.submatrix gi gi) (hA.submatrix gi)
  have hb2 := h2 (A.submatrix gi gi) (hA.submatrix gi)
  rw [permanent_submatrix_perm] at hb1 hb2
  linarith


/-- Downward 4-term averaging with `S_6` conjugator `g` (used for `C43 ch0` from `C51 ch0..3`). -/
lemma dominance_of_downward_4 {H G : Subgroup (Equiv.Perm (Fin 6))}
    (χ : H → ℂ) (φ₁ φ₂ φ₃ φ₄ : G → ℂ) (g : Equiv.Perm (Fin 6))
    (h1 : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H G φ₁ B).re ≤ B.permanent.re)
    (h2 : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H G φ₂ B).re ≤ B.permanent.re)
    (h3 : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H G φ₃ B).re ≤ B.permanent.re)
    (h4 : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H G φ₄ B).re ≤ B.permanent.re)
    (hmatch : ∀ k : Fin 720,
      (4 : ℂ) * normChar720 H χ k =
        normChar720 G φ₁ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
        normChar720 G φ₂ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
        normChar720 G φ₃ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
        normChar720 G φ₄ (finOfPerm6 (g * perm6OfFin k * g⁻¹)))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  let gi : Equiv.Perm (Fin 6) := g⁻¹
  have hshift : ∀ (φ : G → ℂ),
      ∑ k : Fin 720, normChar720 G φ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) * permProd A (perm6OfFin k) =
        d_chi_H G φ (A.submatrix gi gi) := fun φ => by
    rw [d_chi_H_eq_sum_normChar720]
    let e : Fin 720 ≃ Fin 720 :=
      perm6Equiv.trans ((Equiv.mulLeft g).trans ((Equiv.mulRight g⁻¹).trans perm6Equiv.symm))
    refine Fintype.sum_equiv e _ _ fun k => ?_
    change normChar720 G φ (e k) * permProd A (perm6OfFin k) =
      normChar720 G φ (e k) * permProd (A.submatrix gi gi) (perm6OfFin (e k))
    congr 1; rw [permProd_submatrix]; congr 1
    have hek : perm6OfFin (e k) = g * perm6OfFin k * g⁻¹ := perm6OfFin_finOfPerm6 _
    rw [hek]; dsimp only [gi]; group
  have heq : (4 : ℂ) * d_chi_H H χ A =
      d_chi_H G φ₁ (A.submatrix gi gi) + d_chi_H G φ₂ (A.submatrix gi gi) +
      d_chi_H G φ₃ (A.submatrix gi gi) + d_chi_H G φ₄ (A.submatrix gi gi) := by
    rw [d_chi_H_eq_sum_normChar720, Finset.mul_sum]
    calc ∑ k : Fin 720, (4 : ℂ) * (normChar720 H χ k * permProd A (perm6OfFin k))
        = ∑ k : Fin 720, ((4 : ℂ) * normChar720 H χ k) * permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin 720, (normChar720 G φ₁ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
            normChar720 G φ₂ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
            normChar720 G φ₃ (finOfPerm6 (g * perm6OfFin k * g⁻¹)) +
            normChar720 G φ₄ (finOfPerm6 (g * perm6OfFin k * g⁻¹))) * permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun k _ => by rw [hmatch k]
      _ = d_chi_H G φ₁ (A.submatrix gi gi) + d_chi_H G φ₂ (A.submatrix gi gi) +
          d_chi_H G φ₃ (A.submatrix gi gi) + d_chi_H G φ₄ (A.submatrix gi gi) := by
          simp_rw [add_mul, Finset.sum_add_distrib, hshift]
  have hre := congrArg Complex.re heq
  have h4re : ((4 : ℂ) * d_chi_H H χ A).re = 4 * (d_chi_H H χ A).re := by
    have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h4re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have hb1 := h1 (A.submatrix gi gi) (hA.submatrix gi)
  have hb2 := h2 (A.submatrix gi gi) (hA.submatrix gi)
  have hb3 := h3 (A.submatrix gi gi) (hA.submatrix gi)
  have hb4 := h4 (A.submatrix gi gi) (hA.submatrix gi)
  rw [permanent_submatrix_perm] at hb1 hb2 hb3 hb4
  linarith


/-- Build a finite subgroup directly from a computable `inK : Fin 720 → Bool` checked on `Fin N × Fin N`. -/
private def mkSmallSubgroup {N : ℕ} (inK : Fin 720 → Bool) (elemK : Fin N → Fin 720) (posK : Fin 720 → Fin N)
    (h1 : inK 0 = true)
    (helem_pos : ∀ p : Fin 720, inK p = true → elemK (posK p) = p)
    (hmul : ∀ i j : Fin N, inK (p6MulFin (elemK i) (elemK j)) = true)
    (hinv : ∀ i : Fin N, inK (p6InvFin (elemK i)) = true) :
    Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {σ | inK (finOfPerm6 σ) = true}
  one_mem' := by change inK (finOfPerm6 1) = true; rw [finOfPerm6_one]; exact h1
  mul_mem' {a b} ha hb := by
    change inK (finOfPerm6 (a * b)) = true
    have ha' : inK (finOfPerm6 a) = true := ha
    have hb' : inK (finOfPerm6 b) = true := hb
    rw [← perm6OfFin_finOfPerm6 a, ← perm6OfFin_finOfPerm6 b, finOfPerm6_mul]
    rw [← helem_pos _ ha', ← helem_pos _ hb']
    exact hmul (posK (finOfPerm6 a)) (posK (finOfPerm6 b))
  inv_mem' {a} ha := by
    change inK (finOfPerm6 a⁻¹) = true
    have ha' : inK (finOfPerm6 a) = true := ha
    rw [← perm6OfFin_finOfPerm6 a, finOfPerm6_inv, ← helem_pos _ ha']
    exact hinv (posK (finOfPerm6 a))


private lemma mem_mkSmallSubgroup_iff {N : ℕ} {inK : Fin 720 → Bool} {elemK : Fin N → Fin 720}
    {posK : Fin 720 → Fin N} {h1 helem_pos hmul hinv} (p : Fin 720) :
    perm6OfFin p ∈ mkSmallSubgroup inK elemK posK h1 helem_pos hmul hinv ↔ inK p = true := by
  change inK (finOfPerm6 (perm6OfFin p)) = true ↔ inK p = true
  rw [finOfPerm6_perm6OfFin]


private def mkSmallHom {R : Type} (mulR : R → R → R) (oneR : R) (toC : R → ℂ)
    (hone : toC oneR = 1) (hmulR : ∀ x y, toC (mulR x y) = toC x * toC y)
    {N : ℕ} {inK : Fin 720 → Bool} {elemK : Fin N → Fin 720} {posK : Fin 720 → Fin N}
    {h1 helem_pos hmul hinv}
    (valK : Fin N → R)
    (hv1 : valK (posK 0) = oneR)
    (hvmul : ∀ i j : Fin N, valK (posK (p6MulFin (elemK i) (elemK j))) = mulR (valK i) (valK j)) :
    mkSmallSubgroup inK elemK posK h1 helem_pos hmul hinv →* ℂ where
  toFun g := toC (valK (posK (finOfPerm6 g.1)))
  map_one' := by change toC (valK (posK (finOfPerm6 1))) = 1; rw [finOfPerm6_one, hv1, hone]
  map_mul' a b := by
    change toC (valK (posK (finOfPerm6 (a.1 * b.1)))) =
      toC (valK (posK (finOfPerm6 a.1))) * toC (valK (posK (finOfPerm6 b.1)))
    have ha : inK (finOfPerm6 a.1) = true := a.2
    have hb : inK (finOfPerm6 b.1) = true := b.2
    conv_lhs =>
      rw [← perm6OfFin_finOfPerm6 a.1, ← perm6OfFin_finOfPerm6 b.1, finOfPerm6_mul,
        ← helem_pos _ ha, ← helem_pos _ hb, hvmul, hmulR]


private lemma dominance_of_small_intrans_1D {R : Type} (mulR : R → R → R) (oneR : R) (toC : R → ℂ)
    (hone : toC oneR = 1) (hmulR : ∀ x y, toC (mulR x y) = toC x * toC y)
    {N : ℕ} (inK : Fin 720 → Bool) (elemK : Fin N → Fin 720) (posK : Fin 720 → Fin N)
    (h1 : inK 0 = true)
    (helem_pos : ∀ p : Fin 720, inK p = true → elemK (posK p) = p)
    (hmul : ∀ i j : Fin N, inK (p6MulFin (elemK i) (elemK j)) = true)
    (hinv : ∀ i : Fin N, inK (p6InvFin (elemK i)) = true)
    (hnot01 : ∀ i : Fin N, (p6OfNat (elemK i).1).get 0 ≠ 1)
    (valK : Fin N → R) (hv1 : valK (posK 0) = oneR)
    (hvmul : ∀ i j : Fin N, valK (posK (p6MulFin (elemK i) (elemK j))) = mulR (valK i) (valK j))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (mkSmallSubgroup inK elemK posK h1 helem_pos hmul hinv)
      (mkSmallHom mulR oneR toC hone hmulR valK hv1 hvmul) A).re ≤ A.permanent.re := by
  refine dominance_of_intrans_1D _ 0 1 (fun σ hσ => ?_) _ hA
  intro h01
  have hin : inK (finOfPerm6 σ) = true := hσ
  have hget : (p6OfNat (elemK (posK (finOfPerm6 σ))).1).get 0 = 1 := by
    rw [helem_pos _ hin, ← p6_ofPerm_perm6OfFin, perm6OfFin_finOfPerm6, show (P6.ofPerm σ).get 0 = (σ 0).1 from P6.get_ofPerm σ 0, h01]
    rfl
  exact hnot01 (posK (finOfPerm6 σ)) hget


private lemma canonC45_json_eq : canonC45_json = canonC45 := by
  classical
  have hle : canonC45_json ≤ canonC45 := by
    rintro τ ⟨σ, hσ, rfl⟩
    obtain ⟨⟨b, r₁, r₂⟩, hσeq⟩ := c45NativeEquiv.surjective ⟨σ, hσ⟩
    have hσv : σ = c45NativePerm b r₁ r₂ := (congrArg Subtype.val hσeq).symm
    have hdec : ∀ (b : Fin 2) (r₁ r₂ : Fin 3),
        cte_inC45 (finOfPerm6 (g45 * c45NativePerm b r₁ r₂ * g45⁻¹)) = true := by decide
    have hm : perm6OfFin (finOfPerm6 (g45 * σ * g45⁻¹)) ∈ canonC45 :=
      (cte_mem_canonC45_iff _).mpr (by rw [hσv]; exact hdec b r₁ r₂)
    rwa [perm6OfFin_finOfPerm6] at hm
  have hc1 : Fintype.card canonC45_json = 18 := by
    rw [canonC45_json, ← Fintype.card_congr (conjSubgroupEquiv g45 canonC45_native).toEquiv,
      ← Fintype.card_congr c45NativeEquiv]
    simp
  have hc2 : Fintype.card canonC45 = 18 := by
    let e : Fin 18 ≃ canonC45 :=
      { toFun := fun a => ⟨perm6OfFin (cte_elemC45 a), (cte_mem_canonC45_iff _).mpr (by revert a; decide)⟩
        invFun := fun g => cte_posC45 (finOfPerm6 g.1)
        left_inv := fun a => by dsimp; rw [finOfPerm6_perm6OfFin]; revert a; decide
        right_inv := fun g => by
          apply Subtype.ext; dsimp
          have hin : cte_inC45 (finOfPerm6 g.1) = true :=
            (cte_mem_canonC45_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact g.2)
          have he : ∀ p : Fin 720, cte_inC45 p = true → cte_elemC45 (cte_posC45 p) = p :=
            forall_fin720 (by decide)
          rw [he _ hin, perm6OfFin_finOfPerm6] }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc1, hc2])


lemma dom_C45_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 2) A).re ≤ A.permanent.re := by
  have hcore := core1_c3wrc2_omega_dominance_json 1 (by norm_num) hA
  have hEq : d_chi_H canonC45_json
      (fun τ => chi_C45_omega 1 ((conjSubgroupEquiv g45 canonC45_native).symm τ)) A =
      d_chi_H canonC45 (cte_charC45 2) A := by
    refine d_chi_H_congr_subgroup canonC45_json_eq (fun τ => ?_) A
    obtain ⟨⟨b, r₁, r₂⟩, hσeq⟩ := c45NativeEquiv.surjective ((conjSubgroupEquiv g45 canonC45_native).symm τ)
    have hτ1 : τ.1 = g45 * c45NativePerm b r₁ r₂ * g45⁻¹ := by
      have h1 : (conjSubgroupEquiv g45 canonC45_native (c45NativeEquiv (b, r₁, r₂))).1 = τ.1 := by
        rw [hσeq]
        exact congrArg Subtype.val ((conjSubgroupEquiv g45 canonC45_native).apply_symm_apply τ)
      exact h1.symm
    have hchi : chi_C45_omega 1 ((conjSubgroupEquiv g45 canonC45_native).symm τ) =
        omega 1 ^ (r₁.1 + r₂.1) := by
      rw [← hσeq]
      change omega 1 ^ ((c45NativeEquiv.symm (c45NativeEquiv (b, r₁, r₂))).2.1.1 +
        (c45NativeEquiv.symm (c45NativeEquiv (b, r₁, r₂))).2.2.1) = _
      rw [c45NativeEquiv.symm_apply_apply]
    have hdec : ∀ (b : Fin 2) (r₁ r₂ : Fin 3),
        cte_tblC45 2 (cte_clC45 (cte_posC45 (finOfPerm6 (g45 * c45NativePerm b r₁ r₂ * g45⁻¹)))) =
          zomegaPow (r₁.1 + r₂.1) := by decide
    rw [hchi, omega_one_eq_omega3, ← zomegaPow_toC]
    dsimp only [cte_charC45]
    rw [hτ1, hdec b r₁ r₂]
  rwa [hEq] at hcore


lemma dom_C45_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 3) A).re ≤ A.permanent.re := by
  have hcore := core1_c3wrc2_omega_minus_dominance_json 1 (by norm_num) hA
  have hEq : d_chi_H canonC45_json
      (fun τ => chi_C45_omega_minus 1 ((conjSubgroupEquiv g45 canonC45_native).symm τ)) A =
      d_chi_H canonC45 (cte_charC45 3) A := by
    refine d_chi_H_congr_subgroup canonC45_json_eq (fun τ => ?_) A
    obtain ⟨⟨b, r₁, r₂⟩, hσeq⟩ := c45NativeEquiv.surjective ((conjSubgroupEquiv g45 canonC45_native).symm τ)
    have hτ1 : τ.1 = g45 * c45NativePerm b r₁ r₂ * g45⁻¹ := by
      have h1 : (conjSubgroupEquiv g45 canonC45_native (c45NativeEquiv (b, r₁, r₂))).1 = τ.1 := by
        rw [hσeq]
        exact congrArg Subtype.val ((conjSubgroupEquiv g45 canonC45_native).apply_symm_apply τ)
      exact h1.symm
    have hchi : chi_C45_omega_minus 1 ((conjSubgroupEquiv g45 canonC45_native).symm τ) =
        (if b = 0 then (1 : ℂ) else -1) * omega 1 ^ (r₁.1 + r₂.1) := by
      rw [← hσeq]
      change (if (c45NativeEquiv.symm (c45NativeEquiv (b, r₁, r₂))).1 = 0 then (1 : ℂ) else -1) *
        omega 1 ^ ((c45NativeEquiv.symm (c45NativeEquiv (b, r₁, r₂))).2.1.1 +
          (c45NativeEquiv.symm (c45NativeEquiv (b, r₁, r₂))).2.2.1) = _
      rw [c45NativeEquiv.symm_apply_apply]
    have hdec : ∀ (b : Fin 2) (r₁ r₂ : Fin 3),
        cte_tblC45 3 (cte_clC45 (cte_posC45 (finOfPerm6 (g45 * c45NativePerm b r₁ r₂ * g45⁻¹)))) =
          ZOmega.smulInt (if b = 0 then 1 else -1) (zomegaPow (r₁.1 + r₂.1)) := by decide
    rw [hchi, omega_one_eq_omega3, ← zomegaPow_toC]
    dsimp only [cte_charC45]
    rw [hτ1, hdec b r₁ r₂, ZOmega.toC_smulInt]
    split_ifs <;> simp
  rwa [hEq] at hcore


private lemma canonC51_json_eq : canonC51_json = canonC51 := by
  have hdec : ∀ p : Fin 720, isC51Native (g51⁻¹ * perm6OfFin p * g51) = cte_inC51 p :=
    forall_fin720 (by decide)
  ext σ
  rw [← perm6OfFin_finOfPerm6 σ, cte_mem_canonC51_iff, ← hdec]
  constructor
  · rintro ⟨τ, hτ, heq⟩
    have h1 : g51⁻¹ * perm6OfFin (finOfPerm6 σ) * g51 = τ := by
      rw [← heq]; simp [MulAut.conj_apply, mul_assoc]
    rw [h1]; exact hτ
  · intro hin
    refine ⟨g51⁻¹ * perm6OfFin (finOfPerm6 σ) * g51, hin, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]


lemma dom_C51_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 0) A).re ≤ A.permanent.re := by
  have hcore := core2_c2wrs3_triv_dominance_json hA
  have h1 : ∀ m : Fin 10, cte_tblC51 0 m = 1 := by decide
  have hEq : d_chi_H canonC51_json (fun _ => 1) A = d_chi_H canonC51 (cte_charC51 0) A :=
    d_chi_H_congr_subgroup canonC51_json_eq (fun g => by simp [cte_charC51, h1]) A
  rwa [hEq] at hcore


private lemma canonC54_json_eq : canonC54_json = canonC54 := by
  have hdec : ∀ p : Fin 720, isPGL25Native (g54⁻¹ * perm6OfFin p * g54) = cte_inC54 p :=
    forall_fin720 (by decide)
  ext σ
  rw [← perm6OfFin_finOfPerm6 σ, cte_mem_canonC54_iff, ← hdec]
  constructor
  · rintro ⟨τ, hτ, heq⟩
    have h1 : g54⁻¹ * perm6OfFin (finOfPerm6 σ) * g54 = τ := by
      rw [← heq]; simp [MulAut.conj_apply, mul_assoc]
    rw [h1]; exact hτ
  · intro hin
    refine ⟨g54⁻¹ * perm6OfFin (finOfPerm6 σ) * g54, hin, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]


lemma dom_C54_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 0) A).re ≤ A.permanent.re := by
  have hcore := core3_pgl25_triv_dominance_json hA
  have h1 : ∀ m : Fin 7, cte_tblC54 0 m = 1 := by decide
  have hEq : d_chi_H canonC54_json (fun _ => 1) A = d_chi_H canonC54 (cte_charC54 0) A :=
    d_chi_H_congr_subgroup canonC54_json_eq (fun g => by simp [cte_charC54, h1]) A
  rwa [hEq] at hcore


private lemma cte_charC54_1_eq_sign (g : canonC54) :
    ((Equiv.Perm.sign g.1 : ℤ) : ℂ) = cte_charC54 1 g := by
  have hsgn_elem : ∀ a : Fin 120,
      cte_tblC54 1 (cte_clC54 a) = (Equiv.Perm.sign (perm6OfFin (cte_elemC54 a)) : ℤ) :=
    forall_fin120 (by decide)
  have helem_pos : ∀ p : Fin 720, cte_inC54 p = true → cte_elemC54 (cte_posC54 p) = p :=
    forall_fin720 (by decide)
  have hin : cte_inC54 (finOfPerm6 g.1) = true :=
    (cte_mem_canonC54_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact g.2)
  dsimp only [cte_charC54]
  rw [hsgn_elem (cte_posC54 (finOfPerm6 g.1)), helem_pos _ hin, perm6OfFin_finOfPerm6]


lemma dom_C54_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 1) A).re ≤ A.permanent.re := by
  have hcore := core4_pgl25_sign_dominance_json hA
  have hEq : d_chi_H canonC54_json (fun σ => ((Equiv.Perm.sign σ.1 : ℤ) : ℂ)) A =
      d_chi_H canonC54 (cte_charC54 1) A :=
    d_chi_H_congr_subgroup canonC54_json_eq (fun g => cte_charC54_1_eq_sign ⟨g.1, canonC54_json_eq ▸ g.2⟩) A
  rwa [hEq] at hcore


lemma dom_C52_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC52 (cte_charC52 0) A).re ≤ A.permanent.re := by
  have havg := reduction_C52_ch0_avg_C54 A
  let B := A.submatrix (defs6_g52⁻¹ : Equiv.Perm (Fin 6)) (defs6_g52⁻¹ : Equiv.Perm (Fin 6))
  have hB : B.PosSemidef := hA.submatrix (defs6_g52⁻¹ : Equiv.Perm (Fin 6))
  have h0_eq : (fun _ : canonC54 => (1 : ℂ)) = cte_charC54 0 := funext fun g => by
    have h1 : ∀ m : Fin 7, cte_tblC54 0 m = 1 := by decide
    simp [cte_charC54, h1]
  have h1_eq : (fun σ : canonC54 => (Equiv.Perm.sign σ.1 : ℂ)) = cte_charC54 1 :=
    funext fun g => by simpa using cte_charC54_1_eq_sign g
  have h52_eq : (fun _ : canonC52 => (1 : ℂ)) = cte_charC52 0 := funext fun g => by
    have h1 : ∀ m : Fin 5, cte_tblC52 0 m = ⟨1, 0⟩ := by decide
    simp [cte_charC52, h1, ZPhi.toC]
  rw [h52_eq, h0_eq, h1_eq] at havg
  have hre : (d_chi_H canonC52 (cte_charC52 0) A).re =
      (1 / 2 : ℝ) * ((d_chi_H canonC54 (cte_charC54 0) B).re +
        (d_chi_H canonC54 (cte_charC54 1) B).re) := by
    rw [havg]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.re_ofReal_mul, Complex.add_re]
  have hb0 := dom_C54_ch0 hB
  have hb1 := dom_C54_ch1 hB
  have hBp : B.permanent = A.permanent := permanent_submatrix_perm A defs6_g52⁻¹
  rw [hBp] at hb0 hb1
  linarith


private lemma chi_C51_ch1_eq (g : canonC51) : chi_C51_ch1 g = cte_charC51 1 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC51.surjective g
  have hip : ip = ![ip 0, ip 1, ip 2] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 3)) (i0 i1 i2 : Equiv.Perm (Fin 2)),
      (op.sign : ℤ) = cte_tblC51 1 (cte_clC51 (cte_posC51 (finOfPerm6 (wreathPerm e51 op ![i0, i1, i2])))) := by
    decide
  dsimp only [chi_C51_ch1, cte_charC51]
  rw [equivC51.symm_apply_apply]
  have hcoe : (equivC51 (op, ![ip 0, ip 1, ip 2])).1 = wreathPerm e51 op ![ip 0, ip 1, ip 2] := rfl
  rw [hcoe, ← hdec op (ip 0) (ip 1) (ip 2)]


lemma chi_C51_ch2_eq (g : canonC51) : chi_C51_ch2 g = cte_charC51 2 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC51.surjective g
  have hip : ip = ![ip 0, ip 1, ip 2] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 3)) (i0 i1 i2 : Equiv.Perm (Fin 2)),
      ((i0.sign : ℤ) * (i1.sign : ℤ) * (i2.sign : ℤ)) =
        cte_tblC51 2 (cte_clC51 (cte_posC51 (finOfPerm6 (wreathPerm e51 op ![i0, i1, i2])))) := by
    decide
  dsimp only [chi_C51_ch2, cte_charC51]
  rw [equivC51.symm_apply_apply, Fin.prod_univ_three]
  have hcoe : (equivC51 (op, ![ip 0, ip 1, ip 2])).1 = wreathPerm e51 op ![ip 0, ip 1, ip 2] := rfl
  rw [hcoe, ← hdec op (ip 0) (ip 1) (ip 2)]
  simp [mul_assoc]


private lemma chi_C51_ch3_eq (g : canonC51) : chi_C51_ch3 g = cte_charC51 3 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC51.surjective g
  have hip : ip = ![ip 0, ip 1, ip 2] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 3)) (i0 i1 i2 : Equiv.Perm (Fin 2)),
      ((op.sign : ℤ) * ((i0.sign : ℤ) * (i1.sign : ℤ) * (i2.sign : ℤ))) =
        cte_tblC51 3 (cte_clC51 (cte_posC51 (finOfPerm6 (wreathPerm e51 op ![i0, i1, i2])))) := by
    decide
  dsimp only [chi_C51_ch3, chi_C51_ch1, chi_C51_ch2, cte_charC51]
  rw [equivC51.symm_apply_apply, Fin.prod_univ_three]
  have hcoe : (equivC51 (op, ![ip 0, ip 1, ip 2])).1 = wreathPerm e51 op ![ip 0, ip 1, ip 2] := rfl
  rw [hcoe, ← hdec op (ip 0) (ip 1) (ip 2)]
  simp [mul_assoc]


lemma dom_C51_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 1) A).re ≤ A.permanent.re :=
  dominance_of_eq_char_H chi_C51_ch1_eq (hadamard_C51_ch1_dominance hA)


lemma dom_C51_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 3) A).re ≤ A.permanent.re :=
  dominance_of_eq_char_H chi_C51_ch3_eq (hadamard_C51_ch3_dominance hA)


private lemma chi_C53_ch1_eq (g : canonC53) : chi_C53_ch1 g = cte_charC53 1 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC53.surjective g
  have hip : ip = ![ip 0, ip 1] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 2)) (i0 i1 : Equiv.Perm (Fin 3)),
      (op.sign : ℤ) = cte_tblC53 1 (cte_clC53 (cte_posC53 (finOfPerm6 (wreathPerm e53 op ![i0, i1])))) := by
    decide
  dsimp only [chi_C53_ch1, cte_charC53]
  rw [equivC53.symm_apply_apply]
  have hcoe : (equivC53 (op, ![ip 0, ip 1])).1 = wreathPerm e53 op ![ip 0, ip 1] := rfl
  rw [hcoe, ← hdec op (ip 0) (ip 1)]


private lemma chi_C53_ch3_eq (g : canonC53) : chi_C53_ch3 g = cte_charC53 3 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC53.surjective g
  have hip : ip = ![ip 0, ip 1] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 2)) (i0 i1 : Equiv.Perm (Fin 3)),
      ((op.sign : ℤ) * ((i0.sign : ℤ) * (i1.sign : ℤ))) =
        cte_tblC53 3 (cte_clC53 (cte_posC53 (finOfPerm6 (wreathPerm e53 op ![i0, i1])))) := by
    decide
  dsimp only [chi_C53_ch3, chi_C53_ch1, chi_C53_ch2, cte_charC53]
  rw [equivC53.symm_apply_apply, Fin.prod_univ_two]
  have hcoe : (equivC53 (op, ![ip 0, ip 1])).1 = wreathPerm e53 op ![ip 0, ip 1] := rfl
  rw [hcoe, ← hdec op (ip 0) (ip 1)]
  simp


lemma dom_C53_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 1) A).re ≤ A.permanent.re :=
  dominance_of_eq_char_H chi_C53_ch1_eq (hadamard_C53_ch1_dominance hA)


lemma dom_C53_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 3) A).re ≤ A.permanent.re :=
  dominance_of_eq_char_H chi_C53_ch3_eq (hadamard_C53_ch3_dominance hA)


private lemma chi_C48_ch2_eq (g : canonC48) : chi_C48_ch2 g = cte_charC48 2 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC48.surjective g
  have hip : ip = ![ip 0, ip 1, ip 2] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 3)), Equiv.Perm.sign op = 1 →
      ∀ (i0 i1 i2 : Equiv.Perm (Fin 2)),
        zomegaPow (op 0).1 = cte_tblC48 2 (cte_clC48 (cte_posC48 (finOfPerm6 (wreathPerm e48 op ![i0, i1, i2])))) := by
    decide
  dsimp only [chi_C48_ch2, cte_charC48]
  rw [equivC48.symm_apply_apply]
  have hcoe : (equivC48 (op, ![ip 0, ip 1, ip 2])).1 = wreathPerm e48 op.1 ![ip 0, ip 1, ip 2] := rfl
  rw [hcoe]
  change omega3 ^ (op.1 0).1 = _
  rw [← zomegaPow_toC, hdec op.1 (Equiv.Perm.mem_alternatingGroup.mp op.2) (ip 0) (ip 1) (ip 2)]


lemma chi_C48_ch4_eq (g : canonC48) : chi_C48_ch4 g = cte_charC48 4 g := by
  obtain ⟨⟨op, ip⟩, rfl⟩ := equivC48.surjective g
  have hip : ip = ![ip 0, ip 1, ip 2] := by funext i; fin_cases i <;> rfl
  rw [hip]
  have hdec : ∀ (op : Equiv.Perm (Fin 3)), Equiv.Perm.sign op = 1 →
      ∀ (i0 i1 i2 : Equiv.Perm (Fin 2)),
        ZOmega.smulInt ((i0.sign : ℤ) * (i1.sign : ℤ) * (i2.sign : ℤ)) (zomegaPow (op 0).1) =
          cte_tblC48 4 (cte_clC48 (cte_posC48 (finOfPerm6 (wreathPerm e48 op ![i0, i1, i2])))) := by
    decide
  dsimp only [chi_C48_ch4, cte_charC48]
  rw [equivC48.symm_apply_apply, Fin.prod_univ_three]
  have hcoe : (equivC48 (op, ![ip 0, ip 1, ip 2])).1 = wreathPerm e48 op.1 ![ip 0, ip 1, ip 2] := rfl
  rw [hcoe]
  change omega3 ^ (op.1 0).1 * _ = _
  rw [← zomegaPow_toC, ← hdec op.1 (Equiv.Perm.mem_alternatingGroup.mp op.2) (ip 0) (ip 1) (ip 2), ZOmega.toC_smulInt]
  push_cast; ring


lemma dom_C48_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 2) A).re ≤ A.permanent.re := by
  have hred := reduction_C48_ch2_le_C51_ch0 hA
  have h51 := dom_C51_ch0 (hA.submatrix g_51_48)
  have h1 : ∀ m : Fin 10, cte_tblC51 0 m = 1 := by decide
  have htriv : (fun _ : canonC51 => (1 : ℂ)) = cte_charC51 0 := funext fun g => by simp [cte_charC51, h1]
  rw [htriv] at hred
  rw [permanent_submatrix_perm] at h51
  exact dominance_of_eq_char_H chi_C48_ch2_eq (hred.trans h51)


lemma dom_C56_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (_hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 0) A).re ≤ A.permanent.re := by
  classical
  have h1 : ∀ m : Fin 11, cte_tblC56 0 m = 1 := by decide
  have heq : d_chi_H canonC56 (cte_charC56 0) A = A.permanent := by
    unfold d_chi_H
    simp only [cte_charC56, h1, Int.cast_one, inv_one, one_mul]
    rw [permanent_eq_sum_permProd]
    exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
  rw [heq]


private def inK3 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then true else false) else false) else false) else false) else false) else false) else false) else false) else (if p.1 < 540 then false else (if p.1 < 630 then false else (if p.1 < 675 then false else (if p.1 < 697 then false else (if p.1 < 708 then false else (if p.1 < 714 then (if p.1 < 711 then false else (if p.1 < 712 then false else (if p.1 < 713 then false else true))) else false)))))))


private def elemK3 (a : Fin 2) : Fin 720 := (if a.1 < 1 then 0 else 713)


private def posK3 (p : Fin 720) : Fin 2 := (if p.1 < 360 then 0 else (if p.1 < 540 then 0 else (if p.1 < 630 then 0 else (if p.1 < 675 then 0 else (if p.1 < 697 then 0 else (if p.1 < 708 then 0 else (if p.1 < 714 then (if p.1 < 711 then 0 else (if p.1 < 712 then 0 else (if p.1 < 713 then 0 else 1))) else 0)))))))


private def subK3 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK3 elemK3 posK3 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK3_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK3 ↔ inK3 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK3_1 (a : Fin 2) : ℤ := (if a.1 < 1 then 1 else (-1 : ℤ))


private noncomputable def homK3_1 : subK3 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK3_1 (by decide) (by decide)


private lemma dom_K3_1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK3 homK3_1 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK3 elemK3 posK3 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK3_1 (by decide) (by decide) hA


private def inK20 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then true else false) else false) else false) else false) else false) else (if p.1 < 67 then false else (if p.1 < 78 then (if p.1 < 72 then (if p.1 < 69 then (if p.1 < 68 then true else false) else false) else false) else false))) else false) else false) else (if p.1 < 540 then (if p.1 < 450 then false else (if p.1 < 495 then false else (if p.1 < 517 then (if p.1 < 506 then false else (if p.1 < 511 then false else (if p.1 < 514 then (if p.1 < 512 then false else (if p.1 < 513 then true else false)) else false))) else false))) else (if p.1 < 630 then (if p.1 < 585 then (if p.1 < 562 then false else (if p.1 < 573 then (if p.1 < 567 then false else (if p.1 < 570 then false else (if p.1 < 571 then false else (if p.1 < 572 then false else true)))) else false)) else false) else false)))


private def elemK20 (a : Fin 4) : Fin 720 := (if a.1 < 2 then (if a.1 < 1 then 0 else 67) else (if a.1 < 3 then 512 else 572))


private def posK20 (p : Fin 720) : Fin 4 := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then 0 else (if p.1 < 67 then 0 else (if p.1 < 78 then (if p.1 < 72 then (if p.1 < 69 then (if p.1 < 68 then 1 else 0) else 0) else 0) else 0))) else 0) else 0) else (if p.1 < 540 then (if p.1 < 450 then 0 else (if p.1 < 495 then 0 else (if p.1 < 517 then (if p.1 < 506 then 0 else (if p.1 < 511 then 0 else (if p.1 < 514 then (if p.1 < 512 then 0 else (if p.1 < 513 then 2 else 0)) else 0))) else 0))) else (if p.1 < 630 then (if p.1 < 585 then (if p.1 < 562 then 0 else (if p.1 < 573 then (if p.1 < 567 then 0 else (if p.1 < 570 then 0 else (if p.1 < 571 then 0 else (if p.1 < 572 then 0 else 3)))) else 0)) else 0) else 0)))


private def subK20 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK20 elemK20 posK20 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK20_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK20 ↔ inK20 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK20_2 (a : Fin 4) : ℤ := (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then 1 else (-1 : ℤ)))


private noncomputable def homK20_2 : subK20 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK20_2 (by decide) (by decide)


private lemma dom_K20_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK20 homK20_2 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK20 elemK20 posK20 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK20_2 (by decide) (by decide) hA


private def valK20_3 (a : Fin 4) : ℤ := (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then (-1 : ℤ) else 1))


private noncomputable def homK20_3 : subK20 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK20_3 (by decide) (by decide)


private lemma dom_K20_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK20 homK20_3 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK20 elemK20 posK20 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK20_3 (by decide) (by decide) hA


private def inK24 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then true else false) else false) else false) else false) else false) else (if p.1 < 67 then false else (if p.1 < 78 then false else (if p.1 < 84 then (if p.1 < 81 then false else (if p.1 < 82 then true else false)) else false)))) else (if p.1 < 135 then (if p.1 < 112 then (if p.1 < 101 then false else (if p.1 < 106 then (if p.1 < 103 then false else (if p.1 < 104 then false else (if p.1 < 105 then true else false))) else false)) else false) else false)) else (if p.1 < 270 then false else (if p.1 < 315 then (if p.1 < 292 then (if p.1 < 281 then (if p.1 < 275 then (if p.1 < 272 then (if p.1 < 271 then true else false) else false) else false) else false) else false) else (if p.1 < 337 then (if p.1 < 326 then (if p.1 < 320 then false else (if p.1 < 323 then false else (if p.1 < 324 then false else (if p.1 < 325 then false else true)))) else false) else (if p.1 < 348 then false else (if p.1 < 354 then (if p.1 < 351 then (if p.1 < 349 then true else false) else false) else false)))))) else (if p.1 < 540 then (if p.1 < 450 then (if p.1 < 405 then (if p.1 < 382 then false else (if p.1 < 393 then (if p.1 < 387 then (if p.1 < 384 then false else (if p.1 < 385 then true else false)) else false) else false)) else (if p.1 < 427 then false else (if p.1 < 438 then (if p.1 < 432 then false else (if p.1 < 435 then false else (if p.1 < 436 then true else false))) else false))) else (if p.1 < 495 then (if p.1 < 472 then (if p.1 < 461 then (if p.1 < 455 then false else (if p.1 < 458 then false else (if p.1 < 459 then true else false))) else false) else false) else false)) else false))


private def elemK24 (a : Fin 9) : Fin 720 := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 0 else 81) else (if a.1 < 3 then 104 else 270)) else (if a.1 < 6 then (if a.1 < 5 then 325 else 348) else (if a.1 < 7 then 384 else (if a.1 < 8 then 435 else 458))))


private def posK24 (p : Fin 720) : Fin 9 := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then 0 else (if p.1 < 67 then 0 else (if p.1 < 78 then 0 else (if p.1 < 84 then (if p.1 < 81 then 0 else (if p.1 < 82 then 1 else 0)) else 0)))) else (if p.1 < 135 then (if p.1 < 112 then (if p.1 < 101 then 0 else (if p.1 < 106 then (if p.1 < 103 then 0 else (if p.1 < 104 then 0 else (if p.1 < 105 then 2 else 0))) else 0)) else 0) else 0)) else (if p.1 < 270 then 0 else (if p.1 < 315 then (if p.1 < 292 then (if p.1 < 281 then (if p.1 < 275 then (if p.1 < 272 then (if p.1 < 271 then 3 else 0) else 0) else 0) else 0) else 0) else (if p.1 < 337 then (if p.1 < 326 then (if p.1 < 320 then 0 else (if p.1 < 323 then 0 else (if p.1 < 324 then 0 else (if p.1 < 325 then 0 else 4)))) else 0) else (if p.1 < 348 then 0 else (if p.1 < 354 then (if p.1 < 351 then (if p.1 < 349 then 5 else 0) else 0) else 0)))))) else (if p.1 < 540 then (if p.1 < 450 then (if p.1 < 405 then (if p.1 < 382 then 0 else (if p.1 < 393 then (if p.1 < 387 then (if p.1 < 384 then 0 else (if p.1 < 385 then 6 else 0)) else 0) else 0)) else (if p.1 < 427 then 0 else (if p.1 < 438 then (if p.1 < 432 then 0 else (if p.1 < 435 then 0 else (if p.1 < 436 then 7 else 0))) else 0))) else (if p.1 < 495 then (if p.1 < 472 then (if p.1 < 461 then (if p.1 < 455 then 0 else (if p.1 < 458 then 0 else (if p.1 < 459 then 8 else 0))) else 0) else 0) else 0)) else 0))


private def subK24 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK24 elemK24 posK24 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK24_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK24 ↔ inK24 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK24_1 (a : Fin 9) : ZOmega := (if a.1 < 4 then (if a.1 < 2 then (⟨1, 0⟩ : ZOmega) else (if a.1 < 3 then (⟨1, 0⟩ : ZOmega) else (⟨0, 1⟩ : ZOmega))) else (if a.1 < 6 then (⟨0, 1⟩ : ZOmega) else (⟨-1, -1⟩ : ZOmega)))


private noncomputable def homK24_1 : subK24 →* ℂ :=
  mkSmallHom ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul valK24_1 (by decide) (by decide)


private lemma dom_K24_1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK24 homK24_1 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul
    inK24 elemK24 posK24 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK24_1 (by decide) (by decide) hA


private def valK24_2 (a : Fin 9) : ZOmega := (if a.1 < 4 then (if a.1 < 2 then (⟨1, 0⟩ : ZOmega) else (if a.1 < 3 then (⟨1, 0⟩ : ZOmega) else (⟨-1, -1⟩ : ZOmega))) else (if a.1 < 6 then (⟨-1, -1⟩ : ZOmega) else (⟨0, 1⟩ : ZOmega)))


private noncomputable def homK24_2 : subK24 →* ℂ :=
  mkSmallHom ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul valK24_2 (by decide) (by decide)


private lemma dom_K24_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK24 homK24_2 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul
    inK24 elemK24 posK24 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK24_2 (by decide) (by decide) hA


private def inK25 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then true else false) else (if p.1 < 3 then true else false)) else false) else false) else false) else false) else (if p.1 < 135 then (if p.1 < 112 then (if p.1 < 101 then false else (if p.1 < 106 then (if p.1 < 103 then false else (if p.1 < 104 then false else (if p.1 < 105 then false else true))) else (if p.1 < 109 then (if p.1 < 107 then false else (if p.1 < 108 then true else false)) else false))) else false) else false)) else (if p.1 < 270 then (if p.1 < 225 then false else (if p.1 < 247 then false else (if p.1 < 258 then false else (if p.1 < 264 then false else (if p.1 < 267 then (if p.1 < 265 then true else (if p.1 < 266 then false else true)) else false))))) else (if p.1 < 315 then false else (if p.1 < 337 then false else (if p.1 < 348 then (if p.1 < 342 then (if p.1 < 339 then false else (if p.1 < 340 then true else (if p.1 < 341 then false else true))) else false) else false))))) else (if p.1 < 540 then (if p.1 < 450 then (if p.1 < 405 then (if p.1 < 382 then false else (if p.1 < 393 then false else (if p.1 < 399 then (if p.1 < 396 then false else (if p.1 < 397 then true else (if p.1 < 398 then false else true))) else false))) else false) else (if p.1 < 495 then (if p.1 < 472 then false else (if p.1 < 483 then (if p.1 < 477 then (if p.1 < 474 then false else (if p.1 < 475 then false else (if p.1 < 476 then true else false))) else (if p.1 < 480 then (if p.1 < 478 then false else (if p.1 < 479 then true else false)) else false)) else false)) else (if p.1 < 517 then (if p.1 < 506 then false else (if p.1 < 511 then false else (if p.1 < 514 then false else (if p.1 < 515 then false else (if p.1 < 516 then false else true))))) else (if p.1 < 528 then (if p.1 < 522 then (if p.1 < 519 then (if p.1 < 518 then false else true) else false) else false) else false)))) else (if p.1 < 630 then (if p.1 < 585 then false else (if p.1 < 607 then (if p.1 < 596 then (if p.1 < 590 then false else (if p.1 < 593 then false else (if p.1 < 594 then false else (if p.1 < 595 then false else true)))) else (if p.1 < 601 then (if p.1 < 598 then false else (if p.1 < 599 then true else false)) else false)) else false)) else false)))


private def elemK25 (a : Fin 16) : Fin 720 := (if a.1 < 8 then (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 0 else 2) else (if a.1 < 3 then 105 else 107)) else (if a.1 < 6 then (if a.1 < 5 then 264 else 266) else (if a.1 < 7 then 339 else 341))) else (if a.1 < 12 then (if a.1 < 10 then (if a.1 < 9 then 396 else 398) else (if a.1 < 11 then 475 else 478)) else (if a.1 < 14 then (if a.1 < 13 then 516 else 518) else (if a.1 < 15 then 595 else 598))))


private def posK25 (p : Fin 720) : Fin 16 := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then 0 else (if p.1 < 3 then 1 else 0)) else 0) else 0) else 0) else 0) else (if p.1 < 135 then (if p.1 < 112 then (if p.1 < 101 then 0 else (if p.1 < 106 then (if p.1 < 103 then 0 else (if p.1 < 104 then 0 else (if p.1 < 105 then 0 else 2))) else (if p.1 < 109 then (if p.1 < 107 then 0 else (if p.1 < 108 then 3 else 0)) else 0))) else 0) else 0)) else (if p.1 < 270 then (if p.1 < 225 then 0 else (if p.1 < 247 then 0 else (if p.1 < 258 then 0 else (if p.1 < 264 then 0 else (if p.1 < 267 then (if p.1 < 265 then 4 else (if p.1 < 266 then 0 else 5)) else 0))))) else (if p.1 < 315 then 0 else (if p.1 < 337 then 0 else (if p.1 < 348 then (if p.1 < 342 then (if p.1 < 339 then 0 else (if p.1 < 340 then 6 else (if p.1 < 341 then 0 else 7))) else 0) else 0))))) else (if p.1 < 540 then (if p.1 < 450 then (if p.1 < 405 then (if p.1 < 382 then 0 else (if p.1 < 393 then 0 else (if p.1 < 399 then (if p.1 < 396 then 0 else (if p.1 < 397 then 8 else (if p.1 < 398 then 0 else 9))) else 0))) else 0) else (if p.1 < 495 then (if p.1 < 472 then 0 else (if p.1 < 483 then (if p.1 < 477 then (if p.1 < 474 then 0 else (if p.1 < 475 then 0 else (if p.1 < 476 then 10 else 0))) else (if p.1 < 480 then (if p.1 < 478 then 0 else (if p.1 < 479 then 11 else 0)) else 0)) else 0)) else (if p.1 < 517 then (if p.1 < 506 then 0 else (if p.1 < 511 then 0 else (if p.1 < 514 then 0 else (if p.1 < 515 then 0 else (if p.1 < 516 then 0 else 12))))) else (if p.1 < 528 then (if p.1 < 522 then (if p.1 < 519 then (if p.1 < 518 then 0 else 13) else 0) else 0) else 0)))) else (if p.1 < 630 then (if p.1 < 585 then 0 else (if p.1 < 607 then (if p.1 < 596 then (if p.1 < 590 then 0 else (if p.1 < 593 then 0 else (if p.1 < 594 then 0 else (if p.1 < 595 then 0 else 14)))) else (if p.1 < 601 then (if p.1 < 598 then 0 else (if p.1 < 599 then 15 else 0)) else 0)) else 0)) else 0)))


private def subK25 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK25 elemK25 posK25 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK25_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK25 ↔ inK25 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK25_2 (a : Fin 16) : ℤ := (if a.1 < 8 then (if a.1 < 4 then (if a.1 < 2 then 1 else (-1 : ℤ)) else (if a.1 < 6 then 1 else (-1 : ℤ))) else (if a.1 < 12 then (if a.1 < 10 then 1 else (-1 : ℤ)) else (if a.1 < 14 then 1 else (-1 : ℤ))))


private noncomputable def homK25_2 : subK25 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK25_2 (by decide) (by decide)


private lemma dom_K25_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK25 homK25_2 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK25 elemK25 posK25 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK25_2 (by decide) (by decide) hA


private def valK25_3 (a : Fin 16) : ℤ := (if a.1 < 8 then (if a.1 < 4 then (if a.1 < 2 then 1 else (-1 : ℤ)) else (if a.1 < 6 then 1 else (-1 : ℤ))) else (if a.1 < 12 then (if a.1 < 10 then (-1 : ℤ) else 1) else (if a.1 < 14 then (-1 : ℤ) else 1)))


private noncomputable def homK25_3 : subK25 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK25_3 (by decide) (by decide)


private lemma dom_K25_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK25 homK25_3 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK25 elemK25 posK25 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK25_3 (by decide) (by decide) hA


private def valK25_4 (a : Fin 16) : ℤ := (if a.1 < 8 then (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then 1 else (-1 : ℤ))) else (if a.1 < 6 then (if a.1 < 5 then (-1 : ℤ) else 1) else (if a.1 < 7 then (-1 : ℤ) else 1))) else (if a.1 < 12 then (if a.1 < 10 then (if a.1 < 9 then 1 else (-1 : ℤ)) else (if a.1 < 11 then 1 else (-1 : ℤ))) else (if a.1 < 14 then (if a.1 < 13 then (-1 : ℤ) else 1) else (if a.1 < 15 then (-1 : ℤ) else 1))))


private noncomputable def homK25_4 : subK25 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK25_4 (by decide) (by decide)


private lemma dom_K25_4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK25 homK25_4 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK25 elemK25 posK25 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK25_4 (by decide) (by decide) hA


private def valK25_5 (a : Fin 16) : ℤ := (if a.1 < 8 then (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then 1 else (-1 : ℤ))) else (if a.1 < 6 then (if a.1 < 5 then (-1 : ℤ) else 1) else (if a.1 < 7 then (-1 : ℤ) else 1))) else (if a.1 < 12 then (if a.1 < 10 then (if a.1 < 9 then (-1 : ℤ) else 1) else (if a.1 < 11 then (-1 : ℤ) else 1)) else (if a.1 < 14 then (if a.1 < 13 then 1 else (-1 : ℤ)) else (if a.1 < 15 then 1 else (-1 : ℤ)))))


private noncomputable def homK25_5 : subK25 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK25_5 (by decide) (by decide)


private lemma dom_K25_5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK25 homK25_5 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK25 elemK25 posK25 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK25_5 (by decide) (by decide) hA


private def inK26 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then true else false) else false) else false) else false) else (if p.1 < 67 then false else (if p.1 < 78 then false else (if p.1 < 84 then (if p.1 < 81 then (if p.1 < 79 then false else (if p.1 < 80 then false else true)) else (if p.1 < 82 then true else false)) else false)))) else (if p.1 < 135 then (if p.1 < 112 then (if p.1 < 101 then false else (if p.1 < 106 then (if p.1 < 103 then false else (if p.1 < 104 then false else true)) else false)) else false) else false)) else (if p.1 < 270 then false else (if p.1 < 315 then (if p.1 < 292 then (if p.1 < 281 then (if p.1 < 275 then (if p.1 < 272 then true else false) else false) else false) else false) else (if p.1 < 337 then (if p.1 < 326 then (if p.1 < 320 then false else (if p.1 < 323 then false else (if p.1 < 324 then false else true))) else false) else (if p.1 < 348 then false else (if p.1 < 354 then (if p.1 < 351 then (if p.1 < 349 then true else (if p.1 < 350 then true else false)) else false) else false)))))) else (if p.1 < 540 then (if p.1 < 450 then (if p.1 < 405 then (if p.1 < 382 then false else (if p.1 < 393 then (if p.1 < 387 then (if p.1 < 384 then false else (if p.1 < 385 then true else (if p.1 < 386 then true else false))) else false) else false)) else (if p.1 < 427 then false else (if p.1 < 438 then (if p.1 < 432 then false else (if p.1 < 435 then (if p.1 < 433 then false else (if p.1 < 434 then false else true)) else (if p.1 < 436 then true else false))) else false))) else (if p.1 < 495 then (if p.1 < 472 then (if p.1 < 461 then (if p.1 < 455 then false else (if p.1 < 458 then false else (if p.1 < 459 then true else (if p.1 < 460 then true else false)))) else false) else false) else false)) else false))


private def elemK26 (a : Fin 18) : Fin 720 := (if a.1 < 9 then (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 0 else 1) else (if a.1 < 3 then 80 else 81)) else (if a.1 < 6 then (if a.1 < 5 then 104 else 105) else (if a.1 < 7 then 270 else (if a.1 < 8 then 271 else 324)))) else (if a.1 < 13 then (if a.1 < 11 then (if a.1 < 10 then 325 else 348) else (if a.1 < 12 then 349 else 384)) else (if a.1 < 15 then (if a.1 < 14 then 385 else 434) else (if a.1 < 16 then 435 else (if a.1 < 17 then 458 else 459)))))


private def posK26 (p : Fin 720) : Fin 18 := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then 0 else 1) else 0) else 0) else 0) else 0) else (if p.1 < 67 then 0 else (if p.1 < 78 then 0 else (if p.1 < 84 then (if p.1 < 81 then (if p.1 < 79 then 0 else (if p.1 < 80 then 0 else 2)) else (if p.1 < 82 then 3 else 0)) else 0)))) else (if p.1 < 135 then (if p.1 < 112 then (if p.1 < 101 then 0 else (if p.1 < 106 then (if p.1 < 103 then 0 else (if p.1 < 104 then 0 else (if p.1 < 105 then 4 else 5))) else 0)) else 0) else 0)) else (if p.1 < 270 then 0 else (if p.1 < 315 then (if p.1 < 292 then (if p.1 < 281 then (if p.1 < 275 then (if p.1 < 272 then (if p.1 < 271 then 6 else 7) else 0) else 0) else 0) else 0) else (if p.1 < 337 then (if p.1 < 326 then (if p.1 < 320 then 0 else (if p.1 < 323 then 0 else (if p.1 < 324 then 0 else (if p.1 < 325 then 8 else 9)))) else 0) else (if p.1 < 348 then 0 else (if p.1 < 354 then (if p.1 < 351 then (if p.1 < 349 then 10 else (if p.1 < 350 then 11 else 0)) else 0) else 0)))))) else (if p.1 < 540 then (if p.1 < 450 then (if p.1 < 405 then (if p.1 < 382 then 0 else (if p.1 < 393 then (if p.1 < 387 then (if p.1 < 384 then 0 else (if p.1 < 385 then 12 else (if p.1 < 386 then 13 else 0))) else 0) else 0)) else (if p.1 < 427 then 0 else (if p.1 < 438 then (if p.1 < 432 then 0 else (if p.1 < 435 then (if p.1 < 433 then 0 else (if p.1 < 434 then 0 else 14)) else (if p.1 < 436 then 15 else 0))) else 0))) else (if p.1 < 495 then (if p.1 < 472 then (if p.1 < 461 then (if p.1 < 455 then 0 else (if p.1 < 458 then 0 else (if p.1 < 459 then 16 else (if p.1 < 460 then 17 else 0)))) else 0) else 0) else 0)) else 0))


private def subK26 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK26 elemK26 posK26 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK26_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK26 ↔ inK26 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK26_2 (a : Fin 18) : ZOmega := (if a.1 < 9 then (if a.1 < 4 then (⟨1, 0⟩ : ZOmega) else (if a.1 < 6 then (⟨1, 0⟩ : ZOmega) else (⟨0, 1⟩ : ZOmega))) else (if a.1 < 13 then (if a.1 < 11 then (⟨0, 1⟩ : ZOmega) else (if a.1 < 12 then (⟨0, 1⟩ : ZOmega) else (⟨-1, -1⟩ : ZOmega))) else (⟨-1, -1⟩ : ZOmega)))


private noncomputable def homK26_2 : subK26 →* ℂ :=
  mkSmallHom ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul valK26_2 (by decide) (by decide)


private lemma dom_K26_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK26 homK26_2 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul
    inK26 elemK26 posK26 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK26_2 (by decide) (by decide) hA


private def valK26_4 (a : Fin 18) : ZOmega := (if a.1 < 9 then (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then (⟨1, 0⟩ : ZOmega) else (⟨-1, 0⟩ : ZOmega)) else (if a.1 < 3 then (⟨-1, 0⟩ : ZOmega) else (⟨1, 0⟩ : ZOmega))) else (if a.1 < 6 then (if a.1 < 5 then (⟨1, 0⟩ : ZOmega) else (⟨-1, 0⟩ : ZOmega)) else (if a.1 < 7 then (⟨0, 1⟩ : ZOmega) else (⟨0, -1⟩ : ZOmega)))) else (if a.1 < 13 then (if a.1 < 11 then (⟨0, 1⟩ : ZOmega) else (if a.1 < 12 then (⟨0, -1⟩ : ZOmega) else (⟨-1, -1⟩ : ZOmega))) else (if a.1 < 15 then (⟨1, 1⟩ : ZOmega) else (if a.1 < 16 then (⟨-1, -1⟩ : ZOmega) else (if a.1 < 17 then (⟨-1, -1⟩ : ZOmega) else (⟨1, 1⟩ : ZOmega))))))


private noncomputable def homK26_4 : subK26 →* ℂ :=
  mkSmallHom ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul valK26_4 (by decide) (by decide)


private lemma dom_K26_4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK26 homK26_4 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D ZOmega.mul ⟨1, 0⟩ ZOmega.toC (by simp [ZOmega.toC]) ZOmega.toC_mul
    inK26 elemK26 posK26 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK26_4 (by decide) (by decide) hA


private def inK37 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then true else false) else false) else false) else false) else false) else (if p.1 < 67 then false else (if p.1 < 78 then (if p.1 < 72 then (if p.1 < 69 then (if p.1 < 68 then true else false) else false) else false) else false))) else false) else (if p.1 < 270 then (if p.1 < 225 then false else (if p.1 < 247 then false else (if p.1 < 258 then false else (if p.1 < 264 then false else (if p.1 < 267 then (if p.1 < 265 then false else (if p.1 < 266 then true else false)) else false))))) else (if p.1 < 315 then (if p.1 < 292 then false else (if p.1 < 303 then false else (if p.1 < 309 then (if p.1 < 306 then (if p.1 < 304 then true else false) else false) else false))) else false))) else (if p.1 < 540 then (if p.1 < 450 then false else (if p.1 < 495 then false else (if p.1 < 517 then false else (if p.1 < 528 then (if p.1 < 522 then false else (if p.1 < 525 then false else (if p.1 < 526 then false else (if p.1 < 527 then true else false)))) else false)))) else (if p.1 < 630 then (if p.1 < 585 then (if p.1 < 562 then false else (if p.1 < 573 then (if p.1 < 567 then (if p.1 < 564 then false else (if p.1 < 565 then false else (if p.1 < 566 then false else true))) else false) else false)) else false) else (if p.1 < 675 then (if p.1 < 652 then (if p.1 < 641 then false else (if p.1 < 646 then false else (if p.1 < 649 then (if p.1 < 647 then false else (if p.1 < 648 then true else false)) else false))) else (if p.1 < 663 then false else (if p.1 < 669 then false else (if p.1 < 672 then false else (if p.1 < 673 then true else false))))) else false))))


private def elemK37 (a : Fin 8) : Fin 720 := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 0 else 67) else (if a.1 < 3 then 265 else 303)) else (if a.1 < 6 then (if a.1 < 5 then 526 else 566) else (if a.1 < 7 then 647 else 672)))


private def posK37 (p : Fin 720) : Fin 8 := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then 0 else (if p.1 < 67 then 0 else (if p.1 < 78 then (if p.1 < 72 then (if p.1 < 69 then (if p.1 < 68 then 1 else 0) else 0) else 0) else 0))) else 0) else (if p.1 < 270 then (if p.1 < 225 then 0 else (if p.1 < 247 then 0 else (if p.1 < 258 then 0 else (if p.1 < 264 then 0 else (if p.1 < 267 then (if p.1 < 265 then 0 else (if p.1 < 266 then 2 else 0)) else 0))))) else (if p.1 < 315 then (if p.1 < 292 then 0 else (if p.1 < 303 then 0 else (if p.1 < 309 then (if p.1 < 306 then (if p.1 < 304 then 3 else 0) else 0) else 0))) else 0))) else (if p.1 < 540 then (if p.1 < 450 then 0 else (if p.1 < 495 then 0 else (if p.1 < 517 then 0 else (if p.1 < 528 then (if p.1 < 522 then 0 else (if p.1 < 525 then 0 else (if p.1 < 526 then 0 else (if p.1 < 527 then 4 else 0)))) else 0)))) else (if p.1 < 630 then (if p.1 < 585 then (if p.1 < 562 then 0 else (if p.1 < 573 then (if p.1 < 567 then (if p.1 < 564 then 0 else (if p.1 < 565 then 0 else (if p.1 < 566 then 0 else 5))) else 0) else 0)) else 0) else (if p.1 < 675 then (if p.1 < 652 then (if p.1 < 641 then 0 else (if p.1 < 646 then 0 else (if p.1 < 649 then (if p.1 < 647 then 0 else (if p.1 < 648 then 6 else 0)) else 0))) else (if p.1 < 663 then 0 else (if p.1 < 669 then 0 else (if p.1 < 672 then 0 else (if p.1 < 673 then 7 else 0))))) else 0))))


private def subK37 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK37 elemK37 posK37 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK37_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK37 ↔ inK37 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK37_2 (a : Fin 8) : ℤ := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then 1 else (-1 : ℤ))) else (if a.1 < 6 then (if a.1 < 5 then 1 else (-1 : ℤ)) else (if a.1 < 7 then 1 else (-1 : ℤ))))


private noncomputable def homK37_2 : subK37 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK37_2 (by decide) (by decide)


private lemma dom_K37_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK37 homK37_2 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK37 elemK37 posK37 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK37_2 (by decide) (by decide) hA


private def valK37_3 (a : Fin 8) : ℤ := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then (-1 : ℤ) else 1)) else (if a.1 < 6 then (if a.1 < 5 then 1 else (-1 : ℤ)) else (if a.1 < 7 then (-1 : ℤ) else 1)))


private noncomputable def homK37_3 : subK37 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK37_3 (by decide) (by decide)


private lemma dom_K37_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK37 homK37_3 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK37 elemK37 posK37 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK37_3 (by decide) (by decide) hA


private def inK38 (p : Fin 720) : Bool := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then (if p.1 < 22 then (if p.1 < 11 then (if p.1 < 5 then (if p.1 < 2 then (if p.1 < 1 then true else false) else false) else false) else false) else false) else (if p.1 < 67 then false else (if p.1 < 78 then (if p.1 < 72 then (if p.1 < 69 then (if p.1 < 68 then true else false) else false) else false) else false))) else false) else (if p.1 < 270 then false else (if p.1 < 315 then (if p.1 < 292 then (if p.1 < 281 then (if p.1 < 275 then false else (if p.1 < 278 then false else (if p.1 < 279 then false else (if p.1 < 280 then true else false)))) else (if p.1 < 286 then false else (if p.1 < 289 then false else (if p.1 < 290 then true else false)))) else false) else false))) else (if p.1 < 540 then (if p.1 < 450 then false else (if p.1 < 495 then false else (if p.1 < 517 then false else (if p.1 < 528 then (if p.1 < 522 then false else (if p.1 < 525 then false else (if p.1 < 526 then false else (if p.1 < 527 then true else false)))) else false)))) else (if p.1 < 630 then (if p.1 < 585 then (if p.1 < 562 then false else (if p.1 < 573 then (if p.1 < 567 then (if p.1 < 564 then false else (if p.1 < 565 then false else (if p.1 < 566 then false else true))) else false) else false)) else (if p.1 < 607 then false else (if p.1 < 618 then false else (if p.1 < 624 then false else (if p.1 < 627 then (if p.1 < 625 then false else (if p.1 < 626 then false else true)) else false))))) else (if p.1 < 675 then false else (if p.1 < 697 then (if p.1 < 686 then false else (if p.1 < 691 then false else (if p.1 < 694 then (if p.1 < 692 then false else (if p.1 < 693 then false else true)) else false))) else false)))))


private def elemK38 (a : Fin 8) : Fin 720 := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 0 else 67) else (if a.1 < 3 then 279 else 289)) else (if a.1 < 6 then (if a.1 < 5 then 526 else 566) else (if a.1 < 7 then 626 else 693)))


private def posK38 (p : Fin 720) : Fin 8 := (if p.1 < 360 then (if p.1 < 180 then (if p.1 < 90 then (if p.1 < 45 then 0 else (if p.1 < 67 then 0 else (if p.1 < 78 then (if p.1 < 72 then (if p.1 < 69 then (if p.1 < 68 then 1 else 0) else 0) else 0) else 0))) else 0) else (if p.1 < 270 then 0 else (if p.1 < 315 then (if p.1 < 292 then (if p.1 < 281 then (if p.1 < 275 then 0 else (if p.1 < 278 then 0 else (if p.1 < 279 then 0 else (if p.1 < 280 then 2 else 0)))) else (if p.1 < 286 then 0 else (if p.1 < 289 then 0 else (if p.1 < 290 then 3 else 0)))) else 0) else 0))) else (if p.1 < 540 then (if p.1 < 450 then 0 else (if p.1 < 495 then 0 else (if p.1 < 517 then 0 else (if p.1 < 528 then (if p.1 < 522 then 0 else (if p.1 < 525 then 0 else (if p.1 < 526 then 0 else (if p.1 < 527 then 4 else 0)))) else 0)))) else (if p.1 < 630 then (if p.1 < 585 then (if p.1 < 562 then 0 else (if p.1 < 573 then (if p.1 < 567 then (if p.1 < 564 then 0 else (if p.1 < 565 then 0 else (if p.1 < 566 then 0 else 5))) else 0) else 0)) else (if p.1 < 607 then 0 else (if p.1 < 618 then 0 else (if p.1 < 624 then 0 else (if p.1 < 627 then (if p.1 < 625 then 0 else (if p.1 < 626 then 0 else 6)) else 0))))) else (if p.1 < 675 then 0 else (if p.1 < 697 then (if p.1 < 686 then 0 else (if p.1 < 691 then 0 else (if p.1 < 694 then (if p.1 < 692 then 0 else (if p.1 < 693 then 0 else 7)) else 0))) else 0)))))


private def subK38 : Subgroup (Equiv.Perm (Fin 6)) :=
  mkSmallSubgroup inK38 elemK38 posK38 (by decide) (forall_fin720 (by decide)) (by decide) (by decide)


private lemma mem_subK38_iff : ∀ p : Fin 720, perm6OfFin p ∈ subK38 ↔ inK38 p = true :=
  fun p => mem_mkSmallSubgroup_iff p


private def valK38_2 (a : Fin 8) : ℤ := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then 1 else (-1 : ℤ))) else (if a.1 < 6 then (if a.1 < 5 then 1 else (-1 : ℤ)) else (if a.1 < 7 then 1 else (-1 : ℤ))))


private noncomputable def homK38_2 : subK38 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK38_2 (by decide) (by decide)


private lemma dom_K38_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK38 homK38_2 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK38 elemK38 posK38 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK38_2 (by decide) (by decide) hA


private def valK38_3 (a : Fin 8) : ℤ := (if a.1 < 4 then (if a.1 < 2 then (if a.1 < 1 then 1 else (-1 : ℤ)) else (if a.1 < 3 then (-1 : ℤ) else 1)) else (if a.1 < 6 then (if a.1 < 5 then 1 else (-1 : ℤ)) else (if a.1 < 7 then (-1 : ℤ) else 1)))


private noncomputable def homK38_3 : subK38 →* ℂ :=
  mkSmallHom (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl) valK38_3 (by decide) (by decide)


private lemma dom_K38_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subK38 homK38_3 A).re ≤ A.permanent.re :=
  dominance_of_small_intrans_1D (· * ·) (1 : ℤ) (fun z : ℤ => (z : ℂ)) (by simp) (by intro x y; push_cast; rfl)
    inK38 elemK38 posK38 (by decide) (forall_fin720 (by decide)) (by decide) (by decide) (by decide)
    valK38_3 (by decide) (by decide) hA


lemma dom_C45_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 9, ZOmega.conj (cte_tblC45 2 m) = cte_tblC45 4 m := by decide
  have hstar := dominance_of_star_char (cte_charC45 2) (fun B hB => dom_C45_ch2 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC45]; rw [← ZOmega.toC_conj, hdec]) hstar


lemma dom_C45_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 9, ZOmega.conj (cte_tblC45 3 m) = cte_tblC45 5 m := by decide
  have hstar := dominance_of_star_char (cte_charC45 3) (fun B hB => dom_C45_ch3 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC45]; rw [← ZOmega.toC_conj, hdec]) hstar


lemma dom_C48_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 8, ZOmega.conj (cte_tblC48 2 m) = cte_tblC48 3 m := by decide
  have hstar := dominance_of_star_char (cte_charC48 2) (fun B hB => dom_C48_ch2 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC48]; rw [← ZOmega.toC_conj, hdec]) hstar


lemma dom_C46_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC46 (cte_charC46 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC46 k then cte_tblC46 1 (cte_clC46 (cte_posC46 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 1 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC46 1) (cte_charC51 1) (cte_charC51 3) (perm6OfFin 1) (fun B hB => dom_C51_ch1 hB) (fun B hB => dom_C51_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC46 cte_inC46 cte_mem_canonC46_iff (fun p => cte_tblC46 1 (cte_clC46 (cte_posC46 p))) 1 (by have h : (fun p => cte_tblC46 1 (cte_clC46 (cte_posC46 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 1 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 1 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 1 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 3 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 3 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 1 k)
  have hck : finOfPerm6 (perm6OfFin 1 * perm6OfFin k * (perm6OfFin 1)⁻¹) = p6ConjFin 1 k := finOfPerm6_conj 1 k
  rw [hck]
  have hL' : normChar720 canonC46 (cte_charC46 1) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC46 k then cte_tblC46 1 (cte_clC46 (cte_posC46 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC51 (cte_charC51 1) (p6ConjFin 1 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 1 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC51 (cte_charC51 3) (p6ConjFin 1 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C47_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC47 (cte_charC47 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC47 k then cte_tblC47 0 (cte_clC47 (cte_posC47 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 0 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC47 0) (cte_charC51 0) (cte_charC51 3) (perm6OfFin 0) (fun B hB => dom_C51_ch0 hB) (fun B hB => dom_C51_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC47 cte_inC47 cte_mem_canonC47_iff (fun p => cte_tblC47 0 (cte_clC47 (cte_posC47 p))) 1 (by have h : (fun p => cte_tblC47 0 (cte_clC47 (cte_posC47 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 0 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 0 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 3 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 3 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC47 (cte_charC47 0) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC47 k then cte_tblC47 0 (cte_clC47 (cte_posC47 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC51 (cte_charC51 0) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 0 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC51 (cte_charC51 3) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C50_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC50 k then cte_tblC50 1 (cte_clC50 (cte_posC50 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 1 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 3 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC50 1) (cte_charC53 1) (cte_charC53 3) (perm6OfFin 0) (fun B hB => dom_C53_ch1 hB) (fun B hB => dom_C53_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => cte_tblC50 1 (cte_clC50 (cte_posC50 p))) 1 (by have h : (fun p => cte_tblC50 1 (cte_clC50 (cte_posC50 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => cte_tblC53 1 (cte_clC53 (cte_posC53 p))) 1 (by have h : (fun p => cte_tblC53 1 (cte_clC53 (cte_posC53 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => cte_tblC53 3 (cte_clC53 (cte_posC53 p))) 1 (by have h : (fun p => cte_tblC53 3 (cte_clC53 (cte_posC53 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC50 (cte_charC50 1) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC50 k then cte_tblC50 1 (cte_clC50 (cte_posC50 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC53 (cte_charC53 1) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 1 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC53 (cte_charC53 3) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 3 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C50_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC50 k then (⟨cte_tblC50 4 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 0 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 0 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 7 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 7 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC50 4) (cte_charC45 2) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 0 | _ => perm6OfFin 7) (fun B hB => dom_C45_ch2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 4 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC50 4 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC50 (cte_charC50 4) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 k then (⟨cte_tblC50 4 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 4 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 4 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC45 (cte_charC45 2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 p then cte_tblC45 2 (cte_clC45 (cte_posC45 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 2 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 2 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 7)⁻¹ * perm6OfFin k * perm6OfFin 7) = p6ConjFin 7 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C50_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC50 k then (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 1 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 1 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 6 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 6 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC50 5) (cte_charC45 2) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 1 | _ => perm6OfFin 6) (fun B hB => dom_C45_ch2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC50 (cte_charC50 5) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 k then (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 5 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC45 (cte_charC45 2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 p then cte_tblC45 2 (cte_clC45 (cte_posC45 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 2 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 2 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 1)⁻¹ * perm6OfFin k * perm6OfFin 1) = p6ConjFin 1 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 6)⁻¹ * perm6OfFin k * perm6OfFin 6) = p6ConjFin 6 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C50_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC50 k then (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 1 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 1 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 6 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 6 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC50 6) (cte_charC45 3) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 1 | _ => perm6OfFin 6) (fun B hB => dom_C45_ch3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC50 (cte_charC50 6) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 k then (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 6 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC45 (cte_charC45 3) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 p then cte_tblC45 3 (cte_clC45 (cte_posC45 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 3 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 3 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 1)⁻¹ * perm6OfFin k * perm6OfFin 1) = p6ConjFin 1 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 6)⁻¹ * perm6OfFin k * perm6OfFin 6) = p6ConjFin 6 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C50_ch7 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 7) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC50 k then (⟨cte_tblC50 7 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 0 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 0 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 (p6ConjFin 7 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 7 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC50 7) (cte_charC45 3) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 0 | _ => perm6OfFin 7) (fun B hB => dom_C45_ch3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 7 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC50 7 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC50 (cte_charC50 7) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 k then (⟨cte_tblC50 7 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 7 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 7 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC45 (cte_charC45 3) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 p then cte_tblC45 3 (cte_clC45 (cte_posC45 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 3 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 3 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 7)⁻¹ * perm6OfFin k * perm6OfFin 7) = p6ConjFin 7 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C53_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC53 k then (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 0 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 0 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 1 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 1 k))) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 6 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 6 k))) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 7 k) then cte_tblC45 2 (cte_clC45 (cte_posC45 (p6ConjFin 7 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC53 6) (cte_charC45 2) (m := 4) (by omega) (fun r : Fin 4 => match r.1 with | 0 => perm6OfFin 0 | 1 => perm6OfFin 1 | 2 => perm6OfFin 6 | _ => perm6OfFin 7) (fun B hB => dom_C45_ch2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 4 (by have h : (fun p => (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 0 = (⟨4, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC53 (cte_charC53 6) k = (4 : ℂ)⁻¹ * ZOmega.toC (if cte_inC53 k then (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC53 6 = fun x : canonC53 => ZOmega.toC (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC53]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC45 (cte_charC45 2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 p then cte_tblC45 2 (cte_clC45 (cte_posC45 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 2 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 2 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 1)⁻¹ * perm6OfFin k * perm6OfFin 1) = p6ConjFin 1 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 6)⁻¹ * perm6OfFin k * perm6OfFin 6) = p6ConjFin 6 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 7)⁻¹ * perm6OfFin k * perm6OfFin 7) = p6ConjFin 7 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C53_ch7 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 7) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC53 k then (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 0 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 0 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 1 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 1 k))) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 6 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 6 k))) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC45 (p6ConjFin 7 k) then cte_tblC45 3 (cte_clC45 (cte_posC45 (p6ConjFin 7 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC53 7) (cte_charC45 3) (m := 4) (by omega) (fun r : Fin 4 => match r.1 with | 0 => perm6OfFin 0 | 1 => perm6OfFin 1 | 2 => perm6OfFin 6 | _ => perm6OfFin 7) (fun B hB => dom_C45_ch3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 4 (by have h : (fun p => (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 0 = (⟨4, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC53 (cte_charC53 7) k = (4 : ℂ)⁻¹ * ZOmega.toC (if cte_inC53 k then (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC53 7 = fun x : canonC53 => ZOmega.toC (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC53]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC45 (cte_charC45 3) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 p then cte_tblC45 3 (cte_clC45 (cte_posC45 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 3 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 3 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 1)⁻¹ * perm6OfFin k * perm6OfFin 1) = p6ConjFin 1 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 6)⁻¹ * perm6OfFin k * perm6OfFin 6) = p6ConjFin 6 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 7)⁻¹ * perm6OfFin k * perm6OfFin 7) = p6ConjFin 7 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C45_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 k then cte_tblC45 6 (cte_clC45 (cte_posC45 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC45 6) (cte_charC50 5) (cte_charC50 6) (perm6OfFin 0) (fun B hB => dom_C50_ch5 hB) (fun B hB => dom_C50_ch6 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 6 (cte_clC45 (cte_posC45 p))) 2 (by have h : (fun p => cte_tblC45 6 (cte_clC45 (cte_posC45 p))) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC45 (cte_charC45 6) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 k then cte_tblC45 6 (cte_clC45 (cte_posC45 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC50 (cte_charC50 5) (p6ConjFin 0 k) = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 5 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 5 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC50 (cte_charC50 6) (p6ConjFin 0 k) = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 6 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 6 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C49_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 (cte_charC49 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 2 (if cte_inC49 k then cte_tblC49 5 (cte_clC49 (cte_posC49 k)) else ZGauss.zero)) = (ZGauss.add ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 1 (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero)) ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 1 (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC49 5) (cte_charC53 6) (cte_charC53 7) (perm6OfFin 0) (fun B hB => dom_C53_ch6 hB) (fun B hB => dom_C53_ch7 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC49 cte_inC49 cte_mem_canonC49_iff (fun p => cte_tblC49 5 (cte_clC49 (cte_posC49 p))) 4 (by have h : (fun p => cte_tblC49 5 (cte_clC49 (cte_posC49 p))) 0 = (⟨4, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) k
  have hR0 := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 4 (by have h : (fun p => (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 0 = (⟨4, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 4 (by have h : (fun p => (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 0 = (⟨4, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC49 (cte_charC49 5) k = (4 : ℂ)⁻¹ * ZGauss.toC (if cte_inC49 k then cte_tblC49 5 (cte_clC49 (cte_posC49 k)) else ZGauss.zero) := hL
  have hR0' : normChar720 canonC53 (cte_charC53 6) (p6ConjFin 0 k) = (4 : ℂ)⁻¹ * ZGauss.toC (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero) := by
    have hfun : cte_charC53 6 = fun x : canonC53 => ZGauss.toC (⟨cte_tblC53 6 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZGauss) := funext fun x => by dsimp only [cte_charC53]; simp [ZGauss.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC53 (cte_charC53 7) (p6ConjFin 0 k) = (4 : ℂ)⁻¹ * ZGauss.toC (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero) := by
    have hfun : cte_charC53 7 = fun x : canonC53 => ZGauss.toC (⟨cte_tblC53 7 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZGauss) := funext fun x => by dsimp only [cte_charC53]; simp [ZGauss.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZGauss.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZGauss.toC_add, toC_zgauss_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C43_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC43 (cte_charC43 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 6 (if cte_inC43 k then cte_tblC43 3 (cte_clC43 (cte_posC43 k)) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK3 (p6ConjFin 3 k) then (⟨valK3_1 (posK3 (p6ConjFin 3 k)), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK3 (p6ConjFin 85 k) then (⟨valK3_1 (posK3 (p6ConjFin 85 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK3 (p6ConjFin 244 k) then (⟨valK3_1 (posK3 (p6ConjFin 244 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK3 (p6ConjFin 377 k) then (⟨valK3_1 (posK3 (p6ConjFin 377 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK3 (p6ConjFin 144 k) then (⟨valK3_1 (posK3 (p6ConjFin 144 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK3 (p6ConjFin 554 k) then (⟨valK3_1 (posK3 (p6ConjFin 554 k)), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC43 3) (homK3_1) (m := 6) (by omega) (fun r : Fin 6 => match r.1 with | 0 => perm6OfFin 4 | 1 => perm6OfFin 68 | 2 => perm6OfFin 147 | 3 => perm6OfFin 234 | 4 => perm6OfFin 240 | _ => perm6OfFin 326) (fun B hB => dom_K3_1 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC43 cte_inC43 cte_mem_canonC43_iff (fun p => cte_tblC43 3 (cte_clC43 (cte_posC43 p))) 3 (by have h : (fun p => cte_tblC43 3 (cte_clC43 (cte_posC43 p))) 0 = (⟨3, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC43 (cte_charC43 3) k = (3 : ℂ)⁻¹ * ZOmega.toC (if cte_inC43 k then cte_tblC43 3 (cte_clC43 (cte_posC43 k)) else ZOmega.zero) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK3 (homK3_1) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK3 p then (⟨valK3_1 (posK3 p), 0⟩ : ZOmega) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK3 inK3 mem_subK3_iff (fun p => (⟨valK3_1 (posK3 p), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨valK3_1 (posK3 p), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    have hfun : (homK3_1 : subK3 → ℂ) = fun x : subK3 => ZOmega.toC (⟨valK3_1 (posK3 (finOfPerm6 x.1)), 0⟩ : ZOmega) := funext fun x => by change (valK3_1 (posK3 (finOfPerm6 x.1)) : ℂ) = _; simp [ZOmega.toC]
    rw [hfun]; exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 4)⁻¹ * perm6OfFin k * perm6OfFin 4) = p6ConjFin 3 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 68)⁻¹ * perm6OfFin k * perm6OfFin 68) = p6ConjFin 85 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 147)⁻¹ * perm6OfFin k * perm6OfFin 147) = p6ConjFin 244 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 234)⁻¹ * perm6OfFin k * perm6OfFin 234) = p6ConjFin 377 k := finOfPerm6_inv_conj (by decide) k
  have hcj4 : finOfPerm6 ((perm6OfFin 240)⁻¹ * perm6OfFin k * perm6OfFin 240) = p6ConjFin 144 k := finOfPerm6_inv_conj (by decide) k
  have hcj5 : finOfPerm6 ((perm6OfFin 326)⁻¹ * perm6OfFin k * perm6OfFin 326) = p6ConjFin 554 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 6).1 = 2 from rfl, show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hcj4, hcj5, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C45_ch7 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 7) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 k then cte_tblC45 7 (cte_clC45 (cte_posC45 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if inK24 (p6ConjFin 0 k) then valK24_1 (posK24 (p6ConjFin 0 k)) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if inK24 (p6ConjFin 136 k) then valK24_1 (posK24 (p6ConjFin 136 k)) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC45 7) (homK24_1) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 0 | _ => perm6OfFin 136) (fun B hB => dom_K24_1 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 7 (cte_clC45 (cte_posC45 p))) 2 (by have h : (fun p => cte_tblC45 7 (cte_clC45 (cte_posC45 p))) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC45 (cte_charC45 7) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 k then cte_tblC45 7 (cte_clC45 (cte_posC45 k)) else ZOmega.zero) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK24 (homK24_1) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK24 p then valK24_1 (posK24 p) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK24 inK24 mem_subK24_iff (fun p => valK24_1 (posK24 p)) 1 (by have h : (fun p => valK24_1 (posK24 p)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 136)⁻¹ * perm6OfFin k * perm6OfFin 136) = p6ConjFin 136 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C45_ch8 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 8) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 k then cte_tblC45 8 (cte_clC45 (cte_posC45 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if inK24 (p6ConjFin 0 k) then valK24_2 (posK24 (p6ConjFin 0 k)) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if inK24 (p6ConjFin 136 k) then valK24_2 (posK24 (p6ConjFin 136 k)) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC45 8) (homK24_2) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 0 | _ => perm6OfFin 136) (fun B hB => dom_K24_2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 8 (cte_clC45 (cte_posC45 p))) 2 (by have h : (fun p => cte_tblC45 8 (cte_clC45 (cte_posC45 p))) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC45 (cte_charC45 8) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 k then cte_tblC45 8 (cte_clC45 (cte_posC45 k)) else ZOmega.zero) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK24 (homK24_2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK24 p then valK24_2 (posK24 p) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK24 inK24 mem_subK24_iff (fun p => valK24_2 (posK24 p)) 1 (by have h : (fun p => valK24_2 (posK24 p)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 136)⁻¹ * perm6OfFin k * perm6OfFin 136) = p6ConjFin 136 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C46_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC46 (cte_charC46 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC46 k then cte_tblC46 3 (cte_clC46 (cte_posC46 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK37 (p6ConjFin 73 k) then valK37_2 (posK37 (p6ConjFin 73 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK37 (p6ConjFin 78 k) then valK37_2 (posK37 (p6ConjFin 78 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK37 (p6ConjFin 169 k) then valK37_2 (posK37 (p6ConjFin 169 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC46 3) (homK37_2) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 34 | 1 => perm6OfFin 56 | _ => perm6OfFin 247) (fun B hB => dom_K37_2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC46 cte_inC46 cte_mem_canonC46_iff (fun p => cte_tblC46 3 (cte_clC46 (cte_posC46 p))) 3 (by have h : (fun p => cte_tblC46 3 (cte_clC46 (cte_posC46 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC46 (cte_charC46 3) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC46 k then cte_tblC46 3 (cte_clC46 (cte_posC46 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK37 (homK37_2) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK37 p then valK37_2 (posK37 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK37 inK37 mem_subK37_iff (fun p => valK37_2 (posK37 p)) 1 (by have h : (fun p => valK37_2 (posK37 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 34)⁻¹ * perm6OfFin k * perm6OfFin 34) = p6ConjFin 73 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 56)⁻¹ * perm6OfFin k * perm6OfFin 56) = p6ConjFin 78 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 247)⁻¹ * perm6OfFin k * perm6OfFin 247) = p6ConjFin 169 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C46_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC46 (cte_charC46 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC46 k then cte_tblC46 4 (cte_clC46 (cte_posC46 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK37 (p6ConjFin 73 k) then valK37_3 (posK37 (p6ConjFin 73 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK37 (p6ConjFin 78 k) then valK37_3 (posK37 (p6ConjFin 78 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK37 (p6ConjFin 169 k) then valK37_3 (posK37 (p6ConjFin 169 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC46 4) (homK37_3) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 34 | 1 => perm6OfFin 56 | _ => perm6OfFin 247) (fun B hB => dom_K37_3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC46 cte_inC46 cte_mem_canonC46_iff (fun p => cte_tblC46 4 (cte_clC46 (cte_posC46 p))) 3 (by have h : (fun p => cte_tblC46 4 (cte_clC46 (cte_posC46 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC46 (cte_charC46 4) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC46 k then cte_tblC46 4 (cte_clC46 (cte_posC46 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK37 (homK37_3) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK37 p then valK37_3 (posK37 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK37 inK37 mem_subK37_iff (fun p => valK37_3 (posK37 p)) 1 (by have h : (fun p => valK37_3 (posK37 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 34)⁻¹ * perm6OfFin k * perm6OfFin 34) = p6ConjFin 73 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 56)⁻¹ * perm6OfFin k * perm6OfFin 56) = p6ConjFin 78 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 247)⁻¹ * perm6OfFin k * perm6OfFin 247) = p6ConjFin 169 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C47_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC47 (cte_charC47 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC47 k then cte_tblC47 3 (cte_clC47 (cte_posC47 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK38 (p6ConjFin 72 k) then valK38_2 (posK38 (p6ConjFin 72 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK38 (p6ConjFin 90 k) then valK38_2 (posK38 (p6ConjFin 90 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK38 (p6ConjFin 173 k) then valK38_2 (posK38 (p6ConjFin 173 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC47 3) (homK38_2) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 32 | 1 => perm6OfFin 64 | _ => perm6OfFin 259) (fun B hB => dom_K38_2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC47 cte_inC47 cte_mem_canonC47_iff (fun p => cte_tblC47 3 (cte_clC47 (cte_posC47 p))) 3 (by have h : (fun p => cte_tblC47 3 (cte_clC47 (cte_posC47 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC47 (cte_charC47 3) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC47 k then cte_tblC47 3 (cte_clC47 (cte_posC47 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK38 (homK38_2) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK38 p then valK38_2 (posK38 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK38 inK38 mem_subK38_iff (fun p => valK38_2 (posK38 p)) 1 (by have h : (fun p => valK38_2 (posK38 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 32)⁻¹ * perm6OfFin k * perm6OfFin 32) = p6ConjFin 72 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 64)⁻¹ * perm6OfFin k * perm6OfFin 64) = p6ConjFin 90 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 259)⁻¹ * perm6OfFin k * perm6OfFin 259) = p6ConjFin 173 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C47_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC47 (cte_charC47 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC47 k then cte_tblC47 4 (cte_clC47 (cte_posC47 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK38 (p6ConjFin 72 k) then valK38_3 (posK38 (p6ConjFin 72 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK38 (p6ConjFin 90 k) then valK38_3 (posK38 (p6ConjFin 90 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK38 (p6ConjFin 173 k) then valK38_3 (posK38 (p6ConjFin 173 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC47 4) (homK38_3) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 32 | 1 => perm6OfFin 64 | _ => perm6OfFin 259) (fun B hB => dom_K38_3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC47 cte_inC47 cte_mem_canonC47_iff (fun p => cte_tblC47 4 (cte_clC47 (cte_posC47 p))) 3 (by have h : (fun p => cte_tblC47 4 (cte_clC47 (cte_posC47 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC47 (cte_charC47 4) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC47 k then cte_tblC47 4 (cte_clC47 (cte_posC47 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK38 (homK38_3) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK38 p then valK38_3 (posK38 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK38 inK38 mem_subK38_iff (fun p => valK38_3 (posK38 p)) 1 (by have h : (fun p => valK38_3 (posK38 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 32)⁻¹ * perm6OfFin k * perm6OfFin 32) = p6ConjFin 72 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 64)⁻¹ * perm6OfFin k * perm6OfFin 64) = p6ConjFin 90 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 259)⁻¹ * perm6OfFin k * perm6OfFin 259) = p6ConjFin 173 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C48_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 6 (if cte_inC48 k then cte_tblC48 6 (cte_clC48 (cte_posC48 k)) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 13 k) then (⟨valK20_2 (posK20 (p6ConjFin 13 k)), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 16 k) then (⟨valK20_2 (posK20 (p6ConjFin 16 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 258 k) then (⟨valK20_2 (posK20 (p6ConjFin 258 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 606 k) then (⟨valK20_2 (posK20 (p6ConjFin 606 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 150 k) then (⟨valK20_2 (posK20 (p6ConjFin 150 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 229 k) then (⟨valK20_2 (posK20 (p6ConjFin 229 k)), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC48 6) (homK20_2) (m := 6) (by omega) (fun r : Fin 6 => match r.1 with | 0 => perm6OfFin 10 | 1 => perm6OfFin 16 | 2 => perm6OfFin 171 | 3 => perm6OfFin 177 | 4 => perm6OfFin 360 | _ => perm6OfFin 381) (fun B hB => dom_K20_2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 6 (cte_clC48 (cte_posC48 p))) 3 (by have h : (fun p => cte_tblC48 6 (cte_clC48 (cte_posC48 p))) 0 = (⟨3, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC48 (cte_charC48 6) k = (3 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 k then cte_tblC48 6 (cte_clC48 (cte_posC48 k)) else ZOmega.zero) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK20 (homK20_2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK20 p then (⟨valK20_2 (posK20 p), 0⟩ : ZOmega) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK20 inK20 mem_subK20_iff (fun p => (⟨valK20_2 (posK20 p), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨valK20_2 (posK20 p), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    have hfun : (homK20_2 : subK20 → ℂ) = fun x : subK20 => ZOmega.toC (⟨valK20_2 (posK20 (finOfPerm6 x.1)), 0⟩ : ZOmega) := funext fun x => by change (valK20_2 (posK20 (finOfPerm6 x.1)) : ℂ) = _; simp [ZOmega.toC]
    rw [hfun]; exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 10)⁻¹ * perm6OfFin k * perm6OfFin 10) = p6ConjFin 13 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 16)⁻¹ * perm6OfFin k * perm6OfFin 16) = p6ConjFin 16 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 171)⁻¹ * perm6OfFin k * perm6OfFin 171) = p6ConjFin 258 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 177)⁻¹ * perm6OfFin k * perm6OfFin 177) = p6ConjFin 606 k := finOfPerm6_inv_conj (by decide) k
  have hcj4 : finOfPerm6 ((perm6OfFin 360)⁻¹ * perm6OfFin k * perm6OfFin 360) = p6ConjFin 150 k := finOfPerm6_inv_conj (by decide) k
  have hcj5 : finOfPerm6 ((perm6OfFin 381)⁻¹ * perm6OfFin k * perm6OfFin 381) = p6ConjFin 229 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 6).1 = 2 from rfl, show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hcj4, hcj5, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C48_ch7 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 7) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 6 (if cte_inC48 k then cte_tblC48 7 (cte_clC48 (cte_posC48 k)) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 13 k) then (⟨valK20_3 (posK20 (p6ConjFin 13 k)), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 16 k) then (⟨valK20_3 (posK20 (p6ConjFin 16 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 258 k) then (⟨valK20_3 (posK20 (p6ConjFin 258 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 606 k) then (⟨valK20_3 (posK20 (p6ConjFin 606 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 150 k) then (⟨valK20_3 (posK20 (p6ConjFin 150 k)), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 3 (if inK20 (p6ConjFin 229 k) then (⟨valK20_3 (posK20 (p6ConjFin 229 k)), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC48 7) (homK20_3) (m := 6) (by omega) (fun r : Fin 6 => match r.1 with | 0 => perm6OfFin 10 | 1 => perm6OfFin 16 | 2 => perm6OfFin 171 | 3 => perm6OfFin 177 | 4 => perm6OfFin 360 | _ => perm6OfFin 381) (fun B hB => dom_K20_3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 7 (cte_clC48 (cte_posC48 p))) 3 (by have h : (fun p => cte_tblC48 7 (cte_clC48 (cte_posC48 p))) 0 = (⟨3, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC48 (cte_charC48 7) k = (3 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 k then cte_tblC48 7 (cte_clC48 (cte_posC48 k)) else ZOmega.zero) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK20 (homK20_3) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK20 p then (⟨valK20_3 (posK20 p), 0⟩ : ZOmega) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK20 inK20 mem_subK20_iff (fun p => (⟨valK20_3 (posK20 p), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨valK20_3 (posK20 p), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    have hfun : (homK20_3 : subK20 → ℂ) = fun x : subK20 => ZOmega.toC (⟨valK20_3 (posK20 (finOfPerm6 x.1)), 0⟩ : ZOmega) := funext fun x => by change (valK20_3 (posK20 (finOfPerm6 x.1)) : ℂ) = _; simp [ZOmega.toC]
    rw [hfun]; exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 10)⁻¹ * perm6OfFin k * perm6OfFin 10) = p6ConjFin 13 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 16)⁻¹ * perm6OfFin k * perm6OfFin 16) = p6ConjFin 16 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 171)⁻¹ * perm6OfFin k * perm6OfFin 171) = p6ConjFin 258 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 177)⁻¹ * perm6OfFin k * perm6OfFin 177) = p6ConjFin 606 k := finOfPerm6_inv_conj (by decide) k
  have hcj4 : finOfPerm6 ((perm6OfFin 360)⁻¹ * perm6OfFin k * perm6OfFin 360) = p6ConjFin 150 k := finOfPerm6_inv_conj (by decide) k
  have hcj5 : finOfPerm6 ((perm6OfFin 381)⁻¹ * perm6OfFin k * perm6OfFin 381) = p6ConjFin 229 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 6).1 = 2 from rfl, show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hcj4, hcj5, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C49_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 (cte_charC49 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC49 k then (⟨(cte_tblC49 4 (cte_clC49 (cte_posC49 k))).re, 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 0 k) then valK24_1 (posK24 (p6ConjFin 0 k)) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 7 k) then valK24_1 (posK24 (p6ConjFin 7 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 142 k) then valK24_1 (posK24 (p6ConjFin 142 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 137 k) then valK24_1 (posK24 (p6ConjFin 137 k)) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC49 4) (homK24_1) (m := 4) (by omega) (fun r : Fin 4 => match r.1 with | 0 => perm6OfFin 0 | 1 => perm6OfFin 7 | 2 => perm6OfFin 137 | _ => perm6OfFin 142) (fun B hB => dom_K24_1 hB) (fun k => ?_) hA
  have him0 : ∀ m : Fin 6, (cte_tblC49 4 m).im = 0 := by decide
  have hL : normChar720 canonC49 (cte_charC49 4) k = (4 : ℂ)⁻¹ * ZOmega.toC (if cte_inC49 k then (⟨(cte_tblC49 4 (cte_clC49 (cte_posC49 k))).re, 0⟩ : ZOmega) else ZOmega.zero) := by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC49 cte_inC49 cte_mem_canonC49_iff (fun p => (⟨(cte_tblC49 4 (cte_clC49 (cte_posC49 p))).re, 0⟩ : ZOmega)) 4 (by have h : (⟨(cte_tblC49 4 (cte_clC49 (cte_posC49 0))).re, 0⟩ : ZOmega) = ⟨4, 0⟩ := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
    have hfun : cte_charC49 4 = fun x : canonC49 => ZOmega.toC ⟨(cte_tblC49 4 (cte_clC49 (cte_posC49 (finOfPerm6 x.1)))).re, 0⟩ := funext fun x => by dsimp only [cte_charC49, ZGauss.toC, ZOmega.toC]; rw [him0]; simp
    rw [hfun]; exact h0
  have hR_all : ∀ p : Fin 720, normChar720 subK24 (homK24_1) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK24 p then valK24_1 (posK24 p) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK24 inK24 mem_subK24_iff (fun p => valK24_1 (posK24 p)) 1 (by have h : (fun p => valK24_1 (posK24 p)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 7)⁻¹ * perm6OfFin k * perm6OfFin 7) = p6ConjFin 7 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 137)⁻¹ * perm6OfFin k * perm6OfFin 137) = p6ConjFin 142 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 142)⁻¹ * perm6OfFin k * perm6OfFin 142) = p6ConjFin 137 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C50_ch8 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 8) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC50 k then (⟨cte_tblC50 8 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 0 k) then valK24_1 (posK24 (p6ConjFin 0 k)) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 7 k) then valK24_1 (posK24 (p6ConjFin 7 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 136 k) then valK24_1 (posK24 (p6ConjFin 136 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK24 (p6ConjFin 143 k) then valK24_1 (posK24 (p6ConjFin 143 k)) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC50 8) (homK24_1) (m := 4) (by omega) (fun r : Fin 4 => match r.1 with | 0 => perm6OfFin 0 | 1 => perm6OfFin 7 | 2 => perm6OfFin 136 | _ => perm6OfFin 143) (fun B hB => dom_K24_1 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 8 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 4 (by have h : (fun p => (⟨cte_tblC50 8 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨4, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC50 (cte_charC50 8) k = (4 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 k then (⟨cte_tblC50 8 (cte_clC50 (cte_posC50 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 8 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 8 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK24 (homK24_1) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK24 p then valK24_1 (posK24 p) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK24 inK24 mem_subK24_iff (fun p => valK24_1 (posK24 p)) 1 (by have h : (fun p => valK24_1 (posK24 p)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 7)⁻¹ * perm6OfFin k * perm6OfFin 7) = p6ConjFin 7 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 136)⁻¹ * perm6OfFin k * perm6OfFin 136) = p6ConjFin 136 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 143)⁻¹ * perm6OfFin k * perm6OfFin 143) = p6ConjFin 143 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C51_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC51 k then cte_tblC51 6 (cte_clC51 (cte_posC51 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 25 k) then valK25_2 (posK25 (p6ConjFin 25 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 30 k) then valK25_2 (posK25 (p6ConjFin 30 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 218 k) then valK25_2 (posK25 (p6ConjFin 218 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC51 6) (homK25_2) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 25 | 1 => perm6OfFin 48 | _ => perm6OfFin 255) (fun B hB => dom_K25_2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 6 (cte_clC51 (cte_posC51 p))) 3 (by have h : (fun p => cte_tblC51 6 (cte_clC51 (cte_posC51 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC51 (cte_charC51 6) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 k then cte_tblC51 6 (cte_clC51 (cte_posC51 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK25 (homK25_2) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK25 p then valK25_2 (posK25 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK25 inK25 mem_subK25_iff (fun p => valK25_2 (posK25 p)) 1 (by have h : (fun p => valK25_2 (posK25 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 25)⁻¹ * perm6OfFin k * perm6OfFin 25) = p6ConjFin 25 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 48)⁻¹ * perm6OfFin k * perm6OfFin 48) = p6ConjFin 30 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 255)⁻¹ * perm6OfFin k * perm6OfFin 255) = p6ConjFin 218 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C51_ch7 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 7) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC51 k then cte_tblC51 7 (cte_clC51 (cte_posC51 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 25 k) then valK25_3 (posK25 (p6ConjFin 25 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 30 k) then valK25_3 (posK25 (p6ConjFin 30 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 218 k) then valK25_3 (posK25 (p6ConjFin 218 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC51 7) (homK25_3) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 25 | 1 => perm6OfFin 48 | _ => perm6OfFin 255) (fun B hB => dom_K25_3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 7 (cte_clC51 (cte_posC51 p))) 3 (by have h : (fun p => cte_tblC51 7 (cte_clC51 (cte_posC51 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC51 (cte_charC51 7) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 k then cte_tblC51 7 (cte_clC51 (cte_posC51 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK25 (homK25_3) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK25 p then valK25_3 (posK25 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK25 inK25 mem_subK25_iff (fun p => valK25_3 (posK25 p)) 1 (by have h : (fun p => valK25_3 (posK25 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 25)⁻¹ * perm6OfFin k * perm6OfFin 25) = p6ConjFin 25 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 48)⁻¹ * perm6OfFin k * perm6OfFin 48) = p6ConjFin 30 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 255)⁻¹ * perm6OfFin k * perm6OfFin 255) = p6ConjFin 218 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C51_ch8 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 8) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC51 k then cte_tblC51 8 (cte_clC51 (cte_posC51 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 25 k) then valK25_4 (posK25 (p6ConjFin 25 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 30 k) then valK25_4 (posK25 (p6ConjFin 30 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 218 k) then valK25_4 (posK25 (p6ConjFin 218 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC51 8) (homK25_4) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 25 | 1 => perm6OfFin 48 | _ => perm6OfFin 255) (fun B hB => dom_K25_4 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 8 (cte_clC51 (cte_posC51 p))) 3 (by have h : (fun p => cte_tblC51 8 (cte_clC51 (cte_posC51 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC51 (cte_charC51 8) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 k then cte_tblC51 8 (cte_clC51 (cte_posC51 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK25 (homK25_4) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK25 p then valK25_4 (posK25 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK25 inK25 mem_subK25_iff (fun p => valK25_4 (posK25 p)) 1 (by have h : (fun p => valK25_4 (posK25 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 25)⁻¹ * perm6OfFin k * perm6OfFin 25) = p6ConjFin 25 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 48)⁻¹ * perm6OfFin k * perm6OfFin 48) = p6ConjFin 30 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 255)⁻¹ * perm6OfFin k * perm6OfFin 255) = p6ConjFin 218 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C51_ch9 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 9) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if cte_inC51 k then cte_tblC51 9 (cte_clC51 (cte_posC51 k)) else (0 : ℤ))) = ((· + ·) ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 25 k) then valK25_5 (posK25 (p6ConjFin 25 k)) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 30 k) then valK25_5 (posK25 (p6ConjFin 30 k)) else (0 : ℤ)))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 3 (if inK25 (p6ConjFin 218 k) then valK25_5 (posK25 (p6ConjFin 218 k)) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC51 9) (homK25_5) (m := 3) (by omega) (fun r : Fin 3 => match r.1 with | 0 => perm6OfFin 25 | 1 => perm6OfFin 48 | _ => perm6OfFin 255) (fun B hB => dom_K25_5 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 9 (cte_clC51 (cte_posC51 p))) 3 (by have h : (fun p => cte_tblC51 9 (cte_clC51 (cte_posC51 p))) 0 = 3 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC51 (cte_charC51 9) k = (3 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 k then cte_tblC51 9 (cte_clC51 (cte_posC51 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK25 (homK25_5) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if inK25 p then valK25_5 (posK25 p) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) subK25 inK25 mem_subK25_iff (fun p => valK25_5 (posK25 p)) 1 (by have h : (fun p => valK25_5 (posK25 p)) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 25)⁻¹ * perm6OfFin k * perm6OfFin 25) = p6ConjFin 25 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 48)⁻¹ * perm6OfFin k * perm6OfFin 48) = p6ConjFin 30 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 255)⁻¹ * perm6OfFin k * perm6OfFin 255) = p6ConjFin 218 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).1 = 2 from rfl]
  simp only [hcj0, hcj1, hcj2, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C53_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC53 k then (⟨cte_tblC53 5 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 0 k) then valK26_2 (posK26 (p6ConjFin 0 k)) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 6 k) then valK26_2 (posK26 (p6ConjFin 6 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 136 k) then valK26_2 (posK26 (p6ConjFin 136 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 137 k) then valK26_2 (posK26 (p6ConjFin 137 k)) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC53 5) (homK26_2) (m := 4) (by omega) (fun r : Fin 4 => match r.1 with | 0 => perm6OfFin 0 | 1 => perm6OfFin 6 | 2 => perm6OfFin 136 | _ => perm6OfFin 142) (fun B hB => dom_K26_2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 5 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 4 (by have h : (fun p => (⟨cte_tblC53 5 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 0 = (⟨4, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC53 (cte_charC53 5) k = (4 : ℂ)⁻¹ * ZOmega.toC (if cte_inC53 k then (⟨cte_tblC53 5 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC53 5 = fun x : canonC53 => ZOmega.toC (⟨cte_tblC53 5 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC53]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK26 (homK26_2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK26 p then valK26_2 (posK26 p) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK26 inK26 mem_subK26_iff (fun p => valK26_2 (posK26 p)) 1 (by have h : (fun p => valK26_2 (posK26 p)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 6)⁻¹ * perm6OfFin k * perm6OfFin 6) = p6ConjFin 6 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 136)⁻¹ * perm6OfFin k * perm6OfFin 136) = p6ConjFin 136 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 142)⁻¹ * perm6OfFin k * perm6OfFin 142) = p6ConjFin 137 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


lemma dom_C53_ch8 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 8) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC53 k then (⟨cte_tblC53 8 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 0 k) then valK26_4 (posK26 (p6ConjFin 0 k)) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 6 k) then valK26_4 (posK26 (p6ConjFin 6 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 136 k) then valK26_4 (posK26 (p6ConjFin 136 k)) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if inK26 (p6ConjFin 137 k) then valK26_4 (posK26 (p6ConjFin 137 k)) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC53 8) (homK26_4) (m := 4) (by omega) (fun r : Fin 4 => match r.1 with | 0 => perm6OfFin 0 | 1 => perm6OfFin 6 | 2 => perm6OfFin 136 | _ => perm6OfFin 142) (fun B hB => dom_K26_4 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 8 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 4 (by have h : (fun p => (⟨cte_tblC53 8 (cte_clC53 (cte_posC53 p)), 0⟩ : ZOmega)) 0 = (⟨4, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC53 (cte_charC53 8) k = (4 : ℂ)⁻¹ * ZOmega.toC (if cte_inC53 k then (⟨cte_tblC53 8 (cte_clC53 (cte_posC53 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC53 8 = fun x : canonC53 => ZOmega.toC (⟨cte_tblC53 8 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC53]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 subK26 (homK26_4) p = (1 : ℂ)⁻¹ * ZOmega.toC (if inK26 p then valK26_4 (posK26 p) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero subK26 inK26 mem_subK26_iff (fun p => valK26_4 (posK26 p)) 1 (by have h : (fun p => valK26_4 (posK26 p)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 6)⁻¹ * perm6OfFin k * perm6OfFin 6) = p6ConjFin 6 k := finOfPerm6_inv_conj (by decide) k
  have hcj2 : finOfPerm6 ((perm6OfFin 136)⁻¹ * perm6OfFin k * perm6OfFin 136) = p6ConjFin 136 k := finOfPerm6_inv_conj (by decide) k
  have hcj3 : finOfPerm6 ((perm6OfFin 142)⁻¹ * perm6OfFin k * perm6OfFin 142) = p6ConjFin 137 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  simp only [hcj0, hcj1, hcj2, hcj3, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


end LiebOrder6
