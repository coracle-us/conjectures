import Conjectures.LiebOrder6.Order6Base
import Conjectures.LiebOrder6.CertsS6

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): Complete 56-Class Resolution

Combines `Order6Base` with all 28 master certificates (`CertsS6`) and the remaining DAG induction,
normal-quotient, conjugation, and star steps to prove `order6_all_subgroups` unconditionally for
EVERY subgroup `H ≤ S_6`, EVERY finite-dimensional irreducible complex representation `ρ`, and
EVERY `6 × 6` Hermitian PSD matrix `A`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

private lemma dom_C42_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 (cte_charC42 2) A).re ≤ A.permanent.re := by
  refine dominance_canonC42_of_normSq_le_one (cte_charC42 2) ?_ ?_ hA
  · change ZOmega.toC (cte_tblC42 2 (cte_clC42 (cte_posC42 (finOfPerm6 1)))) = 1
    rw [finOfPerm6_one]
    have h : cte_tblC42 2 (cte_clC42 (cte_posC42 0)) = ⟨1, 0⟩ := by decide
    rw [h]; simp [ZOmega.toC]
  · intro σ
    have hu : ∀ m : Fin 6, let x := cte_tblC42 2 m; x.a * x.a - x.a * x.b + x.b * x.b = 1 := by decide
    exact le_of_eq (normSq_zomega_unit _ (hu _))


private lemma dom_C42_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 (cte_charC42 4) A).re ≤ A.permanent.re := by
  refine dominance_canonC42_of_normSq_le_one (cte_charC42 4) ?_ ?_ hA
  · change ZOmega.toC (cte_tblC42 4 (cte_clC42 (cte_posC42 (finOfPerm6 1)))) = 1
    rw [finOfPerm6_one]
    have h : cte_tblC42 4 (cte_clC42 (cte_posC42 0)) = ⟨1, 0⟩ := by decide
    rw [h]; simp [ZOmega.toC]
  · intro σ
    have hu : ∀ m : Fin 6, let x := cte_tblC42 4 m; x.a * x.a - x.a * x.b + x.b * x.b = 1 := by decide
    exact le_of_eq (normSq_zomega_unit _ (hu _))


private lemma dom_C44_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 (cte_charC44 0) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC44 cte_inC44 cte_mem_canonC44_iff
    (fun k => cte_tblC44 0 (cte_clC44 (cte_posC44 k)))
    1 cert_D6_pp_scale 25664494291886854112708826366146677538012160 (by omega) (by decide) (by decide) (by decide)
    cert_D6_pp_target (forall_fin720 (by decide)) (cert_D6_pp_nonneg hA)


private lemma dom_C44_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 (cte_charC44 1) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC44 cte_inC44 cte_mem_canonC44_iff
    (fun k => cte_tblC44 1 (cte_clC44 (cte_posC44 k)))
    1 cert_D6_pm_scale 1 (by omega) (by decide) (by decide) (by decide)
    cert_D6_pm_target (forall_fin720 (by decide)) (cert_D6_pm_nonneg hA)


private lemma dom_C44_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 (cte_charC44 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC44 cte_inC44 cte_mem_canonC44_iff
    (fun k => cte_tblC44 2 (cte_clC44 (cte_posC44 k)))
    1 cert_D6_mp_scale 1 (by omega) (by decide) (by decide) (by decide)
    cert_D6_mp_target (forall_fin720 (by decide)) (cert_D6_mp_nonneg hA)


private lemma dom_C44_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 (cte_charC44 3) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC44 cte_inC44 cte_mem_canonC44_iff
    (fun k => cte_tblC44 3 (cte_clC44 (cte_posC44 k)))
    1 cert_D6_mm_scale 1 (by omega) (by decide) (by decide) (by decide)
    cert_D6_mm_target (forall_fin720 (by decide)) (cert_D6_mm_nonneg hA)


private lemma dom_C48_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 0) A).re ≤ A.permanent.re :=
  dominance_of_cert_zomega_int canonC48 cte_inC48 cte_mem_canonC48_iff
    (fun k => cte_tblC48 0 (cte_clC48 (cte_posC48 k)))
    1 cert_C2wrA3_triv_scale 432 (by omega) (by decide) (by decide) (by decide)
    (forall_fin720 (by decide)) cert_C2wrA3_triv_target (forall_fin720 (by decide)) (cert_C2wrA3_triv_nonneg hA)


private lemma dom_C49_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 (cte_charC49 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_zgauss canonC49 cte_inC49 cte_mem_canonC49_iff
    (fun k => cte_tblC49 2 (cte_clC49 (cte_posC49 k)))
    cert_C32C4_i_scale (by decide) (by decide)
    cert_C32C4_i_target (forall_fin720 (by decide)) (cert_C32C4_i_nonneg hA)


private lemma dom_C50_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC50 cte_inC50 cte_mem_canonC50_iff
    (fun k => cte_tblC50 2 (cte_clC50 (cte_posC50 k)))
    1 cert_S3xS3_d1_scale 44298532617351360 (by omega) (by decide) (by decide) (by decide)
    cert_S3xS3_d1_target (forall_fin720 (by decide)) (cert_S3xS3_d1_nonneg hA)


private lemma dom_C51_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC51 cte_inC51 cte_mem_canonC51_iff
    (fun k => cte_tblC51 2 (cte_clC51 (cte_posC51 k)))
    1 cert_C2wrS3_perBdet_scale 289362821164032 (by omega) (by decide) (by decide) (by decide)
    cert_C2wrS3_perBdet_target (forall_fin720 (by decide)) (cert_C2wrS3_perBdet_nonneg hA)


private lemma dom_C51_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 4) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC51 cte_inC51 cte_mem_canonC51_iff
    (fun k => cte_tblC51 4 (cte_clC51 (cte_posC51 k)))
    2 cert_C2wrS3_2a_scale 36 (by omega) (by decide) (by decide) (by decide)
    cert_C2wrS3_2a_target (forall_fin720 (by decide)) (cert_C2wrS3_2a_nonneg hA)


private lemma dom_C52_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC52 (cte_charC52 1) A).re ≤ A.permanent.re :=
  dominance_of_cert_zphi_zsqrt5 canonC52 cte_inC52 cte_mem_canonC52_iff
    (fun k => cte_tblC52 1 (cte_clC52 (cte_posC52 k)))
    3 cert_PSL25_phip_scale 14108160871355480 (by omega) (by decide) (by decide) (by decide)
    cert_PSL25_phip_target (forall_fin720 (by decide)) (cert_PSL25_phip_nonneg hA)


private lemma dom_C53_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 0) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC53 cte_inC53 cte_mem_canonC53_iff
    (fun k => cte_tblC53 0 (cte_clC53 (cte_posC53 k)))
    1 cert_S3wrC2_triv_scale 4 (by omega) (by decide) (by decide) (by decide)
    cert_S3wrC2_triv_target (forall_fin720 (by decide)) (cert_S3wrC2_triv_nonneg hA)


private lemma dom_C53_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC53 cte_inC53 cte_mem_canonC53_iff
    (fun k => cte_tblC53 2 (cte_clC53 (cte_posC53 k)))
    1 cert_S3wrC2_perMdet_scale 1044576027776 (by omega) (by decide) (by decide) (by decide)
    cert_S3wrC2_perMdet_target (forall_fin720 (by decide)) (cert_S3wrC2_perMdet_nonneg hA)


private lemma dom_C54_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC54 cte_inC54 cte_mem_canonC54_iff
    (fun k => cte_tblC54 2 (cte_clC54 (cte_posC54 k)))
    4 cert_PGL25_4a_scale 75994695809736 (by omega) (by decide) (by decide) (by decide)
    cert_PGL25_4a_target (forall_fin720 (by decide)) (cert_PGL25_4a_nonneg hA)


private lemma dom_C54_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 3) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC54 cte_inC54 cte_mem_canonC54_iff
    (fun k => cte_tblC54 3 (cte_clC54 (cte_posC54 k)))
    4 cert_PGL25_4b_scale 69111687600 (by omega) (by decide) (by decide) (by decide)
    cert_PGL25_4b_target (forall_fin720 (by decide)) (cert_PGL25_4b_nonneg hA)


private lemma dom_C54_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 4) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC54 cte_inC54 cte_mem_canonC54_iff
    (fun k => cte_tblC54 4 (cte_clC54 (cte_posC54 k)))
    5 cert_PGL25_5a_scale 1387592496 (by omega) (by decide) (by decide) (by decide)
    cert_PGL25_5a_target (forall_fin720 (by decide)) (cert_PGL25_5a_nonneg hA)


private lemma dom_C54_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 5) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC54 cte_inC54 cte_mem_canonC54_iff
    (fun k => cte_tblC54 5 (cte_clC54 (cte_posC54 k)))
    5 cert_PGL25_5b_scale 273030036183504 (by omega) (by decide) (by decide) (by decide)
    cert_PGL25_5b_target (forall_fin720 (by decide)) (cert_PGL25_5b_nonneg hA)


private lemma dom_C55_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 3) A).re ≤ A.permanent.re :=
  dominance_of_cert_zphi_zsqrt5 canonC55 cte_inC55 cte_mem_canonC55_iff
    (fun k => cte_tblC55 3 (cte_clC55 (cte_posC55 k)))
    8 cert_A6_phip_scale 587820 (by omega) (by decide) (by decide) (by decide)
    cert_A6_phip_target (forall_fin720 (by decide)) (cert_A6_phip_nonneg hA)


private lemma dom_C56_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 1) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 1 (cte_clC56 (cte_posC56 k)))
    1 cert_S6_det_scale 773384181840 (by omega) (by decide) (by decide) (by decide)
    cert_S6_det_target (forall_fin720 (by decide)) (cert_S6_det_nonneg hA)


private lemma dom_C56_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 2) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 2 (cte_clC56 (cte_posC56 k)))
    5 cert_S6_51_scale 4 (by omega) (by decide) (by decide) (by decide)
    cert_S6_51_target (forall_fin720 (by decide)) (cert_S6_51_nonneg hA)


private lemma dom_C56_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 3) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 3 (cte_clC56 (cte_posC56 k)))
    5 cert_S6_33_scale 6 (by omega) (by decide) (by decide) (by decide)
    cert_S6_33_target (forall_fin720 (by decide)) (cert_S6_33_nonneg hA)


private lemma dom_C56_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 4) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 4 (cte_clC56 (cte_posC56 k)))
    5 cert_S6_222_scale 24 (by omega) (by decide) (by decide) (by decide)
    cert_S6_222_target (forall_fin720 (by decide)) (cert_S6_222_nonneg hA)


private lemma dom_C56_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 5) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 5 (cte_clC56 (cte_posC56 k)))
    5 cert_S6_21111_scale 5552970096 (by omega) (by decide) (by decide) (by decide)
    cert_S6_21111_target (forall_fin720 (by decide)) (cert_S6_21111_nonneg hA)


private lemma dom_C56_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 6) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 6 (cte_clC56 (cte_posC56 k)))
    9 cert_S6_42_scale 4 (by omega) (by decide) (by decide) (by decide)
    cert_S6_42_target (forall_fin720 (by decide)) (cert_S6_42_nonneg hA)


private lemma dom_C56_ch7 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 7) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 7 (cte_clC56 (cte_posC56 k)))
    9 cert_S6_2211_scale 298320 (by omega) (by decide) (by decide) (by decide)
    cert_S6_2211_target (forall_fin720 (by decide)) (cert_S6_2211_nonneg hA)


private lemma dom_C56_ch8 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 8) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 8 (cte_clC56 (cte_posC56 k)))
    10 cert_S6_411_scale 112 (by omega) (by decide) (by decide) (by decide)
    cert_S6_411_target (forall_fin720 (by decide)) (cert_S6_411_nonneg hA)


private lemma dom_C56_ch9 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 9) A).re ≤ A.permanent.re :=
  dominance_of_cert_int canonC56 cte_inC56 cte_mem_canonC56_iff
    (fun k => cte_tblC56 9 (cte_clC56 (cte_posC56 k)))
    10 cert_S6_3111_scale 1792 (by omega) (by decide) (by decide) (by decide)
    cert_S6_3111_target (forall_fin720 (by decide)) (cert_S6_3111_nonneg hA)


private lemma dom_C48_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 4) A).re ≤ A.permanent.re := by
  have hred := reduction_C48_ch4_le_C51_ch2 hA
  have h51 := dom_C51_ch2 (hA.submatrix g_51_48)
  have heq : chi_C51_ch2 = cte_charC51 2 := funext chi_C51_ch2_eq
  rw [heq] at hred
  rw [permanent_submatrix_perm] at h51
  exact dominance_of_eq_char_H chi_C48_ch4_eq (hred.trans h51)


private lemma dom_C42_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 (cte_charC42 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 6, ZOmega.conj (cte_tblC42 2 m) = cte_tblC42 3 m := by decide
  have hstar := dominance_of_star_char (cte_charC42 2) (fun B hB => dom_C42_ch2 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC42]; rw [← ZOmega.toC_conj, hdec]) hstar


private lemma dom_C42_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 (cte_charC42 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 6, ZOmega.conj (cte_tblC42 4 m) = cte_tblC42 5 m := by decide
  have hstar := dominance_of_star_char (cte_charC42 4) (fun B hB => dom_C42_ch4 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC42]; rw [← ZOmega.toC_conj, hdec]) hstar


private lemma dom_C48_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 8, ZOmega.conj (cte_tblC48 4 m) = cte_tblC48 5 m := by decide
  have hstar := dominance_of_star_char (cte_charC48 4) (fun B hB => dom_C48_ch4 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC48]; rw [← ZOmega.toC_conj, hdec]) hstar


private lemma dom_C49_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 (cte_charC49 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 6, ZGauss.conj (cte_tblC49 2 m) = cte_tblC49 3 m := by decide
  have hstar := dominance_of_star_char (cte_charC49 2) (fun B hB => dom_C49_ch2 hB) hA
  exact dominance_of_eq_char_H (fun g => by dsimp only [cte_charC49]; rw [← ZGauss.toC_conj, hdec]) hstar


private lemma dom_C50_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 3) A).re ≤ A.permanent.re := by
  have hinv : ∀ p : Fin 720, cte_inC50 (p6ConjFin 1 p) = cte_inC50 p := forall_fin720 (by decide)
  have hconj : conjSubgroup (perm6OfFin 1) canonC50 = canonC50 := by
    ext σ; rw [← perm6OfFin_finOfPerm6 σ, cte_mem_canonC50_iff]
    constructor
    · rintro ⟨τ, hτ, heq⟩
      rw [perm6OfFin_finOfPerm6] at heq
      have h1 : finOfPerm6 σ = p6ConjFin 1 (finOfPerm6 τ) := by
        rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]; exact congrArg finOfPerm6 heq.symm
      rw [h1, hinv]; exact (cte_mem_canonC50_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact hτ)
    · intro hin
      let τ := (perm6OfFin 1)⁻¹ * perm6OfFin (finOfPerm6 σ) * perm6OfFin 1
      have hτc : p6ConjFin 1 (finOfPerm6 τ) = finOfPerm6 σ := by
        rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]; dsimp [τ]
        rw [show perm6OfFin 1 * ((perm6OfFin 1)⁻¹ * perm6OfFin (finOfPerm6 σ) * perm6OfFin 1) * (perm6OfFin 1)⁻¹ = perm6OfFin (finOfPerm6 σ) by group, finOfPerm6_perm6OfFin]
      have hτin : τ ∈ canonC50 := by
        rw [← perm6OfFin_finOfPerm6 τ, cte_mem_canonC50_iff, ← hinv, hτc]; exact hin
      exact ⟨τ, hτin, by dsimp [τ]; simp [mul_assoc]⟩
  have hval : ∀ p : Fin 720, cte_inC50 p = true →
      cte_tblC50 3 (cte_clC50 (cte_posC50 (p6ConjFin 1 p))) = cte_tblC50 2 (cte_clC50 (cte_posC50 p)) :=
    forall_fin720 (by decide)
  refine dominance_of_conj_char (perm6OfFin 1) hconj (cte_charC50 2) (cte_charC50 3) (fun g => ?_) (fun B hB => dom_C50_ch2 hB) hA
  dsimp only [cte_charC50]
  have h1 : finOfPerm6 (perm6OfFin 1 * g.1 * (perm6OfFin 1)⁻¹) = p6ConjFin 1 (finOfPerm6 g.1) := by
    rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]
  have hin : cte_inC50 (finOfPerm6 g.1) = true := (cte_mem_canonC50_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact g.2)
  rw [h1, hval _ hin]


private lemma dom_C52_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC52 (cte_charC52 2) A).re ≤ A.permanent.re := by
  have hinv : ∀ p : Fin 720, cte_inC52 (p6ConjFin 17 p) = cte_inC52 p := forall_fin720 (by decide)
  have hconj : conjSubgroup (perm6OfFin 17) canonC52 = canonC52 := by
    ext σ; rw [← perm6OfFin_finOfPerm6 σ, cte_mem_canonC52_iff]
    constructor
    · rintro ⟨τ, hτ, heq⟩
      rw [perm6OfFin_finOfPerm6] at heq
      have h1 : finOfPerm6 σ = p6ConjFin 17 (finOfPerm6 τ) := by
        rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]; exact congrArg finOfPerm6 heq.symm
      rw [h1, hinv]; exact (cte_mem_canonC52_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact hτ)
    · intro hin
      let τ := (perm6OfFin 17)⁻¹ * perm6OfFin (finOfPerm6 σ) * perm6OfFin 17
      have hτc : p6ConjFin 17 (finOfPerm6 τ) = finOfPerm6 σ := by
        rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]; dsimp [τ]
        rw [show perm6OfFin 17 * ((perm6OfFin 17)⁻¹ * perm6OfFin (finOfPerm6 σ) * perm6OfFin 17) * (perm6OfFin 17)⁻¹ = perm6OfFin (finOfPerm6 σ) by group, finOfPerm6_perm6OfFin]
      have hτin : τ ∈ canonC52 := by
        rw [← perm6OfFin_finOfPerm6 τ, cte_mem_canonC52_iff, ← hinv, hτc]; exact hin
      exact ⟨τ, hτin, by dsimp [τ]; simp [mul_assoc]⟩
  have hval : ∀ p : Fin 720, cte_inC52 p = true →
      cte_tblC52 2 (cte_clC52 (cte_posC52 (p6ConjFin 17 p))) = cte_tblC52 1 (cte_clC52 (cte_posC52 p)) :=
    forall_fin720 (by decide)
  refine dominance_of_conj_char (perm6OfFin 17) hconj (cte_charC52 1) (cte_charC52 2) (fun g => ?_) (fun B hB => dom_C52_ch1 hB) hA
  dsimp only [cte_charC52]
  have h1 : finOfPerm6 (perm6OfFin 17 * g.1 * (perm6OfFin 17)⁻¹) = p6ConjFin 17 (finOfPerm6 g.1) := by
    rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]
  have hin : cte_inC52 (finOfPerm6 g.1) = true := (cte_mem_canonC52_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact g.2)
  rw [h1, hval _ hin]


private lemma dom_C55_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 4) A).re ≤ A.permanent.re := by
  have hinv : ∀ p : Fin 720, cte_inC55 (p6ConjFin 1 p) = cte_inC55 p := forall_fin720 (by decide)
  have hconj : conjSubgroup (perm6OfFin 1) canonC55 = canonC55 := by
    ext σ; rw [← perm6OfFin_finOfPerm6 σ, cte_mem_canonC55_iff]
    constructor
    · rintro ⟨τ, hτ, heq⟩
      rw [perm6OfFin_finOfPerm6] at heq
      have h1 : finOfPerm6 σ = p6ConjFin 1 (finOfPerm6 τ) := by
        rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]; exact congrArg finOfPerm6 heq.symm
      rw [h1, hinv]; exact (cte_mem_canonC55_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact hτ)
    · intro hin
      let τ := (perm6OfFin 1)⁻¹ * perm6OfFin (finOfPerm6 σ) * perm6OfFin 1
      have hτc : p6ConjFin 1 (finOfPerm6 τ) = finOfPerm6 σ := by
        rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]; dsimp [τ]
        rw [show perm6OfFin 1 * ((perm6OfFin 1)⁻¹ * perm6OfFin (finOfPerm6 σ) * perm6OfFin 1) * (perm6OfFin 1)⁻¹ = perm6OfFin (finOfPerm6 σ) by group, finOfPerm6_perm6OfFin]
      have hτin : τ ∈ canonC55 := by
        rw [← perm6OfFin_finOfPerm6 τ, cte_mem_canonC55_iff, ← hinv, hτc]; exact hin
      exact ⟨τ, hτin, by dsimp [τ]; simp [mul_assoc]⟩
  have hval : ∀ p : Fin 720, cte_inC55 p = true →
      cte_tblC55 4 (cte_clC55 (cte_posC55 (p6ConjFin 1 p))) = cte_tblC55 3 (cte_clC55 (cte_posC55 p)) :=
    forall_fin720 (by decide)
  refine dominance_of_conj_char (perm6OfFin 1) hconj (cte_charC55 3) (cte_charC55 4) (fun g => ?_) (fun B hB => dom_C55_ch3 hB) hA
  dsimp only [cte_charC55]
  have h1 : finOfPerm6 (perm6OfFin 1 * g.1 * (perm6OfFin 1)⁻¹) = p6ConjFin 1 (finOfPerm6 g.1) := by
    rw [← finOfPerm6_conj, perm6OfFin_finOfPerm6]
  have hin : cte_inC55 (finOfPerm6 g.1) = true := (cte_mem_canonC55_iff _).mp (by rw [perm6OfFin_finOfPerm6]; exact g.2)
  rw [h1, hval _ hin]


private lemma dom_C41_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC41 (cte_charC41 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC41 k then cte_tblC41 0 (cte_clC41 (cte_posC41 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 0 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 2 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC41 0) (cte_charC44 0) (cte_charC44 2) (perm6OfFin 25) (fun B hB => dom_C44_ch0 hB) (fun B hB => dom_C44_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC41 cte_inC41 cte_mem_canonC41_iff (fun p => cte_tblC41 0 (cte_clC41 (cte_posC41 p))) 1 (by have h : (fun p => cte_tblC41 0 (cte_clC41 (cte_posC41 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => cte_tblC44 0 (cte_clC44 (cte_posC44 p))) 1 (by have h : (fun p => cte_tblC44 0 (cte_clC44 (cte_posC44 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 25 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => cte_tblC44 2 (cte_clC44 (cte_posC44 p))) 1 (by have h : (fun p => cte_tblC44 2 (cte_clC44 (cte_posC44 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 25 k)
  have hck : finOfPerm6 (perm6OfFin 25 * perm6OfFin k * (perm6OfFin 25)⁻¹) = p6ConjFin 25 k := finOfPerm6_conj 25 k
  rw [hck]
  have hL' : normChar720 canonC41 (cte_charC41 0) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC41 k then cte_tblC41 0 (cte_clC41 (cte_posC41 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC44 (cte_charC44 0) (p6ConjFin 25 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 0 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC44 (cte_charC44 2) (p6ConjFin 25 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 2 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C41_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC41 (cte_charC41 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC41 k then cte_tblC41 1 (cte_clC41 (cte_posC41 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 1 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 3 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC41 1) (cte_charC44 1) (cte_charC44 3) (perm6OfFin 25) (fun B hB => dom_C44_ch1 hB) (fun B hB => dom_C44_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC41 cte_inC41 cte_mem_canonC41_iff (fun p => cte_tblC41 1 (cte_clC41 (cte_posC41 p))) 1 (by have h : (fun p => cte_tblC41 1 (cte_clC41 (cte_posC41 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => cte_tblC44 1 (cte_clC44 (cte_posC44 p))) 1 (by have h : (fun p => cte_tblC44 1 (cte_clC44 (cte_posC44 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 25 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => cte_tblC44 3 (cte_clC44 (cte_posC44 p))) 1 (by have h : (fun p => cte_tblC44 3 (cte_clC44 (cte_posC44 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 25 k)
  have hck : finOfPerm6 (perm6OfFin 25 * perm6OfFin k * (perm6OfFin 25)⁻¹) = p6ConjFin 25 k := finOfPerm6_conj 25 k
  rw [hck]
  have hL' : normChar720 canonC41 (cte_charC41 1) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC41 k then cte_tblC41 1 (cte_clC41 (cte_posC41 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC44 (cte_charC44 1) (p6ConjFin 25 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 1 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC44 (cte_charC44 3) (p6ConjFin 25 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 3 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C42_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 (cte_charC42 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC42 k then cte_tblC42 0 (cte_clC42 (cte_posC42 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 0 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 3 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC42 0) (cte_charC44 0) (cte_charC44 3) (perm6OfFin 9) (fun B hB => dom_C44_ch0 hB) (fun B hB => dom_C44_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC42 cte_inC42 cte_mem_canonC42_iff (fun p => cte_tblC42 0 (cte_clC42 (cte_posC42 p))) 1 (by have h : (fun p => cte_tblC42 0 (cte_clC42 (cte_posC42 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => (⟨cte_tblC44 0 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC44 0 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 9 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => (⟨cte_tblC44 3 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC44 3 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 9 k)
  have hck : finOfPerm6 (perm6OfFin 9 * perm6OfFin k * (perm6OfFin 9)⁻¹) = p6ConjFin 9 k := finOfPerm6_conj 9 k
  rw [hck]
  have hL' : normChar720 canonC42 (cte_charC42 0) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC42 k then cte_tblC42 0 (cte_clC42 (cte_posC42 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC44 (cte_charC44 0) (p6ConjFin 9 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 0 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC44 0 = fun x : canonC44 => ZOmega.toC (⟨cte_tblC44 0 (cte_clC44 (cte_posC44 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC44]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC44 (cte_charC44 3) (p6ConjFin 9 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 3 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC44 3 = fun x : canonC44 => ZOmega.toC (⟨cte_tblC44 3 (cte_clC44 (cte_posC44 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC44]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C42_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 (cte_charC42 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC42 k then cte_tblC42 1 (cte_clC42 (cte_posC42 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 1 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 2 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC42 1) (cte_charC44 1) (cte_charC44 2) (perm6OfFin 9) (fun B hB => dom_C44_ch1 hB) (fun B hB => dom_C44_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC42 cte_inC42 cte_mem_canonC42_iff (fun p => cte_tblC42 1 (cte_clC42 (cte_posC42 p))) 1 (by have h : (fun p => cte_tblC42 1 (cte_clC42 (cte_posC42 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => (⟨cte_tblC44 1 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC44 1 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 9 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => (⟨cte_tblC44 2 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC44 2 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 9 k)
  have hck : finOfPerm6 (perm6OfFin 9 * perm6OfFin k * (perm6OfFin 9)⁻¹) = p6ConjFin 9 k := finOfPerm6_conj 9 k
  rw [hck]
  have hL' : normChar720 canonC42 (cte_charC42 1) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC42 k then cte_tblC42 1 (cte_clC42 (cte_posC42 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC44 (cte_charC44 1) (p6ConjFin 9 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 1 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC44 1 = fun x : canonC44 => ZOmega.toC (⟨cte_tblC44 1 (cte_clC44 (cte_posC44 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC44]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC44 (cte_charC44 2) (p6ConjFin 9 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC44 (p6ConjFin 9 k) then (⟨cte_tblC44 2 (cte_clC44 (cte_posC44 (p6ConjFin 9 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC44 2 = fun x : canonC44 => ZOmega.toC (⟨cte_tblC44 2 (cte_clC44 (cte_posC44 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC44]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C43_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC43 (cte_charC43 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 4 (if cte_inC43 k then cte_tblC43 0 (cte_clC43 (cte_posC43 k)) else ZOmega.zero)) = (ZOmega.add (ZOmega.add (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 0 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 1 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero))) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_4 (cte_charC43 0) (cte_charC51 0) (cte_charC51 1) (cte_charC51 2) (cte_charC51 3) (perm6OfFin 32) (fun B hB => dom_C51_ch0 hB) (fun B hB => dom_C51_ch1 hB) (fun B hB => dom_C51_ch2 hB) (fun B hB => dom_C51_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC43 cte_inC43 cte_mem_canonC43_iff (fun p => cte_tblC43 0 (cte_clC43 (cte_posC43 p))) 1 (by have h : (fun p => cte_tblC43 0 (cte_clC43 (cte_posC43 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 0 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC51 0 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 32 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 1 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC51 1 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 32 k)
  have hR2 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 32 k)
  have hR3 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 32 k)
  have hck : finOfPerm6 (perm6OfFin 32 * perm6OfFin k * (perm6OfFin 32)⁻¹) = p6ConjFin 32 k := finOfPerm6_conj 32 k
  rw [hck]
  have hL' : normChar720 canonC43 (cte_charC43 0) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC43 k then cte_tblC43 0 (cte_clC43 (cte_posC43 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC51 (cte_charC51 0) (p6ConjFin 32 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 0 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 0 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 0 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC51 (cte_charC51 1) (p6ConjFin 32 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 1 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 1 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 1 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  have hR2' : normChar720 canonC51 (cte_charC51 2) (p6ConjFin 32 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 2 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hR2
  have hR3' : normChar720 canonC51 (cte_charC51 3) (p6ConjFin 32 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 (p6ConjFin 32 k) then (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 32 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 3 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hR3
  rw [hL', hR0', hR1', hR2', hR3']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C43_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC43 (cte_charC43 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC43 k then cte_tblC43 1 (cte_clC43 (cte_posC43 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 2 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 4 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC43 1) (cte_charC48 2) (cte_charC48 4) (perm6OfFin 10) (fun B hB => dom_C48_ch2 hB) (fun B hB => dom_C48_ch4 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC43 cte_inC43 cte_mem_canonC43_iff (fun p => cte_tblC43 1 (cte_clC43 (cte_posC43 p))) 1 (by have h : (fun p => cte_tblC43 1 (cte_clC43 (cte_posC43 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 2 (cte_clC48 (cte_posC48 p))) 1 (by have h : (fun p => cte_tblC48 2 (cte_clC48 (cte_posC48 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 10 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 4 (cte_clC48 (cte_posC48 p))) 1 (by have h : (fun p => cte_tblC48 4 (cte_clC48 (cte_posC48 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 10 k)
  have hck : finOfPerm6 (perm6OfFin 10 * perm6OfFin k * (perm6OfFin 10)⁻¹) = p6ConjFin 10 k := finOfPerm6_conj 10 k
  rw [hck]
  have hL' : normChar720 canonC43 (cte_charC43 1) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC43 k then cte_tblC43 1 (cte_clC43 (cte_posC43 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC48 (cte_charC48 2) (p6ConjFin 10 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 2 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero) := hR0
  have hR1' : normChar720 canonC48 (cte_charC48 4) (p6ConjFin 10 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 4 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C43_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC43 (cte_charC43 2) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC43 k then cte_tblC43 2 (cte_clC43 (cte_posC43 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 3 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 5 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC43 2) (cte_charC48 3) (cte_charC48 5) (perm6OfFin 10) (fun B hB => dom_C48_ch3 hB) (fun B hB => dom_C48_ch5 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC43 cte_inC43 cte_mem_canonC43_iff (fun p => cte_tblC43 2 (cte_clC43 (cte_posC43 p))) 1 (by have h : (fun p => cte_tblC43 2 (cte_clC43 (cte_posC43 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 3 (cte_clC48 (cte_posC48 p))) 1 (by have h : (fun p => cte_tblC48 3 (cte_clC48 (cte_posC48 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 10 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 5 (cte_clC48 (cte_posC48 p))) 1 (by have h : (fun p => cte_tblC48 5 (cte_clC48 (cte_posC48 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 10 k)
  have hck : finOfPerm6 (perm6OfFin 10 * perm6OfFin k * (perm6OfFin 10)⁻¹) = p6ConjFin 10 k := finOfPerm6_conj 10 k
  rw [hck]
  have hL' : normChar720 canonC43 (cte_charC43 2) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC43 k then cte_tblC43 2 (cte_clC43 (cte_posC43 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC48 (cte_charC48 3) (p6ConjFin 10 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 3 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero) := hR0
  have hR1' : normChar720 canonC48 (cte_charC48 5) (p6ConjFin 10 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 (p6ConjFin 10 k) then cte_tblC48 5 (cte_clC48 (cte_posC48 (p6ConjFin 10 k))) else ZOmega.zero) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C46_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC46 (cte_charC46 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC46 k then cte_tblC46 0 (cte_clC46 (cte_posC46 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 0 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC46 0) (cte_charC51 0) (cte_charC51 2) (perm6OfFin 1) (fun B hB => dom_C51_ch0 hB) (fun B hB => dom_C51_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC46 cte_inC46 cte_mem_canonC46_iff (fun p => cte_tblC46 0 (cte_clC46 (cte_posC46 p))) 1 (by have h : (fun p => cte_tblC46 0 (cte_clC46 (cte_posC46 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 0 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 0 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 1 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 2 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 2 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 1 k)
  have hck : finOfPerm6 (perm6OfFin 1 * perm6OfFin k * (perm6OfFin 1)⁻¹) = p6ConjFin 1 k := finOfPerm6_conj 1 k
  rw [hck]
  have hL' : normChar720 canonC46 (cte_charC46 0) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC46 k then cte_tblC46 0 (cte_clC46 (cte_posC46 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC51 (cte_charC51 0) (p6ConjFin 1 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 0 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC51 (cte_charC51 2) (p6ConjFin 1 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 1 k) then cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 1 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C47_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC47 (cte_charC47 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC47 k then cte_tblC47 1 (cte_clC47 (cte_posC47 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 1 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC47 1) (cte_charC51 1) (cte_charC51 2) (perm6OfFin 0) (fun B hB => dom_C51_ch1 hB) (fun B hB => dom_C51_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC47 cte_inC47 cte_mem_canonC47_iff (fun p => cte_tblC47 1 (cte_clC47 (cte_posC47 p))) 1 (by have h : (fun p => cte_tblC47 1 (cte_clC47 (cte_posC47 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 1 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 1 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => cte_tblC51 2 (cte_clC51 (cte_posC51 p))) 1 (by have h : (fun p => cte_tblC51 2 (cte_clC51 (cte_posC51 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC47 (cte_charC47 1) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC47 k then cte_tblC47 1 (cte_clC47 (cte_posC47 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC51 (cte_charC51 1) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 1 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC51 (cte_charC51 2) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC51 (p6ConjFin 0 k) then cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 0 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C48_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 (cte_charC48 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC48 k then cte_tblC48 1 (cte_clC48 (cte_posC48 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC51 (p6ConjFin 25 k) then (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 25 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC51 (p6ConjFin 25 k) then (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 25 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC48 1) (cte_charC51 2) (cte_charC51 3) (perm6OfFin 25) (fun B hB => dom_C51_ch2 hB) (fun B hB => dom_C51_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 1 (cte_clC48 (cte_posC48 p))) 1 (by have h : (fun p => cte_tblC48 1 (cte_clC48 (cte_posC48 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 25 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 25 k)
  have hck : finOfPerm6 (perm6OfFin 25 * perm6OfFin k * (perm6OfFin 25)⁻¹) = p6ConjFin 25 k := finOfPerm6_conj 25 k
  rw [hck]
  have hL' : normChar720 canonC48 (cte_charC48 1) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 k then cte_tblC48 1 (cte_clC48 (cte_posC48 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC51 (cte_charC51 2) (p6ConjFin 25 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 (p6ConjFin 25 k) then (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 (p6ConjFin 25 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 2 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 2 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC51 (cte_charC51 3) (p6ConjFin 25 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 (p6ConjFin 25 k) then (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 (p6ConjFin 25 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 3 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 3 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C49_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 (cte_charC49 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 2 (if cte_inC49 k then cte_tblC49 0 (cte_clC49 (cte_posC49 k)) else ZGauss.zero)) = (ZGauss.add ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 1 (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 0 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero)) ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 1 (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 3 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC49 0) (cte_charC53 0) (cte_charC53 3) (perm6OfFin 0) (fun B hB => dom_C53_ch0 hB) (fun B hB => dom_C53_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC49 cte_inC49 cte_mem_canonC49_iff (fun p => cte_tblC49 0 (cte_clC49 (cte_posC49 p))) 1 (by have h : (fun p => cte_tblC49 0 (cte_clC49 (cte_posC49 p))) 0 = (⟨1, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) k
  have hR0 := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 0 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 1 (by have h : (fun p => (⟨cte_tblC53 0 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 0 = (⟨1, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 3 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 1 (by have h : (fun p => (⟨cte_tblC53 3 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 0 = (⟨1, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC49 (cte_charC49 0) k = (1 : ℂ)⁻¹ * ZGauss.toC (if cte_inC49 k then cte_tblC49 0 (cte_clC49 (cte_posC49 k)) else ZGauss.zero) := hL
  have hR0' : normChar720 canonC53 (cte_charC53 0) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZGauss.toC (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 0 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero) := by
    have hfun : cte_charC53 0 = fun x : canonC53 => ZGauss.toC (⟨cte_tblC53 0 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZGauss) := funext fun x => by dsimp only [cte_charC53]; simp [ZGauss.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC53 (cte_charC53 3) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZGauss.toC (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 3 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero) := by
    have hfun : cte_charC53 3 = fun x : canonC53 => ZGauss.toC (⟨cte_tblC53 3 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZGauss) := funext fun x => by dsimp only [cte_charC53]; simp [ZGauss.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZGauss.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZGauss.toC_add, toC_zgauss_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C49_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 (cte_charC49 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 2 (if cte_inC49 k then cte_tblC49 1 (cte_clC49 (cte_posC49 k)) else ZGauss.zero)) = (ZGauss.add ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 1 (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 1 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero)) ((fun (n : ℕ) (x : ZGauss) => ZGauss.smulInt (n : ℤ) x) 1 (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 2 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC49 1) (cte_charC53 1) (cte_charC53 2) (perm6OfFin 0) (fun B hB => dom_C53_ch1 hB) (fun B hB => dom_C53_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC49 cte_inC49 cte_mem_canonC49_iff (fun p => cte_tblC49 1 (cte_clC49 (cte_posC49 p))) 1 (by have h : (fun p => cte_tblC49 1 (cte_clC49 (cte_posC49 p))) 0 = (⟨1, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) k
  have hR0 := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 1 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 1 (by have h : (fun p => (⟨cte_tblC53 1 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 0 = (⟨1, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZGauss.zero ZGauss.toC ZGauss.toC_zero canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => (⟨cte_tblC53 2 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 1 (by have h : (fun p => (⟨cte_tblC53 2 (cte_clC53 (cte_posC53 p)), 0⟩ : ZGauss)) 0 = (⟨1, 0⟩ : ZGauss) := (by decide); exact (congrArg ZGauss.toC h).trans (by simp [ZGauss.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC49 (cte_charC49 1) k = (1 : ℂ)⁻¹ * ZGauss.toC (if cte_inC49 k then cte_tblC49 1 (cte_clC49 (cte_posC49 k)) else ZGauss.zero) := hL
  have hR0' : normChar720 canonC53 (cte_charC53 1) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZGauss.toC (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 1 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero) := by
    have hfun : cte_charC53 1 = fun x : canonC53 => ZGauss.toC (⟨cte_tblC53 1 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZGauss) := funext fun x => by dsimp only [cte_charC53]; simp [ZGauss.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC53 (cte_charC53 2) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZGauss.toC (if cte_inC53 (p6ConjFin 0 k) then (⟨cte_tblC53 2 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))), 0⟩ : ZGauss) else ZGauss.zero) := by
    have hfun : cte_charC53 2 = fun x : canonC53 => ZGauss.toC (⟨cte_tblC53 2 (cte_clC53 (cte_posC53 (finOfPerm6 x.1))), 0⟩ : ZGauss) := funext fun x => by dsimp only [cte_charC53]; simp [ZGauss.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZGauss.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZGauss.toC_add, toC_zgauss_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C50_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 (cte_charC50 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC50 k then cte_tblC50 0 (cte_clC50 (cte_posC50 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 0 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 2 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC50 0) (cte_charC53 0) (cte_charC53 2) (perm6OfFin 0) (fun B hB => dom_C53_ch0 hB) (fun B hB => dom_C53_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => cte_tblC50 0 (cte_clC50 (cte_posC50 p))) 1 (by have h : (fun p => cte_tblC50 0 (cte_clC50 (cte_posC50 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => cte_tblC53 0 (cte_clC53 (cte_posC53 p))) 1 (by have h : (fun p => cte_tblC53 0 (cte_clC53 (cte_posC53 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => cte_tblC53 2 (cte_clC53 (cte_posC53 p))) 1 (by have h : (fun p => cte_tblC53 2 (cte_clC53 (cte_posC53 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC50 (cte_charC50 0) k = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC50 k then cte_tblC50 0 (cte_clC50 (cte_posC50 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC53 (cte_charC53 0) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 0 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC53 (cte_charC53 2) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC53 (p6ConjFin 0 k) then cte_tblC53 2 (cte_clC53 (cte_posC53 (p6ConjFin 0 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C52_ch3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC52 (cte_charC52 3) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC52 k then cte_tblC52 3 (cte_clC52 (cte_posC52 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 2 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 3 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC52 3) (cte_charC54 2) (cte_charC54 3) (perm6OfFin 4) (fun B hB => dom_C54_ch2 hB) (fun B hB => dom_C54_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC52 cte_inC52 cte_mem_canonC52_iff (fun p => cte_tblC52 3 (cte_clC52 (cte_posC52 p))) 4 (by have h : (fun p => cte_tblC52 3 (cte_clC52 (cte_posC52 p))) 0 = (⟨4, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC54 cte_inC54 cte_mem_canonC54_iff (fun p => (⟨cte_tblC54 2 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 4 (by have h : (fun p => (⟨cte_tblC54 2 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 0 = (⟨4, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 4 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC54 cte_inC54 cte_mem_canonC54_iff (fun p => (⟨cte_tblC54 3 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 4 (by have h : (fun p => (⟨cte_tblC54 3 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 0 = (⟨4, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 4 k)
  have hck : finOfPerm6 (perm6OfFin 4 * perm6OfFin k * (perm6OfFin 4)⁻¹) = p6ConjFin 4 k := finOfPerm6_conj 4 k
  rw [hck]
  have hL' : normChar720 canonC52 (cte_charC52 3) k = (4 : ℂ)⁻¹ * ZPhi.toC (if cte_inC52 k then cte_tblC52 3 (cte_clC52 (cte_posC52 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC54 (cte_charC54 2) (p6ConjFin 4 k) = (4 : ℂ)⁻¹ * ZPhi.toC (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 2 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC54 2 = fun x : canonC54 => ZPhi.toC (⟨cte_tblC54 2 (cte_clC54 (cte_posC54 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC54]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC54 (cte_charC54 3) (p6ConjFin 4 k) = (4 : ℂ)⁻¹ * ZPhi.toC (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 3 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC54 3 = fun x : canonC54 => ZPhi.toC (⟨cte_tblC54 3 (cte_clC54 (cte_posC54 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC54]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C52_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC52 (cte_charC52 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC52 k then cte_tblC52 4 (cte_clC52 (cte_posC52 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 4 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 5 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC52 4) (cte_charC54 4) (cte_charC54 5) (perm6OfFin 4) (fun B hB => dom_C54_ch4 hB) (fun B hB => dom_C54_ch5 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC52 cte_inC52 cte_mem_canonC52_iff (fun p => cte_tblC52 4 (cte_clC52 (cte_posC52 p))) 5 (by have h : (fun p => cte_tblC52 4 (cte_clC52 (cte_posC52 p))) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC54 cte_inC54 cte_mem_canonC54_iff (fun p => (⟨cte_tblC54 4 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 5 (by have h : (fun p => (⟨cte_tblC54 4 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 4 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC54 cte_inC54 cte_mem_canonC54_iff (fun p => (⟨cte_tblC54 5 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 5 (by have h : (fun p => (⟨cte_tblC54 5 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 4 k)
  have hck : finOfPerm6 (perm6OfFin 4 * perm6OfFin k * (perm6OfFin 4)⁻¹) = p6ConjFin 4 k := finOfPerm6_conj 4 k
  rw [hck]
  have hL' : normChar720 canonC52 (cte_charC52 4) k = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC52 k then cte_tblC52 4 (cte_clC52 (cte_posC52 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC54 (cte_charC54 4) (p6ConjFin 4 k) = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 4 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC54 4 = fun x : canonC54 => ZPhi.toC (⟨cte_tblC54 4 (cte_clC54 (cte_posC54 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC54]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC54 (cte_charC54 5) (p6ConjFin 4 k) = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC54 (p6ConjFin 4 k) then (⟨cte_tblC54 5 (cte_clC54 (cte_posC54 (p6ConjFin 4 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC54 5 = fun x : canonC54 => ZPhi.toC (⟨cte_tblC54 5 (cte_clC54 (cte_posC54 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC54]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (5 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C55_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC55 k then cte_tblC55 0 (cte_clC55 (cte_posC55 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 0 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 1 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC55 0) (cte_charC56 0) (cte_charC56 1) (perm6OfFin 0) (fun B hB => dom_C56_ch0 hB) (fun B hB => dom_C56_ch1 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC55 cte_inC55 cte_mem_canonC55_iff (fun p => cte_tblC55 0 (cte_clC55 (cte_posC55 p))) 1 (by have h : (fun p => cte_tblC55 0 (cte_clC55 (cte_posC55 p))) 0 = (⟨1, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 0 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 1 (by have h : (fun p => (⟨cte_tblC56 0 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨1, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 1 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 1 (by have h : (fun p => (⟨cte_tblC56 1 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨1, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC55 (cte_charC55 0) k = (1 : ℂ)⁻¹ * ZPhi.toC (if cte_inC55 k then cte_tblC55 0 (cte_clC55 (cte_posC55 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC56 (cte_charC56 0) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 0 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 0 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 0 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC56 (cte_charC56 1) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 1 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 1 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 1 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C55_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC55 k then cte_tblC55 1 (cte_clC55 (cte_posC55 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 2 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 5 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC55 1) (cte_charC56 2) (cte_charC56 5) (perm6OfFin 0) (fun B hB => dom_C56_ch2 hB) (fun B hB => dom_C56_ch5 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC55 cte_inC55 cte_mem_canonC55_iff (fun p => cte_tblC55 1 (cte_clC55 (cte_posC55 p))) 5 (by have h : (fun p => cte_tblC55 1 (cte_clC55 (cte_posC55 p))) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 2 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 5 (by have h : (fun p => (⟨cte_tblC56 2 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 5 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 5 (by have h : (fun p => (⟨cte_tblC56 5 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC55 (cte_charC55 1) k = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC55 k then cte_tblC55 1 (cte_clC55 (cte_posC55 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC56 (cte_charC56 2) (p6ConjFin 0 k) = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 2 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 2 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 2 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC56 (cte_charC56 5) (p6ConjFin 0 k) = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 5 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 5 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 5 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (5 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C55_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 2) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC55 k then cte_tblC55 2 (cte_clC55 (cte_posC55 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 3 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 4 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC55 2) (cte_charC56 3) (cte_charC56 4) (perm6OfFin 0) (fun B hB => dom_C56_ch3 hB) (fun B hB => dom_C56_ch4 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC55 cte_inC55 cte_mem_canonC55_iff (fun p => cte_tblC55 2 (cte_clC55 (cte_posC55 p))) 5 (by have h : (fun p => cte_tblC55 2 (cte_clC55 (cte_posC55 p))) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 3 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 5 (by have h : (fun p => (⟨cte_tblC56 3 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 4 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 5 (by have h : (fun p => (⟨cte_tblC56 4 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨5, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC55 (cte_charC55 2) k = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC55 k then cte_tblC55 2 (cte_clC55 (cte_posC55 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC56 (cte_charC56 3) (p6ConjFin 0 k) = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 3 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 3 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 3 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC56 (cte_charC56 4) (p6ConjFin 0 k) = (5 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 4 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 4 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 4 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (5 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C55_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC55 k then cte_tblC55 5 (cte_clC55 (cte_posC55 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 6 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 7 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC55 5) (cte_charC56 6) (cte_charC56 7) (perm6OfFin 0) (fun B hB => dom_C56_ch6 hB) (fun B hB => dom_C56_ch7 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC55 cte_inC55 cte_mem_canonC55_iff (fun p => cte_tblC55 5 (cte_clC55 (cte_posC55 p))) 9 (by have h : (fun p => cte_tblC55 5 (cte_clC55 (cte_posC55 p))) 0 = (⟨9, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 6 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 9 (by have h : (fun p => (⟨cte_tblC56 6 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨9, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 7 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 9 (by have h : (fun p => (⟨cte_tblC56 7 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨9, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC55 (cte_charC55 5) k = (9 : ℂ)⁻¹ * ZPhi.toC (if cte_inC55 k then cte_tblC55 5 (cte_clC55 (cte_posC55 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC56 (cte_charC56 6) (p6ConjFin 0 k) = (9 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 6 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 6 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 6 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC56 (cte_charC56 7) (p6ConjFin 0 k) = (9 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 7 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 7 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 7 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (9 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C55_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 (cte_charC55 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC55 k then cte_tblC55 6 (cte_clC55 (cte_posC55 k)) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 8 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero)) (ZPhi.smulNat 1 (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 9 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC55 6) (cte_charC56 8) (cte_charC56 9) (perm6OfFin 0) (fun B hB => dom_C56_ch8 hB) (fun B hB => dom_C56_ch9 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC55 cte_inC55 cte_mem_canonC55_iff (fun p => cte_tblC55 6 (cte_clC55 (cte_posC55 p))) 10 (by have h : (fun p => cte_tblC55 6 (cte_clC55 (cte_posC55 p))) 0 = (⟨10, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hR0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 8 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 10 (by have h : (fun p => (⟨cte_tblC56 8 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨10, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 9 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 10 (by have h : (fun p => (⟨cte_tblC56 9 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨10, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC55 (cte_charC55 6) k = (10 : ℂ)⁻¹ * ZPhi.toC (if cte_inC55 k then cte_tblC55 6 (cte_clC55 (cte_posC55 k)) else ZPhi.zero) := hL
  have hR0' : normChar720 canonC56 (cte_charC56 8) (p6ConjFin 0 k) = (10 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 8 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 8 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 8 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC56 (cte_charC56 9) (p6ConjFin 0 k) = (10 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 (p6ConjFin 0 k) then (⟨cte_tblC56 9 (cte_clC56 (cte_posC56 (p6ConjFin 0 k))), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 9 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 9 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (10 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C44_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 (cte_charC44 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC44 k then (⟨cte_tblC44 4 (cte_clC44 (cte_posC44 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC42 (p6ConjFin 18 k) then cte_tblC42 2 (cte_clC42 (cte_posC42 (p6ConjFin 18 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC42 (p6ConjFin 36 k) then cte_tblC42 2 (cte_clC42 (cte_posC42 (p6ConjFin 36 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC44 4) (cte_charC42 2) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 9 | _ => perm6OfFin 50) (fun B hB => dom_C42_ch2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => (⟨cte_tblC44 4 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC44 4 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC44 (cte_charC44 4) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC44 k then (⟨cte_tblC44 4 (cte_clC44 (cte_posC44 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC44 4 = fun x : canonC44 => ZOmega.toC (⟨cte_tblC44 4 (cte_clC44 (cte_posC44 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC44]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC42 (cte_charC42 2) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC42 p then cte_tblC42 2 (cte_clC42 (cte_posC42 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC42 cte_inC42 cte_mem_canonC42_iff (fun p => cte_tblC42 2 (cte_clC42 (cte_posC42 p))) 1 (by have h : (fun p => cte_tblC42 2 (cte_clC42 (cte_posC42 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 9)⁻¹ * perm6OfFin k * perm6OfFin 9) = p6ConjFin 18 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 50)⁻¹ * perm6OfFin k * perm6OfFin 50) = p6ConjFin 36 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C44_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 (cte_charC44 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC44 k then (⟨cte_tblC44 5 (cte_clC44 (cte_posC44 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC42 (p6ConjFin 18 k) then cte_tblC42 4 (cte_clC42 (cte_posC42 (p6ConjFin 18 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC42 (p6ConjFin 36 k) then cte_tblC42 4 (cte_clC42 (cte_posC42 (p6ConjFin 36 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC44 5) (cte_charC42 4) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 9 | _ => perm6OfFin 50) (fun B hB => dom_C42_ch4 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => (⟨cte_tblC44 5 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC44 5 (cte_clC44 (cte_posC44 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC44 (cte_charC44 5) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC44 k then (⟨cte_tblC44 5 (cte_clC44 (cte_posC44 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC44 5 = fun x : canonC44 => ZOmega.toC (⟨cte_tblC44 5 (cte_clC44 (cte_posC44 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC44]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC42 (cte_charC42 4) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC42 p then cte_tblC42 4 (cte_clC42 (cte_posC42 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC42 cte_inC42 cte_mem_canonC42_iff (fun p => cte_tblC42 4 (cte_clC42 (cte_posC42 p))) 1 (by have h : (fun p => cte_tblC42 4 (cte_clC42 (cte_posC42 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 9)⁻¹ * perm6OfFin k * perm6OfFin 9) = p6ConjFin 18 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 50)⁻¹ * perm6OfFin k * perm6OfFin 50) = p6ConjFin 36 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C46_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC46 (cte_charC46 2) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC46 k then (⟨cte_tblC46 2 (cte_clC46 (cte_posC46 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC43 (p6ConjFin 73 k) then cte_tblC43 1 (cte_clC43 (cte_posC43 (p6ConjFin 73 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC43 (p6ConjFin 78 k) then cte_tblC43 1 (cte_clC43 (cte_posC43 (p6ConjFin 78 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC46 2) (cte_charC43 1) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 34 | _ => perm6OfFin 56) (fun B hB => dom_C43_ch1 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC46 cte_inC46 cte_mem_canonC46_iff (fun p => (⟨cte_tblC46 2 (cte_clC46 (cte_posC46 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC46 2 (cte_clC46 (cte_posC46 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC46 (cte_charC46 2) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC46 k then (⟨cte_tblC46 2 (cte_clC46 (cte_posC46 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC46 2 = fun x : canonC46 => ZOmega.toC (⟨cte_tblC46 2 (cte_clC46 (cte_posC46 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC46]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC43 (cte_charC43 1) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC43 p then cte_tblC43 1 (cte_clC43 (cte_posC43 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC43 cte_inC43 cte_mem_canonC43_iff (fun p => cte_tblC43 1 (cte_clC43 (cte_posC43 p))) 1 (by have h : (fun p => cte_tblC43 1 (cte_clC43 (cte_posC43 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 34)⁻¹ * perm6OfFin k * perm6OfFin 34) = p6ConjFin 73 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 56)⁻¹ * perm6OfFin k * perm6OfFin 56) = p6ConjFin 78 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C47_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC47 (cte_charC47 2) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC47 k then (⟨cte_tblC47 2 (cte_clC47 (cte_posC47 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC43 (p6ConjFin 72 k) then cte_tblC43 1 (cte_clC43 (cte_posC43 (p6ConjFin 72 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC43 (p6ConjFin 90 k) then cte_tblC43 1 (cte_clC43 (cte_posC43 (p6ConjFin 90 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC47 2) (cte_charC43 1) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 32 | _ => perm6OfFin 64) (fun B hB => dom_C43_ch1 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC47 cte_inC47 cte_mem_canonC47_iff (fun p => (⟨cte_tblC47 2 (cte_clC47 (cte_posC47 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC47 2 (cte_clC47 (cte_posC47 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC47 (cte_charC47 2) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC47 k then (⟨cte_tblC47 2 (cte_clC47 (cte_posC47 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC47 2 = fun x : canonC47 => ZOmega.toC (⟨cte_tblC47 2 (cte_clC47 (cte_posC47 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC47]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC43 (cte_charC43 1) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC43 p then cte_tblC43 1 (cte_clC43 (cte_posC43 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC43 cte_inC43 cte_mem_canonC43_iff (fun p => cte_tblC43 1 (cte_clC43 (cte_posC43 p))) 1 (by have h : (fun p => cte_tblC43 1 (cte_clC43 (cte_posC43 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 32)⁻¹ * perm6OfFin k * perm6OfFin 32) = p6ConjFin 72 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 64)⁻¹ * perm6OfFin k * perm6OfFin 64) = p6ConjFin 90 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C51_ch5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 (cte_charC51 5) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC51 k then (⟨cte_tblC51 5 (cte_clC51 (cte_posC51 k)), 0⟩ : ZOmega) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC48 (p6ConjFin 25 k) then cte_tblC48 4 (cte_clC48 (cte_posC48 (p6ConjFin 25 k))) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC48 (p6ConjFin 30 k) then cte_tblC48 4 (cte_clC48 (cte_posC48 (p6ConjFin 30 k))) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC51 5) (cte_charC48 4) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 25 | _ => perm6OfFin 48) (fun B hB => dom_C48_ch4 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC51 cte_inC51 cte_mem_canonC51_iff (fun p => (⟨cte_tblC51 5 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 2 (by have h : (fun p => (⟨cte_tblC51 5 (cte_clC51 (cte_posC51 p)), 0⟩ : ZOmega)) 0 = (⟨2, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hL : normChar720 canonC51 (cte_charC51 5) k = (2 : ℂ)⁻¹ * ZOmega.toC (if cte_inC51 k then (⟨cte_tblC51 5 (cte_clC51 (cte_posC51 k)), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC51 5 = fun x : canonC51 => ZOmega.toC (⟨cte_tblC51 5 (cte_clC51 (cte_posC51 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC51]; simp [ZOmega.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC48 (cte_charC48 4) p = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC48 p then cte_tblC48 4 (cte_clC48 (cte_posC48 p)) else ZOmega.zero) := fun p => by
    have h0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC48 cte_inC48 cte_mem_canonC48_iff (fun p => cte_tblC48 4 (cte_clC48 (cte_posC48 p))) 1 (by have h : (fun p => cte_tblC48 4 (cte_clC48 (cte_posC48 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 25)⁻¹ * perm6OfFin k * perm6OfFin 25) = p6ConjFin 25 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 48)⁻¹ * perm6OfFin k * perm6OfFin 48) = p6ConjFin 30 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C53_ch4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 (cte_charC53 4) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC53 k then cte_tblC53 4 (cte_clC53 (cte_posC53 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC50 (p6ConjFin 0 k) then cte_tblC50 2 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC50 (p6ConjFin 1 k) then cte_tblC50 2 (cte_clC50 (cte_posC50 (p6ConjFin 1 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC53 4) (cte_charC50 2) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 0 | _ => perm6OfFin 1) (fun B hB => dom_C50_ch2 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC53 cte_inC53 cte_mem_canonC53_iff (fun p => cte_tblC53 4 (cte_clC53 (cte_posC53 p))) 2 (by have h : (fun p => cte_tblC53 4 (cte_clC53 (cte_posC53 p))) 0 = 2 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hL : normChar720 canonC53 (cte_charC53 4) k = (2 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC53 k then cte_tblC53 4 (cte_clC53 (cte_posC53 k)) else (0 : ℤ)) := hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC50 (cte_charC50 2) p = (1 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC50 p then cte_tblC50 2 (cte_clC50 (cte_posC50 p)) else (0 : ℤ)) := fun p => by
    have h0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => cte_tblC50 2 (cte_clC50 (cte_posC50 p))) 1 (by have h : (fun p => cte_tblC50 2 (cte_clC50 (cte_posC50 p))) 0 = 1 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 1)⁻¹ * perm6OfFin k * perm6OfFin 1) = p6ConjFin 1 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C54_ch6 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 (cte_charC54 6) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC54 k then (⟨cte_tblC54 6 (cte_clC54 (cte_posC54 k)), 0⟩ : ZPhi) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 2 (if cte_inC52 (p6ConjFin 3 k) then cte_tblC52 1 (cte_clC52 (cte_posC52 (p6ConjFin 3 k))) else ZPhi.zero)) (ZPhi.smulNat 2 (if cte_inC52 (p6ConjFin 18 k) then cte_tblC52 1 (cte_clC52 (cte_posC52 (p6ConjFin 18 k))) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC54 6) (cte_charC52 1) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 4 | _ => perm6OfFin 9) (fun B hB => dom_C52_ch1 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC54 cte_inC54 cte_mem_canonC54_iff (fun p => (⟨cte_tblC54 6 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 6 (by have h : (fun p => (⟨cte_tblC54 6 (cte_clC54 (cte_posC54 p)), 0⟩ : ZPhi)) 0 = (⟨6, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hL : normChar720 canonC54 (cte_charC54 6) k = (6 : ℂ)⁻¹ * ZPhi.toC (if cte_inC54 k then (⟨cte_tblC54 6 (cte_clC54 (cte_posC54 k)), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC54 6 = fun x : canonC54 => ZPhi.toC (⟨cte_tblC54 6 (cte_clC54 (cte_posC54 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC54]; simp [ZPhi.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC52 (cte_charC52 1) p = (3 : ℂ)⁻¹ * ZPhi.toC (if cte_inC52 p then cte_tblC52 1 (cte_clC52 (cte_posC52 p)) else ZPhi.zero) := fun p => by
    have h0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC52 cte_inC52 cte_mem_canonC52_iff (fun p => cte_tblC52 1 (cte_clC52 (cte_posC52 p))) 3 (by have h : (fun p => cte_tblC52 1 (cte_clC52 (cte_posC52 p))) 0 = (⟨3, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 4)⁻¹ * perm6OfFin k * perm6OfFin 4) = p6ConjFin 3 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 9)⁻¹ * perm6OfFin k * perm6OfFin 9) = p6ConjFin 18 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (6 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C56_ch10 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 (cte_charC56 10) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, (ZPhi.smulNat 2 (if cte_inC56 k then (⟨cte_tblC56 10 (cte_clC56 (cte_posC56 k)), 0⟩ : ZPhi) else ZPhi.zero)) = (ZPhi.add (ZPhi.smulNat 2 (if cte_inC55 (p6ConjFin 0 k) then cte_tblC55 3 (cte_clC55 (cte_posC55 (p6ConjFin 0 k))) else ZPhi.zero)) (ZPhi.smulNat 2 (if cte_inC55 (p6ConjFin 1 k) then cte_tblC55 3 (cte_clC55 (cte_posC55 (p6ConjFin 1 k))) else ZPhi.zero))) := forall_fin720 (by decide)
  refine dominance_of_conj_avg (cte_charC56 10) (cte_charC55 3) (m := 2) (by omega) (fun r : Fin 2 => match r.1 with | 0 => perm6OfFin 0 | _ => perm6OfFin 1) (fun B hB => dom_C55_ch3 hB) (fun k => ?_) hA
  have hL0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC56 cte_inC56 cte_mem_canonC56_iff (fun p => (⟨cte_tblC56 10 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 16 (by have h : (fun p => (⟨cte_tblC56 10 (cte_clC56 (cte_posC56 p)), 0⟩ : ZPhi)) 0 = (⟨16, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) k
  have hL : normChar720 canonC56 (cte_charC56 10) k = (16 : ℂ)⁻¹ * ZPhi.toC (if cte_inC56 k then (⟨cte_tblC56 10 (cte_clC56 (cte_posC56 k)), 0⟩ : ZPhi) else ZPhi.zero) := by
    have hfun : cte_charC56 10 = fun x : canonC56 => ZPhi.toC (⟨cte_tblC56 10 (cte_clC56 (cte_posC56 (finOfPerm6 x.1))), 0⟩ : ZPhi) := funext fun x => by dsimp only [cte_charC56]; simp [ZPhi.toC]
    rw [hfun]; exact hL0
  have hR_all : ∀ p : Fin 720, normChar720 canonC55 (cte_charC55 3) p = (8 : ℂ)⁻¹ * ZPhi.toC (if cte_inC55 p then cte_tblC55 3 (cte_clC55 (cte_posC55 p)) else ZPhi.zero) := fun p => by
    have h0 := normChar720_of_ring ZPhi.zero ZPhi.toC ZPhi.toC_zero canonC55 cte_inC55 cte_mem_canonC55_iff (fun p => cte_tblC55 3 (cte_clC55 (cte_posC55 p))) 8 (by have h : (fun p => cte_tblC55 3 (cte_clC55 (cte_posC55 p))) 0 = (⟨8, 0⟩ : ZPhi) := (by decide); exact (congrArg ZPhi.toC h).trans (by simp [ZPhi.toC])) p
    exact h0
  have hcj0 : finOfPerm6 ((perm6OfFin 0)⁻¹ * perm6OfFin k * perm6OfFin 0) = p6ConjFin 0 k := finOfPerm6_inv_conj (by decide) k
  have hcj1 : finOfPerm6 ((perm6OfFin 1)⁻¹ * perm6OfFin k * perm6OfFin 1) = p6ConjFin 1 k := finOfPerm6_inv_conj (by decide) k
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [hcj0, hcj1, hL, hR_all]
  have hC := congrArg ZPhi.toC (hdec k)
  simp only [ZPhi.toC_add, ZPhi.toC_smulNat] at hC
  have hD : (16 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C41_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC41 (cte_charC41 2) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 2 (if cte_inC41 k then cte_tblC41 2 (cte_clC41 (cte_posC41 k)) else (0 : ℤ))) = ((· + ·) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 4 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ))) ((fun (n : ℕ) (x : ℤ) => (n : ℤ) * x) 1 (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 5 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC41 2) (cte_charC44 4) (cte_charC44 5) (perm6OfFin 25) (fun B hB => dom_C44_ch4 hB) (fun B hB => dom_C44_ch5 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC41 cte_inC41 cte_mem_canonC41_iff (fun p => cte_tblC41 2 (cte_clC41 (cte_posC41 p))) 2 (by have h : (fun p => cte_tblC41 2 (cte_clC41 (cte_posC41 p))) 0 = 2 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) k
  have hR0 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => cte_tblC44 4 (cte_clC44 (cte_posC44 p))) 2 (by have h : (fun p => cte_tblC44 4 (cte_clC44 (cte_posC44 p))) 0 = 2 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 25 k)
  have hR1 := normChar720_of_ring (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp) canonC44 cte_inC44 cte_mem_canonC44_iff (fun p => cte_tblC44 5 (cte_clC44 (cte_posC44 p))) 2 (by have h : (fun p => cte_tblC44 5 (cte_clC44 (cte_posC44 p))) 0 = 2 := (by decide); exact (congrArg (fun x : ℤ => (x : ℂ)) h).trans (by simp)) (p6ConjFin 25 k)
  have hck : finOfPerm6 (perm6OfFin 25 * perm6OfFin k * (perm6OfFin 25)⁻¹) = p6ConjFin 25 k := finOfPerm6_conj 25 k
  rw [hck]
  have hL' : normChar720 canonC41 (cte_charC41 2) k = (2 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC41 k then cte_tblC41 2 (cte_clC41 (cte_posC41 k)) else (0 : ℤ)) := hL
  have hR0' : normChar720 canonC44 (cte_charC44 4) (p6ConjFin 25 k) = (2 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 4 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)) := hR0
  have hR1' : normChar720 canonC44 (cte_charC44 5) (p6ConjFin 25 k) = (2 : ℂ)⁻¹ * (fun x : ℤ => (x : ℂ)) (if cte_inC44 (p6ConjFin 25 k) then cte_tblC44 5 (cte_clC44 (cte_posC44 (p6ConjFin 25 k))) else (0 : ℤ)) := hR1
  rw [hL', hR0', hR1']
  have hC := congrArg (fun x : ℤ => (x : ℂ)) (hdec k)
  dsimp only at hC ⊢
  simp only [toC_int_add, toC_int_smulNat] at hC
  have hD : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C45_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 0) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 k then cte_tblC45 0 (cte_clC45 (cte_posC45 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 0 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 2 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC45 0) (cte_charC50 0) (cte_charC50 2) (perm6OfFin 0) (fun B hB => dom_C50_ch0 hB) (fun B hB => dom_C50_ch2 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 0 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 0 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 0 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC50 0 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 2 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC50 2 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC45 (cte_charC45 0) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 k then cte_tblC45 0 (cte_clC45 (cte_posC45 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC50 (cte_charC50 0) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 0 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 0 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 0 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC50 (cte_charC50 2) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 2 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 2 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 2 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private lemma dom_C45_ch1 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 (cte_charC45 1) A).re ≤ A.permanent.re := by
  have hdec : ∀ k : Fin 720, ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 2 (if cte_inC45 k then cte_tblC45 1 (cte_clC45 (cte_posC45 k)) else ZOmega.zero)) = (ZOmega.add ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 1 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero)) ((fun (n : ℕ) (x : ZOmega) => ZOmega.smulInt (n : ℤ) x) 1 (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 3 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero))) := forall_fin720 (by decide)
  refine dominance_of_downward_2 (cte_charC45 1) (cte_charC50 1) (cte_charC50 3) (perm6OfFin 0) (fun B hB => dom_C50_ch1 hB) (fun B hB => dom_C50_ch3 hB) (fun k => ?_) hA
  have hL := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC45 cte_inC45 cte_mem_canonC45_iff (fun p => cte_tblC45 1 (cte_clC45 (cte_posC45 p))) 1 (by have h : (fun p => cte_tblC45 1 (cte_clC45 (cte_posC45 p))) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) k
  have hR0 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 1 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC50 1 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 0 k)
  have hR1 := normChar720_of_ring ZOmega.zero ZOmega.toC ZOmega.toC_zero canonC50 cte_inC50 cte_mem_canonC50_iff (fun p => (⟨cte_tblC50 3 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 1 (by have h : (fun p => (⟨cte_tblC50 3 (cte_clC50 (cte_posC50 p)), 0⟩ : ZOmega)) 0 = (⟨1, 0⟩ : ZOmega) := (by decide); exact (congrArg ZOmega.toC h).trans (by simp [ZOmega.toC])) (p6ConjFin 0 k)
  have hck : finOfPerm6 (perm6OfFin 0 * perm6OfFin k * (perm6OfFin 0)⁻¹) = p6ConjFin 0 k := finOfPerm6_conj 0 k
  rw [hck]
  have hL' : normChar720 canonC45 (cte_charC45 1) k = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC45 k then cte_tblC45 1 (cte_clC45 (cte_posC45 k)) else ZOmega.zero) := hL
  have hR0' : normChar720 canonC50 (cte_charC50 1) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 1 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 1 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 1 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hR0
  have hR1' : normChar720 canonC50 (cte_charC50 3) (p6ConjFin 0 k) = (1 : ℂ)⁻¹ * ZOmega.toC (if cte_inC50 (p6ConjFin 0 k) then (⟨cte_tblC50 3 (cte_clC50 (cte_posC50 (p6ConjFin 0 k))), 0⟩ : ZOmega) else ZOmega.zero) := by
    have hfun : cte_charC50 3 = fun x : canonC50 => ZOmega.toC (⟨cte_tblC50 3 (cte_clC50 (cte_posC50 (finOfPerm6 x.1))), 0⟩ : ZOmega) := funext fun x => by dsimp only [cte_charC50]; simp [ZOmega.toC]
    rw [hfun]; exact hR1
  rw [hL', hR0', hR1']
  have hC := congrArg ZOmega.toC (hdec k)
  dsimp only at hC ⊢
  simp only [ZOmega.toC_add, toC_zomega_smulNat] at hC
  have hD : (1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hD
  linear_combination hC


private theorem dominance_canonC41
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC41 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC41 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C41 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C41_ch0 hA
  · exact dom_C41_ch1 hA
  · exact dom_C41_ch2 hA


private theorem dominance_canonC42
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC42 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC42 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C42 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C42_ch0 hA
  · exact dom_C42_ch1 hA
  · exact dom_C42_ch2 hA
  · exact dom_C42_ch3 hA
  · exact dom_C42_ch4 hA
  · exact dom_C42_ch5 hA


private theorem dominance_canonC43
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC43 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC43 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C43 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C43_ch0 hA
  · exact dom_C43_ch1 hA
  · exact dom_C43_ch2 hA
  · exact dom_C43_ch3 hA


private theorem dominance_canonC44
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC44 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC44 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C44 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C44_ch0 hA
  · exact dom_C44_ch1 hA
  · exact dom_C44_ch2 hA
  · exact dom_C44_ch3 hA
  · exact dom_C44_ch4 hA
  · exact dom_C44_ch5 hA


private theorem dominance_canonC45
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC45 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C45 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C45_ch0 hA
  · exact dom_C45_ch1 hA
  · exact dom_C45_ch2 hA
  · exact dom_C45_ch3 hA
  · exact dom_C45_ch4 hA
  · exact dom_C45_ch5 hA
  · exact dom_C45_ch6 hA
  · exact dom_C45_ch7 hA
  · exact dom_C45_ch8 hA


private theorem dominance_canonC46
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC46 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC46 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C46 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C46_ch0 hA
  · exact dom_C46_ch1 hA
  · exact dom_C46_ch2 hA
  · exact dom_C46_ch3 hA
  · exact dom_C46_ch4 hA


private theorem dominance_canonC47
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC47 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC47 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C47 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C47_ch0 hA
  · exact dom_C47_ch1 hA
  · exact dom_C47_ch2 hA
  · exact dom_C47_ch3 hA
  · exact dom_C47_ch4 hA


private theorem dominance_canonC48
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC48 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C48 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C48_ch0 hA
  · exact dom_C48_ch1 hA
  · exact dom_C48_ch2 hA
  · exact dom_C48_ch3 hA
  · exact dom_C48_ch4 hA
  · exact dom_C48_ch5 hA
  · exact dom_C48_ch6 hA
  · exact dom_C48_ch7 hA


private theorem dominance_canonC49
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC49 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC49 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C49 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C49_ch0 hA
  · exact dom_C49_ch1 hA
  · exact dom_C49_ch2 hA
  · exact dom_C49_ch3 hA
  · exact dom_C49_ch4 hA
  · exact dom_C49_ch5 hA


private theorem dominance_canonC50
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC50 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC50 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C50 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C50_ch0 hA
  · exact dom_C50_ch1 hA
  · exact dom_C50_ch2 hA
  · exact dom_C50_ch3 hA
  · exact dom_C50_ch4 hA
  · exact dom_C50_ch5 hA
  · exact dom_C50_ch6 hA
  · exact dom_C50_ch7 hA
  · exact dom_C50_ch8 hA


private theorem dominance_canonC51
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC51 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C51 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C51_ch0 hA
  · exact dom_C51_ch1 hA
  · exact dom_C51_ch2 hA
  · exact dom_C51_ch3 hA
  · exact dom_C51_ch4 hA
  · exact dom_C51_ch5 hA
  · exact dom_C51_ch6 hA
  · exact dom_C51_ch7 hA
  · exact dom_C51_ch8 hA
  · exact dom_C51_ch9 hA


private theorem dominance_canonC52
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC52 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC52 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C52 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C52_ch0 hA
  · exact dom_C52_ch1 hA
  · exact dom_C52_ch2 hA
  · exact dom_C52_ch3 hA
  · exact dom_C52_ch4 hA


private theorem dominance_canonC53
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC53 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C53 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C53_ch0 hA
  · exact dom_C53_ch1 hA
  · exact dom_C53_ch2 hA
  · exact dom_C53_ch3 hA
  · exact dom_C53_ch4 hA
  · exact dom_C53_ch5 hA
  · exact dom_C53_ch6 hA
  · exact dom_C53_ch7 hA
  · exact dom_C53_ch8 hA


private theorem dominance_canonC54
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC54 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC54 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C54 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C54_ch0 hA
  · exact dom_C54_ch1 hA
  · exact dom_C54_ch2 hA
  · exact dom_C54_ch3 hA
  · exact dom_C54_ch4 hA
  · exact dom_C54_ch5 hA
  · exact dom_C54_ch6 hA


private theorem dominance_canonC55
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC55 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC55 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C55 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C55_ch0 hA
  · exact dom_C55_ch1 hA
  · exact dom_C55_ch2 hA
  · exact dom_C55_ch3 hA
  · exact dom_C55_ch4 hA
  · exact dom_C55_ch5 hA
  · exact dom_C55_ch6 hA


private theorem dominance_canonC56
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC56 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC56 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_C56 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dom_C56_ch0 hA
  · exact dom_C56_ch1 hA
  · exact dom_C56_ch2 hA
  · exact dom_C56_ch3 hA
  · exact dom_C56_ch4 hA
  · exact dom_C56_ch5 hA
  · exact dom_C56_ch6 hA
  · exact dom_C56_ch7 hA
  · exact dom_C56_ch8 hA
  · exact dom_C56_ch9 hA
  · exact dom_C56_ch10 hA


/-- **Complete Order-6 Permanental Dominance Theorem (All 56 Conjugacy Classes):**
For EVERY subgroup `H : Subgroup (Equiv.Perm (Fin 6))`, EVERY finite-dimensional irreducible
complex representation `ρ : Representation ℂ H V`, and EVERY `6 × 6` Hermitian PSD complex
matrix `A`, `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. -/
theorem order6_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 6)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  classical
  by_cases htrans : ∀ i j : Fin 6, ∃ σ ∈ H, σ i = j
  · obtain ⟨i, π, hπ⟩ := transitive_subgroup_S6_classify_canon H htrans
    refine dominance_of_conjSubgroup π H ?_ ρ hA
    rw [hπ]
    fin_cases i
    · intro ρ' hρ' B hB; exact @dominance_canonC41 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC42 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC43 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC44 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC45 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC46 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC47 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC48 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC49 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC50 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC51 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC52 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC53 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC54 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC55 _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonC56 _ _ _ _ ρ' hρ' B hB
  · exact order6_intransitive_dominance H htrans ρ hA


end LiebOrder6
