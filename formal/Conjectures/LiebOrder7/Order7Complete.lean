import Conjectures.LiebOrder7.Intransitive7
import Conjectures.LiebOrder7.TransitiveClassify7
import Conjectures.LiebOrder7.CharTable7
import Conjectures.LiebOrder7.CertsS7E
import Conjectures.LiebOrder7.CertsS7_AS1
import Conjectures.LiebOrder7.CertsS7_AS2
import Conjectures.LiebOrder7.CertsS7_AS3
import Conjectures.LiebOrder7.CertsS7_PSL0
import Conjectures.LiebOrder7.CertsS7_PSL1
import Conjectures.LiebOrder7.CertsS7_PSL2
import Conjectures.LiebOrder7.CertsS7_AGL0
import Conjectures.LiebOrder7.CertsS7_AGL1
import Conjectures.LiebOrder7.CertsS7_AGL2
import Conjectures.LiebOrder7.CertsS7_AGL3

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Complete 96-Class Resolution

Combines the elementary intransitive proof (`Intransitive7`, 89 conjugacy classes, 10,788 subgroups,
625 irreps), transitive subgroup classification (`TransitiveClassify7`, 7 conjugacy classes),
exact character-table completeness (`CharTable7`), elementary transitive proofs (`CertsS7E`),
and all 24 exact WB-SOS certificates (`CertsS7_AS1..3`, `CertsS7_PSL0..2`, `CertsS7_AGL0..3`)
to prove `order7_all_subgroups` unconditionally for EVERY subgroup `H : Subgroup (Equiv.Perm (Fin 7))`,
EVERY finite-dimensional irreducible complex representation `ρ : Representation ℂ H V`, and
EVERY `7 × 7` Hermitian positive semidefinite complex matrix `A`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ## 1. 3-Term Downward Induction Combinator -/

theorem dominance_of_downward_3_7 {H G : Subgroup (Equiv.Perm (Fin 7))}
    (χ : H → ℂ) (φ₁ φ₂ φ₃ : G → ℂ)
    (h1 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H G φ₁ B).re ≤ B.permanent.re)
    (h2 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H G φ₂ B).re ≤ B.permanent.re)
    (h3 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H G φ₃ B).re ≤ B.permanent.re)
    (hmatch : ∀ k : Fin 5040,
      (3 : ℂ) * normChar5040 H χ k =
        normChar5040 G φ₁ k + normChar5040 G φ₂ k + normChar5040 G φ₃ k)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have heq : (3 : ℂ) * d_chi_H H χ A = d_chi_H G φ₁ A + d_chi_H G φ₂ A + d_chi_H G φ₃ A := by
    rw [d_chi_H_eq_sum_normChar5040, Finset.mul_sum]
    calc ∑ k : Fin 5040, (3 : ℂ) * (normChar5040 H χ k * permProd A (perm7OfFin k))
        = ∑ k : Fin 5040, ((3 : ℂ) * normChar5040 H χ k) * permProd A (perm7OfFin k) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin 5040, (normChar5040 G φ₁ k + normChar5040 G φ₂ k + normChar5040 G φ₃ k) *
            permProd A (perm7OfFin k) :=
          Finset.sum_congr rfl fun k _ => by rw [hmatch k]
      _ = (∑ k : Fin 5040, normChar5040 G φ₁ k * permProd A (perm7OfFin k)) +
          (∑ k : Fin 5040, normChar5040 G φ₂ k * permProd A (perm7OfFin k)) +
          (∑ k : Fin 5040, normChar5040 G φ₃ k * permProd A (perm7OfFin k)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ = d_chi_H G φ₁ A + d_chi_H G φ₂ A + d_chi_H G φ₃ A := by
          rw [← d_chi_H_eq_sum_normChar5040, ← d_chi_H_eq_sum_normChar5040,
              ← d_chi_H_eq_sum_normChar5040]
  have hre := congrArg Complex.re heq
  have h3re : ((3 : ℂ) * d_chi_H H χ A).re = 3 * (d_chi_H H χ A).re := by
    have : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h3re, Complex.add_re, Complex.add_re] at hre
  have hb1 := h1 A hA
  have hb2 := h2 A hA
  have hb3 := h3 A hA
  linarith

/-! ## 2. `canonS7` (All 15 Irreducible Characters) -/

private lemma dominance_S7_00 {A : Matrix (Fin 7) (Fin 7) ℂ} (_hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨0, by decide⟩) A).re ≤ A.permanent.re := by
  classical
  have h1 : ∀ m : Fin 15, cte_tbl_S7 ⟨0, by decide⟩ m = 1 := by decide
  have heq : d_chi_H canonS7 (cte_char_S7 ⟨0, by decide⟩) A = A.permanent := by
    unfold d_chi_H
    simp only [cte_char_S7, h1, Int.cast_one, inv_one, one_mul]
    rw [permanent_eq_sum_permProd]
    exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
  rw [heq]

theorem dominance_canonS7_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonS7 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_canonS7 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dominance_S7_00 hA
  · exact dominance_S7_01 hA
  · exact dominance_S7_02 hA
  · exact dominance_S7_03 hA
  · exact dominance_S7_04 hA
  · exact dominance_S7_05 hA
  · exact dominance_S7_06 hA
  · exact dominance_S7_07 hA
  · exact dominance_S7_08 hA
  · exact dominance_S7_09 hA
  · exact dominance_S7_10 hA
  · exact dominance_S7_11 hA
  · exact dominance_S7_12 hA
  · exact dominance_S7_13 hA
  · exact dominance_S7_14 hA

/-! ## 3. `canonA7` (All 9 Irreducible Characters) -/

open scoped Classical in
private lemma a7_downward_bridge (iA : Fin 9) (iS1 iS2 : Fin 15) (deg : ℕ) (hdeg : 0 < deg)
    (hA0 : cte_tbl_A7 iA (cte_cl_A7 (cte_pos_A7 0)) = ⟨(deg : ℤ), 0⟩)
    (hS10 : cte_tbl_S7 iS1 (cte_cl_S7 (cte_pos_S7 0)) = (deg : ℤ))
    (hS20 : cte_tbl_S7 iS2 (cte_cl_S7 (cte_pos_S7 0)) = (deg : ℤ))
    (hb0 : ∀ m : Fin 9, (cte_tbl_A7 iA m).b = 0)
    (hcheck : ∀ k : Fin 5040,
      (2 : ℤ) * (if cte_inH_A7 k then (cte_tbl_A7 iA (cte_cl_A7 (cte_pos_A7 k))).a else 0) =
        cte_tbl_S7 iS1 (cte_cl_S7 (cte_pos_S7 k)) + cte_tbl_S7 iS2 (cte_cl_S7 (cte_pos_S7 k))) :
    ∀ k : Fin 5040,
      (2 : ℂ) * normChar5040 canonA7 (cte_char_A7 iA) k =
        normChar5040 canonS7 (cte_char_S7 iS1) k + normChar5040 canonS7 (cte_char_S7 iS2) k := by
  intro k
  have hd_ne : (deg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have h1A : cte_char_A7 iA 1 = (deg : ℂ) := by
    dsimp [cte_char_A7]; rw [finOfPerm7_one, hA0]; simp [ZBeta7.toC]
  have h1S1 : cte_char_S7 iS1 1 = (deg : ℂ) := by
    dsimp [cte_char_S7]; rw [finOfPerm7_one, hS10]; simp
  have h1S2 : cte_char_S7 iS2 1 = (deg : ℂ) := by
    dsimp [cte_char_S7]; rw [finOfPerm7_one, hS20]; simp
  have hC := congrArg (Int.cast : ℤ → ℂ) (hcheck k)
  push_cast at hC
  have htop : perm7OfFin k ∈ canonS7 := Subgroup.mem_top _
  unfold normChar5040
  rw [dif_pos htop, dif_pos htop, h1A, h1S1, h1S2]
  dsimp only [cte_char_A7, cte_char_S7]
  rw [finOfPerm7_perm7OfFin]
  by_cases hm : perm7OfFin k ∈ canonA7
  · have hin : cte_inH_A7 k = true := (cte_mem_A7_iff k).mp hm
    rw [dif_pos hm]
    rw [if_pos hin] at hC
    have hval : ZHeegner7.toC (cte_tbl_A7 iA (cte_cl_A7 (cte_pos_A7 k))) =
        ((cte_tbl_A7 iA (cte_cl_A7 (cte_pos_A7 k))).a : ℂ) := by
      simp [ZBeta7.toC, hb0]
    rw [hval]
    apply mul_left_cancel₀ hd_ne
    calc (deg : ℂ) * ((2 : ℂ) * ((deg : ℂ)⁻¹ * ((cte_tbl_A7 iA (cte_cl_A7 (cte_pos_A7 k))).a : ℂ)))
        = (2 : ℂ) * ((cte_tbl_A7 iA (cte_cl_A7 (cte_pos_A7 k))).a : ℂ) := by field_simp [hd_ne]
      _ = (cte_tbl_S7 iS1 (cte_cl_S7 (cte_pos_S7 k)) : ℂ) +
          (cte_tbl_S7 iS2 (cte_cl_S7 (cte_pos_S7 k)) : ℂ) := hC
      _ = (deg : ℂ) * ((deg : ℂ)⁻¹ * (cte_tbl_S7 iS1 (cte_cl_S7 (cte_pos_S7 k)) : ℂ) +
          (deg : ℂ)⁻¹ * (cte_tbl_S7 iS2 (cte_cl_S7 (cte_pos_S7 k)) : ℂ)) := by field_simp [hd_ne]
  · have hnot : cte_inH_A7 k ≠ true := fun ht => hm ((cte_mem_A7_iff k).mpr ht)
    rw [dif_neg hm, mul_zero]
    rw [if_neg hnot] at hC
    simp only [mul_zero] at hC
    apply mul_left_cancel₀ hd_ne
    rw [mul_zero]
    calc (0 : ℂ)
        = (cte_tbl_S7 iS1 (cte_cl_S7 (cte_pos_S7 k)) : ℂ) +
          (cte_tbl_S7 iS2 (cte_cl_S7 (cte_pos_S7 k)) : ℂ) := hC
      _ = (deg : ℂ) * ((deg : ℂ)⁻¹ * (cte_tbl_S7 iS1 (cte_cl_S7 (cte_pos_S7 k)) : ℂ) +
          (deg : ℂ)⁻¹ * (cte_tbl_S7 iS2 (cte_cl_S7 (cte_pos_S7 k)) : ℂ)) := by field_simp [hd_ne]

private lemma dominance_A7_00 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨0, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨0, by decide⟩) (cte_char_S7 ⟨14, by decide⟩)
    (fun _ hB => dominance_S7_00 hB) (fun _ hB => dominance_S7_14 hB)
    (a7_downward_bridge ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨14, by decide⟩ 1 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

private lemma dominance_A7_01 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨1, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨1, by decide⟩) (cte_char_S7 ⟨13, by decide⟩)
    (fun _ hB => dominance_S7_01 hB) (fun _ hB => dominance_S7_13 hB)
    (a7_downward_bridge ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨13, by decide⟩ 6 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

private lemma dominance_A7_02 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨2, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨2, by decide⟩) (cte_char_S7 ⟨12, by decide⟩)
    (fun _ hB => dominance_S7_02 hB) (fun _ hB => dominance_S7_12 hB)
    (a7_downward_bridge ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨12, by decide⟩ 14 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

private lemma dominance_A7_03 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨3, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨3, by decide⟩) (cte_char_S7 ⟨10, by decide⟩)
    (fun _ hB => dominance_S7_03 hB) (fun _ hB => dominance_S7_10 hB)
    (a7_downward_bridge ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨10, by decide⟩ 15 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

private lemma dominance_A7_04 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨4, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨4, by decide⟩) (cte_char_S7 ⟨11, by decide⟩)
    (fun _ hB => dominance_S7_04 hB) (fun _ hB => dominance_S7_11 hB)
    (a7_downward_bridge ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨11, by decide⟩ 14 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

private lemma dominance_A7_05 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨5, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨5, by decide⟩) (cte_char_S7 ⟨9, by decide⟩)
    (fun _ hB => dominance_S7_05 hB) (fun _ hB => dominance_S7_09 hB)
    (a7_downward_bridge ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨9, by decide⟩ 35 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

private lemma dominance_A7_07 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨7, by decide⟩) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 9,
      ZHeegner7.conj (cte_tbl_A7 ⟨6, by decide⟩ m) = cte_tbl_A7 ⟨7, by decide⟩ m := by decide
  have hstar := dominance_of_star_char7 (cte_char_A7 ⟨6, by decide⟩)
    (fun _ hB => dominance_A7_split hB) hA
  exact dominance_of_eq_char_H7 (fun g => by
    dsimp only [cte_char_A7]; rw [← ZBeta7.toC_conj]; exact congrArg ZBeta7.toC (hdec _)) hstar

private lemma dominance_A7_08 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨8, by decide⟩) A).re ≤ A.permanent.re :=
  dominance_of_downward_2_7 _ (cte_char_S7 ⟨7, by decide⟩) (cte_char_S7 ⟨8, by decide⟩)
    (fun _ hB => dominance_S7_07 hB) (fun _ hB => dominance_S7_08 hB)
    (a7_downward_bridge ⟨8, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ 21 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by apply forall_fin5040; decide +kernel)) hA

theorem dominance_canonA7_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonA7 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_canonA7 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dominance_A7_00 hA
  · exact dominance_A7_01 hA
  · exact dominance_A7_02 hA
  · exact dominance_A7_03 hA
  · exact dominance_A7_04 hA
  · exact dominance_A7_05 hA
  · exact dominance_A7_split hA
  · exact dominance_A7_07 hA
  · exact dominance_A7_08 hA

/-! ## 4. `canonPSL27` (All 6 Irreducible Characters) -/

private lemma dominance_PSL27_3b {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonPSL27 (cte_char_PSL27 ⟨2, by decide⟩) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 6,
      ZHeegner7.conj (cte_tbl_PSL27 ⟨1, by decide⟩ m) = cte_tbl_PSL27 ⟨2, by decide⟩ m := by decide
  have hstar := dominance_of_star_char7 (cte_char_PSL27 ⟨1, by decide⟩)
    (fun _ hB => dominance_PSL27_3a hB) hA
  exact dominance_of_eq_char_H7 (fun g => by
    dsimp only [cte_char_PSL27]; rw [← ZBeta7.toC_conj]; exact congrArg ZBeta7.toC (hdec _)) hstar

theorem dominance_canonPSL27_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonPSL27 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonPSL27 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_canonPSL27 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dominance_PSL27_triv hA
  · exact dominance_PSL27_3a hA
  · exact dominance_PSL27_3b hA
  · exact dominance_PSL27_6 hA
  · exact dominance_PSL27_7 hA
  · exact dominance_PSL27_8 hA

/-! ## 5. `canonAGL17` (All 7 Irreducible Characters) -/

private lemma dominance_AGL17_lin4 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonAGL17 (cte_char_AGL17 ⟨4, by decide⟩) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 7,
      ZOmega.conj (cte_tbl_AGL17 ⟨2, by decide⟩ m) = cte_tbl_AGL17 ⟨4, by decide⟩ m := by decide
  have hstar := dominance_of_star_char7 (cte_char_AGL17 ⟨2, by decide⟩)
    (fun _ hB => dominance_AGL17_lin2 hB) hA
  exact dominance_of_eq_char_H7 (fun g => by
    dsimp only [cte_char_AGL17]; rw [← ZOmega.toC_conj, hdec]) hstar

private lemma dominance_AGL17_lin5 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonAGL17 (cte_char_AGL17 ⟨5, by decide⟩) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 7,
      ZOmega.conj (cte_tbl_AGL17 ⟨1, by decide⟩ m) = cte_tbl_AGL17 ⟨5, by decide⟩ m := by decide
  have hstar := dominance_of_star_char7 (cte_char_AGL17 ⟨1, by decide⟩)
    (fun _ hB => dominance_AGL17_lin1 hB) hA
  exact dominance_of_eq_char_H7 (fun g => by
    dsimp only [cte_char_AGL17]; rw [← ZOmega.toC_conj, hdec]) hstar

theorem dominance_canonAGL17_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonAGL17 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonAGL17 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_canonAGL17 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dominance_AGL17_lin0 hA
  · exact dominance_AGL17_lin1 hA
  · exact dominance_AGL17_lin2 hA
  · exact dominance_AGL17_lin3 hA
  · exact dominance_AGL17_lin4 hA
  · exact dominance_AGL17_lin5 hA
  · exact dominance_canonAGL17_ind1 hA

/-! ## 6. `canonF21` (All 5 Irreducible Characters) -/

private lemma dominance_canonF21_ind2 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 (cte_char_F21 ⟨4, by decide⟩) A).re ≤ A.permanent.re := by
  have hdec : ∀ m : Fin 5,
      ZOHeegner7.conj (cte_tbl_F21 ⟨3, by decide⟩ m) = cte_tbl_F21 ⟨4, by decide⟩ m := by decide
  have hstar := dominance_of_star_char7 (cte_char_F21 ⟨3, by decide⟩)
    (fun _ hB => dominance_canonF21_ind1 hB) hA
  exact dominance_of_eq_char_H7 (fun g => by
    dsimp only [cte_char_F21]; rw [← ZOHeegner7.toC_conj, hdec]) hstar

theorem dominance_canonF21_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonF21 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨i₀, hi₀⟩ := char_complete_canonF21 ρ
  rw [hi₀ A]
  fin_cases i₀
  · exact dominance_canonF21_lin0 (fun _ hB => dominance_AGL17_lin0 hB)
      (fun _ hB => dominance_AGL17_lin3 hB) hA
  · exact dominance_canonF21_lin1 (fun _ hB => dominance_AGL17_lin1 hB)
      (fun _ hB => dominance_AGL17_lin4 hB) hA
  · exact dominance_canonF21_lin2 (fun _ hB => dominance_AGL17_lin2 hB)
      (fun _ hB => dominance_AGL17_lin5 hB) hA
  · exact dominance_canonF21_ind1 hA
  · exact dominance_canonF21_ind2 hA

/-! ## 7. `canonD7` (All 5 Irreducible Characters) -/

open scoped Classical in
theorem dominance_canonD7_triv {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD7 (fun _ => (1 : ℂ)) A).re ≤ A.permanent.re := by
  have hring : ∀ k : Fin 5040,
      ZOmega.smulInt 3 (if k.1 ∈ d7IdxsList then ⟨1, 0⟩ else ZOmega.zero) =
      ZOmega.add
        (ZOmega.add
          (if cte_inH_AGL17 k then cte_tbl_AGL17 ⟨0, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 k)) else ZOmega.zero)
          (if cte_inH_AGL17 k then cte_tbl_AGL17 ⟨2, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 k)) else ZOmega.zero))
        (if cte_inH_AGL17 k then cte_tbl_AGL17 ⟨4, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 k)) else ZOmega.zero) := by
    apply forall_fin5040; decide +kernel
  refine dominance_of_downward_3_7 (fun _ => (1 : ℂ))
    (cte_char_AGL17 ⟨0, by decide⟩) (cte_char_AGL17 ⟨2, by decide⟩) (cte_char_AGL17 ⟨4, by decide⟩)
    (fun _ hB => dominance_AGL17_lin0 hB)
    (fun _ hB => dominance_AGL17_lin2 hB)
    (fun _ hB => dominance_AGL17_lin4 hB)
    (fun k => ?_) hA
  have h0 : cte_tbl_AGL17 ⟨0, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨1, 0⟩ := by decide
  have h2 : cte_tbl_AGL17 ⟨2, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨1, 0⟩ := by decide
  have h4 : cte_tbl_AGL17 ⟨4, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨1, 0⟩ := by decide
  have hC := congrArg ZOmega.toC (hring k)
  rw [ZOmega.toC_smulInt, ZOmega.toC_add, ZOmega.toC_add] at hC
  simp only [apply_ite ZOmega.toC, ZOmega.toC_zero,
    show ZOmega.toC ⟨1, 0⟩ = 1 from by simp [ZOmega.toC]] at hC
  have hD : (if perm7OfFin k ∈ canonD7 then (1 : ℂ) else 0) =
      (if k.1 ∈ d7IdxsList then (1 : ℂ) else 0) := by
    by_cases hm : perm7OfFin k ∈ canonD7
    · rw [if_pos hm, if_pos ((d7_mem_iff_list k).mp hm)]
    · rw [if_neg hm, if_neg (fun ht => hm ((d7_mem_iff_list k).mpr ht))]
  have hG : ∀ i : Fin 7,
      (if perm7OfFin k ∈ canonAGL17 then ZOmega.toC (cte_tbl_AGL17 i (cte_cl_AGL17 (cte_pos_AGL17 k))) else 0) =
      (if cte_inH_AGL17 k = true then ZOmega.toC (cte_tbl_AGL17 i (cte_cl_AGL17 (cte_pos_AGL17 k))) else 0) := by
    intro i
    by_cases hm : perm7OfFin k ∈ canonAGL17
    · rw [if_pos hm, if_pos ((cte_mem_AGL17_iff k).mp hm)]
    · rw [if_neg hm, if_neg (fun ht => hm ((cte_mem_AGL17_iff k).mpr ht))]
  unfold normChar5040 cte_char_AGL17
  simp only [OneMemClass.coe_one, finOfPerm7_one, finOfPerm7_perm7OfFin, h0, h2, h4,
    show ZOmega.toC ⟨1, 0⟩ = 1 from by simp [ZOmega.toC],
    inv_one, one_mul, dite_eq_ite]
  rw [hD, hG ⟨0, by decide⟩, hG ⟨2, by decide⟩, hG ⟨4, by decide⟩]
  simpa using hC

theorem dominance_canonD7_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonD7 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD7 ρ.character A).re ≤ A.permanent.re :=
  dominance_canonD7_elem ρ (fun _ hB => dominance_canonD7_triv hB) hA

/-! ## 8. Complete Order-7 Theorem (All 96 Conjugacy Classes, 11,300 Subgroups) -/

/-- **Complete Order-7 Permanental Dominance Theorem (All 96 Conjugacy Classes):**
For EVERY subgroup `H : Subgroup (Equiv.Perm (Fin 7))`, EVERY finite-dimensional irreducible
complex representation `ρ : Representation ℂ H V`, and EVERY `7 × 7` Hermitian PSD complex
matrix `A`, `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. -/
theorem order7_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 7)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  classical
  by_cases htrans : MulAction.IsPretransitive H (Fin 7)
  · obtain ⟨i, π, hπ⟩ := transitive_subgroup_S7_classify H htrans
    refine dominance_of_conjSubgroup π H ?_ ρ hA
    rw [hπ]
    fin_cases i
    · intro ρ' hρ' B hB; exact @dominance_canonC7_all _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonD7_all _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonF21_all _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonAGL17_all _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonPSL27_all _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonA7_all _ _ _ _ ρ' hρ' B hB
    · intro ρ' hρ' B hB; exact @dominance_canonS7_all _ _ _ _ ρ' hρ' B hB
  · exact order7_intransitive_dominance H htrans ρ hA

end LiebOrder7
