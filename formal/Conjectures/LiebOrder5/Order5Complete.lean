import Conjectures.LiebOrder5.Order4Complete
import Conjectures.LiebOrder5.CertsS5
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Complete Order-5 Subgroup Permanental Dominance (`order5_all_subgroups`)

This file proves Lieb's General Subgroup Permanental Dominance Conjecture unconditionally for
ALL subgroups `H ≤ S_5`:
1. Universal bridge from all 11 `CertsS5` master certificates (`S_5`, `F_20`, `A_5`, `C_5`).
2. Complete representation-theoretic dominance for all 5 transitive subgroups of `S_5`:
   - `canonF20` (order 20: 4 linear + 4D irrep),
   - `canonC5` (order 5: 5 linear irreps via `C5_chi1` + `F_20`-conjugation + `F_20`-average),
   - `canonD5` (order 10: 2 linear via `F_20`-averages + two 2D via `C_5`-averages),
   - `⊤` (`S_5`, order 120: all 7 irreps via `stdRep`, `sylow5ActionHom`, `alt2Std4Hom` + `CertsS5`),
   - `alternatingGroup (Fin 5)` (`A_5`, order 60: 3 restricted `S_5`-averages + two 3D irreps `φ_±`
     constructed algebraically inside `Alt^2(std4)` via the central class-sum idempotent `P_±`).
3. Complete `S_5` subgroup lattice classification (fixed point → `order4_all_subgroups`;
   intransitive → `S_2 × H_3` or `S_3^diag`; transitive → Cauchy 5-cycle + `F_20` normalizer +
   Sylow-5 + `alternatingGroup.isSimpleGroup_five`).

Zero `sorry`, zero `native_decide`, zero external axioms.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv Finset

namespace LiebOrder5

/-! ## 1. Universal Order-5 Certificate Bridge -/

/-- Universal bridge converting any `CertsS5` nonnegative linear form over `Fin 120 → ℂ`
into permanental dominance `(d_chi_H H χ A).re ≤ A.permanent.re`. -/
lemma dominance_of_cert5_C (H : Subgroup (Equiv.Perm (Fin 5))) (χ : H → ℂ)
    (target : Fin 120 → ℂ) (scale : ℕ) (hscale : 0 < scale)
    (hmatch : ∀ k : Fin 120, target k = (scale : ℂ) *
      (1 - if h : perm5OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm5OfFin k, h⟩ else 0))
    {A : Matrix (Fin 5) (Fin 5) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 120, target k * permProd A (perm5OfFin k)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have hsum :
      ∑ k : Fin 120, target k * permProd A (perm5OfFin k) =
        (scale : ℂ) * (A.permanent - d_chi_H H χ A) := by
    simp_rw [hmatch, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm5Equiv _ _ (fun _ => rfl)]
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    congr 1
    unfold d_chi_H
    rw [Finset.mul_sum]
    have hs :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ H),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ =
        ∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [Finset.sum_filter] at hs
    have hrhs : ∑ σ : Equiv.Perm (Fin 5),
        (if σ ∈ H then (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ else 0) =
        ∑ σ : Equiv.Perm (Fin 5),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ H <;> simp [h]
    rw [hrhs] at hs
    have hperm : ∑ k : Fin 120,
        (if h : perm5OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm5OfFin k, h⟩ else 0) *
          permProd A (perm5OfFin k) =
        ∑ σ : Equiv.Perm (Fin 5),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ :=
      Fintype.sum_equiv perm5Equiv _ _ (fun _ => rfl)
    rw [hperm, hs]
    exact fintype_sum_congr_inst fun σ => by simp only [dif_pos σ.2]; ring
  rw [hsum] at hcert
  have hre : ((scale : ℂ) * (A.permanent - d_chi_H H χ A)).re =
      (scale : ℝ) * (A.permanent.re - (d_chi_H H χ A).re) := by
    have : (scale : ℂ) = ((scale : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.re_ofReal_mul, Complex.sub_re]
  rw [hre] at hcert
  have hpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hnn := nonneg_of_mul_nonneg_right hcert hpos
  linarith

/-! ## 2. Canonical `C_5`, `D_5`, and `F_20` Subgroups & Complete Dominance -/

/-- Canonical `C_5 = ⟨(1, 2, 3, 4, 0)⟩ ≤ S_5` matching `grpC5_list`. -/
def canonC5 : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ | σ ∈ grpC5_list}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ i j : Fin 5, grpC5_elem i * grpC5_elem j ∈ grpC5_list := by decide
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hdec i j
  inv_mem' {a} ha := by
    have hdec : ∀ i : Fin 5, (grpC5_elem i)⁻¹ ∈ grpC5_list := by decide
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hdec i

private def c5Elem (i : Fin 5) : canonC5 := ⟨grpC5_elem i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

private def c5Idx (g : canonC5) : Fin 5 :=
  match (finOfPerm5 g.1).1 with
  | 0 => 0 | 33 => 1 | 64 => 2 | 90 => 3 | _ => 4

private lemma c5Idx_left : ∀ i : Fin 5, c5Idx (c5Elem i) = i := by decide

private lemma c5Idx_right (g : canonC5) : c5Elem (c5Idx g) = g := by
  have hdec : ∀ i : Fin 5, (c5Elem (c5Idx (c5Elem i))).1 = grpC5_elem i := by decide
  rcases List.mem_map.mp g.2 with ⟨i, _, hi⟩
  apply Subtype.ext
  have hg : g = c5Elem i := Subtype.ext hi.symm
  rw [hg]
  exact hdec i

private def c5Equiv : Fin 5 ≃ canonC5 := ⟨c5Elem, c5Idx, c5Idx_left, c5Idx_right⟩

private lemma card_canonC5 : Fintype.card canonC5 = 5 := by
  rw [← Fintype.card_congr c5Equiv]; simp

/-- Canonical `F_20 = AGL(1, 5) ≤ S_5` matching `grpF20_list`. -/
def canonF20 : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ | σ ∈ grpF20_list}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ i j : Fin 20, grpF20_elem i * grpF20_elem j ∈ grpF20_list := by decide
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hdec i j
  inv_mem' {a} ha := by
    have hdec : ∀ i : Fin 20, (grpF20_elem i)⁻¹ ∈ grpF20_list := by decide
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hdec i

private def f20Elem (i : Fin 20) : canonF20 :=
  ⟨grpF20_elem i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

private def f20Idx (g : canonF20) : Fin 20 :=
  match (finOfPerm5 g.1).1 with
  | 0 => 0 | 10 => 1 | 23 => 2 | 13 => 3
  | 33 => 4 | 36 => 5 | 29 => 6 | 44 => 7
  | 64 => 8 | 69 => 9 | 55 => 10 | 50 => 11
  | 90 => 12 | 75 => 13 | 86 => 14 | 83 => 15
  | 96 => 16 | 106 => 17 | 119 => 18 | _ => 19

private lemma f20Idx_left : ∀ i : Fin 20, f20Idx (f20Elem i) = i := by decide

private lemma f20Idx_right (g : canonF20) : f20Elem (f20Idx g) = g := by
  have hdec : ∀ i : Fin 20, (f20Elem (f20Idx (f20Elem i))).1 = grpF20_elem i := by decide
  rcases List.mem_map.mp g.2 with ⟨i, _, hi⟩
  apply Subtype.ext
  have hg : g = f20Elem i := Subtype.ext hi.symm
  rw [hg]
  exact hdec i

private def f20Equiv : Fin 20 ≃ canonF20 := ⟨f20Elem, f20Idx, f20Idx_left, f20Idx_right⟩

private lemma card_canonF20 : Fintype.card canonF20 = 20 := by
  rw [← Fintype.card_congr f20Equiv]; simp

/-- Linear character `ε_m : canonF20 →* ℂ` (`s ↦ i^{m s}`) for `m : Fin 4`. -/
private def f20LinHom (m : Fin 4) : canonF20 →* ℂ where
  toFun g := Complex.I ^ (m.1 * ((f20Idx g).1 % 4))
  map_one' := by
    have h1 : f20Idx 1 = 0 := by decide
    simp [h1]
  map_mul' a b := by
    have hdec : ∀ i j : Fin 20,
        ((f20Idx (f20Elem i * f20Elem j)).1 % 4) = ((i.1 % 4) + (j.1 % 4)) % 4 := by decide
    have h := hdec (f20Idx a) (f20Idx b)
    rw [f20Idx_right a, f20Idx_right b] at h
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    have hpow4 : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hI4, one_pow, one_mul]
    rw [h, ← pow_add, ← mul_add]
    have hmod : (m.1 * ((f20Idx a).1 % 4 + (f20Idx b).1 % 4)) % 4 =
        (m.1 * (((f20Idx a).1 % 4 + (f20Idx b).1 % 4) % 4)) % 4 := by
      simp [Nat.mul_mod]
    rw [hpow4 (m.1 * (((f20Idx a).1 % 4 + (f20Idx b).1 % 4) % 4)), ← hmod, ← hpow4]

/-- Direct dominance for `ε_1` of `canonF20` (non-recursive helper for `m = 1` and `m = 3`). -/
private lemma f20_eps1_dominance {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF20 (f20LinHom 1) A).re ≤ A.permanent.re := by
  have h1 : f20LinHom 1 1 = 1 := map_one _
  refine dominance_of_cert5_C canonF20 (f20LinHom 1)
    (fun k => (cert_f20_eps1_target k).toC) cert_f20_eps1_scale (by decide) ?_ (cert_f20_eps1_nonneg hA)
  intro k
  have hd : ∀ k : Fin 120, cert_f20_eps1_target k =
      if h : perm5OfFin k ∈ grpF20_list then
        let s := (f20Idx ⟨perm5OfFin k, h⟩).1 % 4
        let v : ZGauss := match s with | 0 => ⟨0, 0⟩ | 1 => ⟨1, -1⟩ | 2 => ⟨2, 0⟩ | _ => ⟨1, 1⟩
        ZGauss.smulInt (cert_f20_eps1_scale : ℤ) v
      else ⟨cert_f20_eps1_scale, 0⟩ := forall_fin120 (by decide)
  rw [hd k]
  by_cases hm : perm5OfFin k ∈ canonF20
  · have hml : perm5OfFin k ∈ grpF20_list := hm
    rw [dif_pos hm, dif_pos hml, h1, inv_one, one_mul, ZGauss.toC_smulInt]
    simp only [Int.cast_natCast, f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, Fin.val_one, one_mul]
    congr 1
    have hlt : (f20Idx ⟨perm5OfFin k, hm⟩).1 % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : (f20Idx ⟨perm5OfFin k, hm⟩).1 % 4 <;>
      simp [ZGauss.toC, pow_succ] <;> ring
  · have hml : perm5OfFin k ∉ grpF20_list := hm
    rw [dif_neg hm, dif_neg hml]; simp [ZGauss.toC]

/-- Direct dominance for the 4 linear characters `ε_0, ε_1, ε_2, ε_3` of `canonF20`. -/
private lemma f20_lin_dominance (m : Fin 4) {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF20 (f20LinHom m) A).re ≤ A.permanent.re := by
  fin_cases m
  · refine dominance_of_cert5_C canonF20 (f20LinHom 0)
      (fun k => (cert_f20_eps0_target k : ℂ)) cert_f20_eps0_scale (by decide) ?_ (cert_f20_eps0_nonneg hA)
    intro k
    have hd : ∀ k : Fin 120, cert_f20_eps0_target k = (cert_f20_eps0_scale : ℤ) *
        (if perm5OfFin k ∈ grpF20_list then 0 else 1) := forall_fin120 (by decide)
    rw [hd k]; by_cases hm : perm5OfFin k ∈ canonF20
    · have hml : perm5OfFin k ∈ grpF20_list := hm
      rw [dif_pos hm, if_pos hml]; simp [f20LinHom]
    · have hml : perm5OfFin k ∉ grpF20_list := hm
      rw [dif_neg hm, if_neg hml]; simp
  · exact f20_eps1_dominance hA
  · refine dominance_of_cert5_C canonF20 (f20LinHom 2)
      (fun k => (cert_f20_eps2_target k : ℂ)) cert_f20_eps2_scale (by decide) ?_ (cert_f20_eps2_nonneg hA)
    intro k
    have hd : ∀ k : Fin 120, cert_f20_eps2_target k = (cert_f20_eps2_scale : ℤ) *
        (if h : perm5OfFin k ∈ grpF20_list then
          if (f20Idx ⟨perm5OfFin k, h⟩).1 % 2 = 0 then 0 else 2
        else 1) := forall_fin120 (by decide)
    rw [hd k]
    by_cases hm : perm5OfFin k ∈ canonF20
    · have hml : perm5OfFin k ∈ grpF20_list := hm
      rw [dif_pos hm, dif_pos hml, map_one, inv_one, one_mul]
      simp only [Int.cast_mul, Int.cast_natCast, f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1
      have hlt : (f20Idx ⟨perm5OfFin k, hm⟩).1 % 4 < 4 := Nat.mod_lt _ (by decide)
      have h2eq : (f20Idx ⟨perm5OfFin k, hm⟩).1 % 2 = ((f20Idx ⟨perm5OfFin k, hm⟩).1 % 4) % 2 := by omega
      rw [h2eq]
      interval_cases h : (f20Idx ⟨perm5OfFin k, hm⟩).1 % 4 <;>
        simp [pow_succ] <;> norm_num
    · have hml : perm5OfFin k ∉ grpF20_list := hm
      rw [dif_neg hm, dif_neg hml]; simp
  · -- `ε_3(g) = ε_1(g⁻¹)` => transpose of `ε_1`!
    change (d_chi_H canonF20 (f20LinHom 3) A).re ≤ A.permanent.re
    have hinv : (f20LinHom 3 : canonF20 → ℂ) = fun g => f20LinHom 1 g⁻¹ := by
      funext g
      have hdec : ∀ i : Fin 20, ((f20Idx (f20Elem i)⁻¹).1 % 4) = (4 - (i.1 % 4)) % 4 := by decide
      have h := hdec (f20Idx g); rw [f20Idx_right g] at h
      simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, h]
      have hlt : (f20Idx g).1 % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases hmod : (f20Idx g).1 % 4 <;>
        (simp [pow_succ]; try ring)
    rw [hinv, d_chi_H_transpose, ← Matrix.permanent_transpose A]
    exact f20_eps1_dominance hA.transpose

/-- Linear character `χ_m : canonC5 →* ℂ` (`c^r ↦ ζ_5^{m r}`) for `m : Fin 5`. -/
private noncomputable def c5LinHom (m : Fin 5) : canonC5 →* ℂ where
  toFun g := zeta5 ^ (m.1 * (c5Idx g).1)
  map_one' := by
    have h1 : c5Idx 1 = 0 := by decide
    simp [h1]
  map_mul' a b := by
    have hdec : ∀ i j : Fin 5, (c5Idx (c5Elem i * c5Elem j)).1 = (i.1 + j.1) % 5 := by decide
    have h := hdec (c5Idx a) (c5Idx b)
    rw [c5Idx_right a, c5Idx_right b] at h
    have hpow5 : ∀ n : ℕ, zeta5 ^ n = zeta5 ^ (n % 5) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
    rw [h, ← pow_add, ← mul_add]
    have hmod : (m.1 * ((c5Idx a).1 + (c5Idx b).1)) % 5 =
        (m.1 * (((c5Idx a).1 + (c5Idx b).1) % 5)) % 5 := by simp [Nat.mul_mod]
    rw [hpow5 (m.1 * (((c5Idx a).1 + (c5Idx b).1) % 5)), ← hmod, ← hpow5]

/-- Direct dominance for `χ_1` of `canonC5` from `cert_c5_chi1_nonneg`. -/
private lemma c5_chi1_dominance {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC5 (c5LinHom 1) A).re ≤ A.permanent.re := by
  refine dominance_of_cert5_C canonC5 (c5LinHom 1)
    (fun k => (cert_c5_chi1_target k).toC) cert_c5_chi1_scale (by decide) ?_ (cert_c5_chi1_nonneg hA)
  intro k
  have hd : ∀ k : Fin 120, cert_c5_chi1_target k =
      if h : perm5OfFin k ∈ grpC5_list then
        let r := (c5Idx ⟨perm5OfFin k, h⟩).1
        let v : ZZeta5 := match r with
          | 0 => ⟨0, 0, 0, 0⟩ | 1 => ⟨1, -1, 0, 0⟩ | 2 => ⟨1, 0, -1, 0⟩
          | 3 => ⟨1, 0, 0, -1⟩ | _ => ⟨2, 1, 1, 1⟩
        ZZeta5.smulInt (cert_c5_chi1_scale : ℤ) v
      else ⟨cert_c5_chi1_scale, 0, 0, 0⟩ := forall_fin120 (by decide)
  rw [hd k]
  by_cases hm : perm5OfFin k ∈ canonC5
  · have hml : perm5OfFin k ∈ grpC5_list := hm
    rw [dif_pos hm, dif_pos hml, map_one, inv_one, one_mul, ZZeta5.toC_smulInt]
    simp only [Int.cast_natCast, c5LinHom, MonoidHom.coe_mk, OneHom.coe_mk, Fin.val_one, one_mul]
    congr 1
    have hlt : (c5Idx ⟨perm5OfFin k, hm⟩).1 < 5 := (c5Idx ⟨perm5OfFin k, hm⟩).2
    interval_cases h : (c5Idx ⟨perm5OfFin k, hm⟩).1 <;>
      (simp [ZZeta5.toC, zeta5_pow_four]; try ring)
  · have hml : perm5OfFin k ∉ grpC5_list := hm
    rw [dif_neg hm, dif_neg hml]; simp [ZZeta5.toC]

/-- Direct dominance for ALL 5 linear characters `χ_0, χ_1, χ_2, χ_3, χ_4` of `canonC5`. -/
private lemma c5_lin_dominance (m : Fin 5) {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC5 (c5LinHom m) A).re ≤ A.permanent.re := by
  -- Helper: conjugation by `g ∈ F_20` fixing `C_5` shifts `χ_1` to `χ_2, χ_3, χ_4`
  have hconj_c5 : ∀ (π : Equiv.Perm (Fin 5)) (m' : Fin 5)
      (hnorm : ∀ i : Fin 5, π⁻¹ * grpC5_elem i * π ∈ grpC5_list),
      (∀ i : Fin 5, (c5Idx ⟨π⁻¹ * grpC5_elem i * π, hnorm i⟩).1 = (m'.1 * i.1) % 5) →
      d_chi_H canonC5 (c5LinHom m') A = d_chi_H canonC5 (c5LinHom 1) (A.submatrix π π) := by
    intro π m' hnorm hidx
    have hconj_eq : conjSubgroup π canonC5 = canonC5 := by
      ext σ
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have hdec : ∀ i : Fin 5, π * grpC5_elem i * π⁻¹ ∈ grpC5_list := by
          intro i
          -- `π⁻¹ * _ * π` is a bijection on the 5-element set `grpC5_list`
          have hinj : Function.Injective (fun j : Fin 5 => c5Idx ⟨π⁻¹ * grpC5_elem j * π, hnorm j⟩) := by
            intro a b hab
            have h1 := congr_arg c5Elem hab
            rw [c5Idx_right, c5Idx_right] at h1
            have h2 : grpC5_elem a = grpC5_elem b := by
              have hval : π⁻¹ * grpC5_elem a * π = π⁻¹ * grpC5_elem b * π := congr_arg Subtype.val h1
              exact mul_left_cancel (mul_right_cancel hval)
            have h3 : c5Elem a = c5Elem b := Subtype.ext h2
            exact c5Equiv.injective h3
          have hsurj := Finite.surjective_of_injective hinj
          rcases hsurj i with ⟨j, hj⟩
          have h1 := congr_arg c5Elem hj
          rw [c5Idx_right] at h1
          have hval : π⁻¹ * grpC5_elem j * π = grpC5_elem i := congr_arg Subtype.val h1
          have hinv : π * grpC5_elem i * π⁻¹ = grpC5_elem j := by rw [← hval]; group
          rw [hinv]; exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        rcases List.mem_map.mp hτ with ⟨i, _, rfl⟩
        exact hdec i
      · intro hσ
        rcases List.mem_map.mp hσ with ⟨i, _, rfl⟩
        exact ⟨π⁻¹ * grpC5_elem i * π, hnorm i, by simp; group⟩
    have hmain := d_chi_H_conj π canonC5 (c5LinHom 1) A
    rw [← hmain]
    unfold d_chi_H
    simp only [map_one, inv_one, one_mul]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun σ => by rw [hconj_eq]) _ _ fun g => ?_
    congr 1
    have hsymm_val : ((conjSubgroupEquiv π canonC5).symm ⟨g.1, hconj_eq.symm ▸ g.2⟩).1 = π⁻¹ * g.1 * π := rfl
    have hpow5 : ∀ n : ℕ, zeta5 ^ n = zeta5 ^ (n % 5) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
    simp only [c5LinHom, MonoidHom.coe_mk, OneHom.coe_mk, Fin.val_one, one_mul]
    have hidx_g : (c5Idx ((conjSubgroupEquiv π canonC5).symm ⟨g.1, hconj_eq.symm ▸ g.2⟩)).1 =
        (m'.1 * (c5Idx g).1) % 5 := by
      have hg := c5Idx_right g
      have hsub : (conjSubgroupEquiv π canonC5).symm ⟨g.1, hconj_eq.symm ▸ g.2⟩ =
          ⟨π⁻¹ * grpC5_elem (c5Idx g) * π, hnorm (c5Idx g)⟩ := by
        apply Subtype.ext; rw [hsymm_val]; change π⁻¹ * g.1 * π = π⁻¹ * (c5Elem (c5Idx g)).1 * π
        rw [hg]
      rw [hsub]; exact hidx (c5Idx g)
    change zeta5 ^ (m'.1 * (c5Idx g).1) =
      zeta5 ^ (c5Idx ((conjSubgroupEquiv π canonC5).symm ⟨g.1, hconj_eq.symm ▸ g.2⟩)).1
    rw [hidx_g, ← hpow5]
  fin_cases m
  · -- `χ_0` (trivial on `C_5`) = `(1/4) (ε_0 + ε_1 + ε_2 + ε_3)` on `F_20`!
    change (d_chi_H canonC5 (c5LinHom 0) A).re ≤ A.permanent.re
    have h0 := f20_lin_dominance 0 hA
    have h1 := f20_lin_dominance 1 hA
    have h2 := f20_lin_dominance 2 hA
    have h3 := f20_lin_dominance 3 hA
    have havg : d_chi_H canonC5 (c5LinHom 0) A =
        (1 / 4 : ℂ) * (d_chi_H canonF20 (f20LinHom 0) A + d_chi_H canonF20 (f20LinHom 1) A +
          d_chi_H canonF20 (f20LinHom 2) A + d_chi_H canonF20 (f20LinHom 3) A) := by
      unfold d_chi_H
      simp only [map_one, inv_one, one_mul]
      rw [← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      have hterm : ∀ j : Fin 20,
          (1 / 4 : ℂ) * ((f20LinHom 0 (f20Equiv j) * permProd A (f20Equiv j).1 +
            f20LinHom 1 (f20Equiv j) * permProd A (f20Equiv j).1) +
            f20LinHom 2 (f20Equiv j) * permProd A (f20Equiv j).1 +
            f20LinHom 3 (f20Equiv j) * permProd A (f20Equiv j).1) =
          if j.1 % 4 = 0 then permProd A (f20Equiv j).1 else 0 := by
        intro j
        simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, f20Equiv, Equiv.coe_fn_mk, f20Idx_left]
        have hlt : j.1 % 4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases h : j.1 % 4 <;>
          (simp [pow_succ]; try ring)
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => ⟨4 * i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro a _ b _ hab; apply Fin.ext; have := congr_arg Fin.val hab; dsimp at this; omega
      · intro j hj
        have hmod : j.1 % 4 = 0 := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.1 / 4, by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp; omega⟩
      · intro i _
        have hmatch : ∀ i : Fin 5, grpC5_elem i = grpF20_elem ⟨4 * i.1, by omega⟩ := by decide
        simp [c5LinHom, c5Equiv, c5Elem, f20Equiv, f20Elem, hmatch i]
    rw [havg]
    have hre : ((1 / 4 : ℂ) * (d_chi_H canonF20 (f20LinHom 0) A + d_chi_H canonF20 (f20LinHom 1) A +
        d_chi_H canonF20 (f20LinHom 2) A + d_chi_H canonF20 (f20LinHom 3) A)).re =
        ((d_chi_H canonF20 (f20LinHom 0) A).re + (d_chi_H canonF20 (f20LinHom 1) A).re +
         (d_chi_H canonF20 (f20LinHom 2) A).re + (d_chi_H canonF20 (f20LinHom 3) A).re) / 4 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith
  · exact c5_chi1_dominance hA
  · -- `χ_2` via conjugation by `b³ = perm5OfFin 13`
    change (d_chi_H canonC5 (c5LinHom 2) A).re ≤ A.permanent.re
    rw [hconj_c5 (perm5OfFin 13) 2 (by decide) (by decide), ← permanent_submatrix_perm A (perm5OfFin 13)]
    exact c5_chi1_dominance (hA.submatrix (perm5OfFin 13))
  · -- `χ_3` via conjugation by `b = perm5OfFin 10`
    change (d_chi_H canonC5 (c5LinHom 3) A).re ≤ A.permanent.re
    rw [hconj_c5 (perm5OfFin 10) 3 (by decide) (by decide), ← permanent_submatrix_perm A (perm5OfFin 10)]
    exact c5_chi1_dominance (hA.submatrix (perm5OfFin 10))
  · -- `χ_4` via conjugation by `b² = perm5OfFin 23`
    change (d_chi_H canonC5 (c5LinHom 4) A).re ≤ A.permanent.re
    rw [hconj_c5 (perm5OfFin 23) 4 (by decide) (by decide), ← permanent_submatrix_perm A (perm5OfFin 23)]
    exact c5_chi1_dominance (hA.submatrix (perm5OfFin 23))

/-- Exact multiplication and list summation in `ℤ[ζ_5]` for fast `decide` orthonormality on `C_5` and `D_5`. -/
private def z5cAdd : ZZeta5 → ZZeta5 → ZZeta5
  | ⟨a, b, c, d⟩, ⟨e, f, g, h⟩ => ⟨a + e, b + f, c + g, d + h⟩

private def z5cMul : ZZeta5 → ZZeta5 → ZZeta5
  | ⟨a, b, c, d⟩, ⟨e, f, g, h⟩ =>
    let p4 := b * h + c * g + d * f
    let p5 := c * h + d * g
    let p6 := d * h
    ⟨a * e - p4 + p5, a * f + b * e - p4 + p6, a * g + b * f + c * e - p4,
     a * h + b * g + c * f + d * e - p4⟩

private def z5cSumList : List ZZeta5 → ZZeta5
  | [] => ⟨0, 0, 0, 0⟩
  | x :: xs => z5cAdd x (z5cSumList xs)

private lemma z5cAdd_toC (x y : ZZeta5) : (z5cAdd x y).toC = x.toC + y.toC := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  dsimp only [z5cAdd, ZZeta5.toC]; push_cast; ring

private lemma z5cSumList_toC (xs : List ZZeta5) :
    (z5cSumList xs).toC = (xs.map ZZeta5.toC).sum := by
  induction xs with
  | nil => simp [z5cSumList, ZZeta5.toC]
  | cons x xs ih => simp [z5cSumList, z5cAdd_toC, ih]

private lemma z5cMul_toC (x y : ZZeta5) : (z5cMul x y).toC = x.toC * y.toC := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  dsimp only [z5cMul, ZZeta5.toC]; push_cast
  linear_combination
    -((b : ℂ) * h + c * g + d * f) * zeta5_cyclotomic
    -((c : ℂ) * h + d * g) * zeta5_pow_five
    -((d : ℂ) * h) * zeta5 * zeta5_pow_five

private lemma zeta5_pow_mod (n : ℕ) : zeta5 ^ n = zeta5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

/-- Complete `canonC5` dominance for ALL irreps. -/
theorem order5_C5_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC5 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC5 ρ.character A).re ≤ A.permanent.re := by
  let ρs : (m : Fin 5) → Representation ℂ canonC5 (Fin 1 → ℂ) := fun m => rep1D (c5LinHom m)
  let chC5 : Fin 5 → Fin 5 → ZZeta5 := fun m k =>
    match (m.1 * k.1) % 5 with
    | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩
    | 3 => ⟨0, 0, 0, 1⟩ | _ => ⟨-1, -1, -1, -1⟩
  have hchC5_eq : ∀ (m k : Fin 5), (ρs m).character (c5Elem k) = (chC5 m k).toC := by
    intro m k
    simp only [ρs, rep1D_character, c5LinHom, MonoidHom.coe_mk, OneHom.coe_mk, c5Idx_left, chC5]
    rw [zeta5_pow_mod]
    have hlt : (m.1 * k.1) % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases (m.1 * k.1) % 5 <;> (simp [ZZeta5.toC, zeta5_pow_four]; try ring)
  have hortho_Z : ∀ i j : Fin 5,
      z5cSumList ((List.finRange 5).map fun k => z5cMul (chC5 i k) (chC5 j (c5Idx (c5Elem k)⁻¹))) =
        if i = j then ⟨5, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by decide
  have hortho : ∀ i j : Fin 5,
      ((Fintype.card canonC5 : ℂ)⁻¹) *
        ∑ g : canonC5, (ρs i).character g * (ρs j).character g⁻¹ = if i = j then 1 else 0 := by
    intro i j
    rw [card_canonC5, ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 5, (ρs i).character (c5Elem k) * (ρs j).character (c5Elem k)⁻¹ =
        (z5cSumList ((List.finRange 5).map fun k =>
          z5cMul (chC5 i k) (chC5 j (c5Idx (c5Elem k)⁻¹)))).toC := by
      rw [z5cSumList_toC, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, z5cMul_toC, ← hchC5_eq i k, ← hchC5_eq j, c5Idx_right]
    change (5 : ℂ)⁻¹ * ∑ k : Fin 5, (ρs i).character (c5Elem k) * (ρs j).character (c5Elem k)⁻¹ = _
    rw [hsum, hortho_Z i j]
    split_ifs <;> simp [ZZeta5.toC]
  obtain ⟨m₀, hm₀⟩ := irrep_character_mem_of_orthonormal_reps c5Idx c5Elem
    (fun g => ⟨1, by simp [c5Idx_right g]⟩) (fun _ => 1) ρs hortho ρ
  rw [hm₀]
  have hch_eq : (ρs m₀).character = c5LinHom m₀ := funext fun g => rep1D_character (c5LinHom m₀) g
  rw [hch_eq]
  exact c5_lin_dominance m₀ hA

/-- Complete `canonF20` dominance for ALL irreps (4 linear + 4D `stdRep 4|_{F_20}`). -/
theorem order5_F20_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonF20 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF20 ρ.character A).re ≤ A.permanent.re := by
  let cl : canonF20 → Fin 5 := fun g =>
    let idx := (f20Idx g).1
    if idx = 0 then 0
    else if idx % 4 = 0 then 4
    else if idx % 4 = 1 then 1
    else if idx % 4 = 2 then 2 else 3
  let rep : Fin 5 → canonF20
    | 0 => f20Elem 0 | 1 => f20Elem 1 | 2 => f20Elem 2 | 3 => f20Elem 3 | 4 => f20Elem 4
  have hconj20 : ∀ i : Fin 20, ∃ j : Fin 20,
      f20Elem j * f20Elem i * (f20Elem j)⁻¹ = rep (cl (f20Elem i)) := by decide
  have hconj : ∀ g : canonF20, ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro g; rcases hconj20 (f20Idx g) with ⟨j, hj⟩
    exact ⟨f20Elem j, by rwa [f20Idx_right g] at hj⟩
  let dims : Fin 5 → ℕ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 4
  let ρs : (i : Fin 5) → Representation ℂ canonF20 (Fin (dims i) → ℂ)
    | 0 => rep1D (f20LinHom 0)
    | 1 => rep1D (f20LinHom 1)
    | 2 => rep1D (f20LinHom 2)
    | 3 => rep1D (f20LinHom 3)
    | 4 => (stdRep 4).comp canonF20.subtype
  have hch4 : ∀ g : canonF20, (ρs 4).character g =
      if (f20Idx g).1 = 0 then 4 else if (f20Idx g).1 % 4 = 0 then -1 else 0 := by
    intro g
    change (stdRep 4).character g.1 = _
    rw [stdRep_character]
    have hdec : ∀ i : Fin 20,
        ((Finset.univ.filter fun x : Fin 5 => grpF20_elem i x = x).card : ℤ) - 1 =
          if i.1 = 0 then 4 else if i.1 % 4 = 0 then -1 else 0 := by decide
    have h := hdec (f20Idx g)
    have hcast : ((Finset.univ.filter fun x : Fin 5 => grpF20_elem (f20Idx g) x = x).card : ℂ) - 1 =
        if (f20Idx g).1 = 0 then 4 else if (f20Idx g).1 % 4 = 0 then -1 else 0 := by
      have hk := congr_arg (Int.cast : ℤ → ℂ) h
      split_ifs at hk ⊢ <;> simpa using hk
    have hval : grpF20_elem (f20Idx g) = g.1 := congr_arg Subtype.val (f20Idx_right g)
    rwa [hval] at hcast
  -- Exact character values as `ZGauss` for 1-line `decide` orthonormality!
  let chG : Fin 5 → Fin 20 → ZGauss
    | 0, _ => ⟨1, 0⟩
    | 1, i => match i.1 % 4 with | 0 => ⟨1, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨-1, 0⟩ | _ => ⟨0, -1⟩
    | 2, i => if i.1 % 2 = 0 then ⟨1, 0⟩ else ⟨-1, 0⟩
    | 3, i => match i.1 % 4 with | 0 => ⟨1, 0⟩ | 1 => ⟨0, -1⟩ | 2 => ⟨-1, 0⟩ | _ => ⟨0, 1⟩
    | 4, i => if i.1 = 0 then ⟨4, 0⟩ else if i.1 % 4 = 0 then ⟨-1, 0⟩ else ⟨0, 0⟩
  have hchG_eq : ∀ (m : Fin 5) (i : Fin 20), (ρs m).character (f20Elem i) = (chG m i).toC := by
    intro m i
    fin_cases m
    · change (rep1D (f20LinHom 0)).character (f20Elem i) = _
      rw [rep1D_character]; simp [f20LinHom, chG, ZGauss.toC]
    · change (rep1D (f20LinHom 1)).character (f20Elem i) = _
      rw [rep1D_character]
      simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, f20Idx_left, chG]
      have hlt : i.1 % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases h : i.1 % 4 <;> simp [ZGauss.toC, pow_succ]
    · change (rep1D (f20LinHom 2)).character (f20Elem i) = _
      rw [rep1D_character]
      simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, f20Idx_left, chG]
      have hlt : i.1 % 4 < 4 := Nat.mod_lt _ (by decide)
      have h2eq : i.1 % 2 = (i.1 % 4) % 2 := by omega
      rw [h2eq]
      interval_cases h : i.1 % 4 <;> (simp [ZGauss.toC, pow_succ]; try norm_num)
    · change (rep1D (f20LinHom 3)).character (f20Elem i) = _
      rw [rep1D_character]
      simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, f20Idx_left, chG]
      have hlt : i.1 % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases h : i.1 % 4 <;> (simp [ZGauss.toC, pow_succ]; try ring)
    · rw [hch4]; simp only [f20Idx_left, chG]; split_ifs <;> simp [ZGauss.toC]
  have hortho_G : ∀ a b : Fin 5,
      ZGauss.sumList ((List.finRange 20).map fun i => ZGauss.mul (chG a i) (chG b (f20Idx (f20Elem i)⁻¹))) =
        if a = b then ⟨20, 0⟩ else ⟨0, 0⟩ := by decide
  have hortho : ∀ a b : Fin 5,
      ((Fintype.card canonF20 : ℂ)⁻¹) *
        ∑ g : canonF20, (ρs a).character g * (ρs b).character g⁻¹ = if a = b then 1 else 0 := by
    intro a b
    rw [card_canonF20, ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl)]
    have hsum : ∑ i : Fin 20, (ρs a).character (f20Elem i) * (ρs b).character (f20Elem i)⁻¹ =
        (ZGauss.sumList ((List.finRange 20).map fun i =>
          ZGauss.mul (chG a i) (chG b (f20Idx (f20Elem i)⁻¹)))).toC := by
      rw [ZGauss.toC_sumList, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, ZGauss.toC_mul, ← hchG_eq a i, ← hchG_eq b, f20Idx_right]
    change (20 : ℂ)⁻¹ * ∑ i : Fin 20, (ρs a).character (f20Elem i) * (ρs b).character (f20Elem i)⁻¹ = _
    rw [hsum, hortho_G a b]
    split_ifs <;> simp [ZGauss.toC]
  obtain ⟨m₀, hm₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hm₀]
  fin_cases m₀
  · have h0 : (ρs 0).character = f20LinHom 0 := funext fun g => by
      change (rep1D (f20LinHom 0)).character g = _; rw [rep1D_character]
    rw [h0]; exact f20_lin_dominance 0 hA
  · have h1 : (ρs 1).character = f20LinHom 1 := funext fun g => by
      change (rep1D (f20LinHom 1)).character g = _; rw [rep1D_character]
    rw [h1]; exact f20_lin_dominance 1 hA
  · have h2 : (ρs 2).character = f20LinHom 2 := funext fun g => by
      change (rep1D (f20LinHom 2)).character g = _; rw [rep1D_character]
    rw [h2]; exact f20_lin_dominance 2 hA
  · have h3 : (ρs 3).character = f20LinHom 3 := funext fun g => by
      change (rep1D (f20LinHom 3)).character g = _; rw [rep1D_character]
    rw [h3]; exact f20_lin_dominance 3 hA
  · -- 4D irrep `ψ_4` = `(1/4) (χ_1 + χ_2 + χ_3 + χ_4)` on `C_5`!
    have h1 := c5_lin_dominance 1 hA
    have h2 := c5_lin_dominance 2 hA
    have h3 := c5_lin_dominance 3 hA
    have h4 := c5_lin_dominance 4 hA
    have havg : d_chi_H canonF20 (ρs 4).character A =
        (1 / 4 : ℂ) * (d_chi_H canonC5 (c5LinHom 1) A + d_chi_H canonC5 (c5LinHom 2) A +
          d_chi_H canonC5 (c5LinHom 3) A + d_chi_H canonC5 (c5LinHom 4) A) := by
      unfold d_chi_H
      have hc1 : (ρs 4).character 1 = 4 := by
        rw [hch4]
        have hf1 : f20Idx 1 = 0 := by decide
        simp [hf1]
      simp only [hc1, map_one, inv_one, one_mul]
      rw [← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hfactor : (4 : ℂ)⁻¹ = (1 / 4 : ℂ) := by ring
      rw [hfactor]; congr 1
      have hfilt : ∑ j : Fin 20, (ρs 4).character (f20Equiv j) * permProd A (f20Equiv j).1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin 20 => j.1 % 4 = 0),
            (ρs 4).character (f20Equiv j) * permProd A (f20Equiv j).1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hch4]; simp only [f20Equiv, Equiv.coe_fn_mk, f20Idx_left]
        by_cases hj : j.1 % 4 = 0
        · simp only [if_pos hj]
        · have hj0 : j.1 ≠ 0 := fun h => hj (by simp [h])
          rw [if_neg hj, if_neg hj0, if_neg hj, zero_mul]
      rw [hfilt]
      refine (Finset.sum_bij (fun i _ => ⟨4 * i.1, by omega⟩) ?_ ?_ ?_ ?_).symm
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro a _ b _ hab; apply Fin.ext; have := congr_arg Fin.val hab; dsimp at this; omega
      · intro j hj
        have hmod : j.1 % 4 = 0 := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.1 / 4, by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp; omega⟩
      · intro i _
        have hmatch : ∀ i : Fin 5, grpC5_elem i = grpF20_elem ⟨4 * i.1, by omega⟩ := by decide
        have hval : (f20Equiv ⟨4 * i.1, by omega⟩).1 = (c5Equiv i).1 := (hmatch i).symm
        rw [hval, hch4]
        simp only [f20Equiv, Equiv.coe_fn_mk, f20Idx_left, c5LinHom, MonoidHom.coe_mk,
          OneHom.coe_mk, c5Equiv, c5Idx_left]
        have hzc := zeta5_cyclotomic
        have h6 : zeta5 ^ 6 = zeta5 := by rw [zeta5_pow_mod 6]; simp
        have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [zeta5_pow_mod 8]
        have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by rw [zeta5_pow_mod 9]
        have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by rw [zeta5_pow_mod 12]
        have h16 : zeta5 ^ 16 = zeta5 := by rw [zeta5_pow_mod 16]; simp
        fin_cases i
        · simp; ring
        · simp; linear_combination (permProd A (c5Elem 1).1) * hzc
        · simp [h6, h8]; linear_combination (permProd A (c5Elem 2).1) * hzc
        · simp [h6, h9, h12]; linear_combination (permProd A (c5Elem 3).1) * hzc
        · simp [h8, h12, h16]; linear_combination (permProd A (c5Elem 4).1) * hzc
    rw [havg]
    have hre : ((1 / 4 : ℂ) * (d_chi_H canonC5 (c5LinHom 1) A + d_chi_H canonC5 (c5LinHom 2) A +
        d_chi_H canonC5 (c5LinHom 3) A + d_chi_H canonC5 (c5LinHom 4) A)).re =
        ((d_chi_H canonC5 (c5LinHom 1) A).re + (d_chi_H canonC5 (c5LinHom 2) A).re +
         (d_chi_H canonC5 (c5LinHom 3) A).re + (d_chi_H canonC5 (c5LinHom 4) A).re) / 4 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith

/-- Canonical `D_5 = ⟨c, s⟩ ≤ F_20` (order 10, `s = perm5OfFin 23`, `c = perm5OfFin 33`). -/
private def d5Arr : Fin 10 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩ => perm5OfFin 0 | ⟨1, _⟩ => perm5OfFin 33 | ⟨2, _⟩ => perm5OfFin 64
  | ⟨3, _⟩ => perm5OfFin 90 | ⟨4, _⟩ => perm5OfFin 96 | ⟨5, _⟩ => perm5OfFin 23
  | ⟨6, _⟩ => perm5OfFin 119 | ⟨7, _⟩ => perm5OfFin 86 | ⟨8, _⟩ => perm5OfFin 55
  | ⟨9, _⟩ => perm5OfFin 29

private def d5List : List (Equiv.Perm (Fin 5)) := (List.finRange 10).map d5Arr

def canonD5 : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ | σ ∈ d5List}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ i j : Fin 10, d5Arr i * d5Arr j ∈ d5List := by decide
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hdec i j
  inv_mem' {a} ha := by
    have hdec : ∀ i : Fin 10, (d5Arr i)⁻¹ ∈ d5List := by decide
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hdec i

private def d5Elem (i : Fin 10) : canonD5 :=
  ⟨d5Arr i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

private def d5Idx (g : canonD5) : Fin 10 :=
  match (finOfPerm5 g.1).1 with
  | 0 => 0 | 33 => 1 | 64 => 2 | 90 => 3 | 96 => 4
  | 23 => 5 | 119 => 6 | 86 => 7 | 55 => 8 | _ => 9

private lemma d5Idx_left : ∀ i : Fin 10, d5Idx (d5Elem i) = i := by decide

private lemma d5Idx_right (g : canonD5) : d5Elem (d5Idx g) = g := by
  have hdec : ∀ i : Fin 10, (d5Elem (d5Idx (d5Elem i))).1 = d5Arr i := by decide
  rcases List.mem_map.mp g.2 with ⟨i, _, hi⟩
  apply Subtype.ext
  have hg : g = d5Elem i := Subtype.ext hi.symm
  rw [hg]; exact hdec i

private def d5Equiv : Fin 10 ≃ canonD5 := ⟨d5Elem, d5Idx, d5Idx_left, d5Idx_right⟩

private lemma card_canonD5 : Fintype.card canonD5 = 10 := by
  rw [← Fintype.card_congr d5Equiv]; simp

private def d5ToF20 : Fin 10 → Fin 20
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 12 | ⟨4, _⟩ => 16
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 18 | ⟨7, _⟩ => 14 | ⟨8, _⟩ => 10 | ⟨9, _⟩ => 6

private lemma d5ToF20_mod2 : ∀ i : Fin 10, (d5ToF20 i).1 % 2 = 0 := by decide
private lemma d5ToF20_inj : ∀ a b : Fin 10, d5ToF20 a = d5ToF20 b → a = b := by decide
private lemma d5ToF20_surj : ∀ j : Fin 20, j.1 % 2 = 0 → ∃ i : Fin 10, d5ToF20 i = j := by decide
private lemma d5ToF20_elem : ∀ i : Fin 10, d5Arr i = grpF20_elem (d5ToF20 i) := by decide

private def z5cPow (n : ℕ) : ZZeta5 :=
  match n % 5 with
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩ | _ => ⟨-1, -1, -1, -1⟩

private def z5cMM2 (A B : Matrix (Fin 2) (Fin 2) ZZeta5) : Matrix (Fin 2) (Fin 2) ZZeta5 :=
  Matrix.of fun i j => z5cAdd (z5cMul (A i 0) (B 0 j)) (z5cMul (A i 1) (B 1 j))

private lemma z5cMM2_toC (A B : Matrix (Fin 2) (Fin 2) ZZeta5) :
    (z5cMM2 A B).map ZZeta5.toC = A.map ZZeta5.toC * B.map ZZeta5.toC := by
  ext i j
  simp only [Matrix.map_apply, z5cMM2, Matrix.of_apply, z5cAdd_toC, z5cMul_toC,
    Matrix.mul_apply, Fin.sum_univ_two]

private def d5MatZ (k : ℕ) (i : Fin 10) : Matrix (Fin 2) (Fin 2) ZZeta5 :=
  let r := i.1 % 5
  if i.1 < 5 then ![![z5cPow (k * r), ⟨0, 0, 0, 0⟩], ![⟨0, 0, 0, 0⟩, z5cPow (4 * k * r)]]
  else ![![⟨0, 0, 0, 0⟩, z5cPow (4 * k * r)], ![z5cPow (k * r), ⟨0, 0, 0, 0⟩]]

private lemma d5MatZ_one (k : ℕ) : d5MatZ k (d5Idx 1) = Matrix.of fun i j =>
    if i = j then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  have h1 : d5Idx 1 = 0 := by decide
  rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [d5MatZ, z5cPow]

private lemma d5MatZ_mul1 : ∀ i j : Fin 10,
    d5MatZ 1 (d5Idx (d5Elem i * d5Elem j)) = z5cMM2 (d5MatZ 1 i) (d5MatZ 1 j) := by decide

private lemma d5MatZ_mul2 : ∀ i j : Fin 10,
    d5MatZ 2 (d5Idx (d5Elem i * d5Elem j)) = z5cMM2 (d5MatZ 2 i) (d5MatZ 2 j) := by decide

private def d5ChZ : Fin 4 → Fin 10 → ZZeta5
  | 0, _ => ⟨1, 0, 0, 0⟩
  | 1, i => if i.1 < 5 then ⟨1, 0, 0, 0⟩ else ⟨-1, 0, 0, 0⟩
  | 2, i => match i.1 with
      | 0 => ⟨2, 0, 0, 0⟩ | 1 | 4 => ⟨-1, 0, -1, -1⟩ | 2 | 3 => ⟨0, 0, 1, 1⟩ | _ => ⟨0, 0, 0, 0⟩
  | 3, i => match i.1 with
      | 0 => ⟨2, 0, 0, 0⟩ | 1 | 4 => ⟨0, 0, 1, 1⟩ | 2 | 3 => ⟨-1, 0, -1, -1⟩ | _ => ⟨0, 0, 0, 0⟩

private lemma d5MatZ_trace1 : ∀ i : Fin 10,
    z5cAdd (d5MatZ 1 i 0 0) (d5MatZ 1 i 1 1) = d5ChZ 2 i := by decide

private lemma d5MatZ_trace2 : ∀ i : Fin 10,
    z5cAdd (d5MatZ 2 i 0 0) (d5MatZ 2 i 1 1) = d5ChZ 3 i := by decide

private lemma d5ChZ_ortho : ∀ a b : Fin 4,
    z5cSumList ((List.finRange 10).map fun i => z5cMul (d5ChZ a i) (d5ChZ b (d5Idx (d5Elem i)⁻¹))) =
      if a = b then ⟨10, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by decide

private noncomputable def d5Hom (k : ℕ)
    (hmul : ∀ i j : Fin 10, d5MatZ k (d5Idx (d5Elem i * d5Elem j)) = z5cMM2 (d5MatZ k i) (d5MatZ k j)) :
    canonD5 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := (d5MatZ k (d5Idx g)).map ZZeta5.toC
  map_one' := by
    rw [d5MatZ_one k]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ZZeta5.toC]
  map_mul' a b := by
    have h := hmul (d5Idx a) (d5Idx b)
    rw [d5Idx_right a, d5Idx_right b] at h
    rw [h, z5cMM2_toC]

private lemma d5Hom_apply (k : ℕ) (hmul) (g : canonD5) :
    d5Hom k hmul g = (d5MatZ k (d5Idx g)).map ZZeta5.toC := rfl

/-- Complete `canonD5` dominance for ALL irreps (2 linear via `F_20`-averages + two 2D via `C_5`-averages). -/
theorem order5_D5_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonD5 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD5 ρ.character A).re ≤ A.permanent.re := by
  let cl : canonD5 → Fin 4 := fun g =>
    match (d5Idx g).1 with
    | 0 => 0 | 1 | 4 => 1 | 2 | 3 => 2 | _ => 3
  let rep : Fin 4 → canonD5
    | 0 => d5Elem 0 | 1 => d5Elem 1 | 2 => d5Elem 2 | 3 => d5Elem 5
  have hconj10 : ∀ i : Fin 10, ∃ j : Fin 10,
      d5Elem j * d5Elem i * (d5Elem j)⁻¹ = rep (cl (d5Elem i)) := by decide
  have hconj : ∀ g : canonD5, ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro g; rcases hconj10 (d5Idx g) with ⟨j, hj⟩
    exact ⟨d5Elem j, by rwa [d5Idx_right g] at hj⟩
  let sgnD5 : canonD5 →* ℂ :=
    { toFun := fun g => if (d5Idx g).1 < 5 then 1 else -1
      map_one' := by
        have h1 : d5Idx 1 = 0 := by decide
        simp [h1]
      map_mul' := fun a b => by
        have hdec : ∀ i j : Fin 10,
            ((d5Idx (d5Elem i * d5Elem j)).1 < 5) = ((i.1 < 5) = (j.1 < 5)) := by decide
        have h := hdec (d5Idx a) (d5Idx b)
        rw [d5Idx_right a, d5Idx_right b] at h
        by_cases ha : (d5Idx a).1 < 5 <;> by_cases hb : (d5Idx b).1 < 5 <;>
          simp [ha, hb, h] }
  have hpow5 := zeta5_pow_mod
  have h6 : zeta5 ^ 6 = zeta5 := by rw [hpow5 6]; simp
  have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [hpow5 8]
  have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by rw [hpow5 9]
  have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by rw [hpow5 12]
  have h16 : zeta5 ^ 16 = zeta5 := by rw [hpow5 16]; simp
  let dims : Fin 4 → ℕ | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2
  let ρs : (i : Fin 4) → Representation ℂ canonD5 (Fin (dims i) → ℂ)
    | 0 => rep1D (1 : canonD5 →* ℂ)
    | 1 => rep1D sgnD5
    | 2 => repOfMatrixHom (d5Hom 1 d5MatZ_mul1)
    | 3 => repOfMatrixHom (d5Hom 2 d5MatZ_mul2)
  have hchD5_eq : ∀ (a : Fin 4) (i : Fin 10), (ρs a).character (d5Elem i) = (d5ChZ a i).toC := by
    intro a i
    fin_cases a
    · change (rep1D (1 : canonD5 →* ℂ)).character (d5Elem i) = _
      rw [rep1D_character]; simp [d5ChZ, ZZeta5.toC]
    · change (rep1D sgnD5).character (d5Elem i) = _
      rw [rep1D_character]
      simp only [sgnD5, MonoidHom.coe_mk, OneHom.coe_mk, d5Idx_left, d5ChZ]
      split_ifs <;> simp [ZZeta5.toC]
    · change (repOfMatrixHom (d5Hom 1 d5MatZ_mul1)).character (d5Elem i) = _
      rw [repOfMatrixHom_character, d5Hom_apply]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.map_apply, d5Idx_left,
        ← z5cAdd_toC, d5MatZ_trace1 i]; rfl
    · change (repOfMatrixHom (d5Hom 2 d5MatZ_mul2)).character (d5Elem i) = _
      rw [repOfMatrixHom_character, d5Hom_apply]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.map_apply, d5Idx_left,
        ← z5cAdd_toC, d5MatZ_trace2 i]; rfl
  have hortho : ∀ a b : Fin 4,
      ((Fintype.card canonD5 : ℂ)⁻¹) *
        ∑ g : canonD5, (ρs a).character g * (ρs b).character g⁻¹ = if a = b then 1 else 0 := by
    intro a b
    rw [card_canonD5, ← Fintype.sum_equiv d5Equiv _ _ (fun _ => rfl)]
    have hsum : ∑ i : Fin 10, (ρs a).character (d5Elem i) * (ρs b).character (d5Elem i)⁻¹ =
        (z5cSumList ((List.finRange 10).map fun i =>
          z5cMul (d5ChZ a i) (d5ChZ b (d5Idx (d5Elem i)⁻¹)))).toC := by
      rw [z5cSumList_toC, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, z5cMul_toC, ← hchD5_eq a i, ← hchD5_eq b, d5Idx_right]
    change (10 : ℂ)⁻¹ * ∑ i : Fin 10, (ρs a).character (d5Elem i) * (ρs b).character (d5Elem i)⁻¹ = _
    rw [hsum, d5ChZ_ortho a b]
    split_ifs <;> simp [ZZeta5.toC]
  obtain ⟨m₀, hm₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hm₀]
  fin_cases m₀
  · -- `D_5` trivial = `(1/2) (ε_0 + ε_2)` on `F_20`!
    have h0 := f20_lin_dominance 0 hA
    have h2 := f20_lin_dominance 2 hA
    have hc0 : (ρs 0).character = fun _ => 1 := funext fun g => by
      change (rep1D (1 : canonD5 →* ℂ)).character g = 1; rw [rep1D_character]; rfl
    have havg : d_chi_H canonD5 (ρs 0).character A =
        (1 / 2 : ℂ) * (d_chi_H canonF20 (f20LinHom 0) A + d_chi_H canonF20 (f20LinHom 2) A) := by
      unfold d_chi_H
      simp only [hc0, map_one, inv_one, one_mul]
      rw [← Fintype.sum_equiv d5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      have hterm : ∀ j : Fin 20,
          (1 / 2 : ℂ) * (f20LinHom 0 (f20Equiv j) * permProd A (f20Equiv j).1 +
            f20LinHom 2 (f20Equiv j) * permProd A (f20Equiv j).1) =
          if j.1 % 2 = 0 then permProd A (f20Equiv j).1 else 0 := by
        intro j
        simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, f20Equiv, Equiv.coe_fn_mk, f20Idx_left]
        have hlt : j.1 % 4 < 4 := Nat.mod_lt _ (by decide)
        have h2e : j.1 % 2 = (j.1 % 4) % 2 := by omega
        rw [h2e]
        interval_cases h : j.1 % 4 <;> (simp [pow_succ]; try norm_num; try ring)
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => d5ToF20 i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d5ToF20_mod2 i⟩
      · intro a _ b _ hab; exact d5ToF20_inj a b hab
      · intro j hj
        rcases d5ToF20_surj j (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ _, hi⟩
      · intro i _
        simp [d5Equiv, d5Elem, f20Equiv, f20Elem, d5ToF20_elem i]
    rw [havg]
    have hre : ((1 / 2 : ℂ) * (d_chi_H canonF20 (f20LinHom 0) A + d_chi_H canonF20 (f20LinHom 2) A)).re =
        ((d_chi_H canonF20 (f20LinHom 0) A).re + (d_chi_H canonF20 (f20LinHom 2) A).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith
  · -- `D_5` sgn = `(1/2) (ε_1 + ε_3)` on `F_20`!
    have h1 := f20_lin_dominance 1 hA
    have h3 := f20_lin_dominance 3 hA
    have hc1 : (ρs 1).character = sgnD5 := funext fun g => by
      change (rep1D sgnD5).character g = _; rw [rep1D_character]
    have havg : d_chi_H canonD5 (ρs 1).character A =
        (1 / 2 : ℂ) * (d_chi_H canonF20 (f20LinHom 1) A + d_chi_H canonF20 (f20LinHom 3) A) := by
      unfold d_chi_H
      simp only [hc1, map_one, inv_one, one_mul]
      rw [← Fintype.sum_equiv d5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv f20Equiv _ _ (fun _ => rfl),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      have hterm : ∀ j : Fin 20,
          (1 / 2 : ℂ) * (f20LinHom 1 (f20Equiv j) * permProd A (f20Equiv j).1 +
            f20LinHom 3 (f20Equiv j) * permProd A (f20Equiv j).1) =
          if j.1 % 2 = 0 then (if j.1 % 4 = 0 then (1 : ℂ) else -1) * permProd A (f20Equiv j).1
          else 0 := by
        intro j
        simp only [f20LinHom, MonoidHom.coe_mk, OneHom.coe_mk, f20Equiv, Equiv.coe_fn_mk, f20Idx_left]
        have hlt : j.1 % 4 < 4 := Nat.mod_lt _ (by decide)
        have h2e : j.1 % 2 = (j.1 % 4) % 2 := by omega
        rw [h2e]
        interval_cases h : j.1 % 4 <;> (simp [pow_succ]; try ring)
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => d5ToF20 i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d5ToF20_mod2 i⟩
      · intro a _ b _ hab; exact d5ToF20_inj a b hab
      · intro j hj
        rcases d5ToF20_surj j (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ _, hi⟩
      · intro i _
        have hsgn_dec : ∀ i : Fin 10, (i.1 < 5) = ((d5ToF20 i).1 % 4 = 0) := by decide
        have hsgn : (if i.1 < 5 then (1 : ℂ) else -1) =
            (if (d5ToF20 i).1 % 4 = 0 then 1 else -1) := by simp only [hsgn_dec i]
        simp only [sgnD5, MonoidHom.coe_mk, OneHom.coe_mk, d5Equiv, Equiv.coe_fn_mk, d5Idx_left, hsgn]
        simp only [d5Elem, f20Equiv, Equiv.coe_fn_mk, f20Elem, d5ToF20_elem i]
    rw [havg]
    have hre : ((1 / 2 : ℂ) * (d_chi_H canonF20 (f20LinHom 1) A + d_chi_H canonF20 (f20LinHom 3) A)).re =
        ((d_chi_H canonF20 (f20LinHom 1) A).re + (d_chi_H canonF20 (f20LinHom 3) A).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith
  · -- `ρ_1` = `(1/2) (χ_1 + χ_4)` on `C_5`!
    have h1 := c5_lin_dominance 1 hA
    have h4 := c5_lin_dominance 4 hA
    have havg : d_chi_H canonD5 (ρs 2).character A =
        (1 / 2 : ℂ) * (d_chi_H canonC5 (c5LinHom 1) A + d_chi_H canonC5 (c5LinHom 4) A) := by
      unfold d_chi_H
      have hc1 : (ρs 2).character 1 = 2 := by
        rw [show (1 : canonD5) = d5Elem 0 by decide, hchD5_eq 2 0]; simp [d5ChZ, ZZeta5.toC]
      simp only [hc1, map_one, inv_one, one_mul]
      rw [← Fintype.sum_equiv d5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
      have h2inv : (2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by ring
      rw [h2inv]; congr 1
      have hfin10 : ∀ f : Fin 10 → ℂ, ∑ i : Fin 10, f i =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
        intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
        ring
      rw [hfin10, Fin.sum_univ_five]
      have hm0 : (d5Elem 0).1 = (c5Elem 0).1 := by decide
      have hm1 : (d5Elem 1).1 = (c5Elem 1).1 := by decide
      have hm2 : (d5Elem 2).1 = (c5Elem 2).1 := by decide
      have hm3 : (d5Elem 3).1 = (c5Elem 3).1 := by decide
      have hm4 : (d5Elem 4).1 = (c5Elem 4).1 := by decide
      simp only [d5Equiv, c5Equiv, Equiv.coe_fn_mk, hchD5_eq 2, d5ChZ, ZZeta5.toC,
        c5LinHom, MonoidHom.coe_mk, OneHom.coe_mk, c5Idx_left,
        hm0, hm1, hm2, hm3, hm4]
      norm_num; simp only [h8, h12, h16, zeta5_pow_four]; ring
    rw [havg]
    have hre : ((1 / 2 : ℂ) * (d_chi_H canonC5 (c5LinHom 1) A + d_chi_H canonC5 (c5LinHom 4) A)).re =
        ((d_chi_H canonC5 (c5LinHom 1) A).re + (d_chi_H canonC5 (c5LinHom 4) A).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith
  · -- `ρ_2` = `(1/2) (χ_2 + χ_3)` on `C_5`!
    have h2 := c5_lin_dominance 2 hA
    have h3 := c5_lin_dominance 3 hA
    have havg : d_chi_H canonD5 (ρs 3).character A =
        (1 / 2 : ℂ) * (d_chi_H canonC5 (c5LinHom 2) A + d_chi_H canonC5 (c5LinHom 3) A) := by
      unfold d_chi_H
      have hc1 : (ρs 3).character 1 = 2 := by
        rw [show (1 : canonD5) = d5Elem 0 by decide, hchD5_eq 3 0]; simp [d5ChZ, ZZeta5.toC]
      simp only [hc1, map_one, inv_one, one_mul]
      rw [← Fintype.sum_equiv d5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv c5Equiv _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
      have h2inv : (2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by ring
      rw [h2inv]; congr 1
      have hfin10 : ∀ f : Fin 10 → ℂ, ∑ i : Fin 10, f i =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
        intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
        ring
      rw [hfin10, Fin.sum_univ_five]
      have hm0 : (d5Elem 0).1 = (c5Elem 0).1 := by decide
      have hm1 : (d5Elem 1).1 = (c5Elem 1).1 := by decide
      have hm2 : (d5Elem 2).1 = (c5Elem 2).1 := by decide
      have hm3 : (d5Elem 3).1 = (c5Elem 3).1 := by decide
      have hm4 : (d5Elem 4).1 = (c5Elem 4).1 := by decide
      simp only [d5Equiv, c5Equiv, Equiv.coe_fn_mk, hchD5_eq 3, d5ChZ, ZZeta5.toC,
        c5LinHom, MonoidHom.coe_mk, OneHom.coe_mk, c5Idx_left,
        hm0, hm1, hm2, hm3, hm4]
      norm_num; simp only [h6, h8, h9, h12, zeta5_pow_four]; ring
    rw [havg]
    have hre : ((1 / 2 : ℂ) * (d_chi_H canonC5 (c5LinHom 2) A + d_chi_H canonC5 (c5LinHom 3) A)).re =
        ((d_chi_H canonC5 (c5LinHom 2) A).re + (d_chi_H canonC5 (c5LinHom 3) A).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith

/-! ## 3. Functorial `S_5` Representations (`sylow5ActionHom`, `alt2Std4Hom`) & Complete `S_5` Dominance -/

/-- The 6 canonical 5-cycles `(0 1 a b c)` uniquely indexing the 6 Sylow-5 subgroups of `S_5`. -/
private def sylow5Cycle : Fin 6 → Equiv.Perm (Fin 5)
  | 0 => perm5OfFin 33  -- (1, 2, 3, 4, 0)
  | 1 => perm5OfFin 34  -- (1, 2, 4, 0, 3)
  | 2 => perm5OfFin 41  -- (1, 3, 4, 2, 0)
  | 3 => perm5OfFin 37  -- (1, 3, 0, 4, 2)
  | 4 => perm5OfFin 46  -- (1, 4, 3, 0, 2)
  | 5 => perm5OfFin 42  -- (1, 4, 0, 2, 3)

private def sylow5Set (i : Fin 6) : Finset (Equiv.Perm (Fin 5)) :=
  let c := sylow5Cycle i
  {c, c * c, c * c * c, c * c * c * c}

private def sylow5ActFun (g : Equiv.Perm (Fin 5)) (i : Fin 6) : Fin 6 :=
  let t := g * sylow5Cycle i * g⁻¹
  let u := if t 0 = 1 then t
    else if (t * t) 0 = 1 then t * t
    else if (t * t * t) 0 = 1 then t * t * t
    else t * t * t * t
  if u = sylow5Cycle 0 then 0
  else if u = sylow5Cycle 1 then 1
  else if u = sylow5Cycle 2 then 2
  else if u = sylow5Cycle 3 then 3
  else if u = sylow5Cycle 4 then 4
  else 5

private lemma sylow5Act_mem : ∀ k : Fin 120, ∀ i : Fin 6,
    perm5OfFin k * sylow5Cycle i * (perm5OfFin k)⁻¹ ∈ sylow5Set (sylow5ActFun (perm5OfFin k) i) :=
  forall_fin120 (by decide)

private lemma sylow5Set_disj : ∀ i j : Fin 6, i ≠ j → Disjoint (sylow5Set i) (sylow5Set j) := by
  decide

private lemma sylow5Cycle_pow5 : ∀ i : Fin 6,
    let c := sylow5Cycle i; c * c * c * c * c = 1 := by decide

private lemma sylow5Set_closed_pow (i : Fin 6) : ∀ x ∈ sylow5Set i,
    x * x ∈ sylow5Set i ∧ x * x * x ∈ sylow5Set i ∧ x * x * x * x ∈ sylow5Set i := by
  intro x hx
  have h5 := sylow5Cycle_pow5 i
  dsimp only at h5
  set c := sylow5Cycle i
  simp only [sylow5Set, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
  · refine ⟨Or.inr (Or.inr (Or.inr (by group))), Or.inl ?_, Or.inr (Or.inr (Or.inl ?_))⟩
    · calc (c * c) * (c * c) * (c * c) = (c * c * c * c * c) * c := by group
        _ = c := by rw [h5, one_mul]
    · calc (c * c) * (c * c) * (c * c) * (c * c) = (c * c * c * c * c) * (c * c * c) := by group
        _ = c * c * c := by rw [h5, one_mul]
  · refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inr ?_)), Or.inr (Or.inl ?_)⟩
    · calc (c * c * c) * (c * c * c) = (c * c * c * c * c) * c := by group
        _ = c := by rw [h5, one_mul]
    · calc (c * c * c) * (c * c * c) * (c * c * c) = (c * c * c * c * c) * (c * c * c * c) := by group
        _ = c * c * c * c := by rw [h5, one_mul]
    · calc (c * c * c) * (c * c * c) * (c * c * c) * (c * c * c) =
          (c * c * c * c * c) * (c * c * c * c * c) * (c * c) := by group
        _ = c * c := by rw [h5, one_mul, one_mul]
  · refine ⟨Or.inr (Or.inr (Or.inl ?_)), Or.inr (Or.inl ?_), Or.inl ?_⟩
    · calc (c * c * c * c) * (c * c * c * c) = (c * c * c * c * c) * (c * c * c) := by group
        _ = c * c * c := by rw [h5, one_mul]
    · calc (c * c * c * c) * (c * c * c * c) * (c * c * c * c) =
          (c * c * c * c * c) * (c * c * c * c * c) * (c * c) := by group
        _ = c * c := by rw [h5, one_mul, one_mul]
    · calc (c * c * c * c) * (c * c * c * c) * (c * c * c * c) * (c * c * c * c) =
          (c * c * c * c * c) * (c * c * c * c * c) * (c * c * c * c * c) * c := by group
        _ = c := by rw [h5, one_mul, one_mul, one_mul]

private lemma sylow5Act_conj_mem (g : Equiv.Perm (Fin 5)) (i : Fin 6) :
    g * sylow5Cycle i * g⁻¹ ∈ sylow5Set (sylow5ActFun g i) := by
  have h := sylow5Act_mem (finOfPerm5 g) i
  rwa [perm5OfFin_finOfPerm5] at h

private lemma sylow5Act_conj_set (g : Equiv.Perm (Fin 5)) (i : Fin 6) :
    ∀ x ∈ sylow5Set i, g * x * g⁻¹ ∈ sylow5Set (sylow5ActFun g i) := by
  intro x hx
  have hc := sylow5Act_conj_mem g i
  have hcl := sylow5Set_closed_pow (sylow5ActFun g i) _ hc
  simp only [sylow5Set, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hc
  · have : g * (sylow5Cycle i * sylow5Cycle i) * g⁻¹ =
        (g * sylow5Cycle i * g⁻¹) * (g * sylow5Cycle i * g⁻¹) := by group
    rw [this]; exact hcl.1
  · have : g * (sylow5Cycle i * sylow5Cycle i * sylow5Cycle i) * g⁻¹ =
        (g * sylow5Cycle i * g⁻¹) * (g * sylow5Cycle i * g⁻¹) * (g * sylow5Cycle i * g⁻¹) := by group
    rw [this]; exact hcl.2.1
  · have : g * (sylow5Cycle i * sylow5Cycle i * sylow5Cycle i * sylow5Cycle i) * g⁻¹ =
        (g * sylow5Cycle i * g⁻¹) * (g * sylow5Cycle i * g⁻¹) * (g * sylow5Cycle i * g⁻¹) *
          (g * sylow5Cycle i * g⁻¹) := by group
    rw [this]; exact hcl.2.2

private lemma sylow5Act_mul (g h : Equiv.Perm (Fin 5)) (i : Fin 6) :
    sylow5ActFun (g * h) i = sylow5ActFun g (sylow5ActFun h i) := by
  have h1 : (g * h) * sylow5Cycle i * (g * h)⁻¹ ∈ sylow5Set (sylow5ActFun (g * h) i) :=
    sylow5Act_conj_mem (g * h) i
  have h2 : (g * h) * sylow5Cycle i * (g * h)⁻¹ ∈ sylow5Set (sylow5ActFun g (sylow5ActFun h i)) := by
    have heq : (g * h) * sylow5Cycle i * (g * h)⁻¹ = g * (h * sylow5Cycle i * h⁻¹) * g⁻¹ := by group
    rw [heq]
    exact sylow5Act_conj_set g (sylow5ActFun h i) _ (sylow5Act_conj_mem h i)
  by_contra hne
  exact Finset.disjoint_left.mp (sylow5Set_disj _ _ hne) h1 h2

private lemma sylow5Act_one : ∀ i : Fin 6, sylow5ActFun 1 i = i := by decide

/-- Conjugation action of `S_5` on its 6 Sylow-5 subgroups (`MonoidHom` `S_5 →* S_6`). -/
def sylow5ActionHom : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin 6) where
  toFun g :=
    { toFun := sylow5ActFun g
      invFun := sylow5ActFun g⁻¹
      left_inv := fun i => by rw [← sylow5Act_mul, inv_mul_cancel, sylow5Act_one]
      right_inv := fun i => by rw [← sylow5Act_mul, mul_inv_cancel, sylow5Act_one] }
  map_one' := by ext i; exact congr_arg Fin.val (sylow5Act_one i)
  map_mul' g h := by ext i; exact congr_arg Fin.val (sylow5Act_mul g h i)

/-- Integer `4 × 4` matrix of `stdRep 4`. -/
private def std4Int (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    if h : (σ⁻¹ i.castSucc).1 < 4 then (if ⟨(σ⁻¹ i.castSucc).1, h⟩ = j then 1 else 0) else -1

private lemma std4Int_cast (σ : Equiv.Perm (Fin 5)) :
    (std4Int σ).map (Int.cast : ℤ → ℂ) = LinearMap.toMatrix' (stdRep 4 σ) := by
  ext i j
  simp only [Matrix.map_apply, std4Int, Matrix.of_apply, LinearMap.toMatrix'_apply]
  change _ = (if h : (σ⁻¹ i.castSucc).1 < 4 then
      (Pi.single j (1 : ℂ) : Fin 4 → ℂ) ⟨(σ⁻¹ i.castSucc).1, h⟩ else -∑ r : Fin 4, Pi.single j (1 : ℂ) r)
  by_cases h : (σ⁻¹ i.castSucc).1 < 4
  · rw [dif_pos h, dif_pos h]
    by_cases heq : (⟨(σ⁻¹ i.castSucc).1, h⟩ : Fin 4) = j
    · rw [if_pos heq, heq, Pi.single_eq_same]; simp
    · rw [if_neg heq, Pi.single_eq_of_ne heq]; simp
  · rw [dif_neg h, dif_neg h]; simp

private lemma std4Int_one : std4Int 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma std4Int_mul (σ τ : Equiv.Perm (Fin 5)) : std4Int (σ * τ) = std4Int σ * std4Int τ := by
  have hC : ((std4Int (σ * τ)).map (Int.cast : ℤ → ℂ)) =
      ((std4Int σ * std4Int τ).map (Int.cast : ℤ → ℂ)) := by
    rw [std4Int_cast, map_mul, LinearMap.toMatrix'_mul, ← std4Int_cast, ← std4Int_cast]
    ext i j; simp [Matrix.mul_apply]
  ext i j
  have hij := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hC
  simp only [Matrix.map_apply] at hij
  exact_mod_cast hij

/-- The 6 ordered pairs `(i < j)` in `Fin 4` indexing `Alt^2(ℂ^4)`. -/
private def pair6 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

/-- Exterior square `⋀² M : Matrix (Fin 6) (Fin 6) R` of any `4 × 4` matrix `M`. -/
private def wedge2 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun a b =>
    let p := pair6 a; let q := pair6 b
    M p.1 q.1 * M p.2 q.2 - M p.1 q.2 * M p.2 q.1

private lemma wedge2_one {R : Type*} [CommRing R] : wedge2 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> (dsimp only [wedge2, pair6]; simp)

/-- Cauchy-Binet identity for `2 × 2` minors: `⋀² (M * N) = ⋀² M * ⋀² N`. -/
private lemma wedge2_mul {R : Type*} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) R) :
    wedge2 (M * N) = wedge2 M * wedge2 N := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [wedge2, pair6, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four] <;> ring

/-- Integer 6D representation `Alt^2(std4)` of `S_5`. -/
private def alt2Std4Int : Equiv.Perm (Fin 5) →* Matrix (Fin 6) (Fin 6) ℤ where
  toFun σ := wedge2 (std4Int σ)
  map_one' := by rw [std4Int_one, wedge2_one]
  map_mul' σ τ := by rw [std4Int_mul, wedge2_mul]

/-- Complex 6D representation `Alt^2(std4)` of `S_5` (`(3, 1, 1)`). -/
private def alt2Std4Hom : Equiv.Perm (Fin 5) →* Matrix (Fin 6) (Fin 6) ℂ where
  toFun σ := (alt2Std4Int σ).map (Int.cast : ℤ → ℂ)
  map_one' := by rw [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map]
  map_mul' σ τ := by
    rw [map_mul]; ext i j; simp [Matrix.mul_apply]

/-- Explicit `S_5` conjugacy class map and conjugator witness table (balanced BSTs for O(log n) kernel eval). -/
private def s5Cl (k : Fin 120) : Fin 7 :=
  (if k.1 < 60 then (if k.1 < 30 then (if k.1 < 15 then (if k.1 < 7 then (if k.1 < 3 then (if k.1 < 1 then 0 else (if k.1 < 2 then 1 else 1)) else (if k.1 < 5 then (if k.1 < 4 then 3 else 3) else (if k.1 < 6 then 1 else 1))) else (if k.1 < 11 then (if k.1 < 9 then (if k.1 < 8 then 2 else 3) else (if k.1 < 10 then 5 else 5)) else (if k.1 < 13 then (if k.1 < 12 then 3 else 3) else (if k.1 < 14 then 5 else 1)))) else (if k.1 < 22 then (if k.1 < 18 then (if k.1 < 16 then 3 else (if k.1 < 17 then 2 else 5)) else (if k.1 < 20 then (if k.1 < 19 then 5 else 3) else (if k.1 < 21 then 3 else 1))) else (if k.1 < 26 then (if k.1 < 24 then (if k.1 < 23 then 5 else 2) else (if k.1 < 25 then 1 else 2)) else (if k.1 < 28 then (if k.1 < 27 then 2 else 4) else (if k.1 < 29 then 4 else 2))))) else (if k.1 < 45 then (if k.1 < 37 then (if k.1 < 33 then (if k.1 < 31 then 3 else (if k.1 < 32 then 4 else 5)) else (if k.1 < 35 then (if k.1 < 34 then 6 else 6) else (if k.1 < 36 then 5 else 5))) else (if k.1 < 41 then (if k.1 < 39 then (if k.1 < 38 then 6 else 3) else (if k.1 < 40 then 5 else 4)) else (if k.1 < 43 then (if k.1 < 42 then 6 else 6) else (if k.1 < 44 then 5 else 5)))) else (if k.1 < 52 then (if k.1 < 48 then (if k.1 < 46 then 3 else (if k.1 < 47 then 6 else 4)) else (if k.1 < 50 then (if k.1 < 49 then 3 else 4) else (if k.1 < 51 then 5 else 6))) else (if k.1 < 56 then (if k.1 < 54 then (if k.1 < 53 then 6 else 5) else (if k.1 < 55 then 1 else 2)) else (if k.1 < 58 then (if k.1 < 57 then 3 else 5) else (if k.1 < 59 then 5 else 3)))))) else (if k.1 < 90 then (if k.1 < 75 then (if k.1 < 67 then (if k.1 < 63 then (if k.1 < 61 then 2 else (if k.1 < 62 then 4 else 5)) else (if k.1 < 65 then (if k.1 < 64 then 6 else 6) else (if k.1 < 66 then 4 else 4))) else (if k.1 < 71 then (if k.1 < 69 then (if k.1 < 68 then 2 else 6) else (if k.1 < 70 then 5 else 4)) else (if k.1 < 73 then (if k.1 < 72 then 6 else 5) else (if k.1 < 74 then 6 else 3)))) else (if k.1 < 82 then (if k.1 < 78 then (if k.1 < 76 then 5 else (if k.1 < 77 then 4 else 6)) else (if k.1 < 80 then (if k.1 < 79 then 3 else 5) else (if k.1 < 81 then 1 else 3))) else (if k.1 < 86 then (if k.1 < 84 then (if k.1 < 83 then 2 else 5) else (if k.1 < 85 then 5 else 6)) else (if k.1 < 88 then (if k.1 < 87 then 2 else 4) else (if k.1 < 89 then 4 else 6))))) else (if k.1 < 105 then (if k.1 < 97 then (if k.1 < 93 then (if k.1 < 91 then 6 else (if k.1 < 92 then 4 else 4)) else (if k.1 < 95 then (if k.1 < 94 then 6 else 2) else (if k.1 < 96 then 5 else 6))) else (if k.1 < 101 then (if k.1 < 99 then (if k.1 < 98 then 5 else 5) else (if k.1 < 100 then 3 else 6)) else (if k.1 < 103 then (if k.1 < 102 then 4 else 5) else (if k.1 < 104 then 3 else 3)))) else (if k.1 < 112 then (if k.1 < 108 then (if k.1 < 106 then 1 else (if k.1 < 107 then 5 else 2)) else (if k.1 < 110 then (if k.1 < 109 then 6 else 5) else (if k.1 < 111 then 4 else 2))) else (if k.1 < 116 then (if k.1 < 114 then (if k.1 < 113 then 6 else 4) else (if k.1 < 115 then 4 else 6)) else (if k.1 < 118 then (if k.1 < 117 then 6 else 4) else (if k.1 < 119 then 5 else 2)))))))

private def s5Wit (k : Fin 120) : Fin 120 :=
  (if k.1 < 60 then (if k.1 < 30 then (if k.1 < 15 then (if k.1 < 7 then (if k.1 < 3 then (if k.1 < 1 then 0 else (if k.1 < 2 then 0 else 3)) else (if k.1 < 5 then (if k.1 < 4 then 0 else 1) else (if k.1 < 6 then 2 else 16))) else (if k.1 < 11 then (if k.1 < 9 then (if k.1 < 8 then 0 else 9) else (if k.1 < 10 then 0 else 1)) else (if k.1 < 13 then (if k.1 < 12 then 8 else 11) else (if k.1 < 14 then 4 else 13)))) else (if k.1 < 22 then (if k.1 < 18 then (if k.1 < 16 then 6 else (if k.1 < 17 then 2 else 2)) else (if k.1 < 20 then (if k.1 < 19 then 5 else 10) else (if k.1 < 21 then 7 else 12))) else (if k.1 < 26 then (if k.1 < 24 then (if k.1 < 23 then 3 else 3) else (if k.1 < 25 then 90 else 30)) else (if k.1 < 28 then (if k.1 < 27 then 33 else 0) else (if k.1 < 29 then 1 else 32))))) else (if k.1 < 45 then (if k.1 < 37 then (if k.1 < 33 then (if k.1 < 31 then 64 else (if k.1 < 32 then 64 else 33)) else (if k.1 < 35 then (if k.1 < 34 then 0 else 1) else (if k.1 < 36 then 32 else 35))) else (if k.1 < 41 then (if k.1 < 39 then (if k.1 < 38 then 4 else 61) else (if k.1 < 40 then 30 else 61)) else (if k.1 < 43 then (if k.1 < 42 then 2 else 5) else (if k.1 < 44 then 34 else 31)))) else (if k.1 < 52 then (if k.1 < 48 then (if k.1 < 46 then 60 else (if k.1 < 47 then 3 else 60)) else (if k.1 < 50 then (if k.1 < 49 then 70 else 70) else (if k.1 < 51 then 45 else 18))) else (if k.1 < 56 then (if k.1 < 54 then (if k.1 < 53 then 19 else 44) else (if k.1 < 55 then 76 else 24)) else (if k.1 < 58 then (if k.1 < 57 then 51 else 24) else (if k.1 < 59 then 25 else 50)))))) else (if k.1 < 90 then (if k.1 < 75 then (if k.1 < 67 then (if k.1 < 63 then (if k.1 < 61 then 39 else (if k.1 < 62 then 6 else 39)) else (if k.1 < 65 then (if k.1 < 64 then 6 else 13) else (if k.1 < 66 then 50 else 7))) else (if k.1 < 71 then (if k.1 < 69 then (if k.1 < 68 then 38 else 7) else (if k.1 < 70 then 38 else 51)) else (if k.1 < 73 then (if k.1 < 72 then 12 else 47) else (if k.1 < 74 then 22 else 67)))) else (if k.1 < 82 then (if k.1 < 78 then (if k.1 < 76 then 42 else (if k.1 < 77 then 67 else 20)) else (if k.1 < 80 then (if k.1 < 79 then 53 else 28) else (if k.1 < 81 then 73 else 48))) else (if k.1 < 86 then (if k.1 < 84 then (if k.1 < 83 then 26 else 26) else (if k.1 < 85 then 41 else 16)) else (if k.1 < 88 then (if k.1 < 87 then 41 else 48) else (if k.1 < 89 then 8 else 8))))) else (if k.1 < 105 then (if k.1 < 97 then (if k.1 < 93 then (if k.1 < 91 then 10 else (if k.1 < 92 then 53 else 10)) else (if k.1 < 95 then (if k.1 < 94 then 14 else 36) else (if k.1 < 96 then 36 else 23))) else (if k.1 < 101 then (if k.1 < 99 then (if k.1 < 98 then 46 else 43) else (if k.1 < 100 then 66 else 21)) else (if k.1 < 103 then (if k.1 < 102 then 66 else 29) else (if k.1 < 104 then 52 else 49)))) else (if k.1 < 112 then (if k.1 < 108 then (if k.1 < 106 then 72 else (if k.1 < 107 then 27 else 27)) else (if k.1 < 110 then (if k.1 < 109 then 17 else 40) else (if k.1 < 111 then 49 else 40))) else (if k.1 < 116 then (if k.1 < 114 then (if k.1 < 113 then 9 else 9) else (if k.1 < 115 then 52 else 11)) else (if k.1 < 118 then (if k.1 < 117 then 15 else 11) else (if k.1 < 119 then 37 else 37)))))))

private def s5RepIdx : Fin 7 → Fin 120 := ![0, 1, 7, 3, 27, 9, 33]

private lemma s5Wit_spec : ∀ k : Fin 120,
    perm5OfFin (s5Wit k) * perm5OfFin k * (perm5OfFin (s5Wit k))⁻¹ = perm5OfFin (s5RepIdx (s5Cl k)) :=
  forall_fin120 (by decide)

private def s5ChInt : Fin 7 → Fin 120 → ℤ
  | 0, _ => 1
  | 1, k => (Equiv.Perm.sign (perm5OfFin k) : ℤ)
  | 2, k => ((Finset.univ.filter fun i : Fin 5 => perm5OfFin k i = i).card : ℤ) - 1
  | 3, k => (Equiv.Perm.sign (perm5OfFin k) : ℤ) *
      (((Finset.univ.filter fun i : Fin 5 => perm5OfFin k i = i).card : ℤ) - 1)
  | 4, k => (Equiv.Perm.sign (perm5OfFin k) : ℤ) *
      (((Finset.univ.filter fun i : Fin 6 => sylow5ActionHom (perm5OfFin k) i = i).card : ℤ) - 1)
  | 5, k => ((Finset.univ.filter fun i : Fin 6 => sylow5ActionHom (perm5OfFin k) i = i).card : ℤ) - 1
  | 6, k => (alt2Std4Int (perm5OfFin k)).trace

private lemma sum_fin120_split {M : Type*} [AddCommMonoid M] (f : Fin 120 → M) :
    ∑ k : Fin 120, f k = ∑ q : Fin 12, ∑ r : Fin 10, f ⟨10 * q.1 + r.1, by omega⟩ := by
  rw [← Fintype.sum_prod_type']
  let e : Fin 12 × Fin 10 ≃ Fin 120 :=
    { toFun := fun p => ⟨10 * p.1.1 + p.2.1, by omega⟩
      invFun := fun k => (⟨k.1 / 10, by omega⟩, ⟨k.1 % 10, by omega⟩)
      left_inv := fun ⟨q, r⟩ => by ext <;> dsimp <;> omega
      right_inv := fun k => by apply Fin.ext; dsimp; omega }
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

private lemma s5ChInt_ortho : ∀ a b : Fin 7,
    ∑ k : Fin 120, s5ChInt a k * s5ChInt b (finOfPerm5 (perm5OfFin k)⁻¹) =
      if a = b then 120 else 0 := by
  intro a b
  rw [sum_fin120_split]
  revert a b
  decide

private lemma s5_target_det : ∀ k : Fin 120,
    cert_s5_det_target k = (cert_s5_det_scale : ℤ) * (1 - s5ChInt 1 k) := forall_fin120 (by decide)
private lemma s5_target_41 : ∀ k : Fin 120,
    4 * cert_s5_41_target k = (cert_s5_41_scale : ℤ) * (4 - s5ChInt 2 k) := forall_fin120 (by decide)
private lemma s5_target_2111 : ∀ k : Fin 120,
    4 * cert_s5_2111_target k = (cert_s5_2111_scale : ℤ) * (4 - s5ChInt 3 k) := forall_fin120 (by decide)
private lemma s5_target_32 : ∀ k : Fin 120,
    5 * cert_s5_32_target k = (cert_s5_32_scale : ℤ) * (5 - s5ChInt 4 k) := forall_fin120 (by decide)
private lemma s5_target_221 : ∀ k : Fin 120,
    5 * cert_s5_221_target k = (cert_s5_221_scale : ℤ) * (5 - s5ChInt 5 k) := forall_fin120 (by decide)
private lemma s5_target_311 : ∀ k : Fin 120,
    6 * cert_s5_311_target k = (cert_s5_311_scale : ℤ) * (6 - s5ChInt 6 k) := forall_fin120 (by decide)

/-- Reusable normalized `S_5` immanant dominance for each of the 7 irreps (indexed `0..6`). -/
private lemma s5_chInt_dominance (m : Fin 7) {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (((s5ChInt m 0 : ℤ) : ℂ)⁻¹ *
      ∑ k : Fin 120, ((s5ChInt m k : ℤ) : ℂ) * permProd A (perm5OfFin k)).re ≤ A.permanent.re := by
  let χ : (⊤ : Subgroup (Equiv.Perm (Fin 5))) → ℂ := fun g => (s5ChInt m (finOfPerm5 g.1) : ℂ)
  have h1 : χ 1 = (s5ChInt m 0 : ℂ) := by
    have : finOfPerm5 (1 : Equiv.Perm (Fin 5)) = 0 := by decide
    simp [χ, this]
  have hd : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 5))) χ A =
      ((s5ChInt m 0 : ℤ) : ℂ)⁻¹ * ∑ k : Fin 120, ((s5ChInt m k : ℤ) : ℂ) * permProd A (perm5OfFin k) := by
    unfold d_chi_H
    rw [h1]
    congr 1
    exact (Fintype.sum_equiv (perm5Equiv.trans Subgroup.topEquiv.symm.toEquiv) _ _ fun k => by
      change (s5ChInt m k : ℂ) * permProd A (perm5OfFin k) =
        (s5ChInt m (finOfPerm5 (perm5OfFin k)) : ℂ) * permProd A (perm5OfFin k)
      rw [finOfPerm5_perm5OfFin]).symm
  rw [← hd]
  fin_cases m
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 5))) χ A = A.permanent := by
      rw [hd, permanent_eq_sum_permProd, ← Fintype.sum_equiv perm5Equiv _ _ (fun _ => rfl)]
      simp [s5ChInt, perm5Equiv]
    rw [heq]
  · refine dominance_of_cert5_C ⊤ χ (fun k => (cert_s5_det_target k : ℂ))
      cert_s5_det_scale (by decide) (fun k => by
        have hdk : (cert_s5_det_target k : ℂ) = (cert_s5_det_scale : ℂ) * (1 - (s5ChInt 1 k : ℂ)) := by
          exact_mod_cast s5_target_det k
        have h1m : χ 1 = 1 := by rw [h1]; exact_mod_cast (by decide : s5ChInt 1 0 = 1)
        have hkm : χ ⟨perm5OfFin k, trivial⟩ = (s5ChInt 1 k : ℂ) := by
          simp only [χ, finOfPerm5_perm5OfFin]; rfl
        rw [dif_pos (Subgroup.mem_top _), h1m, hkm]; linear_combination hdk) (cert_s5_det_nonneg hA)
  · refine dominance_of_cert5_C ⊤ χ (fun k => (cert_s5_41_target k : ℂ))
      cert_s5_41_scale (by decide) (fun k => by
        have hdk : (4 : ℂ) * (cert_s5_41_target k : ℂ) = (cert_s5_41_scale : ℂ) * (4 - (s5ChInt 2 k : ℂ)) := by
          exact_mod_cast s5_target_41 k
        have h1m : χ 1 = 4 := by rw [h1]; exact_mod_cast (by decide : s5ChInt 2 0 = 4)
        have hkm : χ ⟨perm5OfFin k, trivial⟩ = (s5ChInt 2 k : ℂ) := by
          simp only [χ, finOfPerm5_perm5OfFin]; rfl
        rw [dif_pos (Subgroup.mem_top _), h1m, hkm]; linear_combination (1 / 4 : ℂ) * hdk) (cert_s5_41_nonneg hA)
  · refine dominance_of_cert5_C ⊤ χ (fun k => (cert_s5_2111_target k : ℂ))
      cert_s5_2111_scale (by decide) (fun k => by
        have hdk : (4 : ℂ) * (cert_s5_2111_target k : ℂ) = (cert_s5_2111_scale : ℂ) * (4 - (s5ChInt 3 k : ℂ)) := by
          exact_mod_cast s5_target_2111 k
        have h1m : χ 1 = 4 := by rw [h1]; exact_mod_cast (by decide : s5ChInt 3 0 = 4)
        have hkm : χ ⟨perm5OfFin k, trivial⟩ = (s5ChInt 3 k : ℂ) := by
          simp only [χ, finOfPerm5_perm5OfFin]; rfl
        rw [dif_pos (Subgroup.mem_top _), h1m, hkm]; linear_combination (1 / 4 : ℂ) * hdk) (cert_s5_2111_nonneg hA)
  · refine dominance_of_cert5_C ⊤ χ (fun k => (cert_s5_32_target k : ℂ))
      cert_s5_32_scale (by decide) (fun k => by
        have hdk : (5 : ℂ) * (cert_s5_32_target k : ℂ) = (cert_s5_32_scale : ℂ) * (5 - (s5ChInt 4 k : ℂ)) := by
          exact_mod_cast s5_target_32 k
        have h1m : χ 1 = 5 := by rw [h1]; exact_mod_cast (by decide : s5ChInt 4 0 = 5)
        have hkm : χ ⟨perm5OfFin k, trivial⟩ = (s5ChInt 4 k : ℂ) := by
          simp only [χ, finOfPerm5_perm5OfFin]; rfl
        rw [dif_pos (Subgroup.mem_top _), h1m, hkm]; linear_combination (1 / 5 : ℂ) * hdk) (cert_s5_32_nonneg hA)
  · refine dominance_of_cert5_C ⊤ χ (fun k => (cert_s5_221_target k : ℂ))
      cert_s5_221_scale (by decide) (fun k => by
        have hdk : (5 : ℂ) * (cert_s5_221_target k : ℂ) = (cert_s5_221_scale : ℂ) * (5 - (s5ChInt 5 k : ℂ)) := by
          exact_mod_cast s5_target_221 k
        have h1m : χ 1 = 5 := by rw [h1]; exact_mod_cast (by decide : s5ChInt 5 0 = 5)
        have hkm : χ ⟨perm5OfFin k, trivial⟩ = (s5ChInt 5 k : ℂ) := by
          simp only [χ, finOfPerm5_perm5OfFin]; rfl
        rw [dif_pos (Subgroup.mem_top _), h1m, hkm]; linear_combination (1 / 5 : ℂ) * hdk) (cert_s5_221_nonneg hA)
  · refine dominance_of_cert5_C ⊤ χ (fun k => (cert_s5_311_target k : ℂ))
      cert_s5_311_scale (by decide) (fun k => by
        have hdk : (6 : ℂ) * (cert_s5_311_target k : ℂ) = (cert_s5_311_scale : ℂ) * (6 - (s5ChInt 6 k : ℂ)) := by
          exact_mod_cast s5_target_311 k
        have h1m : χ 1 = 6 := by rw [h1]; exact_mod_cast (by decide : s5ChInt 6 0 = 6)
        have hkm : χ ⟨perm5OfFin k, trivial⟩ = (s5ChInt 6 k : ℂ) := by
          simp only [χ, finOfPerm5_perm5OfFin]; rfl
        rw [dif_pos (Subgroup.mem_top _), h1m, hkm]; linear_combination (1 / 6 : ℂ) * hdk) (cert_s5_311_nonneg hA)

/-- Complete `S_5 = ⊤` dominance for ALL irreps. -/
theorem order5_S5_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 5))) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 5))) ρ.character A).re ≤ A.permanent.re := by
  let cl : (⊤ : Subgroup (Equiv.Perm (Fin 5))) → Fin 7 := fun g => s5Cl (finOfPerm5 g.1)
  let rep : Fin 7 → (⊤ : Subgroup (Equiv.Perm (Fin 5))) := fun c => ⟨perm5OfFin (s5RepIdx c), trivial⟩
  have hconj : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 5))), ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro ⟨σ, _⟩
    have h := s5Wit_spec (finOfPerm5 σ)
    refine ⟨⟨perm5OfFin (s5Wit (finOfPerm5 σ)), trivial⟩, Subtype.ext ?_⟩
    simpa [cl, rep, perm5OfFin_finOfPerm5] using h
  let dims : Fin 7 → ℕ | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 4 | 4 => 5 | 5 => 5 | 6 => 6
  let sgnHom : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* ℂ :=
    { toFun := fun g => ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let ρ4 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 5))) (Fin 4 → ℂ) :=
    (stdRep 4).comp Subgroup.topEquiv.toMonoidHom
  let ρ5 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5 → ℂ) :=
    (stdRep 5).comp (sylow5ActionHom.comp Subgroup.topEquiv.toMonoidHom)
  let ρs : (i : Fin 7) → Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 5))) (Fin (dims i) → ℂ)
    | 0 => rep1D (1 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* ℂ)
    | 1 => rep1D sgnHom
    | 2 => ρ4
    | 3 => twistSign ρ4
    | 4 => twistSign ρ5
    | 5 => ρ5
    | 6 => repOfMatrixHom (alt2Std4Hom.comp Subgroup.topEquiv.toMonoidHom)
  have hch_eq : ∀ (m : Fin 7) (k : Fin 120),
      (ρs m).character ⟨perm5OfFin k, trivial⟩ = (s5ChInt m k : ℂ) := by
    intro m k
    fin_cases m
    · change (rep1D (1 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* ℂ)).character _ = _
      rw [rep1D_character]; simp [s5ChInt]
    · change (rep1D sgnHom).character _ = _
      rw [rep1D_character]; simp [sgnHom, s5ChInt]
    · change (stdRep 4).character (perm5OfFin k) = _; rw [stdRep_character]; simp [s5ChInt]
    · change (twistSign ρ4).character ⟨perm5OfFin k, trivial⟩ = _; rw [twistSign_character]
      change _ * (stdRep 4).character (perm5OfFin k) = _; rw [stdRep_character]; simp [s5ChInt]
    · change (twistSign ρ5).character ⟨perm5OfFin k, trivial⟩ = _; rw [twistSign_character]
      change _ * (stdRep 5).character (sylow5ActionHom (perm5OfFin k)) = _
      rw [stdRep_character]; simp [s5ChInt]
    · change (stdRep 5).character (sylow5ActionHom (perm5OfFin k)) = _
      rw [stdRep_character]; simp [s5ChInt]
    · change (repOfMatrixHom (alt2Std4Hom.comp Subgroup.topEquiv.toMonoidHom)).character _ = _
      rw [repOfMatrixHom_character]
      simp [alt2Std4Hom, s5ChInt, Matrix.trace, Matrix.diag]
  let eTop : Fin 120 ≃ (⊤ : Subgroup (Equiv.Perm (Fin 5))) :=
    perm5Equiv.trans Subgroup.topEquiv.symm.toEquiv
  have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 5))) = 120 := by
    rw [← Fintype.card_congr eTop]; simp
  have hortho : ∀ a b : Fin 7,
      ((Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 5))) : ℂ)⁻¹) *
        ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 5))), (ρs a).character g * (ρs b).character g⁻¹ =
        if a = b then 1 else 0 := by
    intro a b
    rw [hcard, ← Fintype.sum_equiv eTop _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 120, (ρs a).character (eTop k) * (ρs b).character (eTop k)⁻¹ =
        ((∑ k : Fin 120, s5ChInt a k * s5ChInt b (finOfPerm5 (perm5OfFin k)⁻¹) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (ρs a).character (eTop k) = (s5ChInt a k : ℂ) := hch_eq a k
      have h2 : (eTop k)⁻¹ = ⟨perm5OfFin (finOfPerm5 (perm5OfFin k)⁻¹), trivial⟩ := by
        apply Subtype.ext; change (perm5OfFin k)⁻¹ = _; rw [perm5OfFin_finOfPerm5]
      rw [h1, h2, hch_eq b, Int.cast_mul]
    rw [hsum, s5ChInt_ortho a b]
    split_ifs <;> norm_num
  obtain ⟨m₀, hm₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hm₀]
  have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 5))) (ρs m₀).character A =
      ((s5ChInt m₀ 0 : ℤ) : ℂ)⁻¹ *
        ∑ k : Fin 120, ((s5ChInt m₀ k : ℤ) : ℂ) * permProd A (perm5OfFin k) := by
    unfold d_chi_H
    have h1 : (1 : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) = ⟨perm5OfFin 0, trivial⟩ := by
      apply Subtype.ext; decide
    rw [h1, hch_eq m₀ 0, ← Fintype.sum_equiv eTop _ _ (fun _ => rfl)]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    change (ρs m₀).character ⟨perm5OfFin k, trivial⟩ * _ = _; rw [hch_eq m₀ k]; rfl
  rw [heq]
  exact s5_chInt_dominance m₀ hA

/-! ## 4. Algebraic Construction of `A_5` 3D Irreps (`φ_±`) & Complete `A_5` Dominance -/

private lemma forall_fin60 {P : Fin 60 → Prop}
    (h : ∀ q : Fin 6, ∀ r : Fin 10, P ⟨10 * q.1 + r.1, by omega⟩) : ∀ k : Fin 60, P k := fun k => by
  have hk : k = ⟨10 * (k.1 / 10) + (k.1 % 10), by omega⟩ := by apply Fin.ext; dsimp; omega
  rw [hk]; exact h ⟨k.1 / 10, by omega⟩ ⟨k.1 % 10, by omega⟩

private lemma grpA5_elem_mem_alt (i : Fin 60) : grpA5_elem i ∈ alternatingGroup (Fin 5) := by
  have hdec : ∀ i : Fin 60, Equiv.Perm.sign (grpA5_elem i) = 1 := forall_fin60 (by decide)
  exact hdec i

private def a5Elem (i : Fin 60) : alternatingGroup (Fin 5) :=
  ⟨grpA5_elem i, grpA5_elem_mem_alt i⟩

private def a5Fin120To60 (k : Fin 120) : Fin 60 :=
  (if k.1 < 60 then (if k.1 < 30 then (if k.1 < 15 then (if k.1 < 7 then (if k.1 < 3 then (if k.1 < 1 then 0 else (if k.1 < 2 then 0 else 0)) else (if k.1 < 5 then (if k.1 < 4 then 1 else 2) else (if k.1 < 6 then 0 else 0))) else (if k.1 < 11 then (if k.1 < 9 then (if k.1 < 8 then 3 else 4) else (if k.1 < 10 then 0 else 0)) else (if k.1 < 13 then (if k.1 < 12 then 5 else 6) else (if k.1 < 14 then 0 else 0)))) else (if k.1 < 22 then (if k.1 < 18 then (if k.1 < 16 then 7 else (if k.1 < 17 then 8 else 0)) else (if k.1 < 20 then (if k.1 < 19 then 0 else 9) else (if k.1 < 21 then 10 else 0))) else (if k.1 < 26 then (if k.1 < 24 then (if k.1 < 23 then 0 else 11) else (if k.1 < 25 then 0 else 12)) else (if k.1 < 28 then (if k.1 < 27 then 13 else 0) else (if k.1 < 29 then 0 else 14))))) else (if k.1 < 45 then (if k.1 < 37 then (if k.1 < 33 then (if k.1 < 31 then 15 else (if k.1 < 32 then 0 else 0)) else (if k.1 < 35 then (if k.1 < 34 then 16 else 17) else (if k.1 < 36 then 0 else 0))) else (if k.1 < 41 then (if k.1 < 39 then (if k.1 < 38 then 18 else 19) else (if k.1 < 40 then 0 else 0)) else (if k.1 < 43 then (if k.1 < 42 then 20 else 21) else (if k.1 < 44 then 0 else 0)))) else (if k.1 < 52 then (if k.1 < 48 then (if k.1 < 46 then 22 else (if k.1 < 47 then 23 else 0)) else (if k.1 < 50 then (if k.1 < 49 then 24 else 0) else (if k.1 < 51 then 0 else 25))) else (if k.1 < 56 then (if k.1 < 54 then (if k.1 < 53 then 26 else 0) else (if k.1 < 55 then 0 else 27)) else (if k.1 < 58 then (if k.1 < 57 then 28 else 0) else (if k.1 < 59 then 0 else 29)))))) else (if k.1 < 90 then (if k.1 < 75 then (if k.1 < 67 then (if k.1 < 63 then (if k.1 < 61 then 30 else (if k.1 < 62 then 0 else 0)) else (if k.1 < 65 then (if k.1 < 64 then 31 else 32) else (if k.1 < 66 then 0 else 0))) else (if k.1 < 71 then (if k.1 < 69 then (if k.1 < 68 then 33 else 34) else (if k.1 < 70 then 0 else 0)) else (if k.1 < 73 then (if k.1 < 72 then 35 else 0) else (if k.1 < 74 then 36 else 37)))) else (if k.1 < 82 then (if k.1 < 78 then (if k.1 < 76 then 0 else (if k.1 < 77 then 0 else 38)) else (if k.1 < 80 then (if k.1 < 79 then 39 else 0) else (if k.1 < 81 then 0 else 40))) else (if k.1 < 86 then (if k.1 < 84 then (if k.1 < 83 then 41 else 0) else (if k.1 < 85 then 0 else 42)) else (if k.1 < 88 then (if k.1 < 87 then 43 else 0) else (if k.1 < 89 then 0 else 44))))) else (if k.1 < 105 then (if k.1 < 97 then (if k.1 < 93 then (if k.1 < 91 then 45 else (if k.1 < 92 then 0 else 0)) else (if k.1 < 95 then (if k.1 < 94 then 46 else 47) else (if k.1 < 96 then 0 else 48))) else (if k.1 < 101 then (if k.1 < 99 then (if k.1 < 98 then 0 else 0) else (if k.1 < 100 then 49 else 50)) else (if k.1 < 103 then (if k.1 < 102 then 0 else 0) else (if k.1 < 104 then 51 else 52)))) else (if k.1 < 112 then (if k.1 < 108 then (if k.1 < 106 then 0 else (if k.1 < 107 then 0 else 53)) else (if k.1 < 110 then (if k.1 < 109 then 54 else 0) else (if k.1 < 111 then 0 else 55))) else (if k.1 < 116 then (if k.1 < 114 then (if k.1 < 113 then 56 else 0) else (if k.1 < 115 then 0 else 57)) else (if k.1 < 118 then (if k.1 < 117 then 58 else 0) else (if k.1 < 119 then 0 else 59)))))))

private def a5Idx (g : alternatingGroup (Fin 5)) : Fin 60 := a5Fin120To60 (finOfPerm5 g.1)

private lemma a5Idx_left : ∀ i : Fin 60, a5Idx (a5Elem i) = i := forall_fin60 (by decide)

private lemma a5Idx_right (g : alternatingGroup (Fin 5)) : a5Elem (a5Idx g) = g := by
  have hdec : ∀ k : Fin 120, Equiv.Perm.sign (perm5OfFin k) = 1 →
      grpA5_elem (a5Fin120To60 k) = perm5OfFin k := forall_fin120 (by decide)
  apply Subtype.ext
  have h := hdec (finOfPerm5 g.1) (by rw [perm5OfFin_finOfPerm5]; exact g.2)
  simpa [a5Elem, a5Idx, perm5OfFin_finOfPerm5] using h

private def a5Equiv : Fin 60 ≃ alternatingGroup (Fin 5) := ⟨a5Elem, a5Idx, a5Idx_left, a5Idx_right⟩

private lemma card_a5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [← Fintype.card_congr a5Equiv]; simp

private def a5Cl60 (k : Fin 60) : Fin 5 :=
  (if k.1 < 30 then (if k.1 < 15 then (if k.1 < 7 then (if k.1 < 3 then (if k.1 < 1 then 0 else (if k.1 < 2 then 2 else 2)) else (if k.1 < 5 then (if k.1 < 4 then 1 else 2) else (if k.1 < 6 then 2 else 2))) else (if k.1 < 11 then (if k.1 < 9 then (if k.1 < 8 then 2 else 1) else (if k.1 < 10 then 2 else 2)) else (if k.1 < 13 then (if k.1 < 12 then 1 else 1) else (if k.1 < 14 then 1 else 1)))) else (if k.1 < 22 then (if k.1 < 18 then (if k.1 < 16 then 2 else (if k.1 < 17 then 3 else 4)) else (if k.1 < 20 then (if k.1 < 19 then 3 else 2) else (if k.1 < 21 then 4 else 4))) else (if k.1 < 26 then (if k.1 < 24 then (if k.1 < 23 then 2 else 3) else (if k.1 < 25 then 2 else 4)) else (if k.1 < 28 then (if k.1 < 27 then 3 else 1) else (if k.1 < 29 then 2 else 2))))) else (if k.1 < 45 then (if k.1 < 37 then (if k.1 < 33 then (if k.1 < 31 then 1 else (if k.1 < 32 then 4 else 4)) else (if k.1 < 35 then (if k.1 < 34 then 1 else 3) else (if k.1 < 36 then 3 else 4))) else (if k.1 < 41 then (if k.1 < 39 then (if k.1 < 38 then 2 else 3) else (if k.1 < 40 then 2 else 2)) else (if k.1 < 43 then (if k.1 < 42 then 1 else 3) else (if k.1 < 44 then 1 else 3)))) else (if k.1 < 52 then (if k.1 < 48 then (if k.1 < 46 then 4 else (if k.1 < 47 then 4 else 1)) else (if k.1 < 50 then (if k.1 < 49 then 3 else 2) else (if k.1 < 51 then 4 else 2))) else (if k.1 < 56 then (if k.1 < 54 then (if k.1 < 53 then 2 else 1) else (if k.1 < 55 then 4 else 1)) else (if k.1 < 58 then (if k.1 < 57 then 4 else 3) else (if k.1 < 59 then 3 else 1))))))

private def a5Wit60 (k : Fin 60) : Fin 60 :=
  (if k.1 < 30 then (if k.1 < 15 then (if k.1 < 7 then (if k.1 < 3 then (if k.1 < 1 then 0 else (if k.1 < 2 then 45 else 57)) else (if k.1 < 5 then (if k.1 < 4 then 48 else 48) else (if k.1 < 6 then 36 else 37))) else (if k.1 < 11 then (if k.1 < 9 then (if k.1 < 8 then 50 else 50) else (if k.1 < 10 then 49 else 38)) else (if k.1 < 13 then (if k.1 < 12 then 49 else 2) else (if k.1 < 14 then 0 else 1)))) else (if k.1 < 22 then (if k.1 < 18 then (if k.1 < 16 then 0 else (if k.1 < 17 then 0 else 5)) else (if k.1 < 20 then (if k.1 < 19 then 2 else 2) else (if k.1 < 21 then 3 else 4))) else (if k.1 < 26 then (if k.1 < 24 then (if k.1 < 23 then 1 else 1) else (if k.1 < 25 then 3 else 7)) else (if k.1 < 28 then (if k.1 < 27 then 9 else 9) else (if k.1 < 29 then 6 else 9))))) else (if k.1 < 45 then (if k.1 < 37 then (if k.1 < 33 then (if k.1 < 31 then 6 else (if k.1 < 32 then 10 else 0)) else (if k.1 < 35 then (if k.1 < 34 then 3 else 3) else (if k.1 < 36 then 6 else 6))) else (if k.1 < 41 then (if k.1 < 39 then (if k.1 < 38 then 4 else 10) else (if k.1 < 40 then 10 else 8)) else (if k.1 < 43 then (if k.1 < 42 then 10 else 8) else (if k.1 < 44 then 4 else 4)))) else (if k.1 < 52 then (if k.1 < 48 then (if k.1 < 46 then 11 else (if k.1 < 47 then 2 else 8)) else (if k.1 < 50 then (if k.1 < 49 then 11 else 5) else (if k.1 < 51 then 8 else 7))) else (if k.1 < 56 then (if k.1 < 54 then (if k.1 < 53 then 11 else 11) else (if k.1 < 55 then 1 else 7)) else (if k.1 < 58 then (if k.1 < 57 then 9 else 5) else (if k.1 < 59 then 7 else 5))))))

private def a5Rep60 : Fin 5 → Fin 60 := ![0, 13, 15, 16, 32]

private lemma a5Wit60_spec : ∀ i : Fin 60,
    a5Elem (a5Wit60 i) * a5Elem i * (a5Elem (a5Wit60 i))⁻¹ = a5Elem (a5Rep60 (a5Cl60 i)) :=
  forall_fin60 (by decide)

/-- The 12-element conjugacy class `5A` of `(1, 2, 3, 4, 0)` in `A_5`. -/
private def a5Class5A : Finset (Fin 60) := {16, 18, 23, 26, 34, 35, 38, 42, 44, 48, 57, 58}

private def a5Class5A_elem : Fin 12 → Fin 60
  | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 18 | ⟨2, _⟩ => 23 | ⟨3, _⟩ => 26
  | ⟨4, _⟩ => 34 | ⟨5, _⟩ => 35 | ⟨6, _⟩ => 38 | ⟨7, _⟩ => 42
  | ⟨8, _⟩ => 44 | ⟨9, _⟩ => 48 | ⟨10, _⟩ => 57 | ⟨11, _⟩ => 58

private def T_5A_int : Matrix (Fin 6) (Fin 6) ℤ :=
  ∑ i ∈ a5Class5A, alt2Std4Int (grpA5_elem i)

private lemma a5Class5A_conj : ∀ h : Fin 60, ∀ i ∈ a5Class5A,
    a5Idx (a5Elem h * a5Elem i * (a5Elem h)⁻¹) ∈ a5Class5A := by
  have hmem : ∀ i : Fin 60, i ∈ a5Class5A ↔ a5Cl60 i = 3 := forall_fin60 (by decide)
  have hdec : ∀ h : Fin 60, ∀ j : Fin 12,
      a5Cl60 (a5Idx (a5Elem h * a5Elem (a5Class5A_elem j) * (a5Elem h)⁻¹)) = 3 :=
    forall_fin60 (by decide)
  have hsurj : ∀ i : Fin 60, a5Cl60 i = 3 → ∃ j : Fin 12, a5Class5A_elem j = i :=
    forall_fin60 (by decide)
  intro h i hi
  rw [hmem] at hi ⊢
  rcases hsurj i hi with ⟨j, rfl⟩
  exact hdec h j

private lemma T_5A_comm (h : alternatingGroup (Fin 5)) :
    alt2Std4Int h.1 * T_5A_int = T_5A_int * alt2Std4Int h.1 := by
  dsimp only [T_5A_int]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  let φ : Fin 60 → Fin 60 := fun i => a5Idx (h * a5Elem i * h⁻¹)
  refine Finset.sum_bij (fun i _ => φ i) ?_ ?_ ?_ ?_
  · intro i hi
    have hh := a5Class5A_conj (a5Idx h) i hi
    rwa [a5Idx_right h] at hh
  · intro a _ b _ hab
    have h1 := congr_arg a5Elem hab
    rw [a5Idx_right, a5Idx_right] at h1
    exact a5Equiv.injective (mul_left_cancel (mul_right_cancel h1))
  · intro j hj
    have hinv := a5Class5A_conj (a5Idx h⁻¹) j hj
    rw [a5Idx_right h⁻¹, inv_inv] at hinv
    refine ⟨a5Idx (h⁻¹ * a5Elem j * h), hinv, ?_⟩
    dsimp [φ]
    rw [a5Idx_right]
    have : h * (h⁻¹ * a5Elem j * h) * h⁻¹ = a5Elem j := by group
    rw [this, a5Idx_left]
  · intro i _
    have heq : (a5Elem (φ i)).1 = h.1 * (a5Elem i).1 * h.1⁻¹ := by
      dsimp [φ]; rw [a5Idx_right]; rfl
    change alt2Std4Int h.1 * alt2Std4Int (a5Elem i).1 = alt2Std4Int (a5Elem (φ i)).1 * alt2Std4Int h.1
    rw [heq, ← map_mul, ← map_mul]
    congr 1; group

/-- Exact `ZSqrt5` multiplication for verifying `B10_±`, `C10_±` intertwiners by pure kernel `decide`. -/
private def z5mul (x y : ZSqrt5) : ZSqrt5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

private lemma z5mul_toC (x y : ZSqrt5) : (z5mul x y).toC = x.toC * y.toC := by
  have hs5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  dsimp [z5mul, ZSqrt5.toC, ZSqrt5.toR]; push_cast
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * hs5

private def z5mm {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ZSqrt5)
    (B : Matrix (Fin k) (Fin n) ZSqrt5) : Matrix (Fin m) (Fin n) ZSqrt5 :=
  Matrix.of fun i j => ZSqrt5.sumList ((List.finRange k).map fun t => z5mul (A i t) (B t j))

private lemma z5mm_toC {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ZSqrt5)
    (B : Matrix (Fin k) (Fin n) ZSqrt5) :
    (z5mm A B).map ZSqrt5.toC = A.map ZSqrt5.toC * B.map ZSqrt5.toC := by
  ext i j
  simp only [Matrix.map_apply, z5mm, Matrix.of_apply, ZSqrt5.toC_sumList, List.map_map,
    ← Fin.sum_univ_def, Matrix.mul_apply, Function.comp_apply, z5mul_toC]

private def B10p_z5 : Matrix (Fin 6) (Fin 3) ZSqrt5 :=
  ![![⟨5, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩],
    ![⟨0, -1⟩, ⟨5, 0⟩, ⟨0, 1⟩],
    ![⟨0, 1⟩, ⟨0, -1⟩, ⟨5, 0⟩],
    ![⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -3⟩],
    ![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩],
    ![⟨0, -3⟩, ⟨0, -1⟩, ⟨0, -1⟩]]

private def C10p_z5 : Matrix (Fin 3) (Fin 6) ZSqrt5 :=
  ![![⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-5, 1⟩, ⟨-5, -1⟩, ⟨0, -4⟩],
    ![⟨0, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨5, 1⟩, ⟨0, 4⟩, ⟨-5, 1⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩, ⟨0, -4⟩, ⟨5, -1⟩, ⟨5, 1⟩]]

private def B10m_z5 : Matrix (Fin 6) (Fin 3) ZSqrt5 := B10p_z5.map fun x => ⟨x.a, -x.b⟩
private def C10m_z5 : Matrix (Fin 3) (Fin 6) ZSqrt5 := C10p_z5.map fun x => ⟨x.a, -x.b⟩

private def P100_z5 (sgn : ℤ) : Matrix (Fin 6) (Fin 6) ZSqrt5 :=
  Matrix.of fun i j =>
    ⟨if i = j then 50 else 0, sgn * 5 * (T_5A_int i j - if i = j then 2 else 0)⟩

private lemma C10p_mul_B10p : z5mm C10p_z5 B10p_z5 = Matrix.of fun i j => if i = j then ⟨100, 0⟩ else ⟨0, 0⟩ := by
  decide
private lemma C10m_mul_B10m : z5mm C10m_z5 B10m_z5 = Matrix.of fun i j => if i = j then ⟨100, 0⟩ else ⟨0, 0⟩ := by
  decide
private lemma B10p_mul_C10p : z5mm B10p_z5 C10p_z5 = P100_z5 1 := by decide
private lemma B10m_mul_C10m : z5mm B10m_z5 C10m_z5 = P100_z5 (-1) := by decide

/-- Build the 3D `MonoidHom` `A_5 →* Matrix (Fin 3) (Fin 3) ℂ` for `φ_+` (`sgn = 1`) and `φ_-` (`sgn = -1`). -/
private noncomputable def phi3Hom (B10 : Matrix (Fin 6) (Fin 3) ZSqrt5)
    (C10 : Matrix (Fin 3) (Fin 6) ZSqrt5) (sgn : ℤ)
    (hCB : z5mm C10 B10 = Matrix.of fun i j => if i = j then ⟨100, 0⟩ else ⟨0, 0⟩)
    (hBC : z5mm B10 C10 = P100_z5 sgn) :
    alternatingGroup (Fin 5) →* Matrix (Fin 3) (Fin 3) ℂ :=
  let B : Matrix (Fin 6) (Fin 3) ℂ := (1 / 10 : ℂ) • B10.map ZSqrt5.toC
  let C : Matrix (Fin 3) (Fin 6) ℂ := (1 / 10 : ℂ) • C10.map ZSqrt5.toC
  let P : Matrix (Fin 6) (Fin 6) ℂ := (1 / 100 : ℂ) • (P100_z5 sgn).map ZSqrt5.toC
  have hCB_C : C * B = 1 := by
    dsimp [B, C]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← z5mm_toC, hCB]
    ext i j; fin_cases i <;> fin_cases j <;> (simp [ZSqrt5.toC, ZSqrt5.toR]; try norm_num)
  have hBC_C : B * C = P := by
    dsimp [B, C, P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← z5mm_toC, hBC]
    congr 1; norm_num
  have hP_comm : ∀ h : alternatingGroup (Fin 5), alt2Std4Hom h.1 * P = P * alt2Std4Hom h.1 := by
    intro h
    have hP_eq : P = (1 / 2 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) +
        ((sgn : ℂ) * (Real.sqrt 5 : ℂ) / 20) •
          (T_5A_int.map (Int.cast : ℤ → ℂ) - (2 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) := by
      ext i j
      simp only [P, P100_z5, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, ZSqrt5.toC, ZSqrt5.toR]
      split_ifs <;> push_cast <;> ring
    have hT_comm_C : alt2Std4Hom h.1 * T_5A_int.map (Int.cast : ℤ → ℂ) =
        T_5A_int.map (Int.cast : ℤ → ℂ) * alt2Std4Hom h.1 := by
      ext i j
      have hij := congr_arg (fun M : Matrix (Fin 6) (Fin 6) ℤ => (M i j : ℂ)) (T_5A_comm h)
      simpa [alt2Std4Hom, Matrix.mul_apply] using hij
    rw [hP_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hT_comm_C]
  { toFun := fun g => C * alt2Std4Hom g.1 * B
    map_one' := by simp [hCB_C]
    map_mul' := fun g h => by
      have hPB : P * B = B := by rw [← hBC_C, Matrix.mul_assoc, hCB_C, Matrix.mul_one]
      calc C * alt2Std4Hom (g * h).1 * B
          = C * alt2Std4Hom g.1 * alt2Std4Hom h.1 * (P * B) := by
              rw [Subgroup.coe_mul, map_mul, hPB]; simp [Matrix.mul_assoc]
        _ = C * alt2Std4Hom g.1 * (P * alt2Std4Hom h.1) * B := by
              rw [Matrix.mul_assoc (C * alt2Std4Hom g.1), ← hP_comm h]; simp [Matrix.mul_assoc]
        _ = (C * alt2Std4Hom g.1 * B) * (C * alt2Std4Hom h.1 * B) := by
              rw [← hBC_C]; simp [Matrix.mul_assoc] }

private lemma phi3Hom_trace_eq (B10 : Matrix (Fin 6) (Fin 3) ZSqrt5)
    (C10 : Matrix (Fin 3) (Fin 6) ZSqrt5) (sgn : ℤ)
    (hCB : z5mm C10 B10 = Matrix.of fun i j => if i = j then ⟨100, 0⟩ else ⟨0, 0⟩)
    (hBC : z5mm B10 C10 = P100_z5 sgn) (g : alternatingGroup (Fin 5)) :
    (phi3Hom B10 C10 sgn hCB hBC g).trace =
      (1 / 100 : ℂ) * (alt2Std4Hom g.1 * (P100_z5 sgn).map ZSqrt5.toC).trace := by
  dsimp [phi3Hom]
  have hBC_C : ((1 / 10 : ℂ) • B10.map ZSqrt5.toC) * ((1 / 10 : ℂ) • C10.map ZSqrt5.toC) =
      (1 / 100 : ℂ) • (P100_z5 sgn).map ZSqrt5.toC := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← z5mm_toC, hBC]; congr 1; norm_num
  calc ((1 / 10 : ℂ) • C10.map ZSqrt5.toC * alt2Std4Hom g.1 * ((1 / 10 : ℂ) • B10.map ZSqrt5.toC)).trace
      = (alt2Std4Hom g.1 * ((1 / 10 : ℂ) • B10.map ZSqrt5.toC) * ((1 / 10 : ℂ) • C10.map ZSqrt5.toC)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (alt2Std4Hom g.1 * ((1 / 100 : ℂ) • (P100_z5 sgn).map ZSqrt5.toC)).trace := by
          rw [Matrix.mul_assoc, hBC_C]
    _ = (1 / 100 : ℂ) * (alt2Std4Hom g.1 * (P100_z5 sgn).map ZSqrt5.toC).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact `ZSqrt5` trace `2 * φ_±` on the 5 `A_5` conjugacy classes. -/
private def phi3Trace2 (sgn : ℤ) (c : Fin 5) : ZSqrt5 :=
  match c with
  | 0 => ⟨6, 0⟩ | 1 => ⟨-2, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨1, sgn⟩ | 4 => ⟨1, -sgn⟩

private lemma phi3_rep_trace_z5 (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ c : Fin 5,
      ZSqrt5.sumList ((List.finRange 6).map fun i =>
        ZSqrt5.sumList ((List.finRange 6).map fun j =>
          ZSqrt5.smulInt (alt2Std4Int (grpA5_elem (a5Rep60 c)) i j) (P100_z5 sgn j i))) =
      ZSqrt5.smulInt 50 (phi3Trace2 sgn c) := by
  rcases hsgn with rfl | rfl <;> decide

private lemma phi3Hom_character_eq (B10 : Matrix (Fin 6) (Fin 3) ZSqrt5)
    (C10 : Matrix (Fin 3) (Fin 6) ZSqrt5) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hCB : z5mm C10 B10 = Matrix.of fun i j => if i = j then ⟨100, 0⟩ else ⟨0, 0⟩)
    (hBC : z5mm B10 C10 = P100_z5 sgn) (g : alternatingGroup (Fin 5)) :
    (repOfMatrixHom (phi3Hom B10 C10 sgn hCB hBC)).character g =
      (1 / 2 : ℂ) * (phi3Trace2 sgn (a5Cl60 (a5Idx g))).toC := by
  let ρ3 := repOfMatrixHom (phi3Hom B10 C10 sgn hCB hBC)
  have hconj : ρ3.character g = ρ3.character (a5Elem (a5Rep60 (a5Cl60 (a5Idx g)))) := by
    have h := a5Wit60_spec (a5Idx g)
    rw [a5Idx_right g] at h
    rw [← h, Representation.char_conj]
  rw [hconj, repOfMatrixHom_character, phi3Hom_trace_eq]
  have htr_z5 : (alt2Std4Hom (a5Elem (a5Rep60 (a5Cl60 (a5Idx g)))).1 * (P100_z5 sgn).map ZSqrt5.toC).trace =
      (ZSqrt5.smulInt 50 (phi3Trace2 sgn (a5Cl60 (a5Idx g)))).toC := by
    rw [← phi3_rep_trace_z5 sgn hsgn (a5Cl60 (a5Idx g)), ZSqrt5.toC_sumList, List.map_map,
      ← Fin.sum_univ_def]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Function.comp_apply, ZSqrt5.toC_sumList,
      List.map_map, ← Fin.sum_univ_def, ZSqrt5.toC_smulInt, alt2Std4Hom, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.map_apply, a5Elem]
  rw [htr_z5, ZSqrt5.toC_smulInt]; push_cast; ring

/-- Complete `A_5 = alternatingGroup (Fin 5)` dominance for ALL 5 irreps (`1, 4, 5, φ_+, φ_-`). -/
theorem order5_A5_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 5)) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 5)) ρ.character A).re ≤ A.permanent.re := by
  let cl : alternatingGroup (Fin 5) → Fin 5 := fun g => a5Cl60 (a5Idx g)
  let rep : Fin 5 → alternatingGroup (Fin 5) := fun c => a5Elem (a5Rep60 c)
  have hconj : ∀ g : alternatingGroup (Fin 5), ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro g; refine ⟨a5Elem (a5Wit60 (a5Idx g)), ?_⟩
    have h := a5Wit60_spec (a5Idx g); rwa [a5Idx_right g] at h
  let dims : Fin 5 → ℕ | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 3
  let ρs : (i : Fin 5) → Representation ℂ (alternatingGroup (Fin 5)) (Fin (dims i) → ℂ)
    | 0 => rep1D (1 : alternatingGroup (Fin 5) →* ℂ)
    | 1 => (stdRep 4).comp (alternatingGroup (Fin 5)).subtype
    | 2 => (stdRep 5).comp (sylow5ActionHom.comp (alternatingGroup (Fin 5)).subtype)
    | 3 => repOfMatrixHom (phi3Hom B10p_z5 C10p_z5 1 C10p_mul_B10p B10p_mul_C10p)
    | 4 => repOfMatrixHom (phi3Hom B10m_z5 C10m_z5 (-1) C10m_mul_B10m B10m_mul_C10m)
  -- Exact `2 * χ` character table over `ZSqrt5` for 1-line `decide` orthonormality!
  let ch2 : Fin 5 → Fin 5 → ZSqrt5
    | 0, _ => ⟨2, 0⟩
    | 1, c => match c with | 0 => ⟨8, 0⟩ | 1 => ⟨0, 0⟩ | 2 => ⟨2, 0⟩ | _ => ⟨-2, 0⟩
    | 2, c => match c with | 0 => ⟨10, 0⟩ | 1 => ⟨2, 0⟩ | 2 => ⟨-2, 0⟩ | _ => ⟨0, 0⟩
    | 3, c => phi3Trace2 1 c
    | 4, c => phi3Trace2 (-1) c
  have hch_eq : ∀ (m : Fin 5) (g : alternatingGroup (Fin 5)),
      (ρs m).character g = (1 / 2 : ℂ) * (ch2 m (cl g)).toC := by
    intro m g
    have h12 : ∀ (m' : Fin 2) (i : Fin 60),
        (match m' with
         | 0 => 2 * (((Finset.univ.filter fun x : Fin 5 => grpA5_elem i x = x).card : ℤ) - 1)
         | 1 => 2 * (((Finset.univ.filter fun x : Fin 6 => sylow5ActionHom (grpA5_elem i) x = x).card : ℤ) - 1)) =
        (ch2 (if m' = 0 then 1 else 2) (a5Cl60 i)).a := by decide
    fin_cases m
    · change (rep1D (1 : alternatingGroup (Fin 5) →* ℂ)).character g = _
      rw [rep1D_character]; simp [ch2, ZSqrt5.toC, ZSqrt5.toR]
    · change (stdRep 4).character g.1 = _
      rw [stdRep_character]
      have h := h12 0 (a5Idx g)
      have hval : grpA5_elem (a5Idx g) = g.1 := congr_arg Subtype.val (a5Idx_right g)
      have hb0 : (ch2 1 (cl g)).b = 0 := by generalize cl g = c; fin_cases c <;> rfl
      rw [hval] at h
      have hC : (2 : ℂ) * (((Finset.univ.filter fun x : Fin 5 => g.1 x = x).card : ℂ) - 1) =
          ((ch2 1 (cl g)).a : ℂ) := by exact_mod_cast h
      dsimp [ZSqrt5.toC, ZSqrt5.toR]; rw [hb0]; push_cast; linear_combination (1 / 2 : ℂ) * hC
    · change (stdRep 5).character (sylow5ActionHom g.1) = _
      rw [stdRep_character]
      have h := h12 1 (a5Idx g)
      have hval : grpA5_elem (a5Idx g) = g.1 := congr_arg Subtype.val (a5Idx_right g)
      have hb0 : (ch2 2 (cl g)).b = 0 := by generalize cl g = c; fin_cases c <;> rfl
      rw [hval] at h
      have hC : (2 : ℂ) * (((Finset.univ.filter fun x : Fin 6 => sylow5ActionHom g.1 x = x).card : ℂ) - 1) =
          ((ch2 2 (cl g)).a : ℂ) := by exact_mod_cast h
      dsimp [ZSqrt5.toC, ZSqrt5.toR]; rw [hb0]; push_cast; linear_combination (1 / 2 : ℂ) * hC
    · change (repOfMatrixHom (phi3Hom B10p_z5 C10p_z5 1 C10p_mul_B10p B10p_mul_C10p)).character g = _
      exact phi3Hom_character_eq B10p_z5 C10p_z5 1 (Or.inl rfl) C10p_mul_B10p B10p_mul_C10p g
    · change (repOfMatrixHom (phi3Hom B10m_z5 C10m_z5 (-1) C10m_mul_B10m B10m_mul_C10m)).character g = _
      exact phi3Hom_character_eq B10m_z5 C10m_z5 (-1) (Or.inr rfl) C10m_mul_B10m B10m_mul_C10m g
  have hortho_z5 : ∀ a b : Fin 5,
      ZSqrt5.sumList ((List.finRange 6).map fun q =>
        ZSqrt5.sumList ((List.finRange 10).map fun r =>
          let i : Fin 60 := ⟨10 * q.1 + r.1, by omega⟩
          z5mul (ch2 a (a5Cl60 i)) (ch2 b (a5Cl60 (a5Idx (a5Elem i)⁻¹))))) =
      if a = b then ⟨240, 0⟩ else ⟨0, 0⟩ := by decide
  have hortho : ∀ a b : Fin 5,
      ((Fintype.card (alternatingGroup (Fin 5)) : ℂ)⁻¹) *
        ∑ g : alternatingGroup (Fin 5), (ρs a).character g * (ρs b).character g⁻¹ =
        if a = b then 1 else 0 := by
    intro a b
    rw [card_a5, ← Fintype.sum_equiv a5Equiv _ _ (fun _ => rfl)]
    have hsum60 : ∀ f : Fin 60 → ℂ, ∑ i : Fin 60, f i =
        ∑ q : Fin 6, ∑ r : Fin 10, f ⟨10 * q.1 + r.1, by omega⟩ := by
      intro f; rw [← Fintype.sum_prod_type']
      let e : Fin 6 × Fin 10 ≃ Fin 60 :=
        { toFun := fun p => ⟨10 * p.1.1 + p.2.1, by omega⟩
          invFun := fun k => (⟨k.1 / 10, by omega⟩, ⟨k.1 % 10, by omega⟩)
          left_inv := fun ⟨q, r⟩ => by ext <;> dsimp <;> omega
          right_inv := fun k => by apply Fin.ext; dsimp; omega }
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    have hsum : ∑ i : Fin 60, (ρs a).character (a5Elem i) * (ρs b).character (a5Elem i)⁻¹ =
        (1 / 4 : ℂ) * (ZSqrt5.sumList ((List.finRange 6).map fun q =>
          ZSqrt5.sumList ((List.finRange 10).map fun r =>
            let i : Fin 60 := ⟨10 * q.1 + r.1, by omega⟩
            z5mul (ch2 a (a5Cl60 i)) (ch2 b (a5Cl60 (a5Idx (a5Elem i)⁻¹)))))).toC := by
      rw [hsum60, ZSqrt5.toC_sumList, List.map_map, ← Fin.sum_univ_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Function.comp_apply, ZSqrt5.toC_sumList, List.map_map, ← Fin.sum_univ_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      let i : Fin 60 := ⟨10 * q.1 + r.1, by omega⟩
      rw [hch_eq a (a5Elem i), hch_eq b (a5Elem i)⁻¹]
      simp only [cl, a5Idx_left, z5mul_toC]; ring
    change (60 : ℂ)⁻¹ * ∑ i : Fin 60, (ρs a).character (a5Elem i) * (ρs b).character (a5Elem i)⁻¹ = _
    rw [hsum, hortho_z5 a b]
    split_ifs <;> (simp [ZSqrt5.toC, ZSqrt5.toR]; try norm_num)
  obtain ⟨m₀, hm₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hm₀]
  -- Helper: `A_5` average of a pair `(m_even, m_odd)` of sign-conjugate `S_5` irreps
  have hS5_avg : ∀ (m1 m2 : Fin 7) (mA : Fin 5) (d : ℕ) (hd : 0 < d),
      s5ChInt m1 0 = d → s5ChInt m2 0 = d → (ch2 mA 0).a = 2 * d → (ch2 mA 0).b = 0 →
      (∀ k : Fin 120,
        if Equiv.Perm.sign (perm5OfFin k) = 1 then
          s5ChInt m1 k + s5ChInt m2 k = (ch2 mA (a5Cl60 (a5Fin120To60 k))).a ∧
          (ch2 mA (a5Cl60 (a5Fin120To60 k))).b = 0
        else s5ChInt m1 k + s5ChInt m2 k = 0) →
      (d_chi_H (alternatingGroup (Fin 5)) (ρs mA).character A).re ≤ A.permanent.re := by
    intro m1 m2 mA d hd h1d h2d hAd hAb hmatch
    have hm1 := s5_chInt_dominance m1 hA
    have hm2 := s5_chInt_dominance m2 hA
    have havg : d_chi_H (alternatingGroup (Fin 5)) (ρs mA).character A =
        (1 / 2 : ℂ) * ((((s5ChInt m1 0 : ℤ) : ℂ)⁻¹ *
            ∑ k : Fin 120, ((s5ChInt m1 k : ℤ) : ℂ) * permProd A (perm5OfFin k)) +
          (((s5ChInt m2 0 : ℤ) : ℂ)⁻¹ *
            ∑ k : Fin 120, ((s5ChInt m2 k : ℤ) : ℂ) * permProd A (perm5OfFin k))) := by
      unfold d_chi_H
      have h1A : (ρs mA).character 1 = (d : ℂ) := by
        rw [hch_eq mA 1]
        have hc0 : cl 1 = 0 := by decide
        rw [hc0]; dsimp [ZSqrt5.toC, ZSqrt5.toR]; rw [hAd, hAb]; push_cast; ring
      rw [h1A, h1d, h2d, ← mul_add, ← Finset.sum_add_distrib]
      have hsub :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ alternatingGroup (Fin 5)),
            (if h : σ ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨σ, h⟩ else 0) * permProd A σ =
          ∑ σ : alternatingGroup (Fin 5),
            (if h : σ.1 ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
        Finset.sum_subtype _ (fun _ => by simp) _
      rw [Finset.sum_filter] at hsub
      have hsub' : ∑ σ : alternatingGroup (Fin 5), (ρs mA).character σ * permProd A σ.1 =
          ∑ k : Fin 120,
            (if h : perm5OfFin k ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨perm5OfFin k, h⟩ else 0) *
              permProd A (perm5OfFin k) := by
        have hperm := Fintype.sum_equiv perm5Equiv
          (fun k => (if h : perm5OfFin k ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨perm5OfFin k, h⟩ else 0) * permProd A (perm5OfFin k))
          (fun σ => (if h : σ ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨σ, h⟩ else 0) * permProd A σ)
          (fun _ => rfl)
        rw [hperm]
        have hrhs : ∑ σ : Equiv.Perm (Fin 5),
            (if σ ∈ alternatingGroup (Fin 5) then
              (if h : σ ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨σ, h⟩ else 0) * permProd A σ
            else 0) =
            ∑ σ : Equiv.Perm (Fin 5),
              (if h : σ ∈ alternatingGroup (Fin 5) then (ρs mA).character ⟨σ, h⟩ else 0) * permProd A σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases h : σ ∈ alternatingGroup (Fin 5) <;> simp [h]
        rw [hrhs] at hsub
        rw [hsub]
        exact fintype_sum_congr_inst fun σ => by simp only [dif_pos σ.2]
      rw [fintype_sum_congr_inst (i2 := inferInstance) (fun _ => rfl), hsub']
      simp only [Int.cast_natCast]
      rw [← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk := hmatch k
      by_cases hs : Equiv.Perm.sign (perm5OfFin k) = 1
      · rw [if_pos hs] at hmk
        have hmem : perm5OfFin k ∈ alternatingGroup (Fin 5) := hs
        rw [dif_pos hmem, hch_eq mA ⟨perm5OfFin k, hmem⟩]
        have hcl : cl ⟨perm5OfFin k, hmem⟩ = a5Cl60 (a5Fin120To60 k) := by
          simp [cl, a5Idx, finOfPerm5_perm5OfFin]
        rw [hcl]; dsimp [ZSqrt5.toC, ZSqrt5.toR]; rw [hmk.2]
        have hC : ((s5ChInt m1 k : ℤ) : ℂ) + ((s5ChInt m2 k : ℤ) : ℂ) =
            ((ch2 mA (a5Cl60 (a5Fin120To60 k))).a : ℂ) := by exact_mod_cast hmk.1
        push_cast; linear_combination -(1 / 2 : ℂ) * permProd A (perm5OfFin k) * hC
      · rw [if_neg hs] at hmk
        have hmem : perm5OfFin k ∉ alternatingGroup (Fin 5) := hs
        rw [dif_neg hmem, zero_mul]
        have hC : ((s5ChInt m1 k : ℤ) : ℂ) + ((s5ChInt m2 k : ℤ) : ℂ) = 0 := by exact_mod_cast hmk
        linear_combination -(1 / 2 : ℂ) * permProd A (perm5OfFin k) * hC
    rw [havg]
    have hre : ((1 / 2 : ℂ) * ((((s5ChInt m1 0 : ℤ) : ℂ)⁻¹ *
            ∑ k : Fin 120, ((s5ChInt m1 k : ℤ) : ℂ) * permProd A (perm5OfFin k)) +
          (((s5ChInt m2 0 : ℤ) : ℂ)⁻¹ *
            ∑ k : Fin 120, ((s5ChInt m2 k : ℤ) : ℂ) * permProd A (perm5OfFin k)))).re =
        ((((s5ChInt m1 0 : ℤ) : ℂ)⁻¹ *
            ∑ k : Fin 120, ((s5ChInt m1 k : ℤ) : ℂ) * permProd A (perm5OfFin k)).re +
         (((s5ChInt m2 0 : ℤ) : ℂ)⁻¹ *
            ∑ k : Fin 120, ((s5ChInt m2 k : ℤ) : ℂ) * permProd A (perm5OfFin k)).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith
  -- Direct `φ_+` dominance from `cert_a5_phip_nonneg`
  have hphip : ∀ {B : Matrix (Fin 5) (Fin 5) ℂ}, B.PosSemidef →
      (d_chi_H (alternatingGroup (Fin 5)) (ρs 3).character B).re ≤ B.permanent.re := by
    intro B hB
    refine dominance_of_cert5_C (alternatingGroup (Fin 5)) (ρs 3).character
      (fun k => (cert_a5_phip_target k).toC) cert_a5_phip_scale (by decide) ?_ (cert_a5_phip_nonneg hB)
    intro k
    have hd : ∀ k : Fin 120,
        ZSqrt5.smulInt 6 (cert_a5_phip_target k) =
          if Equiv.Perm.sign (perm5OfFin k) = 1 then
            let c := a5Cl60 (a5Fin120To60 k)
            let t := phi3Trace2 1 c
            ZSqrt5.smulInt (cert_a5_phip_scale : ℤ) ⟨6 - t.a, -t.b⟩
          else ZSqrt5.smulInt (cert_a5_phip_scale : ℤ) ⟨6, 0⟩ := forall_fin120 (by decide)
    have hdk := congr_arg ZSqrt5.toC (hd k)
    rw [ZSqrt5.toC_smulInt] at hdk
    by_cases hs : Equiv.Perm.sign (perm5OfFin k) = 1
    · have hm : perm5OfFin k ∈ alternatingGroup (Fin 5) := hs
      rw [if_pos hs, ZSqrt5.toC_smulInt] at hdk
      rw [dif_pos hm, hch_eq 3 1, hch_eq 3 ⟨perm5OfFin k, hm⟩]
      have hcl1 : cl 1 = 0 := by decide
      have hclk : cl ⟨perm5OfFin k, hm⟩ = a5Cl60 (a5Fin120To60 k) := by
        simp [cl, a5Idx, finOfPerm5_perm5OfFin]
      rw [hcl1, hclk]
      dsimp [ch2, phi3Trace2, ZSqrt5.toC, ZSqrt5.toR] at hdk ⊢
      push_cast at hdk ⊢
      linear_combination (1 / 6 : ℂ) * hdk
    · have hm : perm5OfFin k ∉ alternatingGroup (Fin 5) := hs
      rw [if_neg hs, ZSqrt5.toC_smulInt] at hdk
      rw [dif_neg hm]
      dsimp [ZSqrt5.toC, ZSqrt5.toR] at hdk ⊢
      push_cast at hdk ⊢
      linear_combination (1 / 6 : ℂ) * hdk
  fin_cases m₀
  · exact hS5_avg 0 1 0 1 (by norm_num) (by decide) (by decide) rfl rfl (forall_fin120 (by decide))
  · exact hS5_avg 2 3 1 4 (by norm_num) (by decide) (by decide) rfl rfl (forall_fin120 (by decide))
  · exact hS5_avg 4 5 2 5 (by norm_num) (by decide) (by decide) rfl rfl (forall_fin120 (by decide))
  · exact hphip hA
  · -- `φ_-` = conjugate of `φ_+` by `Equiv.swap 0 1`!
    let sw : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1
    have hconj_eq : conjSubgroup sw (alternatingGroup (Fin 5)) = alternatingGroup (Fin 5) := by
      ext σ
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        change Equiv.Perm.sign (sw * τ * sw⁻¹) = 1
        simp [map_mul, show Equiv.Perm.sign τ = 1 from hτ]
      · intro hσ
        refine ⟨sw⁻¹ * σ * sw, ?_, by simp; group⟩
        change Equiv.Perm.sign (sw⁻¹ * σ * sw) = 1
        simp [map_mul, show Equiv.Perm.sign σ = 1 from hσ]
    have hswap_cl : ∀ i : Fin 60,
        a5Cl60 (a5Fin120To60 (finOfPerm5 (sw⁻¹ * grpA5_elem i * sw))) =
          match a5Cl60 i with | 3 => 4 | 4 => 3 | c => c := forall_fin60 (by decide)
    have hd_eq : d_chi_H (alternatingGroup (Fin 5)) (ρs 4).character A =
        d_chi_H (alternatingGroup (Fin 5)) (ρs 3).character (A.submatrix sw sw) := by
      rw [← d_chi_H_conj sw (alternatingGroup (Fin 5)) (ρs 3).character A]
      unfold d_chi_H
      have h14 : (ρs 4).character 1 = 3 := by
        rw [hch_eq 4 1, show cl 1 = 0 by decide]; simp [ch2, phi3Trace2, ZSqrt5.toC, ZSqrt5.toR]; norm_num
      have h13 : (ρs 3).character 1 = 3 := by
        rw [hch_eq 3 1, show cl 1 = 0 by decide]; simp [ch2, phi3Trace2, ZSqrt5.toC, ZSqrt5.toR]; norm_num
      dsimp only
      rw [h14, map_one, h13]
      refine congrArg ((3 : ℂ)⁻¹ * ·) ?_
      rw [fintype_sum_congr_inst (i2 := inferInstance) (fun _ => rfl)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun σ => by rw [hconj_eq]) _ _ fun g => ?_
      refine congrArg (· * permProd A g.1) ?_
      rw [hch_eq 4 g, hch_eq 3]
      have hcl_symm : cl ((conjSubgroupEquiv sw (alternatingGroup (Fin 5))).symm
          ((Equiv.subtypeEquivRight fun σ => by rw [hconj_eq]) g)) =
          match cl g with | 3 => 4 | 4 => 3 | c => c := by
        have h := hswap_cl (a5Idx g)
        have hval : grpA5_elem (a5Idx g) = g.1 := congr_arg Subtype.val (a5Idx_right g)
        rw [hval] at h
        exact h
      rw [hcl_symm]
      have hch_swap : ∀ c : Fin 5, ch2 4 c = ch2 3 (match c with | 3 => 4 | 4 => 3 | c => c) := by decide
      exact congr_arg (fun z : ZSqrt5 => (1 / 2 : ℂ) * z.toC) (hch_swap (cl g))
    rw [hd_eq, ← permanent_submatrix_perm A sw]
    exact hphip (hA.submatrix sw)

/-! ## 5. Complete `S_5` Subgroup Lattice Classification & Main Order-5 Theorem -/

private lemma s5_five_cycle_conj : ∀ k : Fin 120,
    perm5OfFin k ^ 5 = 1 → perm5OfFin k ≠ 1 →
      perm5OfFin (s5Wit k) * perm5OfFin k * (perm5OfFin (s5Wit k))⁻¹ = perm5OfFin 33 :=
  forall_fin120 (by decide)

private lemma grpC5_elem_eq_pow : ∀ i : Fin 5, grpC5_elem i = perm5OfFin 33 ^ i.1 := by decide

private lemma f20_out_d5_gen : ∀ i : Fin 20, grpF20_elem i ∉ d5List →
    ∀ j : Fin 20, ∃ (a : Fin 5) (b : Fin 4), grpC5_elem a * grpF20_elem i ^ b.1 = grpF20_elem j := by
  decide

private lemma grpC5_elem_even : ∀ i : Fin 5, Equiv.Perm.sign (grpC5_elem i) = 1 := by decide

private lemma perm5_33_mem_c5 : perm5OfFin 33 ∈ canonC5 := by
  show perm5OfFin 33 ∈ grpC5_list; decide

private lemma s5_norm_c5_le_f20 : ∀ k : Fin 120,
    perm5OfFin k * perm5OfFin 33 * (perm5OfFin k)⁻¹ ∈ grpC5_list →
    perm5OfFin k ∈ grpF20_list := forall_fin120 (by decide)

private lemma perm2_cases_dec : ∀ x : Equiv.Perm (Fin 2), x = 1 ∨ x = Equiv.swap 0 1 := by decide

private lemma perm2_rel_dec : ∀ x y : Equiv.Perm (Fin 2), x = y ∨ x = Equiv.swap 0 1 * y := by decide

private lemma perm2_card_dec : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide

private lemma perm3_card_dec5 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

private lemma perm3_involution_fix5 : ∀ σ : Equiv.Perm (Fin 3), σ * σ = 1 → ∃ k : Fin 3, σ k = k := by
  decide

private lemma perm3_even_sq : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
    ∃ γ : Equiv.Perm (Fin 3), γ * γ = σ := by decide

/-- **Complete Order-5 Subgroup Permanental Dominance:**
For EVERY subgroup `H ≤ S_5`, EVERY finite-dimensional irreducible complex representation `ρ`
of `H`, and EVERY `5 × 5` Hermitian PSD matrix `A`, `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. -/
theorem order5_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 5)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  -- Case 1: `H` fixes a point `i : Fin 5` => conjugate to `0` => `dominance_of_fixes_zero` + `order4_all_subgroups`
  by_cases hfix : ∃ i : Fin 5, ∀ σ ∈ H, σ i = i
  · rcases hfix with ⟨i, hi⟩
    let π : Equiv.Perm (Fin 5) := Equiv.swap 0 i
    refine dominance_of_conjSubgroup π H ?_ ρ hA
    intro ρ' _ B hB
    refine dominance_of_fixes_zero (conjSubgroup π H) ?_ (fun K ρ4 _ C hC => order4_all_subgroups K ρ4 hC) ρ' hB
    intro τ hτ; rcases hτ with ⟨σ, hσ, rfl⟩; simp [π, hi σ hσ]
  · push Not at hfix
    -- Case 2 vs Case 3: transitive vs intransitive (with no fixed point)
    by_cases htrans : ∀ i j : Fin 5, ∃ σ ∈ H, σ i = j
    · -- Case 3: `H` is transitive on `Fin 5` => `5 ∣ |H|` => Cauchy gives a 5-cycle => conjugate `canonC5 ≤ H'`
      have h5dvd : 5 ∣ Fintype.card H := by
        have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : Fin 5)
        have hfull : Fintype.card (MulAction.orbit H (0 : Fin 5)) = 5 := by
          have heq : (MulAction.orbit H (0 : Fin 5) : Set (Fin 5)) = Set.univ := by
            ext j; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
            rcases htrans 0 j with ⟨σ, hσ, h0j⟩; exact ⟨⟨σ, hσ⟩, h0j⟩
          rw [Fintype.card_of_subtype Finset.univ (fun x => by rw [heq]; simp)]; simp
        rw [hfull] at horb
        exact ⟨Fintype.card (MulAction.stabilizer H (0 : Fin 5)), horb.symm⟩
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      obtain ⟨g5, hg5_ord⟩ := exists_prime_orderOf_dvd_card 5 h5dvd
      have hg5_pow : g5.1 ^ 5 = 1 := by
        have h1 : g5 ^ 5 = 1 := by
          have h := pow_orderOf_eq_one g5
          rwa [hg5_ord] at h
        exact congr_arg Subtype.val h1
      have hg5_ne : g5.1 ≠ 1 := fun h => by
        have : g5 = 1 := Subtype.ext h
        rw [this, orderOf_one] at hg5_ord; norm_num at hg5_ord
      have hex_conj : ∃ π : Equiv.Perm (Fin 5), π * g5.1 * π⁻¹ = perm5OfFin 33 := by
        refine ⟨perm5OfFin (s5Wit (finOfPerm5 g5.1)), ?_⟩
        have h := s5_five_cycle_conj (finOfPerm5 g5.1) (by rwa [perm5OfFin_finOfPerm5]) (by rwa [perm5OfFin_finOfPerm5])
        rwa [perm5OfFin_finOfPerm5] at h
      rcases hex_conj with ⟨π, hπ⟩
      refine dominance_of_conjSubgroup π H ?_ ρ hA
      intro ρ' _ B hB
      let H' := conjSubgroup π H
      have hc_mem : perm5OfFin 33 ∈ H' := ⟨g5.1, g5.2, hπ⟩
      have hC5_le : canonC5 ≤ H' := by
        intro σ hσ
        rcases List.mem_map.mp hσ with ⟨i, _, rfl⟩
        rw [grpC5_elem_eq_pow i]; exact H'.pow_mem hc_mem i.1
      -- Split on whether `H' ≤ canonF20` (the normalizer of `canonC5` in `S_5`)
      by_cases hleF20 : H' ≤ canonF20
      · have h5_dvd' : 5 ∣ Fintype.card H' := by
          have := Subgroup.card_dvd_of_le hC5_le
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonC5] at this
        have h_dvd20 : Fintype.card H' ∣ 20 := by
          have := Subgroup.card_dvd_of_le hleF20
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonF20] at this
        have hcases : Fintype.card H' = 5 ∨ Fintype.card H' = 10 ∨ Fintype.card H' = 20 := by
          rcases h5_dvd' with ⟨q, hq⟩
          have hqle : q ≤ 4 := by have := Nat.le_of_dvd (by norm_num) h_dvd20; omega
          interval_cases q <;> simp_all
        rcases hcases with h5 | h10 | h20
        · have heq : H' = canonC5 :=
            (Subgroup.eq_of_le_of_card_ge hC5_le
              (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h5, card_canonC5])).symm
          exact dominance_of_eq heq ρ' fun ρ'' _ => order5_C5_dominance ρ'' hB
        · -- `|H'| = 10` and `canonC5 ≤ H' ≤ canonF20` => `H' = canonD5`!
          have hleD5 : H' ≤ canonD5 := by
            intro σ hσ
            by_contra hnD5
            have hσF : σ ∈ canonF20 := hleF20 hσ
            have hallF20 : canonF20 ≤ H' := by
              intro τ hτ
              rcases List.mem_map.mp hτ with ⟨j, _, rfl⟩
              have hval : grpF20_elem (f20Idx ⟨σ, hσF⟩) = σ := congr_arg Subtype.val (f20Idx_right ⟨σ, hσF⟩)
              rcases f20_out_d5_gen (f20Idx ⟨σ, hσF⟩) (by rwa [hval]) j with ⟨a, b, hab⟩
              rw [hval] at hab; rw [← hab]
              exact H'.mul_mem (hC5_le (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)) (H'.pow_mem hσ b.1)
            have hle20 := Subgroup.card_le_of_le hallF20
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonF20, h10] at hle20
            omega
          have heq : H' = canonD5 :=
            Subgroup.eq_of_le_of_card_ge hleD5
              (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h10, card_canonD5])
          exact dominance_of_eq heq ρ' fun ρ'' _ => order5_D5_dominance ρ'' hB
        · have heq : H' = canonF20 :=
            Subgroup.eq_of_le_of_card_ge hleF20
              (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h20, card_canonF20])
          exact dominance_of_eq heq ρ' fun ρ'' _ => order5_F20_dominance ρ'' hB
      · -- `∃ g ∈ H', g ∉ canonF20` => `K = H' ⊓ A_5` has ≥ 2 Sylow-5 subgroups => `|K| = 60` => `A_5 ≤ H'`!
        have hex_out : ∃ g ∈ H', g ∉ canonF20 := by
          by_contra hall; push Not at hall; exact hleF20 hall
        rcases hex_out with ⟨g, hgH, hgnF⟩
        let K : Subgroup (Equiv.Perm (Fin 5)) := H' ⊓ alternatingGroup (Fin 5)
        have hC5_le_A5 : canonC5 ≤ alternatingGroup (Fin 5) := by
          intro σ hσ; rcases List.mem_map.mp hσ with ⟨i, _, rfl⟩
          exact grpC5_elem_even i
        have hC5_le_K : canonC5 ≤ K := le_inf hC5_le hC5_le_A5
        have hconjC5_le_K : conjSubgroup g canonC5 ≤ K := by
          intro τ hτ
          rcases hτ with ⟨σ, hσ, rfl⟩
          refine ⟨H'.mul_mem (H'.mul_mem hgH (hC5_le hσ)) (H'.inv_mem hgH), ?_⟩
          change Equiv.Perm.sign (g * σ * g⁻¹) = 1
          simp [map_mul, show Equiv.Perm.sign σ = 1 from hC5_le_A5 hσ]
        have hC5_ne_conj : conjSubgroup g canonC5 ≠ canonC5 := by
          intro heq
          have hmem : g * perm5OfFin 33 * g⁻¹ ∈ grpC5_list := by
            have : g * perm5OfFin 33 * g⁻¹ ∈ conjSubgroup g canonC5 :=
              ⟨perm5OfFin 33, perm5_33_mem_c5, rfl⟩
            rwa [heq] at this
          have h := s5_norm_c5_le_f20 (finOfPerm5 g) (by rwa [perm5OfFin_finOfPerm5])
          rw [perm5OfFin_finOfPerm5] at h
          exact hgnF h
        -- Count Sylow-5 subgroups of `K`: `P1 = canonC5.subgroupOf K`, `P2 = (conjSubgroup g canonC5).subgroupOf K`
        have hK_dvd60 : Fintype.card K ∣ 60 := by
          have := Subgroup.card_dvd_of_le (inf_le_right : K ≤ alternatingGroup (Fin 5))
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_a5] at this
        have h5_dvd_K : 5 ∣ Fintype.card K := by
          have := Subgroup.card_dvd_of_le hC5_le_K
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonC5] at this
        have h25_ndvd_K : ¬ (25 ∣ Fintype.card K) := fun h => by
          have h60 := dvd_trans h hK_dvd60; omega
        -- Therefore any order-5 subgroup of `K` IS a Sylow-5 subgroup of `K`!
        let P1_sub : Subgroup K := canonC5.subgroupOf K
        let P2_sub : Subgroup K := (conjSubgroup g canonC5).subgroupOf K
        have hP1_card : Nat.card P1_sub = 5 := by
          have he : P1_sub ≃* canonC5 :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hC5_le_K y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          rw [Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card, card_canonC5]
        have hP2_card : Nat.card P2_sub = 5 := by
          have he : P2_sub ≃* conjSubgroup g canonC5 :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hconjC5_le_K y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          rw [Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card,
            ← Fintype.card_congr (conjSubgroupEquiv g canonC5).toEquiv, card_canonC5]
        have hP1_ne_P2 : P1_sub ≠ P2_sub := by
          intro h; apply hC5_ne_conj; ext σ
          constructor
          · intro hσ
            have : (⟨σ, hconjC5_le_K hσ⟩ : K) ∈ P2_sub := hσ
            rw [← h] at this; exact this
          · intro hσ
            have : (⟨σ, hC5_le_K hσ⟩ : K) ∈ P1_sub := hσ
            rw [h] at this; exact this
        have hP1_5 : IsPGroup 5 P1_sub := IsPGroup.of_card (n := 1) (by rw [hP1_card]; norm_num)
        have hP2_5 : IsPGroup 5 P2_sub := IsPGroup.of_card (n := 1) (by rw [hP2_card]; norm_num)
        obtain ⟨S1, hS1⟩ := hP1_5.exists_le_sylow
        obtain ⟨S2, hS2⟩ := hP2_5.exists_le_sylow
        have hS_card : ∀ S : Sylow 5 K, Nat.card S = 5 := by
          intro S
          have hcardS := Sylow.card_eq_multiplicity S
          have hfac : (Nat.card K).factorization 5 = 1 := by
            rw [Nat.card_eq_fintype_card]
            have hKpos : Fintype.card K ≠ 0 := Fintype.card_ne_zero
            have hge1 : 1 ≤ (Fintype.card K).factorization 5 :=
              (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hKpos).mp (by simpa using h5_dvd_K)
            have hlt2 : (Fintype.card K).factorization 5 < 2 := by
              by_contra hge2; push Not at hge2
              have h25 : 5 ^ 2 ∣ Fintype.card K :=
                (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hKpos).mpr hge2
              exact h25_ndvd_K (by norm_num at h25; exact h25)
            omega
          rw [hfac, pow_one] at hcardS; exact hcardS
        have hS1_eq : (S1 : Subgroup K) = P1_sub :=
          (Subgroup.eq_of_le_of_card_ge hS1 (by rw [hS_card S1, hP1_card])).symm
        have hS2_eq : (S2 : Subgroup K) = P2_sub :=
          (Subgroup.eq_of_le_of_card_ge hS2 (by rw [hS_card S2, hP2_card])).symm
        have hS1_ne_S2 : S1 ≠ S2 := fun h => hP1_ne_P2 (by rw [← hS1_eq, ← hS2_eq, h])
        have hnsyl_ge2 : 2 ≤ Fintype.card (Sylow 5 K) := by
          have : ({S1, S2} : Finset (Sylow 5 K)).card = 2 := Finset.card_pair hS1_ne_S2
          exact this ▸ Finset.card_le_univ _
        have hnsyl_mod : Fintype.card (Sylow 5 K) ≡ 1 [MOD 5] := by
          simpa [Nat.card_eq_fintype_card] using card_sylow_modEq_one 5 K
        have hnsyl_dvd_idx : Fintype.card (Sylow 5 K) ∣ S1.1.index := by
          simpa [Nat.card_eq_fintype_card] using S1.card_dvd_index
        have hnsyl_ge6 : 6 ≤ Fintype.card (Sylow 5 K) := by
          have hmod : Fintype.card (Sylow 5 K) % 5 = 1 := hnsyl_mod
          omega
        have hmul_dvd : 5 * Fintype.card (Sylow 5 K) ∣ Fintype.card K := by
          have hmul := S1.1.card_mul_index
          rw [hS_card S1, Nat.card_eq_fintype_card] at hmul
          rw [← hmul]
          exact Nat.mul_dvd_mul_left 5 hnsyl_dvd_idx
        have hK_ge30 : 30 ≤ Fintype.card K := by
          have hle := Nat.le_of_dvd Fintype.card_pos hmul_dvd
          omega
        have hK_30_or_60 : Fintype.card K = 30 ∨ Fintype.card K = 60 := by
          have hle := Nat.le_of_dvd (by norm_num) hK_dvd60
          rcases h5_dvd_K with ⟨q, hq⟩
          have hq_lo : 6 ≤ q := by omega
          have hq_hi : q ≤ 12 := by omega
          interval_cases q <;> simp_all
        have hK_eq60 : Fintype.card K = 60 := by
          rcases hK_30_or_60 with h30 | h60
          · -- Index-2 subgroup of `A_5` contradicts `alternatingGroup.normal_subgroup_eq_bot_or_eq_top`!
            exfalso
            let L : Subgroup (alternatingGroup (Fin 5)) := K.subgroupOf (alternatingGroup (Fin 5))
            have hL_card : Nat.card L = 30 := by
              have he : L ≃* K :=
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_mul' := fun _ _ => rfl }
              rw [Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card, h30]
            have hL_idx : L.index = 2 := by
              have hmul := L.card_mul_index
              rw [hL_card, Nat.card_eq_fintype_card, card_a5] at hmul; omega
            have : L.Normal := Subgroup.normal_of_index_eq_two hL_idx
            rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by simp) (N := L) with hbot | htop
            · rw [hbot, Subgroup.card_bot] at hL_card; omega
            · rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, card_a5] at hL_card
              omega
          · exact h60
        have hA5_le : alternatingGroup (Fin 5) ≤ H' := by
          have hK_eq_A5 : K = alternatingGroup (Fin 5) :=
            Subgroup.eq_of_le_of_card_ge inf_le_right
              (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hK_eq60, card_a5])
          rw [← hK_eq_A5]; exact inf_le_left
        have h60_dvd : 60 ∣ Fintype.card H' := by
          have := Subgroup.card_dvd_of_le hA5_le
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_a5] at this
        have h_dvd120 : Fintype.card H' ∣ 120 := by
          have h := Subgroup.card_subgroup_dvd_card H'
          have h120 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
            rw [← Fintype.card_congr perm5Equiv]; simp
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h120] at h
          exact h
        have h60_or_120 : Fintype.card H' = 60 ∨ Fintype.card H' = 120 := by
          rcases h60_dvd with ⟨q, hq⟩
          have hle := Nat.le_of_dvd (by norm_num) h_dvd120
          have hqle : q ≤ 2 := by omega
          interval_cases q <;> simp_all
        rcases h60_or_120 with h60 | h120
        · have heq : H' = alternatingGroup (Fin 5) :=
            (Subgroup.eq_of_le_of_card_ge hA5_le
              (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h60, card_a5])).symm
          exact dominance_of_eq heq ρ' fun ρ'' _ => order5_A5_dominance ρ'' hB
        · have htop : H' = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            rw [Nat.card_eq_fintype_card, h120]
            rw [Nat.card_eq_fintype_card, ← Fintype.card_congr perm5Equiv]; simp
          exact dominance_of_eq htop ρ' fun ρ'' _ => order5_S5_dominance ρ'' hB
    · -- Case 2: Intransitive with no fixed point => has a 2-element invariant subset => `S_2 × H_3` or `S_3^diag`!
      push Not at htrans
      rcases htrans with ⟨i0, j0, hij0⟩
      let O : Finset (Fin 5) := Finset.univ.filter fun y => ∃ σ ∈ H, σ i0 = y
      have hi0_mem : i0 ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, H.one_mem, rfl⟩⟩
      have hj0_nmem : j0 ∉ O := fun h => by
        rcases (Finset.mem_filter.mp h).2 with ⟨σ, hσ, heq⟩; exact hij0 σ hσ heq
      have hO_inv : ∀ σ ∈ H, ∀ y ∈ O, σ y ∈ O := by
        intro σ hσ y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨τ, hτ, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ * τ, H.mul_mem hσ hτ, rfl⟩⟩
      have hO_gt1 : 1 < O.card := by
        rcases hfix i0 with ⟨σ, hσ, hne⟩
        have hσi : σ i0 ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, hσ, rfl⟩⟩
        have hsub : ({i0, σ i0} : Finset (Fin 5)) ⊆ O := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({i0, σ i0} : Finset (Fin 5)).card = 2 := Finset.card_pair hne.symm
        have := Finset.card_le_card hsub; omega
      have hO_lt5 : O.card < 5 := by
        have hlt : O ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hj0_nmem (h ▸ Finset.mem_univ j0)
        simpa using Finset.card_lt_card hlt
      have hO_ne4 : O.card ≠ 4 := by
        intro h4
        have hc1 : (Finset.univ \ O).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
          simp [h4] at hadd; omega
        rcases Finset.card_eq_one.mp hc1 with ⟨z, hz⟩
        rcases hfix z with ⟨σ, hσ, hne⟩
        have hz_nmem : z ∉ O := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).2
        have hσz_nmem : σ z ∉ O := fun h => by
          have : σ⁻¹ (σ z) ∈ O := hO_inv σ⁻¹ (H.inv_mem hσ) (σ z) h
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this; exact hz_nmem this
        have hσz_mem : σ z ∈ ({z} : Finset (Fin 5)) := by
          rw [← hz, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hσz_nmem⟩
        exact hne (Finset.mem_singleton.mp hσz_mem)
      let P : Finset (Fin 5) := if O.card = 2 then O else Finset.univ \ O
      have hP_card : P.card = 2 := by
        dsimp only [P]; split_ifs with h2
        · exact h2
        · have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
          simp at hadd; omega
      have hP_inv : ∀ σ ∈ H, ∀ y ∈ P, σ y ∈ P := by
        intro σ hσ y hy
        dsimp only [P] at hy ⊢; split_ifs at hy ⊢ with h2
        · exact hO_inv σ hσ y hy
        · rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨Finset.mem_univ _, fun h => hy.2 ?_⟩
          have := hO_inv σ⁻¹ (H.inv_mem hσ) (σ y) h
          rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
      have hexπ : ∃ π : Equiv.Perm (Fin 5), π 0 ∈ P ∧ π 1 ∈ P := by
        rcases Finset.card_eq_two.mp hP_card with ⟨a, b, hab, hPab⟩
        let π₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 a
        let b' : Fin 5 := π₁⁻¹ b
        have hb'_ne0 : b' ≠ 0 := fun h => hab (by
          have : b = π₁ 0 := by rw [← h]; dsimp only [b']; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simpa [π₁] using this.symm)
        let π : Equiv.Perm (Fin 5) := π₁ * Equiv.swap 1 b'
        refine ⟨π, ?_, ?_⟩
        · have h0 : π 0 = a := by
            simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hb'_ne0.symm]
            simp [π₁]
          rw [h0, hPab]; simp
        · have h1 : π 1 = b := by
            simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left, b', Equiv.Perm.inv_def,
              Equiv.apply_symm_apply]
          rw [h1, hPab]; simp
      rcases hexπ with ⟨π, hπ0, hπ1⟩
      refine dominance_of_conjSubgroup π⁻¹ H ?_ ρ hA
      intro ρ' _ B hB
      let H' := conjSubgroup π⁻¹ H
      have hP_pair : P = {π 0, π 1} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hP_card, Finset.card_pair (fun h => by have := π.injective h; simp at this)]
      have hH'_nofix : ∀ i : Fin 5, ∃ τ ∈ H', τ i ≠ i := by
        intro i; rcases hfix (π i) with ⟨σ, hσ, hne⟩
        refine ⟨π⁻¹ * σ * π⁻¹⁻¹, ⟨σ, hσ, rfl⟩, fun heq => hne ?_⟩
        have h1 := congr_arg π heq
        simpa [Equiv.Perm.mul_apply] using h1
      have hH'_le_embed : ∀ τ ∈ H', ∃ α : Equiv.Perm (Fin 2), ∃ β : Equiv.Perm (Fin 3),
          embed23 α β = τ := by
        intro τ hτ
        rcases hτ with ⟨σ, hσ, rfl⟩
        let τ0 : Equiv.Perm (Fin 5) := π⁻¹ * σ * π⁻¹⁻¹
        have hlt2 : ∀ x : Fin 5, x.1 < 2 → (τ0 x).1 < 2 := by
          intro x hx
          have hxP : π x ∈ P := by
            have hx01 : x.1 = 0 ∨ x.1 = 1 := by omega
            rcases hx01 with h | h
            · rw [show x = 0 from Fin.ext h]; exact hπ0
            · rw [show x = 1 from Fin.ext h]; exact hπ1
          have hσx : σ (π x) ∈ P := hP_inv σ hσ (π x) hxP
          rw [hP_pair] at hσx; simp only [Finset.mem_insert, Finset.mem_singleton] at hσx
          rcases hσx with h | h <;> simp [τ0, Equiv.Perm.mul_apply, h]
        have hge2 : ∀ x : Fin 5, ¬ (x.1 < 2) → ¬ ((τ0 x).1 < 2) := by
          intro x hx hlt
          have hyP : π (τ0 x) ∈ P := by
            have hy01 : (τ0 x).1 = 0 ∨ (τ0 x).1 = 1 := by omega
            rcases hy01 with h | h
            · rw [show τ0 x = 0 from Fin.ext h]; exact hπ0
            · rw [show τ0 x = 1 from Fin.ext h]; exact hπ1
          have hσy : π x ∈ P := by
            have h1 := hP_inv σ⁻¹ (H.inv_mem hσ) _ hyP
            simpa [τ0, Equiv.Perm.mul_apply] using h1
          rw [hP_pair] at hσy; simp only [Finset.mem_insert, Finset.mem_singleton] at hσy
          rcases hσy with h | h
          · have : x = 0 := π.injective h; subst this; simp at hx
          · have : x = 1 := π.injective h; subst this; simp at hx
        have hlt2_inv : ∀ x : Fin 5, x.1 < 2 → (τ0.symm x).1 < 2 := by
          intro x hx
          have hsym : τ0.symm = π⁻¹ * σ⁻¹ * π⁻¹⁻¹ := by
            rw [← Equiv.Perm.inv_def]; dsimp [τ0]; group
          rw [hsym]
          have hxP : π x ∈ P := by
            have hx01 : x.1 = 0 ∨ x.1 = 1 := by omega
            rcases hx01 with h | h
            · rw [show x = 0 from Fin.ext h]; exact hπ0
            · rw [show x = 1 from Fin.ext h]; exact hπ1
          have hσx := hP_inv σ⁻¹ (H.inv_mem hσ) (π x) hxP
          rw [hP_pair] at hσx; simp only [Finset.mem_insert, Finset.mem_singleton] at hσx
          rcases hσx with h | h <;> simp [Equiv.Perm.mul_apply, h]
        have hge2_inv : ∀ x : Fin 5, ¬ (x.1 < 2) → ¬ ((τ0.symm x).1 < 2) := by
          intro x hx hlt
          have h1 := hlt2 (τ0.symm x) hlt
          rw [Equiv.apply_symm_apply] at h1
          exact hx h1
        let α : Equiv.Perm (Fin 2) :=
          { toFun := fun i => ⟨(τ0 ⟨i.1, by omega⟩).1, hlt2 ⟨i.1, by omega⟩ i.2⟩
            invFun := fun i => ⟨(τ0.symm ⟨i.1, by omega⟩).1, hlt2_inv ⟨i.1, by omega⟩ i.2⟩
            left_inv := fun i => by
              apply Fin.ext; dsimp; exact congr_arg Fin.val (Equiv.symm_apply_apply τ0 ⟨i.1, by omega⟩)
            right_inv := fun i => by
              apply Fin.ext; dsimp; exact congr_arg Fin.val (Equiv.apply_symm_apply τ0 ⟨i.1, by omega⟩) }
        let β : Equiv.Perm (Fin 3) :=
          { toFun := fun i => ⟨(τ0 ⟨i.1 + 2, by omega⟩).1 - 2, by
              have h := hge2 ⟨i.1 + 2, by omega⟩ (by dsimp; omega); omega⟩
            invFun := fun i => ⟨(τ0.symm ⟨i.1 + 2, by omega⟩).1 - 2, by
              have h := hge2_inv ⟨i.1 + 2, by omega⟩ (by dsimp; omega); omega⟩
            left_inv := fun i => by
              apply Fin.ext; dsimp
              have h := hge2 ⟨i.1 + 2, by omega⟩ (by dsimp; omega)
              have hsub : (⟨(τ0 ⟨i.1 + 2, by omega⟩).1 - 2 + 2, by omega⟩ : Fin 5) = τ0 ⟨i.1 + 2, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun i => by
              apply Fin.ext; dsimp
              have h := hge2_inv ⟨i.1 + 2, by omega⟩ (by dsimp; omega)
              have hsub : (⟨(τ0.symm ⟨i.1 + 2, by omega⟩).1 - 2 + 2, by omega⟩ : Fin 5) = τ0.symm ⟨i.1 + 2, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hsub, Equiv.apply_symm_apply]; dsimp; omega }
        refine ⟨α, β, ?_⟩
        apply Equiv.ext; intro x
        by_cases hx : x.1 < 2
        · apply Fin.ext; simp only [embed23, Equiv.coe_fn_mk, dif_pos hx, α]; rfl
        · apply Fin.ext; simp only [embed23, Equiv.coe_fn_mk, dif_neg hx, β]
          have h1 : (⟨x.1 - 2 + 2, by omega⟩ : Fin 5) = x := by apply Fin.ext; dsimp; omega
          have h2 := hge2 x hx
          change (τ0 ⟨x.1 - 2 + 2, by omega⟩).1 - 2 + 2 = (τ0 x).1
          rw [h1]; omega
      let H3 : Subgroup (Equiv.Perm (Fin 3)) :=
        { carrier := {β | ∃ α : Equiv.Perm (Fin 2), embed23 α β ∈ H'}
          one_mem' := ⟨1, by rw [embed23_one]; exact H'.one_mem⟩
          mul_mem' := fun ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ => ⟨α₁ * α₂, by rw [embed23_mul]; exact H'.mul_mem h₁ h₂⟩
          inv_mem' := fun {β} ⟨α, hα⟩ => ⟨α⁻¹, by
            have hinv : embed23 α⁻¹ β⁻¹ = (embed23 α β)⁻¹ := by
              rw [eq_inv_iff_mul_eq_one, ← embed23_mul, inv_mul_cancel, inv_mul_cancel, embed23_one]
            rw [hinv]; exact H'.inv_mem hα⟩ }
      -- Subcase 2a vs 2b: does `H'` contain `embed23 (swap 0 1) 1`?
      by_cases hsw : embed23 (Equiv.swap 0 1) 1 ∈ H'
      · -- Subcase 2a: `H' = (⊤.prod H3).map embed23Hom`!
        have heq : H' = ((⊤ : Subgroup (Equiv.Perm (Fin 2))).prod H3).map embed23Hom := by
          ext τ
          constructor
          · intro hτ
            rcases hH'_le_embed τ hτ with ⟨α, β, rfl⟩
            exact ⟨(α, β), ⟨trivial, ⟨α, hτ⟩⟩, rfl⟩
          · rintro ⟨⟨α, β⟩, ⟨_, ⟨α', hα'⟩⟩, rfl⟩
            change embed23 α β ∈ H'
            rcases perm2_rel_dec α α' with rfl | rfl
            · exact hα'
            · have : embed23 (Equiv.swap 0 1 * α') β = embed23 (Equiv.swap 0 1) 1 * embed23 α' β := by
                rw [← embed23_mul, one_mul]
              rw [this]; exact H'.mul_mem hsw hα'
        exact dominance_of_eq heq ρ' fun ρ'' _ =>
          dominance_of_direct_S2_H3 H3 (fun ρ3 _ C hC => order3_all_subgroups H3 ρ3 hC) ρ'' hB
      · -- Subcase 2b: `embed23 (swap 0 1) 1 ∉ H'` => `H' = subgroupS3Diag`!
        have huniq : ∀ {α₁ α₂ β}, embed23 α₁ β ∈ H' → embed23 α₂ β ∈ H' → α₁ = α₂ := by
          intro α₁ α₂ β h1 h2
          have hmul : embed23 (α₁ * α₂⁻¹) 1 ∈ H' := by
            have : embed23 (α₁ * α₂⁻¹) 1 = embed23 α₁ β * (embed23 α₂ β)⁻¹ := by
              rw [eq_mul_inv_iff_mul_eq, ← embed23_mul, inv_mul_cancel_right, one_mul]
            rw [this]; exact H'.mul_mem h1 (H'.inv_mem h2)
          rcases perm2_cases_dec (α₁ * α₂⁻¹) with h | h
          · exact mul_inv_eq_one.mp h
          · rw [h] at hmul; exact (hsw hmul).elim
        let φ : H3 →* Equiv.Perm (Fin 2) :=
          { toFun := fun β => Classical.choose β.2
            map_one' := huniq (Classical.choose_spec (1 : H3).2) (by
              change embed23 1 1 ∈ H'; rw [embed23_one]; exact H'.one_mem)
            map_mul' := fun b1 b2 => huniq (Classical.choose_spec (b1 * b2).2) (by
              change embed23 _ (b1.1 * b2.1) ∈ H'
              rw [embed23_mul]; exact H'.mul_mem (Classical.choose_spec b1.2) (Classical.choose_spec b2.2)) }
        have hφ_surj : ∃ β : H3, φ β = Equiv.swap 0 1 := by
          rcases hH'_nofix 0 with ⟨τ, hτ, hne⟩
          rcases hH'_le_embed τ hτ with ⟨α, β, rfl⟩
          have hα : α = Equiv.swap 0 1 := by
            rcases perm2_cases_dec α with rfl | rfl
            · exfalso; apply hne; simp [embed23]
            · rfl
          refine ⟨⟨β, ⟨α, hτ⟩⟩, ?_⟩
          rw [← hα]; exact huniq (Classical.choose_spec (⟨β, ⟨α, hτ⟩⟩ : H3).2) hτ
        -- `2 ∣ |H3|` and `|H3| ∣ 6` and `|H3| ≠ 2` (since order-2 in `S_3` fixes a point in `{2,3,4}`!)
        have h2dvd : 2 ∣ Fintype.card H3 := by
          rcases hφ_surj with ⟨β0, hβ0⟩
          have hker_idx : φ.ker.index = 2 := by
            have hsurj : Function.Surjective φ := by
              intro α
              rcases perm2_cases_dec α with rfl | rfl
              · exact ⟨1, map_one φ⟩
              · exact ⟨β0, hβ0⟩
            have he := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
            rw [Subgroup.index_eq_card, Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card, perm2_card_dec]
          have hmul := φ.ker.card_mul_index
          rw [hker_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
          exact ⟨Fintype.card φ.ker, by omega⟩
        have hH3_dvd6 : Fintype.card H3 ∣ 6 := by
          have h := Subgroup.card_subgroup_dvd_card H3
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, perm3_card_dec5] at h
          exact h
        have hH3_ne2 : Fintype.card H3 ≠ 2 := by
          intro h2
          have hsq1 : ∀ β : H3, β * β = 1 := fun β => by
            have := pow_card_eq_one (x := β); rwa [h2, sq] at this
          rcases hφ_surj with ⟨β0, hβ0⟩
          have hβ0_ne : β0 ≠ 1 := fun h => by
            rw [h, map_one] at hβ0
            have h0 := congr_fun (congr_arg DFunLike.coe hβ0) (0 : Fin 2)
            simp at h0
          have hβ0_sq : β0.1 * β0.1 = 1 := congr_arg Subtype.val (hsq1 β0)
          rcases perm3_involution_fix5 β0.1 hβ0_sq with ⟨k, hk⟩
          have hall2 : ∀ b : H3, b = 1 ∨ b = β0 := fun b => by
            by_contra hne; push Not at hne
            have h3 : ({1, β0, b} : Finset H3).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hβ0_ne.symm, hne.1.symm]),
                Finset.card_pair hne.2.symm]
            have := Finset.card_le_univ ({1, β0, b} : Finset H3); omega
          rcases hH'_nofix ⟨k.1 + 2, by omega⟩ with ⟨τ, hτ, hne⟩
          rcases hH'_le_embed τ hτ with ⟨α, β, rfl⟩
          apply hne
          rcases hall2 ⟨β, ⟨α, hτ⟩⟩ with h | h
          · have hβ1 : β = 1 := congr_arg Subtype.val h
            subst hβ1; apply Fin.ext
            simp only [embed23, Equiv.coe_fn_mk, show ¬ (k.1 + 2 < 2) by omega, dite_false]
            dsimp; omega
          · have hβeq : β = β0.1 := congr_arg Subtype.val h
            subst hβeq; apply Fin.ext
            simp only [embed23, Equiv.coe_fn_mk, show ¬ (k.1 + 2 < 2) by omega, dite_false]
            have hsub : (⟨k.1 + 2 - 2, by omega⟩ : Fin 3) = k := by apply Fin.ext; dsimp; omega
            rw [hsub, hk]
        have hH3_eq6 : Fintype.card H3 = 6 := by
          have hle := Nat.le_of_dvd (by norm_num) hH3_dvd6
          rcases h2dvd with ⟨q, hq⟩
          have hqle : q ≤ 3 := by omega
          interval_cases q <;> simp_all
        have hH3_top : H3 = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_eq_fintype_card, hH3_eq6, Nat.card_eq_fintype_card, perm3_card_dec5]
        -- Every element of `S_3` satisfies `φ(β) = if sign β = 1 then 1 else swap 0 1`!
        have hφ_eq_sign : ∀ β : Equiv.Perm (Fin 3),
            embed23 (if Equiv.Perm.sign β = 1 then 1 else Equiv.swap 0 1) β ∈ H' := by
          have hker_card : Nat.card φ.ker = 3 := by
            rcases hφ_surj with ⟨β0, hβ0⟩
            have hsurj : Function.Surjective φ := fun α => by
              rcases perm2_cases_dec α with rfl | rfl
              · exact ⟨1, map_one φ⟩
              · exact ⟨β0, hβ0⟩
            have he := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
            have hidx : φ.ker.index = 2 := by
              rw [Subgroup.index_eq_card, Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card, perm2_card_dec]
            have hmul := φ.ker.card_mul_index
            rw [hidx, Nat.card_eq_fintype_card (α := H3), hH3_eq6] at hmul; omega
          have hker_even : ∀ b : H3, b ∈ φ.ker → Equiv.Perm.sign b.1 = 1 := by
            intro b hb
            have hcard_f : Fintype.card φ.ker = 3 := by rwa [← Nat.card_eq_fintype_card]
            have hpow3 : (⟨b, hb⟩ : φ.ker) ^ 3 = 1 := by
              calc (⟨b, hb⟩ : φ.ker) ^ 3 = (⟨b, hb⟩ : φ.ker) ^ Fintype.card φ.ker := by rw [hcard_f]
                _ = 1 := pow_card_eq_one
            have hb3 : b.1 ^ 3 = 1 := congr_arg (fun x : φ.ker => x.1.1) hpow3
            have hs : Equiv.Perm.sign b.1 ^ 3 = 1 := by rw [← map_pow, hb3, map_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign b.1) with h1 | hm1
            · exact h1
            · rw [hm1] at hs; exact absurd hs (by decide)
          intro β
          have hβ : β ∈ H3 := hH3_top ▸ trivial
          have hmem := Classical.choose_spec hβ
          have hα_eq : Classical.choose hβ = if Equiv.Perm.sign β = 1 then 1 else Equiv.swap 0 1 := by
            by_cases hs : Equiv.Perm.sign β = 1
            · rw [if_pos hs]
              -- Every even element in `S_3` is a square => in `φ.ker`!
              rcases perm3_even_sq β hs with ⟨γ, rfl⟩
              have hγ : γ ∈ H3 := hH3_top ▸ trivial
              have hφsq : φ ⟨γ * γ, hβ⟩ = φ ⟨γ, hγ⟩ * φ ⟨γ, hγ⟩ := map_mul φ ⟨γ, hγ⟩ ⟨γ, hγ⟩
              change φ ⟨γ * γ, hβ⟩ = 1
              rw [hφsq]
              rcases perm2_cases_dec (φ ⟨γ, hγ⟩) with h | h <;> simp [h]
            · rw [if_neg hs]
              rcases perm2_cases_dec (Classical.choose hβ) with h | h
              · exfalso; exact hs (hker_even ⟨β, hβ⟩ h)
              · exact h
          rwa [← hα_eq]
        have heq : H' = subgroupS3Diag := by
          ext τ
          constructor
          · intro hτ
            rcases hH'_le_embed τ hτ with ⟨α, β, rfl⟩
            have h2 := hφ_eq_sign β
            have hα : α = if Equiv.Perm.sign β = 1 then 1 else Equiv.swap 0 1 := huniq hτ h2
            rw [hα]; exact ⟨β, rfl⟩
          · rintro ⟨β, rfl⟩; exact hφ_eq_sign β
        exact dominance_of_eq heq ρ' fun ρ'' _ =>
          dominance_of_S3Diag (fun ρ3 _ C hC => order3_S3_dominance ρ3 hC) ρ'' hB

end LiebOrder5
