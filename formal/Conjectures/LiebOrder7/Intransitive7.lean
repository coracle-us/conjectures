import Conjectures.LiebOrder5.Defs
import Conjectures.LiebOrder5.BlockLieb
import Conjectures.LiebOrder5.Order4Complete
import Conjectures.LiebOrder5.Order5Complete
import Conjectures.LiebOrder6.Intransitive
import Conjectures.LiebOrder6.Main
import Mathlib.RepresentationTheory.Maschke

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Complete Intransitive Resolution

Proves `order7_intransitive_dominance` for ALL 89 intransitive conjugacy classes
(10,788 subgroups, 625 irreducible characters) of `S_7` completely elementarily:
1. Universal Schur nonnegativity (`d_chi_H_re_nonneg_of_finrank_pos`) & Maschke convexity
   (`dominance_reducible_of_irrep_bounds`, yielding `order4_any_rep_bounds`).
2. Sharp `3 × 3` permanent bounds (`per3_unit_ge_two_thirds_7`, `per3_unit_ge_four_norm_z`,
   diagonal scaling normalization).
3. Case 1: Fixed-point subgroups (`H ≤ S_1 × S_6`, 56 classes, 317 irreps) via
   `LiebOrder6.lieb_order6_all_subgroups` + `lieb_block_1_succ`.
4. Case 2: Any 2-orbit (`H ≤ S_2 × S_5`, covering all direct & subdirect `(5,2)` and
   `(3,2,2)` classes) via Clifford index-2 + `LiebOrder5.order5_all_subgroups` + `lieb_block_2_5`.
5. Case 3: Invariant `(4,3)` partition with transitive projections (`H_1 ≤ S_4`, `H_2 ≤ S_3`):
   - Direct products (`H = H_1 × H_2`) via `S_3` central projectors / `C_3` central element;
   - Index-2 subdirects (`|N_2| = 3`, 6 classes) via `A_3` eigenspace splitting `E_1 + (E_ω + E_ω̄) = 1`;
   - Higher-quotient Goursat classes `#72` (`A_4 ×_{C_3} C_3`) & `#76` (`S_4 ×_{S_3} S_3`) via
     `quotV4Hom`, `order4_any_rep_bounds`, and the sharp `3 × 3` permanent bounds.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

private lemma d_chi_H_eq {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n)) [Fintype H] (χ : H → ℂ) (A : Matrix n n ℂ) :
    d_chi_H H χ A = (χ 1)⁻¹ * ∑ σ : H, χ σ * permProd A σ.1 := by
  unfold d_chi_H
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl

/-! ## 1. Universal Schur Nonnegativity & Maschke Reducible Dominance -/

open scoped Classical in
/-- **Universal Schur Nonnegativity:** For ANY subgroup `H ≤ S_n`, ANY finite-dimensional complex
representation `ρ : Representation ℂ H V` (`0 < finrank ℂ V`), and ANY Hermitian PSD matrix `A`,
`0 ≤ (d_chi_H H ρ.character A).re`. -/
lemma d_chi_H_re_nonneg_of_finrank_pos {n : Type*} [DecidableEq n] [Fintype n]
    {H : Subgroup (Equiv.Perm n)} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)
    (hpos : 0 < Module.finrank ℂ V)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H H ρ.character A).re := by
  let d := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let M : H → Matrix (Fin d) (Fin d) ℂ := fun h => LinearMap.toMatrix b b (ρ h)
  have hM_mul : ∀ h₁ h₂ : H, M (h₁ * h₂) = M h₁ * M h₂ := fun h₁ h₂ => by
    simp [M, map_mul, LinearMap.toMatrix_mul]
  have hM_one : M 1 = 1 := by simp [M]
  let Gram : Matrix (Fin d) (Fin d) ℂ := ∑ h : H, (M h)ᴴ * M h
  have hGram_psd : Gram.PosSemidef :=
    Finset.sum_induction (fun h => (M h)ᴴ * M h) (fun X => X.PosSemidef)
      (fun _ _ hX hY => hX.add hY) Matrix.PosSemidef.zero
      (fun h _ => Matrix.posSemidef_conjTranspose_mul_self (M h))
  have hGram_pd : Gram.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hGram_psd.isHermitian fun v hv => ?_
    have hsum : star v ⬝ᵥ Gram *ᵥ v = ∑ h : H, star v ⬝ᵥ ((M h)ᴴ * M h) *ᵥ v := by
      simp [Gram, Matrix.sum_mulVec, dotProduct_sum]
    rw [hsum]
    have h1_pos : 0 < star v ⬝ᵥ ((M 1)ᴴ * M 1) *ᵥ v := by
      simp only [hM_one, conjTranspose_one, one_mul, one_mulVec]
      exact Matrix.dotProduct_star_self_pos_iff.mpr hv
    exact lt_of_lt_of_le h1_pos (Finset.single_le_sum
      (fun h _ => (Matrix.posSemidef_conjTranspose_mul_self (M h)).dotProduct_mulVec_nonneg v)
      (Finset.mem_univ 1))
  obtain ⟨U, hU⟩ := posSemidef_exists_gram (n := Fin d) hGram_psd
  have hU_det : IsUnit U.det := by
    have hdet : Gram.det = star U.det * U.det := by
      rw [hU, Matrix.det_mul, Matrix.det_conjTranspose]
    have hne : Gram.det ≠ 0 := hGram_pd.det_pos.ne'
    have hUne : U.det ≠ 0 := fun h => hne (by simp [hdet, h])
    exact isUnit_iff_ne_zero.mpr hUne
  have hU_mul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU_det
  have hU_mul' : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_det
  let M' : H →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun g => U * M g * U⁻¹
      map_one' := by simp [hM_one, hU_mul]
      map_mul' := fun g h => by
        rw [hM_mul]
        calc
          U * (M g * M h) * U⁻¹
              = U * M g * (U⁻¹ * U) * M h * U⁻¹ := by
                rw [hU_mul', Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (U * M g * U⁻¹) * (U * M h * U⁻¹) := by simp only [Matrix.mul_assoc] }
  have hGram_inv_act : ∀ g : H, (M g)ᴴ * Gram * M g = Gram := fun g => by
    simp only [Gram, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    change (M g)ᴴ * ((M h)ᴴ * M h) * M g = (M (h * g))ᴴ * M (h * g)
    rw [hM_mul, conjTranspose_mul]
    simp [Matrix.mul_assoc]
  have hunit : ∀ g : H, (M' g)ᴴ = M' g⁻¹ := fun g => by
    have hprod : (M' g)ᴴ * M' g = 1 := by
      have hUi : (U⁻¹)ᴴ * Uᴴ = 1 := by
        rw [← conjTranspose_mul, hU_mul, conjTranspose_one]
      calc
        (U * M g * U⁻¹)ᴴ * (U * M g * U⁻¹)
            = (U⁻¹)ᴴ * (M g)ᴴ * Uᴴ * (U * M g * U⁻¹) := by
              simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = (U⁻¹)ᴴ * ((M g)ᴴ * (Uᴴ * U) * M g) * U⁻¹ := by simp [Matrix.mul_assoc]
        _ = (U⁻¹)ᴴ * ((M g)ᴴ * Gram * M g) * U⁻¹ := by rw [← hU]
        _ = (U⁻¹)ᴴ * Gram * U⁻¹ := by rw [hGram_inv_act g]
        _ = (U⁻¹)ᴴ * (Uᴴ * U) * U⁻¹ := by rw [hU]
        _ = ((U⁻¹)ᴴ * Uᴴ) * (U * U⁻¹) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUi, hU_mul, one_mul]
    have hmul_eq : (M' g)ᴴ * (M' g * M' g⁻¹) = M' g⁻¹ := by
      rw [← Matrix.mul_assoc, hprod, one_mul]
    rwa [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] at hmul_eq
  have hchar : ∀ g : H, ρ.character g = (M' g).trace := fun g => by
    simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, M', MonoidHom.coe_mk,
      OneHom.coe_mk]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul']
    simp [M]
  have h1 : ρ.character 1 = (d : ℂ) := by simp [Representation.char_one, d]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hpos
  have hsum_nn := schur_unitary_nonneg H M' hunit hA
  rw [d_chi_H_eq]
  simp_rw [hchar]
  rw [← hchar 1, h1]
  have hinv_re : ((d : ℂ)⁻¹ * ∑ g : H, (M' g).trace * permProd A g.1).re =
      (d : ℝ)⁻¹ * (∑ g : H, (M' g).trace * permProd A g.1).re := by
    have : (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hinv_re]
  exact mul_nonneg (inv_nonneg.mpr hd_pos.le) hsum_nn

open scoped Classical in
/-- Any finite-dimensional representation of `H ≤ S_n` satisfies permanent dominance whenever
every irreducible representation of `H` does (via Maschke semisimple splitting + `finrank` induction). -/
lemma dominance_reducible_of_irrep_bounds {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n))
    (hirr : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ H W) [Representation.IsIrreducible σ]
      {A : Matrix n n ℂ}, A.PosSemidef → (d_chi_H H σ.character A).re ≤ A.permanent.re)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∀ (k : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), Module.finrank ℂ V = k → 0 < k →
      (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ _ ρ hk hk_pos
    by_cases hred : Representation.IsIrreducible ρ
    · exact @hirr V _ _ _ ρ hred A hA
    · have hnot_simp : ¬ IsSimpleModule (MonoidAlgebra ℂ H) ρ.asModule := by
        rwa [← Representation.irreducible_iff_isSimpleModule_asModule]
      have hnt : Nontrivial ρ.asModule := by
        have hpos_v : 0 < Module.finrank ℂ V := hk.symm ▸ hk_pos
        have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos_v
        exact ρ.asModuleEquiv.symm.injective.nontrivial
      rw [isSimpleModule_iff, isSimpleOrder_iff] at hnot_simp
      push Not at hnot_simp
      obtain ⟨pMod, hp_bot, hp_top⟩ := hnot_simp inferInstance
      obtain ⟨q, hcompl⟩ := MonoidAlgebra.Submodule.exists_isCompl pMod
      let W₁ : Submodule ℂ V := Submodule.map ρ.asModuleEquiv.toLinearMap (pMod.restrictScalars ℂ)
      let W₂ : Submodule ℂ V := Submodule.map ρ.asModuleEquiv.toLinearMap (q.restrictScalars ℂ)
      have hW_mem : ∀ (M : Submodule (MonoidAlgebra ℂ H) ρ.asModule) (g : H),
          (M.restrictScalars ℂ).map ρ.asModuleEquiv.toLinearMap ≤
            ((M.restrictScalars ℂ).map ρ.asModuleEquiv.toLinearMap).comap (ρ g) := by
        intro M g x hx
        rcases hx with ⟨y, hy, rfl⟩
        refine ⟨MonoidAlgebra.of ℂ H g • y, M.smul_mem _ hy, ?_⟩
        change ρ.asModuleEquiv (MonoidAlgebra.of ℂ H g • y) = ρ g (ρ.asModuleEquiv y)
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      have hcompl_sub : IsCompl W₁ W₂ := by
        have hc : IsCompl (pMod.restrictScalars ℂ) (q.restrictScalars ℂ) :=
          ⟨Submodule.disjoint_def.mpr fun v h1 h2 => Submodule.disjoint_def.mp hcompl.disjoint v h1 h2,
           Submodule.codisjoint_iff_exists_add_eq.mpr fun v =>
             Submodule.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint v⟩
        exact (Submodule.orderIsoMapComap ρ.asModuleEquiv).isCompl_iff.mp hc
      let ρ₁ := ρ.subrepresentation W₁ (hW_mem pMod)
      let ρ₂ := ρ.subrepresentation W₂ (hW_mem q)
      have hne1 : W₁ ≠ ⊥ := fun h => hp_bot (by
        ext y; simp only [Submodule.mem_bot]
        constructor
        · intro hy'
          have hmem : ρ.asModuleEquiv y ∈ W₁ := ⟨y, hy', rfl⟩
          rw [h, Submodule.mem_bot] at hmem
          exact ρ.asModuleEquiv.injective (by simpa using hmem)
        · intro hy'; subst hy'; exact pMod.zero_mem)
      have hne2 : W₂ ≠ ⊥ := fun h => hp_top (by
        have hW1_top : W₁ = ⊤ := by
          have := hcompl_sub.codisjoint
          rwa [codisjoint_iff, h, sup_bot_eq] at this
        ext y; simp only [Submodule.mem_top, iff_true]
        have hmem : ρ.asModuleEquiv y ∈ W₁ := by rw [hW1_top]; trivial
        rcases hmem with ⟨y', hy', hyy'⟩
        have heq : y' = y := ρ.asModuleEquiv.injective hyy'
        rwa [← heq])
      have hrank_add : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = Module.finrank ℂ V :=
        Submodule.finrank_add_eq_of_isCompl hcompl_sub
      have hpos1 : 0 < Module.finrank ℂ W₁ :=
        Nat.pos_of_ne_zero fun h => hne1 (Submodule.finrank_eq_zero.mp h)
      have hpos2 : 0 < Module.finrank ℂ W₂ :=
        Nat.pos_of_ne_zero fun h => hne2 (Submodule.finrank_eq_zero.mp h)
      have hlt1 : Module.finrank ℂ W₁ < k := by omega
      have hlt2 : Module.finrank ℂ W₂ < k := by omega
      have hdom1 := ih (Module.finrank ℂ W₁) hlt1 ρ₁ rfl hpos1
      have hdom2 := ih (Module.finrank ℂ W₂) hlt2 ρ₂ rfl hpos2
      let eV : (W₁ × W₂) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl_sub
      have hchar_add : ∀ g : H, ρ.character g = ρ₁.character g + ρ₂.character g := by
        intro g
        simp only [Representation.character]
        let f : (W₁ × W₂) →ₗ[ℂ] (W₁ × W₂) :=
          eV.symm.toLinearMap ∘ₗ (ρ g) ∘ₗ eV.toLinearMap
        have htr_conj : LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ (W₁ × W₂) f := by
          exact (LinearMap.trace_conj' (ρ g) eV.symm).symm
        have hf_eq : f = (ρ₁ g).prodMap (ρ₂ g) := by
          refine LinearMap.ext fun ⟨x, y⟩ => ?_
          exact eV.symm_apply_eq.mpr (by simp [eV, ρ₁, ρ₂, map_add])
        rw [htr_conj, hf_eq]
        simpa using congr_arg (fun T => T (ρ₁ g, ρ₂ g)) (LinearMap.trace_prodMap ℂ ↥W₁ ↥W₂)
      let d1 : ℝ := Module.finrank ℂ W₁
      let d2 : ℝ := Module.finrank ℂ W₂
      let dV : ℝ := Module.finrank ℂ V
      have hd1_pos : 0 < d1 := Nat.cast_pos.mpr hpos1
      have hd2_pos : 0 < d2 := Nat.cast_pos.mpr hpos2
      have hdV_pos : 0 < dV := by dsimp [dV]; rw [hk]; exact Nat.cast_pos.mpr hk_pos
      have hd_sum : d1 + d2 = dV := by dsimp [d1, d2, dV]; exact_mod_cast hrank_add
      have hsplit : d_chi_H H ρ.character A =
          ((d1 / dV : ℝ) : ℂ) * d_chi_H H ρ₁.character A +
          ((d2 / dV : ℝ) : ℂ) * d_chi_H H ρ₂.character A := by
        rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
        have h1V : ρ.character 1 = (dV : ℂ) := by simp [Representation.char_one, dV]
        have h11 : ρ₁.character 1 = (d1 : ℂ) := by simp [Representation.char_one, d1]
        have h12 : ρ₂.character 1 = (d2 : ℂ) := by simp [Representation.char_one, d2]
        rw [h1V, h11, h12]
        have hsum : ∑ g : H, ρ.character g * permProd A g.1 =
            ∑ g : H, ρ₁.character g * permProd A g.1 + ∑ g : H, ρ₂.character g * permProd A g.1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hchar_add g, add_mul]
        rw [hsum]
        have hd1C : (d1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd1_pos.ne'
        have hd2C : (d2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd2_pos.ne'
        have hdVC : (dV : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdV_pos.ne'
        push_cast
        field_simp [hd1C, hd2C, hdVC]
      have hre : (d_chi_H H ρ.character A).re =
          (d1 / dV) * (d_chi_H H ρ₁.character A).re +
          (d2 / dV) * (d_chi_H H ρ₂.character A).re := by
        rw [hsplit]
        simp [Complex.add_re]
      rw [hre]
      have hw1 : 0 ≤ d1 / dV := div_nonneg hd1_pos.le hdV_pos.le
      have hw2 : 0 ≤ d2 / dV := div_nonneg hd2_pos.le hdV_pos.le
      have hwsum : d1 / dV + d2 / dV = 1 := by
        rw [← add_div, hd_sum, div_self hdV_pos.ne']
      calc
        (d1 / dV) * (d_chi_H H ρ₁.character A).re + (d2 / dV) * (d_chi_H H ρ₂.character A).re
            ≤ (d1 / dV) * A.permanent.re + (d2 / dV) * A.permanent.re :=
              add_le_add (mul_le_mul_of_nonneg_left hdom1 hw1) (mul_le_mul_of_nonneg_left hdom2 hw2)
        _ = (d1 / dV + d2 / dV) * A.permanent.re := by ring
        _ = A.permanent.re := by rw [hwsum, one_mul]

/-- Any finite-dimensional representation of any `K ≤ S_4` satisfies `0 ≤ d_χ^K(A).re ≤ per(A).re`. -/
lemma order4_any_rep_bounds (K : Subgroup (Equiv.Perm (Fin 4)))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ K V) (hpos : 0 < Module.finrank ℂ V)
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H K ρ.character A).re ∧ (d_chi_H K ρ.character A).re ≤ A.permanent.re := by
  refine ⟨d_chi_H_re_nonneg_of_finrank_pos ρ hpos hA, ?_⟩
  exact dominance_reducible_of_irrep_bounds K
    (fun {W} _ _ _ σ _ {B} hB => order4_all_subgroups K σ hB) hA
    (Module.finrank ℂ V) ρ rfl hpos

open scoped Classical in
/-- Any `n × n` PSD matrix has nonnegative real permanent. -/
lemma orderN_permanent_re_nonneg {n : Type*} [DecidableEq n] [Fintype n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ A.permanent.re := by
  let trivRep : Representation ℂ (⊤ : Subgroup (Equiv.Perm n)) (Fin 1 → ℂ) := rep1D 1
  have hpeq : d_chi_H (⊤ : Subgroup (Equiv.Perm n)) trivRep.character A = A.permanent := by
    rw [d_chi_H_eq]
    have hch : ∀ g : (⊤ : Subgroup (Equiv.Perm n)), trivRep.character g = 1 := fun g => by
      change (rep1D (1 : (⊤ : Subgroup (Equiv.Perm n)) →* ℂ)).character g = 1
      rw [rep1D_character]; rfl
    simp only [hch, inv_one, one_mul, permanent_eq_sum_permProd]
    exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
  rw [← hpeq]
  exact d_chi_H_re_nonneg_of_finrank_pos trivRep (by simp) hA

/-! ## 2. Sharp `3 × 3` Permanent Inequalities & Diagonal Scaling -/

private lemma am_gm_three_cube_7 {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * u * v * w ≤ (u + v + w) ^ 3 := by
  have hid :
      (u + v + w) ^ 3 - 27 * u * v * w =
        (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 +
          3 * u * (v - w) ^ 2 + 3 * v * (w - u) ^ 2 + 3 * w * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ (u + v + w) ^ 3 - 27 * u * v * w := by rw [hid]; positivity
  linarith

private lemma per3_unit_identities {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 3, B i i = 1) :
    let x1 := Complex.normSq (B 0 1)
    let x2 := Complex.normSq (B 1 2)
    let x3 := Complex.normSq (B 2 0)
    let z := B 0 1 * B 1 2 * B 2 0
    B.permanent.re = 1 + (x1 + x2 + x3) + 2 * z.re ∧
    0 ≤ 1 - (x1 + x2 + x3) + 2 * z.re ∧
    Complex.normSq z = x1 * x2 * x3 := by
  have h10 : B 1 0 = star (B 0 1) := (hB.isHermitian.apply 1 0).symm
  have h21 : B 2 1 = star (B 1 2) := (hB.isHermitian.apply 2 1).symm
  have h02 : B 0 2 = star (B 2 0) := (hB.isHermitian.apply 0 2).symm
  let x1 := Complex.normSq (B 0 1)
  let x2 := Complex.normSq (B 1 2)
  let x3 := Complex.normSq (B 2 0)
  let z : ℂ := B 0 1 * B 1 2 * B 2 0
  have h01 : (B 0 1 * B 1 0).re = x1 := by
    rw [h10]; simp [x1, Complex.mul_re, Complex.normSq_apply]
  have h12 : (B 1 2 * B 2 1).re = x2 := by
    rw [h21]; simp [x2, Complex.mul_re, Complex.normSq_apply]
  have h20 : (B 0 2 * B 2 0).re = x3 := by
    rw [h02]; simp [x3, Complex.mul_re, Complex.normSq_apply]
  have hz_bar : B 0 2 * B 2 1 * B 1 0 = star z := by
    simp only [z, star_mul', h10, h21, h02]; ring
  have hperm_re : B.permanent.re = 1 + (x1 + x2 + x3) + 2 * z.re := by
    rw [permanent_fin_three, hdiag 0, hdiag 1, hdiag 2, hz_bar]
    have hzb : (star z).re = z.re := by simp
    simp only [Complex.add_re, mul_one, one_mul, Complex.one_re, h01, h12, h20, hzb]
    change 1 + x2 + x1 + x3 + z.re + z.re = 1 + (x1 + x2 + x3) + 2 * z.re
    ring
  have hdet_re : 0 ≤ 1 - (x1 + x2 + x3) + 2 * z.re := by
    have hdet : 0 ≤ B.det.re := (Complex.le_def.mp hB.det_nonneg).1
    have hdet_eq : B.det.re = 1 - (x1 + x2 + x3) + 2 * z.re := by
      rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2]
      have hz2 : (B 0 2 * B 1 0 * B 2 1).re = z.re := by
        have : B 0 2 * B 1 0 * B 2 1 = star z := by rw [← hz_bar]; ring
        rw [this]; simp
      simp only [Complex.add_re, Complex.sub_re, mul_one, one_mul, Complex.one_re, h01, h12, h20, hz2]
      change 1 - x2 - x1 + z.re + z.re - x3 = 1 - (x1 + x2 + x3) + 2 * z.re
      ring
    linarith
  have hz_nsq : Complex.normSq z = x1 * x2 * x3 := by simp [z, x1, x2, x3, map_mul]
  exact ⟨hperm_re, hdet_re, hz_nsq⟩

/-- Order-6 Lemma 2.2 (Step 3) on `3 × 3` unit-diagonal PSD matrices: `1 + (2/3) s₂ ≤ per(B).re`. -/
lemma per3_unit_ge_two_thirds_7 {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 3, B i i = 1) :
    1 + (2 / 3 : ℝ) * (Complex.normSq (B 0 1) + Complex.normSq (B 1 2) + Complex.normSq (B 2 0)) ≤
      B.permanent.re := by
  obtain ⟨hperm, hdet, hz⟩ := per3_unit_identities hB hdiag
  let x1 := Complex.normSq (B 0 1)
  let x2 := Complex.normSq (B 1 2)
  let x3 := Complex.normSq (B 2 0)
  let s := x1 + x2 + x3
  have hx1 : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2 : 0 ≤ x2 := Complex.normSq_nonneg _
  have hx3 : 0 ≤ x3 := Complex.normSq_nonneg _
  have hs : 0 ≤ s := by positivity
  have hz_sq : (B 0 1 * B 1 2 * B 2 0).re ^ 2 ≤ x1 * x2 * x3 := by
    have h1 : (B 0 1 * B 1 2 * B 2 0).re ^ 2 ≤ Complex.normSq (B 0 1 * B 1 2 * B 2 0) := by
      simp [Complex.normSq_apply, sq]; exact mul_self_nonneg _
    linarith
  have ham : 27 * x1 * x2 * x3 ≤ s ^ 3 := am_gm_three_cube_7 hx1 hx2 hx3
  rw [hperm]
  by_cases hcase : s ≤ 3 / 4
  · have hsq : (2 * (B 0 1 * B 1 2 * B 2 0).re) ^ 2 ≤ (s / 3) ^ 2 := by nlinarith
    have hneg : -(s / 3) ≤ 2 * (B 0 1 * B 1 2 * B 2 0).re := by nlinarith
    linarith
  · linarith

/-- Order-6 Lemma 2.3 on `3 × 3` unit-diagonal PSD matrices: `1 + 4 ‖z‖ ≤ per(B).re`. -/
lemma per3_unit_ge_four_norm_z {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 3, B i i = 1) :
    1 + 4 * ‖B 0 1 * B 1 2 * B 2 0‖ ≤ B.permanent.re := by
  obtain ⟨hperm, hdet, hz⟩ := per3_unit_identities hB hdiag
  let x1 := Complex.normSq (B 0 1)
  let x2 := Complex.normSq (B 1 2)
  let x3 := Complex.normSq (B 2 0)
  let s := x1 + x2 + x3
  let z := B 0 1 * B 1 2 * B 2 0
  have hx1 : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2 : 0 ≤ x2 := Complex.normSq_nonneg _
  have hx3 : 0 ≤ x3 := Complex.normSq_nonneg _
  have hs_nn : 0 ≤ s := by positivity
  have hx_le1 : ∀ i j : Fin 3, Complex.normSq (B i j) ≤ 1 := fun i j => by
    have h2 : 0 ≤ (B.submatrix ![i, j] ![i, j]).det.re :=
      (Complex.le_def.mp (hB.submatrix ![i, j]).det_nonneg).1
    rw [Matrix.det_fin_two] at h2
    have hji : B j i = star (B i j) := (hB.isHermitian.apply j i).symm
    have hii : B i i = 1 := hdiag i
    have hjj : B j j = 1 := hdiag j
    have hprod : (B i j * B j i).re = Complex.normSq (B i j) := by
      rw [hji]; simp [Complex.mul_re, Complex.normSq_apply]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hii, hjj,
      mul_one, Complex.sub_re, Complex.one_re, hprod] at h2
    linarith
  have hs_le3 : s ≤ 3 := by
    have h1 := hx_le1 0 1; have h2 := hx_le1 1 2; have h3 := hx_le1 2 0
    change x1 + x2 + x3 ≤ 3; linarith
  let u : ℝ := Real.sqrt (s / 3)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = s / 3 := Real.sq_sqrt (by positivity)
  have hs_eq : s = 3 * u ^ 2 := by linarith
  have hu_le1 : u ≤ 1 := by
    have hu2 : u ^ 2 ≤ 1 := by linarith
    nlinarith
  have ham : 27 * x1 * x2 * x3 ≤ s ^ 3 := am_gm_three_cube_7 hx1 hx2 hx3
  have hz_norm_sq : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
  have hz_le_u3 : ‖z‖ ≤ u ^ 3 := by
    have hsq : ‖z‖ ^ 2 ≤ (u ^ 3) ^ 2 := by
      calc
        ‖z‖ ^ 2 = x1 * x2 * x3 := by rw [hz_norm_sq, hz]
        _ ≤ (s / 3) ^ 3 := by linarith
        _ = (u ^ 2) ^ 3 := by rw [hu_sq]
        _ = (u ^ 3) ^ 2 := by ring
    nlinarith [norm_nonneg z, pow_nonneg hu_nn 3]
  have hz_re_ge : -‖z‖ ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1
  rw [hperm]
  by_cases hu_half : u ≤ 1 / 2
  · have hid : (1 + s + 2 * z.re) - (1 + 4 * ‖z‖) ≥
        3 * u ^ 2 * (1 - 2 * u) + 6 * (u ^ 3 - ‖z‖) := by
      have h1 : 2 * z.re ≥ -2 * ‖z‖ := by linarith
      nlinarith
    have hrem : 0 ≤ 3 * u ^ 2 * (1 - 2 * u) + 6 * (u ^ 3 - ‖z‖) := by
      have h12 : 0 ≤ 1 - 2 * u := by linarith
      have h3 : 0 ≤ u ^ 3 - ‖z‖ := by linarith
      positivity
    linarith
  · have hu_ge : 1 / 2 ≤ u := by linarith
    have hid : (1 + s + 2 * z.re) - (1 + 4 * ‖z‖) ≥
        (2 * u - 1) * (3 / 2 - 2 * (u - 1 / 2) ^ 2) + 4 * (u ^ 3 - ‖z‖) := by
      have hp1 : 1 + s + 2 * z.re ≥ 2 * s := by linarith
      have hp2 : 2 * s - (1 + 4 * u ^ 3) = (2 * u - 1) * (3 / 2 - 2 * (u - 1 / 2) ^ 2) := by
        rw [hs_eq]; ring
      linarith
    have hrem : 0 ≤ (2 * u - 1) * (3 / 2 - 2 * (u - 1 / 2) ^ 2) + 4 * (u ^ 3 - ‖z‖) := by
      have h21 : 0 ≤ 2 * u - 1 := by linarith
      have hsq : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have h32 : 0 ≤ 3 / 2 - 2 * (u - 1 / 2) ^ 2 := by linarith
      have hz3 : 0 ≤ u ^ 3 - ‖z‖ := by linarith
      positivity
    linarith

/-- If a diagonal entry of a PSD matrix is `0` (in real part), then the entire column and row vanish,
hence `permProd A σ = 0` for all `σ`. -/
lemma permProd_eq_zero_of_diag_re_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {i : n} (hi : (A i i).re ≤ 0)
    (σ : Equiv.Perm n) : permProd A σ = 0 := by
  have hii_nn := psd_diag_re_nonneg hA i
  have hii_re : (A i i).re = 0 := le_antisymm hi hii_nn
  have hii : A i i = 0 := Complex.ext hii_re (psd_diag_im_eq_zero hA i)
  have hcol : A i (σ i) = 0 := by
    have h2 : 0 ≤ (A.submatrix ![i, σ i] ![i, σ i]).det.re :=
      (Complex.le_def.mp (hA.submatrix ![i, σ i]).det_nonneg).1
    rw [Matrix.det_fin_two] at h2
    have hji : A (σ i) i = star (A i (σ i)) := (hA.isHermitian.apply (σ i) i).symm
    have hprod : (A i (σ i) * A (σ i) i).re = Complex.normSq (A i (σ i)) := by
      rw [hji]; simp [Complex.mul_re, Complex.normSq_apply]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hii, zero_mul,
      zero_sub, Complex.neg_re, hprod] at h2
    have hns : Complex.normSq (A i (σ i)) ≤ 0 := by linarith
    exact Complex.normSq_eq_zero.mp (le_antisymm hns (Complex.normSq_nonneg _))
  unfold permProd
  exact Finset.prod_eq_zero (Finset.mem_univ i) hcol

/-! ## 3. Case 1: Fixed-Point Subgroups (`H ≤ S_1 × S_6`, 56 Classes, 317 Irreps) -/

private theorem dominance_of_fixes_zero_7
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7))) (hfix : ∀ σ ∈ H, σ 0 = 0)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let restrictHom : H →* Equiv.Perm (Fin 6) :=
    { toFun := fun σ =>
        have h0 : σ.1 0 = 0 := hfix σ.1 σ.2
        have hne : ∀ i : Fin 6, σ.1 i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1.injective (hi.trans h0.symm))
        have hinv0 : σ.1⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ.1).mpr h0.symm
        have hinv_ne : ∀ i : Fin 6, σ.1⁻¹ i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1⁻¹.injective (hi.trans hinv0.symm))
        { toFun := fun i => (σ.1 i.succ).pred (hne i)
          invFun := fun i => (σ.1⁻¹ i.succ).pred (hinv_ne i)
          left_inv := fun i => by apply Fin.succ_injective; simp
          right_inv := fun i => by apply Fin.succ_injective; simp }
      map_one' := by apply Equiv.ext; intro i; apply Fin.succ_injective; simp
      map_mul' := fun σ τ => by
        apply Equiv.ext; intro i; apply Fin.succ_injective
        simp [Subgroup.coe_mul, Equiv.Perm.mul_apply] }
  have hlift : ∀ σ : H, liftPerm0 (restrictHom σ) = σ.1 := by
    intro σ; apply Equiv.ext; intro x
    refine Fin.cases (hfix σ.1 σ.2).symm (fun i => by simp [restrictHom]) x
  have hinj : Function.Injective restrictHom := by
    intro σ τ h
    apply Subtype.ext; apply Equiv.ext; intro x
    have h1 := congr_arg (fun α => liftPerm0 α x) h
    rwa [hlift σ, hlift τ] at h1
  let K : Subgroup (Equiv.Perm (Fin 6)) := restrictHom.range
  let e : H ≃* K := MulEquiv.ofBijective restrictHom.rangeRestrict
    ⟨fun σ τ h => hinj (congr_arg Subtype.val h), restrictHom.rangeRestrict_surjective⟩
  let ρ6 : Representation ℂ K V := transportRep e.symm ρ
  have : Representation.IsIrreducible ρ6 := transportRep_isIrreducible e.symm ρ
  let B : Matrix (Fin 6) (Fin 6) ℂ := A.submatrix Fin.succ Fin.succ
  have hB : B.PosSemidef := hA.submatrix Fin.succ
  have hdom6 := (LiebOrder6.lieb_order6_all_subgroups K ρ6 hB).2
  have hfact : d_chi_H H ρ.character A = A 0 0 * d_chi_H K ρ6.character B := by
    rw [d_chi_H_eq, d_chi_H_eq]
    have h1 : ρ6.character 1 = ρ.character 1 := by
      change ρ.character (e.symm 1) = ρ.character 1; rw [map_one]
    rw [h1]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          A 0 0 * ∑ τ : K, ρ6.character τ * permProd B τ.1 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e.toEquiv _ _ fun σ => ?_
      have hch : ρ6.character (e σ) = ρ.character σ := by
        change ρ.character (e.symm (e σ)) = ρ.character σ; rw [MulEquiv.symm_apply_apply]
      have hpp : permProd A σ.1 = A 0 0 * permProd B (e σ).1 := by
        rw [← hlift σ]; change permProd A (liftPerm0 (e σ).1) = _
        unfold permProd; rw [Fin.prod_univ_succ]; simp [B, Matrix.submatrix_apply]
      change ρ.character σ * permProd A σ.1 = A 0 0 * (ρ6.character (e σ) * permProd B (e σ).1)
      rw [hch, hpp]; ring
    rw [hsum]; ring
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have hd_im := d_chi_H_im_eq_zero ρ6 hB.isHermitian
  have hp_im := permanent_im_eq_zero hB.isHermitian
  have hre1 : (d_chi_H H ρ.character A).re = (A 0 0).re * (d_chi_H K ρ6.character B).re := by
    rw [hfact]; simp [Complex.mul_re, h0_im, hd_im]
  have hre2 : (A 0 0 * B.permanent).re = (A 0 0).re * B.permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  rw [hre1]
  exact le_trans (mul_le_mul_of_nonneg_left hdom6 h0_nn)
    (by rw [← hre2]; exact lieb_block_1_succ (k := 5) hA)

/-! ## 4. Case 2: Invariant 2-Set (`H ≤ S_2 × S_5`, Covers ALL `(5,2)` & `(3,2,2)` Classes) -/

/-- Embed `(α, β) ∈ S_2 × S_5` into `S_7` acting on `{0, 1}` and `{2, 3, 4, 5, 6}`. -/
def embed25 (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) where
  toFun i :=
    if h : i.1 < 2 then ⟨(α ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  invFun i :=
    if h : i.1 < 2 then ⟨(α⁻¹ ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 2
    · have h' : (α ⟨i.1, h⟩).1 < 2 := (α ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.symm_apply_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 5) = β ⟨i.1 - 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; dsimp; omega
  right_inv i := by
    by_cases h : i.1 < 2
    · have h' : (α⁻¹ ⟨i.1, h⟩).1 < 2 := (α⁻¹ ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.apply_symm_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 5) = β⁻¹ ⟨i.1 - 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; dsimp; omega

private lemma embed25_mul (α₁ α₂ : Equiv.Perm (Fin 2)) (β₁ β₂ : Equiv.Perm (Fin 5)) :
    embed25 (α₁ * α₂) (β₁ * β₂) = embed25 α₁ β₁ * embed25 α₂ β₂ := by
  apply Equiv.ext; intro i
  by_cases h : i.1 < 2
  · have h2 : (α₂ ⟨i.1, h⟩).1 < 2 := (α₂ ⟨i.1, h⟩).2
    apply Fin.ext; simp only [embed25, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_pos h, dif_pos h2]
  · have h2 : ¬ ((β₂ ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
    apply Fin.ext; simp only [embed25, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_neg h, dif_neg h2]
    have : (⟨(β₂ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 5) = β₂ ⟨i.1 - 2, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [this]

private lemma embed25_one : embed25 1 1 = 1 := by ext i; fin_cases i <;> decide

private lemma embed25_injective {α₁ α₂ : Equiv.Perm (Fin 2)} {β₁ β₂ : Equiv.Perm (Fin 5)}
    (h : embed25 α₁ β₁ = embed25 α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 7) => (σ ⟨i.1, by omega⟩).1) h
    have hlt : i.1 < 2 := i.2
    simp only [embed25, Equiv.coe_fn_mk, dif_pos hlt] at hi
    exact Fin.ext hi
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 7) => (σ ⟨i.1 + 2, by omega⟩).1) h
    have hnot : ¬ (i.1 + 2 < 2) := by omega
    simp only [embed25, Equiv.coe_fn_mk, dif_neg hnot] at hi
    have heq : (⟨i.1 + 2 - 2, by omega⟩ : Fin 5) = i := by apply Fin.ext; dsimp; omega
    rw [heq] at hi; apply Fin.ext; omega

private lemma permProd_embed25 (A : Matrix (Fin 7) (Fin 7) ℂ)
    (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 5)) :
    permProd A (embed25 α β) =
      permProd (A.submatrix ![0, 1] ![0, 1]) α *
      permProd (A.submatrix ![2, 3, 4, 5, 6] ![2, 3, 4, 5, 6]) β := by
  unfold permProd
  rw [Fin.prod_univ_seven, Fin.prod_univ_two, Fin.prod_univ_five]
  simp only [Matrix.submatrix_apply, embed25, Equiv.coe_fn_mk]
  have h01 : ∀ y : Fin 2, (⟨y.1, by omega⟩ : Fin 7) = ![0, 1] y := fun y => by fin_cases y <;> rfl
  have h26 : ∀ y : Fin 5, (⟨y.1 + 2, by omega⟩ : Fin 7) = ![2, 3, 4, 5, 6] y := fun y => by
    fin_cases y <;> rfl
  simp only [show (0 : Fin 7).1 < 2 by decide, show (1 : Fin 7).1 < 2 by decide,
    show ¬ ((2 : Fin 7).1 < 2) by decide, show ¬ ((3 : Fin 7).1 < 2) by decide,
    show ¬ ((4 : Fin 7).1 < 2) by decide, show ¬ ((5 : Fin 7).1 < 2) by decide,
    show ¬ ((6 : Fin 7).1 < 2) by decide, dite_true, dite_false]
  change A 0 ⟨(α 0).1, _⟩ * A 1 ⟨(α 1).1, _⟩ * A 2 ⟨(β 0).1 + 2, _⟩ * A 3 ⟨(β 1).1 + 2, _⟩ *
      A 4 ⟨(β 2).1 + 2, _⟩ * A 5 ⟨(β 3).1 + 2, _⟩ * A 6 ⟨(β 4).1 + 2, _⟩ =
    A 0 (![0, 1] (α 0)) * A 1 (![0, 1] (α 1)) *
      (A 2 (![2, 3, 4, 5, 6] (β 0)) * A 3 (![2, 3, 4, 5, 6] (β 1)) *
       A 4 (![2, 3, 4, 5, 6] (β 2)) * A 5 (![2, 3, 4, 5, 6] (β 3)) *
       A 6 (![2, 3, 4, 5, 6] (β 4)))
  rw [h01 (α 0), h01 (α 1), h26 (β 0), h26 (β 1), h26 (β 2), h26 (β 3), h26 (β 4)]
  ring

private lemma perm2_cases_7 : ∀ α : Equiv.Perm (Fin 2), α = 1 ∨ α = Equiv.swap 0 1 := by decide
private lemma perm2_rel_7 : ∀ α α' : Equiv.Perm (Fin 2), α = α' ∨ α = Equiv.swap 0 1 * α' := by decide

private lemma permanent_submatrix_equiv7 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix β β ℂ) (e : α ≃ β) :
    (A.submatrix e e).permanent = A.permanent := by
  rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  unfold permProd
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

private theorem lieb_block_2_5 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3, 4, 5, 6] ![2, 3, 4, 5, 6]).permanent).re ≤ A.permanent.re := by
  let e : Fin 2 ⊕ Fin 5 ≃ Fin 7 := finSumFinEquiv
  let B : Matrix (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ℂ := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have h1 := lieb_block_sum hB
  have hBperm : B.permanent = A.permanent := permanent_submatrix_equiv7 A e
  have hL : B.submatrix Sum.inl Sum.inl = A.submatrix ![0, 1] ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR : B.submatrix Sum.inr Sum.inr = A.submatrix ![2, 3, 4, 5, 6] ![2, 3, 4, 5, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rwa [hL, hR, hBperm] at h1

private def twistPM7 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ε : G →* ℂ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := ε g • ρ g
  map_one' := by simp [map_one]
  map_mul' g h := by
    ext v
    change (ε (g * h)) • ρ (g * h) v = ε g • (ρ g (ε h • ρ h v))
    rw [map_mul, map_mul, Module.End.mul_apply, map_smul, smul_smul, mul_comm]

private lemma twistPM7_character {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ε : G →* ℂ) (ρ : Representation ℂ G V) (g : G) :
    (twistPM7 ε ρ).character g = ε g * ρ.character g := by
  simp [Representation.character, twistPM7, map_smul]

private lemma twistPM7_isIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ε : G →* ℂ) (hε : ∀ g : G, ε g = 1 ∨ ε g = -1)
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (twistPM7 ε ρ) := by
  let iso : Subrepresentation (twistPM7 ε ρ) ≃o Subrepresentation ρ :=
    { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
        have hmem := s.apply_mem_toSubmodule g hv
        change ε g • (ρ g v) ∈ s.toSubmodule at hmem
        rcases hε g with h1 | hm1
        · rwa [h1, one_smul] at hmem
        · have hneg := s.toSubmodule.smul_mem (-1 : ℂ) hmem
          rwa [hm1, smul_smul, neg_mul, mul_neg, one_mul, neg_neg, one_smul] at hneg⟩
      invFun := fun s => ⟨s.toSubmodule, fun g v hv => by
        change ε g • (ρ g v) ∈ s.toSubmodule
        exact s.toSubmodule.smul_mem (ε g) (s.apply_mem_toSubmodule g hv)⟩
      left_inv := fun s => by ext x; rfl
      right_inv := fun s => by ext x; rfl
      map_rel_iff' := Iff.rfl }
  exact iso.isSimpleOrder_iff.mpr inferInstance

open scoped Classical in
/-- Uniform closure for ALL subgroups `H ≤ S_2 × S_5` (covering BOTH direct and subdirect
`(5,2)` and `(3,2,2)` classes in one stroke). -/
private theorem dominance_of_le_S2xS5
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (hH : ∀ τ ∈ H, ∃ (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 5)), embed25 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let H5 : Subgroup (Equiv.Perm (Fin 5)) :=
    { carrier := {β | ∃ α : Equiv.Perm (Fin 2), embed25 α β ∈ H}
      one_mem' := ⟨1, by rw [embed25_one]; exact H.one_mem⟩
      mul_mem' := fun {β₁ β₂} ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ =>
        ⟨α₁ * α₂, by rw [embed25_mul]; exact H.mul_mem hα₁ hα₂⟩
      inv_mem' := fun {β} ⟨α, hα⟩ => ⟨α⁻¹, by
        have hinv : embed25 α⁻¹ β⁻¹ = (embed25 α β)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← embed25_mul, inv_mul_cancel, inv_mul_cancel, embed25_one]
        rw [hinv]; exact H.inv_mem hα⟩ }
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![0, 1] ![0, 1]
  let A5 : Matrix (Fin 5) (Fin 5) ℂ := A.submatrix ![2, 3, 4, 5, 6] ![2, 3, 4, 5, 6]
  have hA2 : A2.PosSemidef := hA.submatrix ![0, 1]
  have hA5 : A5.PosSemidef := hA.submatrix ![2, 3, 4, 5, 6]
  have hA2_det := order2_det_nonneg_and_le_perm hA2
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hA5_pim := permanent_im_eq_zero hA5.isHermitian
  have hA5_pnn := orderN_permanent_re_nonneg hA5
  have hblk := lieb_block_2_5 hA
  have hblk_re : (A2.permanent * A5.permanent).re = A2.permanent.re * A5.permanent.re := by
    simp [Complex.mul_re, hA2_pim, hA5_pim]
  have hA2p : A2.permanent = A2 0 0 * A2 1 1 + A2 0 1 * A2 1 0 := by
    rw [permanent_eq_sum_permProd]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [permProd, Fin.prod_univ_two]
  have hA2d : A2.det = A2 0 0 * A2 1 1 - A2 0 1 * A2 1 0 := Matrix.det_fin_two A2
  by_cases hsw : embed25 (Equiv.swap 0 1) 1 ∈ H
  · -- Subcase 2a: Direct product `S_2 × H_5`
    let eP : Equiv.Perm (Fin 2) × H5 ≃* H :=
      { toFun := fun p => ⟨embed25 p.1 p.2.1, by
          rcases p.2.2 with ⟨α', hα'⟩
          rcases perm2_rel_7 p.1 α' with h | h
          · rw [h]; exact hα'
          · rw [h]
            have : embed25 (Equiv.swap 0 1 * α') p.2.1 =
                embed25 (Equiv.swap 0 1) 1 * embed25 α' p.2.1 := by
              rw [← embed25_mul, one_mul]
            rw [this]; exact H.mul_mem hsw hα'⟩
        invFun := fun g =>
          let hmem := hH g.1 g.2
          let α := Classical.choose hmem
          let β := Classical.choose (Classical.choose_spec hmem)
          (α, ⟨β, ⟨α, (Classical.choose_spec (Classical.choose_spec hmem)).symm ▸ g.2⟩⟩)
        left_inv := fun p => by
          have hmem := hH (embed25 p.1 p.2.1) (by
            rcases p.2.2 with ⟨α', hα'⟩
            rcases perm2_rel_7 p.1 α' with h | h
            · rw [h]; exact hα'
            · rw [h]
              have : embed25 (Equiv.swap 0 1 * α') p.2.1 =
                  embed25 (Equiv.swap 0 1) 1 * embed25 α' p.2.1 := by
                rw [← embed25_mul, one_mul]
              rw [this]; exact H.mul_mem hsw hα')
          have heq := embed25_injective (Classical.choose_spec (Classical.choose_spec hmem))
          exact Prod.ext heq.1 (Subtype.ext heq.2)
        right_inv := fun g => Subtype.ext (Classical.choose_spec (Classical.choose_spec (hH g.1 g.2)))
        map_mul' := fun p q => Subtype.ext (embed25_mul p.1 q.1 p.2.1 q.2.1) }
    let ρP : Representation ℂ (Equiv.Perm (Fin 2) × H5) V := transportRep eP ρ
    have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
    let z : Equiv.Perm (Fin 2) × H5 := (Equiv.swap 0 1, 1)
    have hz_center : z ∈ Submonoid.center (Equiv.Perm (Fin 2) × H5) := by
      rw [Submonoid.mem_center_iff]
      rintro ⟨α, β⟩
      apply Prod.ext
      · rcases perm2_cases_7 α with rfl | rfl <;> simp [z]
      · simp [z]
    have hz2 : z * z = 1 := Prod.ext (Equiv.swap_mul_self _ _) (one_mul 1)
    obtain ⟨c, hc_pm, hc_char, hc_act⟩ := central_involution_character ρP hz_center hz2
    let incl5 : H5 →* Equiv.Perm (Fin 2) × H5 := MonoidHom.inr (Equiv.Perm (Fin 2)) H5
    let ρ5 : Representation ℂ H5 V := ρP.comp incl5
    have hρ5_irr : Representation.IsIrreducible ρ5 := by
      let iso : Subrepresentation ρ5 ≃o Subrepresentation ρP :=
        { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
            rcases g with ⟨α, β⟩
            rcases perm2_cases_7 α with rfl | rfl
            · exact s.apply_mem_toSubmodule β hv
            · have hsplit : (Equiv.swap (0 : Fin 2) 1, β) = z * (1, β) := by ext1 <;> simp [z]
              rw [hsplit, map_mul, Module.End.mul_apply, hc_act, LinearMap.smul_apply,
                LinearMap.id_apply]
              exact s.toSubmodule.smul_mem c (s.apply_mem_toSubmodule β hv)⟩
          invFun := fun s => ⟨s.toSubmodule, fun β v hv => s.apply_mem_toSubmodule (1, β) hv⟩
          left_inv := fun s => by ext x; rfl
          right_inv := fun s => by ext x; rfl
          map_rel_iff' := Iff.rfl }
      exact iso.isSimpleOrder_iff.mpr inferInstance
    have hdom5 := order5_all_subgroups H5 ρ5 hA5
    have hfact : d_chi_H H ρ.character A =
        (if c = 1 then A2.permanent else A2.det) * d_chi_H H5 ρ5.character A5 := by
      rw [d_chi_H_eq, d_chi_H_eq]
      have h1 : ρ.character 1 = ρ5.character 1 := by
        have he1 : eP (1, 1) = 1 := map_one eP
        change ρ.character 1 = ρ.character (eP (1, 1)); rw [he1]
      rw [h1]
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (if c = 1 then A2.permanent else A2.det) *
              ∑ β : H5, ρ5.character β * permProd A5 β.1 := by
        rw [← Fintype.sum_equiv eP.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        have ht1 : ∑ β : H5, ρ.character (eP (1, β)) * permProd A (eP (1, β)).1 =
            permProd A2 1 * ∑ β : H5, ρ5.character β * permProd A5 β.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          change ρ5.character β * permProd A (embed25 1 β.1) = _
          rw [permProd_embed25 A 1 β.1]; ring
        have ht2 : ∑ β : H5, ρ.character (eP (Equiv.swap 0 1, β)) * permProd A (eP (Equiv.swap 0 1, β)).1 =
            (c * permProd A2 (Equiv.swap 0 1)) * ∑ β : H5, ρ5.character β * permProd A5 β.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          have hch : ρ.character (eP (Equiv.swap 0 1, β)) = c * ρ5.character β := by
            change ρP.character (Equiv.swap 0 1, β) = c * ρP.character (1, β)
            have hsp : (Equiv.swap (0 : Fin 2) 1, β) = z * (1, β) := by ext1 <;> simp [z]
            rw [hsp, hc_char]
          rw [hch]
          change c * ρ5.character β * permProd A (embed25 (Equiv.swap 0 1) β.1) = _
          rw [permProd_embed25 A (Equiv.swap 0 1) β.1]; ring
        change (∑ β : H5, ρ.character (eP (1, β)) * permProd A (eP (1, β)).1) +
            (∑ β : H5, ρ.character (eP (Equiv.swap 0 1, β)) * permProd A (eP (Equiv.swap 0 1, β)).1) = _
        rw [ht1, ht2, ← add_mul]; congr 1
        have hp1 : permProd A2 1 = A2 0 0 * A2 1 1 := by simp [permProd, Fin.prod_univ_two]
        have hp2 : permProd A2 (Equiv.swap 0 1) = A2 0 1 * A2 1 0 := by simp [permProd, Fin.prod_univ_two]
        rw [hp1, hp2]
        rcases hc_pm with rfl | rfl
        · simp [hA2p]
        · simp [show (-1 : ℂ) ≠ 1 by norm_num, hA2d, sub_eq_add_neg]
      rw [hsum]; ring
    have hd5_im := d_chi_H_im_eq_zero ρ5 hA5.isHermitian
    rw [hfact]
    split_ifs
    · have hre : (A2.permanent * d_chi_H H5 ρ5.character A5).re =
          A2.permanent.re * (d_chi_H H5 ρ5.character A5).re := by
        simp [Complex.mul_re, hA2_pim, hd5_im]
      rw [hre]
      have hle := mul_le_mul_of_nonneg_left hdom5 (order2_permanent_re_nonneg hA2)
      linarith [hblk, hblk_re]
    · have hre : (A2.det * d_chi_H H5 ρ5.character A5).re =
          A2.det.re * (d_chi_H H5 ρ5.character A5).re := by
        simp [Complex.mul_re, hA2_det.2.2, hd5_im]
      rw [hre]
      have hle1 := mul_le_mul_of_nonneg_left hdom5 hA2_det.1
      have hle2 := mul_le_mul_of_nonneg_right hA2_det.2.1 hA5_pnn
      linarith [hblk, hblk_re]
  · -- Subcase 2b: Subdirect graph `H = {(φ β, β) | β ∈ H_5}`
    have huniq : ∀ {α₁ α₂ β}, embed25 α₁ β ∈ H → embed25 α₂ β ∈ H → α₁ = α₂ := by
      intro α₁ α₂ β h1 h2
      have hmul : embed25 (α₁ * α₂⁻¹) 1 ∈ H := by
        have : embed25 (α₁ * α₂⁻¹) 1 = embed25 α₁ β * (embed25 α₂ β)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, ← embed25_mul, inv_mul_cancel_right, one_mul]
        rw [this]; exact H.mul_mem h1 (H.inv_mem h2)
      rcases perm2_cases_7 (α₁ * α₂⁻¹) with h | h
      · exact mul_inv_eq_one.mp h
      · rw [h] at hmul; exact (hsw hmul).elim
    let φ : H5 →* Equiv.Perm (Fin 2) :=
      { toFun := fun β => Classical.choose β.2
        map_one' := huniq (Classical.choose_spec (1 : H5).2) (by
          change embed25 1 1 ∈ H; rw [embed25_one]; exact H.one_mem)
        map_mul' := fun b1 b2 => huniq (Classical.choose_spec (b1 * b2).2) (by
          change embed25 _ (b1.1 * b2.1) ∈ H
          rw [embed25_mul]; exact H.mul_mem (Classical.choose_spec b1.2) (Classical.choose_spec b2.2)) }
    let eG : H5 ≃* H :=
      { toFun := fun β => ⟨embed25 (φ β) β.1, Classical.choose_spec β.2⟩
        invFun := fun g =>
          let hmem := hH g.1 g.2
          let α := Classical.choose hmem
          let β := Classical.choose (Classical.choose_spec hmem)
          ⟨β, ⟨α, (Classical.choose_spec (Classical.choose_spec hmem)).symm ▸ g.2⟩⟩
        left_inv := fun β => by
          have hmem := hH (embed25 (φ β) β.1) (Classical.choose_spec β.2)
          exact Subtype.ext (embed25_injective (Classical.choose_spec (Classical.choose_spec hmem))).2
        right_inv := fun g => by
          have hmem := hH g.1 g.2
          have hspec := Classical.choose_spec (Classical.choose_spec hmem)
          let α := Classical.choose hmem
          let β := Classical.choose (Classical.choose_spec hmem)
          have hβ : β ∈ H5 := ⟨α, hspec.symm ▸ g.2⟩
          have hα : φ ⟨β, hβ⟩ = α := huniq (Classical.choose_spec hβ) (hspec.symm ▸ g.2)
          apply Subtype.ext
          change embed25 (φ ⟨β, hβ⟩) β = g.1
          rw [hα]; exact hspec
        map_mul' := fun b1 b2 => Subtype.ext (by
          change embed25 (φ (b1 * b2)) (b1.1 * b2.1) = embed25 (φ b1) b1.1 * embed25 (φ b2) b2.1
          rw [map_mul, embed25_mul]) }
    let ε : H5 →* ℂ :=
      { toFun := fun β => ((Equiv.Perm.sign (φ β) : ℤ) : ℂ)
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul] }
    have hε_pm : ∀ β : H5, ε β = 1 ∨ ε β = -1 := fun β => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (φ β)) with h | h
      · left; simp [ε, h]
      · right; simp [ε, h]
    let ρ5 : Representation ℂ H5 V := transportRep eG ρ
    have : Representation.IsIrreducible ρ5 := transportRep_isIrreducible eG ρ
    let ρ5t : Representation ℂ H5 V := twistPM7 ε ρ5
    have : Representation.IsIrreducible ρ5t := twistPM7_isIrreducible ε hε_pm ρ5
    have hdom1 := order5_all_subgroups H5 ρ5 hA5
    have hdom2 := order5_all_subgroups H5 ρ5t hA5
    have hfact :
        d_chi_H H ρ.character A =
          (1 / 2 : ℂ) * A2.permanent * d_chi_H H5 ρ5.character A5 +
          (1 / 2 : ℂ) * A2.det * d_chi_H H5 ρ5t.character A5 := by
      rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
      have h1a : ρ5.character 1 = ρ.character 1 := by
        change ρ.character (eG 1) = ρ.character 1; rw [map_one]
      have h1b : ρ5t.character 1 = ρ.character 1 := by
        rw [twistPM7_character, map_one, one_mul, h1a]
      rw [h1a, h1b]
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (1 / 2 : ℂ) * A2.permanent * ∑ β : H5, ρ5.character β * permProd A5 β.1 +
            (1 / 2 : ℂ) * A2.det * ∑ β : H5, ρ5t.character β * permProd A5 β.1 := by
        rw [← Fintype.sum_equiv eG.toEquiv _ _ (fun _ => rfl),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        change ρ.character (eG β) * permProd A (eG β).1 = _
        have hpp : permProd A (eG β).1 = permProd A2 (φ β) * permProd A5 β.1 :=
          permProd_embed25 A (φ β) β.1
        have hch1 : ρ5.character β = ρ.character (eG β) := rfl
        have hch2 : ρ5t.character β = ε β * ρ.character (eG β) := twistPM7_character ε ρ5 β
        rw [hpp, hch1, hch2]
        have h2ind : permProd A2 (φ β) = (1 / 2 : ℂ) * A2.permanent + (1 / 2 : ℂ) * A2.det * ε β := by
          rcases perm2_cases_7 (φ β) with h | h
          · have he1 : ε β = 1 := by simp [ε, h]
            rw [h, he1, hA2p, hA2d]; simp [permProd, Fin.prod_univ_two]; ring
          · have hem1 : ε β = -1 := by simp [ε, h]
            rw [h, hem1, hA2p, hA2d]; simp [permProd, Fin.prod_univ_two]; ring
        rw [h2ind]; ring
      rw [hsum]; ring
    have hd1_im := d_chi_H_im_eq_zero ρ5 hA5.isHermitian
    have hd2_im := d_chi_H_im_eq_zero ρ5t hA5.isHermitian
    have hre :
        (d_chi_H H ρ.character A).re =
          (1 / 2 : ℝ) * A2.permanent.re * (d_chi_H H5 ρ5.character A5).re +
          (1 / 2 : ℝ) * A2.det.re * (d_chi_H H5 ρ5t.character A5).re := by
      rw [hfact]
      simp [Complex.add_re, Complex.mul_re, hA2_pim, hA2_det.2.2, hd1_im, hd2_im]
    rw [hre]
    have hle1 : (1 / 2 : ℝ) * A2.permanent.re * (d_chi_H H5 ρ5.character A5).re ≤
        (1 / 2 : ℝ) * A2.permanent.re * A5.permanent.re :=
      mul_le_mul_of_nonneg_left hdom1 (by linarith [order2_permanent_re_nonneg hA2])
    have hle2 : (1 / 2 : ℝ) * A2.det.re * (d_chi_H H5 ρ5t.character A5).re ≤
        (1 / 2 : ℝ) * A2.det.re * A5.permanent.re :=
      mul_le_mul_of_nonneg_left hdom2 (by linarith [hA2_det.1])
    have hle3 : (1 / 2 : ℝ) * A2.det.re * A5.permanent.re ≤
        (1 / 2 : ℝ) * A2.permanent.re * A5.permanent.re := by
      have := mul_le_mul_of_nonneg_right hA2_det.2.1 hA5_pnn
      linarith
    linarith [hblk, hblk_re]

/-! ## 5. Case 3: Invariant `(4, 3)` Partition (`H ≤ S_4 × S_3` with Transitive Projections) -/

/-- Embed `(α, β) ∈ S_4 × S_3` into `S_7` acting on `{0,1,2,3}` and `{4,5,6}`. -/
def embed43 (α : Equiv.Perm (Fin 4)) (β : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 7) where
  toFun i :=
    if h : i.1 < 4 then ⟨(α ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β ⟨i.1 - 4, by omega⟩).1 + 4, by omega⟩
  invFun i :=
    if h : i.1 < 4 then ⟨(α⁻¹ ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β⁻¹ ⟨i.1 - 4, by omega⟩).1 + 4, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 4
    · have h' : (α ⟨i.1, h⟩).1 < 4 := (α ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.symm_apply_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β ⟨i.1 - 4, by omega⟩).1 + 4 < 4) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β ⟨i.1 - 4, by omega⟩).1 + 4 - 4, by omega⟩ : Fin 3) = β ⟨i.1 - 4, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; dsimp; omega
  right_inv i := by
    by_cases h : i.1 < 4
    · have h' : (α⁻¹ ⟨i.1, h⟩).1 < 4 := (α⁻¹ ⟨i.1, h⟩).2
      apply Fin.ext; simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.apply_symm_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β⁻¹ ⟨i.1 - 4, by omega⟩).1 + 4 < 4) := by omega
      apply Fin.ext; simp only [dif_neg h, dif_neg h']
      have : (⟨(β⁻¹ ⟨i.1 - 4, by omega⟩).1 + 4 - 4, by omega⟩ : Fin 3) = β⁻¹ ⟨i.1 - 4, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; dsimp; omega

private lemma embed43_mul (α₁ α₂ : Equiv.Perm (Fin 4)) (β₁ β₂ : Equiv.Perm (Fin 3)) :
    embed43 (α₁ * α₂) (β₁ * β₂) = embed43 α₁ β₁ * embed43 α₂ β₂ := by
  apply Equiv.ext; intro i
  by_cases h : i.1 < 4
  · have h2 : (α₂ ⟨i.1, h⟩).1 < 4 := (α₂ ⟨i.1, h⟩).2
    apply Fin.ext; simp only [embed43, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_pos h, dif_pos h2]
  · have h2 : ¬ ((β₂ ⟨i.1 - 4, by omega⟩).1 + 4 < 4) := by omega
    apply Fin.ext; simp only [embed43, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_neg h, dif_neg h2]
    have : (⟨(β₂ ⟨i.1 - 4, by omega⟩).1 + 4 - 4, by omega⟩ : Fin 3) = β₂ ⟨i.1 - 4, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [this]

private lemma embed43_one : embed43 1 1 = 1 := by ext i; fin_cases i <;> decide

private lemma embed43_inv (α : Equiv.Perm (Fin 4)) (β : Equiv.Perm (Fin 3)) :
    (embed43 α β)⁻¹ = embed43 α⁻¹ β⁻¹ := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, ← embed43_mul, inv_mul_cancel, inv_mul_cancel, embed43_one]

private lemma embed43_injective {α₁ α₂ : Equiv.Perm (Fin 4)} {β₁ β₂ : Equiv.Perm (Fin 3)}
    (h : embed43 α₁ β₁ = embed43 α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 7) => (σ ⟨i.1, by omega⟩).1) h
    have hlt : i.1 < 4 := i.2
    simp only [embed43, Equiv.coe_fn_mk, dif_pos hlt] at hi
    exact Fin.ext hi
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 7) => (σ ⟨i.1 + 4, by omega⟩).1) h
    have hnot : ¬ (i.1 + 4 < 4) := by omega
    simp only [embed43, Equiv.coe_fn_mk, dif_neg hnot] at hi
    have heq : (⟨i.1 + 4 - 4, by omega⟩ : Fin 3) = i := by apply Fin.ext; dsimp; omega
    rw [heq] at hi; apply Fin.ext; omega

private lemma permProd_embed43 (A : Matrix (Fin 7) (Fin 7) ℂ)
    (α : Equiv.Perm (Fin 4)) (β : Equiv.Perm (Fin 3)) :
    permProd A (embed43 α β) =
      permProd (A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]) α *
      permProd (A.submatrix ![4, 5, 6] ![4, 5, 6]) β := by
  unfold permProd
  rw [Fin.prod_univ_seven, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.submatrix_apply, embed43, Equiv.coe_fn_mk]
  have h03 : ∀ y : Fin 4, (⟨y.1, by omega⟩ : Fin 7) = ![0, 1, 2, 3] y := fun y => by
    fin_cases y <;> rfl
  have h46 : ∀ y : Fin 3, (⟨y.1 + 4, by omega⟩ : Fin 7) = ![4, 5, 6] y := fun y => by
    fin_cases y <;> rfl
  simp only [show (0 : Fin 7).1 < 4 by decide, show (1 : Fin 7).1 < 4 by decide,
    show (2 : Fin 7).1 < 4 by decide, show (3 : Fin 7).1 < 4 by decide,
    show ¬ ((4 : Fin 7).1 < 4) by decide, show ¬ ((5 : Fin 7).1 < 4) by decide,
    show ¬ ((6 : Fin 7).1 < 4) by decide, dite_true, dite_false]
  change A 0 ⟨(α 0).1, _⟩ * A 1 ⟨(α 1).1, _⟩ * A 2 ⟨(α 2).1, _⟩ * A 3 ⟨(α 3).1, _⟩ *
      A 4 ⟨(β 0).1 + 4, _⟩ * A 5 ⟨(β 1).1 + 4, _⟩ * A 6 ⟨(β 2).1 + 4, _⟩ =
    (A 0 (![0, 1, 2, 3] (α 0)) * A 1 (![0, 1, 2, 3] (α 1)) *
      A 2 (![0, 1, 2, 3] (α 2)) * A 3 (![0, 1, 2, 3] (α 3))) *
    (A 4 (![4, 5, 6] (β 0)) * A 5 (![4, 5, 6] (β 1)) * A 6 (![4, 5, 6] (β 2)))
  rw [h03 (α 0), h03 (α 1), h03 (α 2), h03 (α 3), h46 (β 0), h46 (β 1), h46 (β 2)]
  ring

private theorem lieb_block_4_3 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).permanent *
      (A.submatrix ![4, 5, 6] ![4, 5, 6]).permanent).re ≤ A.permanent.re := by
  let e : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv
  let B : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℂ := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have h1 := lieb_block_sum hB
  have hBperm : B.permanent = A.permanent := permanent_submatrix_equiv7 A e
  have hL : B.submatrix Sum.inl Sum.inl = A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR : B.submatrix Sum.inr Sum.inr = A.submatrix ![4, 5, 6] ![4, 5, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rwa [hL, hR, hBperm] at h1

private def c3Perm7 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
private def sw01_7 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private lemma perm3_cases_7 : ∀ β : Equiv.Perm (Fin 3),
    β = 1 ∨ β = c3Perm7 ∨ β = c3Perm7⁻¹ ∨
    β = sw01_7 ∨ β = sw01_7 * c3Perm7 ∨ β = sw01_7 * c3Perm7⁻¹ := by decide

private lemma perm3_c3_conj_swap : ∀ β : Equiv.Perm (Fin 3),
    Equiv.Perm.sign β = -1 → β * c3Perm7 * β⁻¹ = c3Perm7⁻¹ := by decide

private lemma s3_nofix_eq_C3_or_top_7 (K : Subgroup (Equiv.Perm (Fin 3)))
    (hnofix : ∀ i : Fin 3, ∃ σ ∈ K, σ i ≠ i) :
    K = alternatingGroup (Fin 3) ∨ K = ⊤ := by
  have h3_le : alternatingGroup (Fin 3) ≤ K := by
    have hmem_c3 : ∃ σ ∈ K, σ = c3Perm7 ∨ σ = c3Perm7⁻¹ := by
      rcases hnofix 0 with ⟨σ, hσ, hne0⟩
      by_cases h3 : σ = c3Perm7 ∨ σ = c3Perm7⁻¹
      · exact ⟨σ, hσ, h3⟩
      · have hfix_σ : ∃ k : Fin 3, σ k = k := by
          have hd : ∀ τ : Equiv.Perm (Fin 3),
              τ = c3Perm7 ∨ τ = c3Perm7⁻¹ ∨ ∃ k : Fin 3, τ k = k := by decide
          rcases hd σ with h | h | h
          · exact (h3 (Or.inl h)).elim
          · exact (h3 (Or.inr h)).elim
          · exact h
        rcases hfix_σ with ⟨k, hk⟩
        rcases hnofix k with ⟨τ, hτ, hnek⟩
        by_cases hτ3 : τ = c3Perm7 ∨ τ = c3Perm7⁻¹
        · exact ⟨τ, hτ, hτ3⟩
        · have hmul3 : σ * τ = c3Perm7 ∨ σ * τ = c3Perm7⁻¹ := by
            have hne_1 : σ ≠ 1 := fun h => hne0 (by simp [h])
            have hne_c3 : σ ≠ c3Perm7 := fun h => h3 (Or.inl h)
            have hne_c3i : σ ≠ c3Perm7⁻¹ := fun h => h3 (Or.inr h)
            have hτ_c3 : τ ≠ c3Perm7 := fun h => hτ3 (Or.inl h)
            have hτ_c3i : τ ≠ c3Perm7⁻¹ := fun h => hτ3 (Or.inr h)
            rcases perm3_cases_7 σ with rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hne_1 rfl).elim
            · exact (hne_c3 rfl).elim
            · exact (hne_c3i rfl).elim
            all_goals
              rcases perm3_cases_7 τ with rfl | rfl | rfl | rfl | rfl | rfl
              · exfalso; exact hnek rfl
              · exact (hτ_c3 rfl).elim
              · exact (hτ_c3i rfl).elim
              · first | exact (hnek hk).elim | exact Or.inl (by decide) | exact Or.inr (by decide)
              · first | exact (hnek hk).elim | exact Or.inl (by decide) | exact Or.inr (by decide)
              · first | exact (hnek hk).elim | exact Or.inl (by decide) | exact Or.inr (by decide)
          exact ⟨σ * τ, K.mul_mem hσ hτ, hmul3⟩
    rcases hmem_c3 with ⟨σ, hσ, rfl | rfl⟩
    · intro τ hτ
      have hc : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 →
          x = 1 ∨ x = c3Perm7 ∨ x = c3Perm7 * c3Perm7 := by decide
      rcases hc τ hτ with rfl | rfl | rfl
      · exact K.one_mem
      · exact hσ
      · exact K.mul_mem hσ hσ
    · have hc3 : c3Perm7 ∈ K := by
        have h : c3Perm7 = (c3Perm7⁻¹)⁻¹ := (inv_inv _).symm
        rw [h]; exact K.inv_mem hσ
      intro τ hτ
      have hc : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 →
          x = 1 ∨ x = c3Perm7 ∨ x = c3Perm7 * c3Perm7 := by decide
      rcases hc τ hτ with rfl | rfl | rfl
      · exact K.one_mem
      · exact hc3
      · exact K.mul_mem hc3 hc3
  by_cases heven : ∀ σ ∈ K, Equiv.Perm.sign σ = 1
  · left; exact le_antisymm (fun σ hσ => heven σ hσ) h3_le
  · push Not at heven
    rcases heven with ⟨τ, hτK, hτ_ne⟩
    have hτ_neg : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
      · exact absurd h hτ_ne
      · exact h
    right
    rw [eq_top_iff]
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · exact h3_le hs
    · have hprod_even : σ * τ⁻¹ ∈ alternatingGroup (Fin 3) := by
        change Equiv.Perm.sign (σ * τ⁻¹) = 1
        simp [hs, hτ_neg]
      have heq : σ = (σ * τ⁻¹) * τ := by simp
      rw [heq]
      exact K.mul_mem (h3_le hprod_even) hτK

private lemma s3_normal_card_ne_two_7 (N : Subgroup (Equiv.Perm (Fin 3)))
    (hnorm : ∀ β : Equiv.Perm (Fin 3), ∀ n ∈ N, β * n * β⁻¹ ∈ N) :
    Fintype.card N ≠ 2 := by
  intro hcard
  have hne1 : ∃ n ∈ N, n ≠ 1 := by
    by_contra hall
    push Not at hall
    have hbot : N = ⊥ := by
      ext x; simp only [Subgroup.mem_bot]
      exact ⟨fun hx => hall x hx, fun hx => hx ▸ N.one_mem⟩
    have hc1 : Fintype.card N = 1 := by
      rw [← Nat.card_eq_fintype_card, hbot]; exact Subgroup.card_bot
    omega
  rcases hne1 with ⟨n, hn, hne⟩
  have hord : n ^ 2 = 1 := by
    have h : (⟨n, hn⟩ : N) ^ 2 = 1 := by rw [← hcard]; exact pow_card_eq_one
    exact congr_arg Subtype.val h
  have hconj : ∃ β : Equiv.Perm (Fin 3), β * n * β⁻¹ ≠ n ∧ β * n * β⁻¹ ≠ 1 := by
    have hd : ∀ x : Equiv.Perm (Fin 3), x ≠ 1 → x ^ 2 = 1 →
        ∃ β : Equiv.Perm (Fin 3), β * x * β⁻¹ ≠ x ∧ β * x * β⁻¹ ≠ 1 := by decide
    exact hd n hne hord
  rcases hconj with ⟨β, hne_n, hne_1⟩
  let m := β * n * β⁻¹
  have hm : m ∈ N := hnorm β n hn
  have hsub : ({1, ⟨n, hn⟩, ⟨m, hm⟩} : Finset N).card = 3 := by
    have h1n : (1 : N) ≠ ⟨n, hn⟩ := fun h => hne (congr_arg Subtype.val h).symm
    have h1m : (1 : N) ≠ ⟨m, hm⟩ := fun h => hne_1 (congr_arg Subtype.val h).symm
    have hnm : (⟨n, hn⟩ : N) ≠ ⟨m, hm⟩ := fun h => hne_n (congr_arg Subtype.val h).symm
    rw [Finset.card_insert_of_notMem, Finset.card_pair hnm]
    simp [h1n, h1m]
  have hle : ({1, ⟨n, hn⟩, ⟨m, hm⟩} : Finset N).card ≤ Fintype.card N :=
    Finset.card_le_univ _
  omega

private lemma c3Perm7_even : Equiv.Perm.sign c3Perm7 = 1 := by decide

private lemma c3Perm7_sq_even : Equiv.Perm.sign (c3Perm7 * c3Perm7) = 1 := by decide

private noncomputable def c3Elem7 (k : Fin 3) : alternatingGroup (Fin 3) :=
  if k = 0 then 1 else if k = 1 then ⟨c3Perm7, c3Perm7_even⟩ else ⟨c3Perm7 * c3Perm7, c3Perm7_sq_even⟩

private noncomputable def c3Idx7 (g : alternatingGroup (Fin 3)) : Fin 3 :=
  if g.1 = 1 then 0 else if g.1 = c3Perm7 then 1 else 2

private lemma c3Idx7_left (k : Fin 3) : c3Idx7 (c3Elem7 k) = k := by
  have h1c : c3Perm7 ≠ 1 := by decide
  have hc2_1 : c3Perm7 * c3Perm7 ≠ 1 := by decide
  have hc2_c : c3Perm7 * c3Perm7 ≠ c3Perm7 := by decide
  fin_cases k <;> simp [c3Idx7, c3Elem7, h1c, hc2_1, hc2_c]

private lemma c3Idx7_right (g : alternatingGroup (Fin 3)) : c3Elem7 (c3Idx7 g) = g := by
  rcases g with ⟨σ, hσ⟩
  have h1c : c3Perm7 ≠ 1 := by decide
  have hc2_1 : c3Perm7 * c3Perm7 ≠ 1 := by decide
  have hc2_c : c3Perm7 * c3Perm7 ≠ c3Perm7 := by decide
  rcases perm3_cases_7 σ with rfl | rfl | rfl | rfl | rfl | rfl
  · ext; simp [c3Idx7, c3Elem7]
  · ext; simp [c3Idx7, c3Elem7, h1c]
  · have hinv : c3Perm7⁻¹ = c3Perm7 * c3Perm7 := by decide
    ext; simp [c3Idx7, c3Elem7, hinv, hc2_1, hc2_c]
  · exfalso; have hs : Equiv.Perm.sign sw01_7 = -1 := by decide
    change Equiv.Perm.sign sw01_7 = 1 at hσ; rw [hs] at hσ; exact absurd hσ (by decide)
  · exfalso; have hs : Equiv.Perm.sign (sw01_7 * c3Perm7) = -1 := by decide
    change Equiv.Perm.sign (sw01_7 * c3Perm7) = 1 at hσ; rw [hs] at hσ; exact absurd hσ (by decide)
  · exfalso; have hs : Equiv.Perm.sign (sw01_7 * c3Perm7⁻¹) = -1 := by decide
    change Equiv.Perm.sign (sw01_7 * c3Perm7⁻¹) = 1 at hσ; rw [hs] at hσ; exact absurd hσ (by decide)

private lemma omegaA4_pow_mod3_7 (n : ℕ) : omegaA4 ^ n = omegaA4 ^ (n % 3) := by
  have hc : omegaA4 ^ 3 = 1 := omegaA4_cube
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hc, one_pow, one_mul]

private noncomputable def c3CharHom7 (k : Fin 3) : alternatingGroup (Fin 3) →* ℂ where
  toFun g := omegaA4 ^ (k.1 * (c3Idx7 g).1)
  map_one' := by
    have h0 : c3Idx7 1 = 0 := by simpa [c3Elem7] using c3Idx7_left 0
    simp [h0]
  map_mul' a b := by
    have hmul : ∀ i j : Fin 3, (c3Idx7 (c3Elem7 i * c3Elem7 j)).1 = (i.1 + j.1) % 3 := by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first
        | simpa [c3Elem7] using congr_arg Fin.val (c3Idx7_left 0)
        | simpa [c3Elem7] using congr_arg Fin.val (c3Idx7_left 1)
        | simpa [c3Elem7] using congr_arg Fin.val (c3Idx7_left 2)
        | (have he : c3Elem7 1 * c3Elem7 1 = c3Elem7 2 := Subtype.ext (by
             simp only [c3Elem7]; change c3Perm7 * c3Perm7 = c3Perm7 * c3Perm7; rfl)
           rw [he, c3Idx7_left]; rfl)
        | (have he : c3Elem7 1 * c3Elem7 2 = c3Elem7 0 := Subtype.ext (by
             simp only [c3Elem7]; change c3Perm7 * (c3Perm7 * c3Perm7) = 1; decide)
           rw [he, c3Idx7_left]; rfl)
        | (have he : c3Elem7 2 * c3Elem7 1 = c3Elem7 0 := Subtype.ext (by
             simp only [c3Elem7]; change (c3Perm7 * c3Perm7) * c3Perm7 = 1; decide)
           rw [he, c3Idx7_left]; rfl)
        | (have he : c3Elem7 2 * c3Elem7 2 = c3Elem7 1 := Subtype.ext (by
             simp only [c3Elem7]; change (c3Perm7 * c3Perm7) * (c3Perm7 * c3Perm7) = c3Perm7; decide)
           rw [he, c3Idx7_left]; rfl)
    have h := hmul (c3Idx7 a) (c3Idx7 b)
    rw [c3Idx7_right a, c3Idx7_right b] at h
    have hmod : (k.1 * ((c3Idx7 a).1 + (c3Idx7 b).1)) % 3 =
        (k.1 * (((c3Idx7 a).1 + (c3Idx7 b).1) % 3)) % 3 := by
      simp [Nat.mul_mod]
    rw [omegaA4_pow_mod3_7 (k.1 * (c3Idx7 (a * b)).1), h, ← hmod, ← omegaA4_pow_mod3_7,
      mul_add, pow_add]

private lemma order3_c3_char7_re_nonneg (k : Fin 3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A).re := by
  let ρ : Representation ℂ (alternatingGroup (Fin 3)) (Fin 1 → ℂ) := rep1D (c3CharHom7 k)
  have hch : ρ.character = c3CharHom7 k := funext fun g => rep1D_character (c3CharHom7 k) g
  rw [← hch]
  exact d_chi_H_re_nonneg_of_finrank_pos ρ (by simp) hA

private lemma rep1D_isIrreducible7 {G : Type*} [Group G] (φ : G →* ℂ) :
    Representation.IsIrreducible (rep1D φ) := by
  have h1 : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
  have : Nontrivial (Subrepresentation (rep1D φ)) :=
    ⟨⟨⊥, ⊤, fun h => by
      have hm := congr_arg (fun s : Subrepresentation (rep1D φ) =>
        (fun _ : Fin 1 => (1 : ℂ)) ∈ s.toSubmodule) h
      have h0 : (fun _ : Fin 1 => (1 : ℂ)) = 0 := hm.mpr trivial
      exact one_ne_zero (congr_fun h0 0)⟩⟩
  refine ⟨fun s => ?_⟩
  have hle : Module.finrank ℂ s.toSubmodule ≤ 1 := by
    simpa [h1] using Submodule.finrank_le s.toSubmodule
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1s
  · left; apply Subrepresentation.ext
    exact Submodule.finrank_eq_zero.mp h0
  · right; apply Subrepresentation.ext
    exact Submodule.eq_top_of_finrank_eq (by rw [h1s, h1])

private lemma order3_c3_char7_dominance (k : Fin 3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A).re ≤ A.permanent.re := by
  let ρ : Representation ℂ (alternatingGroup (Fin 3)) (Fin 1 → ℂ) := rep1D (c3CharHom7 k)
  have : ρ.IsIrreducible := rep1D_isIrreducible7 _
  have hch : ρ.character = c3CharHom7 k := funext fun g => rep1D_character (c3CharHom7 k) g
  rw [← hch]
  exact order3_all_subgroups (alternatingGroup (Fin 3)) ρ hA

private lemma order3_c3_char7_im_eq_zero (k : Fin 3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A).im = 0 := by
  let ρ : Representation ℂ (alternatingGroup (Fin 3)) (Fin 1 → ℂ) := rep1D (c3CharHom7 k)
  have hch : ρ.character = c3CharHom7 k := funext fun g => rep1D_character (c3CharHom7 k) g
  rw [← hch]
  exact d_chi_H_im_eq_zero ρ hA.isHermitian

/-- **Subcase 3a-i:** Direct product `H = H₁ × A₃` on `(4, 3)`. -/
private theorem dominance_of_direct_H1_C3
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (H1 : Subgroup (Equiv.Perm (Fin 4)))
    (hH : ∀ τ, τ ∈ H ↔ ∃ α ∈ H1, ∃ β ∈ alternatingGroup (Fin 3), embed43 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let eP : H1 × alternatingGroup (Fin 3) ≃* H :=
    { toFun := fun p => ⟨embed43 p.1.1 p.2.1, (hH _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
      invFun := fun g =>
        let h := (hH g.1).mp g.2
        (⟨Classical.choose h, (Classical.choose_spec h).1⟩,
         ⟨Classical.choose (Classical.choose_spec h).2, (Classical.choose_spec (Classical.choose_spec h).2).1⟩)
      left_inv := fun p => by
        have h := (hH (embed43 p.1.1 p.2.1)).mp ((hH _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩)
        have hinj := embed43_injective (Classical.choose_spec (Classical.choose_spec h).2).2
        exact Prod.ext (Subtype.ext hinj.1) (Subtype.ext hinj.2)
      right_inv := fun g =>
        Subtype.ext (Classical.choose_spec (Classical.choose_spec ((hH g.1).mp g.2)).2).2
      map_mul' := fun p q => Subtype.ext (embed43_mul p.1.1 q.1.1 p.2.1 q.2.1) }
  let ρP : Representation ℂ (H1 × alternatingGroup (Fin 3)) V := transportRep eP ρ
  have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
  have hc3_even : c3Perm7 ∈ alternatingGroup (Fin 3) := by
    change Equiv.Perm.sign c3Perm7 = 1; decide
  let c : alternatingGroup (Fin 3) := ⟨c3Perm7, hc3_even⟩
  let z : H1 × alternatingGroup (Fin 3) := (1, c)
  have hc_pow : ∀ β : alternatingGroup (Fin 3), β = 1 ∨ β = c ∨ β = c * c := by
    rintro ⟨σ, hσ⟩
    have hd : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
        τ = 1 ∨ τ = c3Perm7 ∨ τ = c3Perm7 * c3Perm7 := by decide
    rcases hd σ hσ with h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; exact Subtype.ext h
  have hz_center : z ∈ Submonoid.center (H1 × alternatingGroup (Fin 3)) := by
    rw [Submonoid.mem_center_iff]
    rintro ⟨α, β⟩
    rcases hc_pow β with rfl | rfl | rfl <;> ext1 <;> simp [z, mul_assoc]
  obtain ⟨ζ, hζ⟩ := central_elem_eq_smul_of_isIrreducible ρP hz_center
  have hc3 : c ^ 3 = 1 := Subtype.ext (by change c3Perm7 ^ 3 = 1; decide)
  have hζ3 : ζ ^ 3 = 1 := by
    have hz3 : z ^ 3 = 1 := Prod.ext (one_pow 3) hc3
    have hpow : ρP (z ^ 3) = (ζ ^ 3) • LinearMap.id := by
      rw [map_pow, hζ]; ext v; simp [pow_succ, mul_smul]
    rw [hz3, map_one] at hpow
    have hpos := finrank_pos_of_isIrreducible ρP
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hpow
    change v = (ζ ^ 3) • v at hv'
    have hsub : (ζ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hv h0).elim
  have hζ_cases : ζ = 1 ∨ ζ = omegaA4 ∨ ζ = omegaA4 ^ 2 := by
    have hfac : (ζ - 1) * (ζ - omegaA4) * (ζ - omegaA4 ^ 2) = 0 := by
      linear_combination hζ3 - (ζ ^ 2 - ζ) * omegaA4_cyclotomic + (ζ - 1) * omegaA4_cube
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  let k : Fin 3 := if ζ = 1 then 0 else if ζ = omegaA4 then 1 else 2
  have hk_zeta : omegaA4 ^ k.1 = ζ := by
    rcases hζ_cases with rfl | rfl | rfl
    · simp [k]
    · have hne : omegaA4 ≠ 1 := fun h => by
        have hre := congr_arg Complex.re h
        simp [omegaA4] at hre; norm_num at hre
      simp [k, hne]
    · have hne1 : omegaA4 ^ 2 ≠ 1 := fun h => by
        have hre := congr_arg Complex.re h
        have h2 : omegaA4 ^ 2 = -1 - omegaA4 := by linear_combination omegaA4_cyclotomic
        rw [h2] at hre; simp [omegaA4] at hre; norm_num at hre
      have hne2 : omegaA4 ^ 2 ≠ omegaA4 := fun h => by
        have him := congr_arg Complex.im h
        have h2 : omegaA4 ^ 2 = -1 - omegaA4 := by linear_combination omegaA4_cyclotomic
        rw [h2] at him; simp [omegaA4] at him
        have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
        linarith
      simp [k, hne1, hne2]
  let incl1 : H1 →* H1 × alternatingGroup (Fin 3) := MonoidHom.inl H1 (alternatingGroup (Fin 3))
  let ρ1 : Representation ℂ H1 V := ρP.comp incl1
  have hρ1_irr : Representation.IsIrreducible ρ1 := by
    let iso : Subrepresentation ρ1 ≃o Subrepresentation ρP :=
      { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
          rcases g with ⟨α, β⟩
          rcases hc_pow β with rfl | rfl | rfl
          · exact s.apply_mem_toSubmodule α hv
          · have hsp : (α, c) = z * (α, 1) := by ext1 <;> simp [z]
            rw [hsp, map_mul, Module.End.mul_apply, hζ, LinearMap.smul_apply, LinearMap.id_apply]
            exact s.toSubmodule.smul_mem ζ (s.apply_mem_toSubmodule α hv)
          · have hsp : (α, c * c) = z * (z * (α, 1)) := by ext1 <;> simp [z]
            rw [hsp, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hζ,
              LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply]
            exact s.toSubmodule.smul_mem ζ (s.toSubmodule.smul_mem ζ (s.apply_mem_toSubmodule α hv))⟩
        invFun := fun s => ⟨s.toSubmodule, fun α v hv => s.apply_mem_toSubmodule (α, 1) hv⟩
        left_inv := fun s => by ext x; rfl
        right_inv := fun s => by ext x; rfl
        map_rel_iff' := Iff.rfl }
    exact iso.isSimpleOrder_iff.mpr inferInstance
  let A1 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![4, 5, 6] ![4, 5, 6]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2, 3]
  have hA2 : A2.PosSemidef := hA.submatrix ![4, 5, 6]
  have hdom1 := order4_all_subgroups H1 ρ1 hA1
  have hc3_re_nn := order3_c3_char7_re_nonneg k hA2
  have hc3_dom := order3_c3_char7_dominance k hA2
  have hc3_im := order3_c3_char7_im_eq_zero k hA2
  have hA1_pnn := orderN_permanent_re_nonneg hA1
  have hA1_pim := permanent_im_eq_zero hA1.isHermitian
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hd1_im := d_chi_H_im_eq_zero ρ1 hA1.isHermitian
  have hd1_nn := d_chi_H_re_nonneg_of_finrank_pos ρ1 (finrank_pos_of_isIrreducible ρ1) hA1
  -- Match `c3CharHom7 k` against `ζ` via `c3Elem7 1 = c`!
  have hfact : d_chi_H H ρ.character A =
      d_chi_H H1 ρ1.character A1 * d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A2 := by
    rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
    have h1 : ρ.character 1 = ρ1.character 1 := by
      change ρ.character 1 = ρP.character (1, 1)
      have he1 : eP (1, 1) = 1 := map_one eP
      change ρ.character 1 = ρ.character (eP (1, 1))
      rw [he1]
    have hc1 : (c3CharHom7 k) 1 = 1 := map_one _
    rw [h1, hc1, inv_one, one_mul]
    have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
    have hch_z : ∀ α : H1, ρ.character (eP (α, c)) = ζ * ρ1.character α := fun α => by
      change (LinearMap.trace ℂ V) (ρP (α, c)) = ζ * (LinearMap.trace ℂ V) (ρP (α, 1))
      have hsp : (α, c) = z * (α, 1) := by ext1 <;> simp [z]
      rw [hsp, map_mul ρP, hζ, smul_mul_assoc, h1id, one_mul, map_smul, smul_eq_mul]
    have hch_z2 : ∀ α : H1, ρ.character (eP (α, c * c)) = ζ ^ 2 * ρ1.character α := fun α => by
      change (LinearMap.trace ℂ V) (ρP (α, c * c)) = ζ ^ 2 * (LinearMap.trace ℂ V) (ρP (α, 1))
      have hsp : (α, c * c) = z * (z * (α, 1)) := by ext1 <;> simp [z]
      rw [hsp, map_mul ρP, map_mul ρP, hζ, smul_mul_assoc, smul_mul_assoc, h1id, one_mul, one_mul,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two]
    have hc_c3 : c = c3Elem7 1 := by ext; simp [c, c3Elem7]
    have hc2_c3 : c * c = c3Elem7 2 := by ext; simp [c, c3Elem7]
    have hc3_v1 : (c3CharHom7 k) c = ζ := by
      rw [hc_c3]; simp [c3CharHom7, c3Idx7_left, hk_zeta]
    have hc3_v2 : (c3CharHom7 k) (c * c) = ζ ^ 2 := by
      rw [hc2_c3]; simp [c3CharHom7, c3Idx7_left, ← hk_zeta, pow_mul]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          (∑ α : H1, ρ1.character α * permProd A1 α.1) *
          (∑ β : alternatingGroup (Fin 3), (c3CharHom7 k) β * permProd A2 β.1) := by
      rw [← Fintype.sum_equiv eP.toEquiv (fun p => ρ.character (eP p) * permProd A (eP p).1)
        (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      change ρ.character (eP (α, β)) * permProd A (embed43 α.1 β.1) = _
      rw [permProd_embed43 A α.1 β.1]
      rcases hc_pow β with rfl | rfl | rfl
      · simp [map_one]; change ρ1.character α * (permProd A1 α.1 * permProd A2 1) = _; ring
      · rw [hch_z α, hc3_v1]; ring
      · rw [hch_z2 α, hc3_v2]; ring
    rw [hsum]; ring
  rw [hfact]
  have hre : (d_chi_H H1 ρ1.character A1 * d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A2).re =
      (d_chi_H H1 ρ1.character A1).re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A2).re := by
    simp [Complex.mul_re, hd1_im, hc3_im]
  have hblk_re : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, hA1_pim, hA2_pim]
  rw [hre]
  calc
    (d_chi_H H1 ρ1.character A1).re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A2).re
        ≤ A1.permanent.re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A2).re :=
          mul_le_mul_of_nonneg_right hdom1 hc3_re_nn
    _ ≤ A1.permanent.re * A2.permanent.re :=
          mul_le_mul_of_nonneg_left hc3_dom hA1_pnn
    _ ≤ A.permanent.re := by rw [← hblk_re]; exact lieb_block_4_3 hA

/-! ### Subcases 3a-ii & 3b: `H ≤ H₁ × S₃` (direct and index-2 subdirect) -/

private lemma order4_any_rep_bounds_univ (K : Subgroup (Equiv.Perm (Fin 4)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ K V) (hpos : 0 < Module.finrank ℂ V)
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    0 ≤ (d_chi_H K ρ.character A).re ∧ (d_chi_H K ρ.character A).re ≤ A.permanent.re := by
  let d := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] (Fin d → ℂ) := b.equivFun
  let ρ' : Representation ℂ K (Fin d → ℂ) :=
    { toFun := fun g => e.conj (ρ g)
      map_one' := by
        apply LinearMap.ext; intro v
        simp [LinearEquiv.conj_apply]
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v
        simp [LinearEquiv.conj_apply, map_mul, Module.End.mul_apply] }
  have hchar : ρ'.character = ρ.character := funext fun g => by
    change (LinearMap.trace ℂ (Fin d → ℂ)) (e.conj (ρ g)) = (LinearMap.trace ℂ V) (ρ g)
    exact LinearMap.trace_conj' (ρ g) e
  have hpos' : 0 < Module.finrank ℂ (Fin d → ℂ) := by simpa [d] using hpos
  have hb := order4_any_rep_bounds K ρ' hpos' hA
  rwa [hchar] at hb

private lemma schur_linearMap_eq_smul {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (T : V →ₗ[ℂ] V) (hcomm : ∀ g : G, ρ g * T = T * ρ g) :
    ∃ μ : ℂ, T = μ • LinearMap.id := by
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := T
      isIntertwining' := fun g => (hcomm g).symm }
  have hbij :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
  obtain ⟨μ, hμ⟩ := hbij.surjective f
  refine ⟨μ, ?_⟩
  have hlin := congr_arg Representation.IntertwiningMap.toLinearMap hμ
  have hone : (1 : Representation.IntertwiningMap ρ ρ).toLinearMap = LinearMap.id := rfl
  simpa [f, Representation.IntertwiningMap.algebraMap_apply, hone] using hlin.symm

private lemma s3_conj_sum_cases {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (C : V →ₗ[ℂ] V) (hC3 : C * C * C = 1)
    (hcomm : ∀ g : G, ρ g * (C + C * C) = (C + C * C) * ρ g) :
    C = 1 ∨ C + C * C = -LinearMap.id := by
  obtain ⟨μ, hμ⟩ := schur_linearMap_eq_smul ρ (C + C * C) hcomm
  have hT2 : (C + C * C) * (C + C * C) = (C + C * C) + (2 : ℂ) • LinearMap.id := by
    calc
      (C + C * C) * (C + C * C)
          = C * C + C * (C * C) + (C * C) * C + (C * C) * (C * C) := by
            simp only [add_mul, mul_add]; abel
      _ = C * C + 1 + 1 + C := by
            have hC3' : C * (C * C) = 1 := by rw [← mul_assoc]; exact hC3
            have hC4 : (C * C) * (C * C) = C := by
              calc
                (C * C) * (C * C) = (C * C * C) * C := by simp only [mul_assoc]
                _ = 1 * C := by rw [hC3]
                _ = C := one_mul C
            rw [hC3', hC3, hC4]
      _ = (C + C * C) + (2 : ℂ) • LinearMap.id := by
            have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
            rw [h1id, two_smul]; abel
  have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρ
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpoly : (μ ^ 2 - μ - 2) • v = 0 := by
    have hmul : (μ • (1 : V →ₗ[ℂ] V)) * (μ • (1 : V →ₗ[ℂ] V)) = (μ ^ 2) • (1 : V →ₗ[ℂ] V) := by
      rw [smul_mul_smul_comm, one_mul, ← pow_two]
    have hv1 := congr_arg (fun f : V →ₗ[ℂ] V => f v) hT2
    rw [hμ] at hv1
    have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
    rw [h1id, hmul] at hv1
    change (μ ^ 2) • v = μ • v + (2 : ℂ) • v at hv1
    rw [sub_smul, sub_smul, hv1]
    module
  rcases smul_eq_zero.mp hpoly with h0 | h0
  · have hfac : (μ - 2) * (μ + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with h2 | hm1
    · left
      have hμ2 : μ = 2 := sub_eq_zero.mp h2
      rw [hμ2] at hμ
      have hCC : C * C = (2 : ℂ) • LinearMap.id - C := eq_sub_of_add_eq' hμ
      have hmulC : C * C + 1 = (2 : ℂ) • C := by
        have h := congr_arg (fun X => X * C) hμ
        have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
        rw [add_mul, hC3, smul_mul_assoc, h1id, one_mul] at h
        exact h
      have h3C : (3 : ℂ) • C = (3 : ℂ) • (1 : V →ₗ[ℂ] V) := by
        have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
        rw [h1id] at hCC
        calc
          (3 : ℂ) • C = (2 : ℂ) • C + C := by module
          _ = (C * C + 1) + C := by rw [hmulC]
          _ = (((2 : ℂ) • (1 : V →ₗ[ℂ] V) - C) + 1) + C := by rw [hCC]
          _ = (3 : ℂ) • (1 : V →ₗ[ℂ] V) := by module
      have hC1 : C = (3 : ℂ)⁻¹ • ((3 : ℂ) • (1 : V →ₗ[ℂ] V)) := by
        rw [← h3C, smul_smul]; norm_num
      rw [hC1, smul_smul]; norm_num
    · right
      have hμm1 : μ = -1 := eq_neg_of_add_eq_zero_left hm1
      rw [hμ, hμm1, neg_one_smul]
  · exact (hv h0).elim

private noncomputable def std2Sum7 (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 0 0 * A 1 1 * A 2 2 -
    (1 / 2 : ℂ) * (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0)

private lemma std2Sum7_eq_avg_c3 {A : Matrix (Fin 3) (Fin 3) ℂ} :
    std2Sum7 A =
      (1 / 2 : ℂ) * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 1) A +
        d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 2) A) := by
  have hd_val : ∀ k : Fin 3,
      d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 k) A =
        A 0 0 * A 1 1 * A 2 2 +
          omegaA4 ^ k.1 * (A 0 1 * A 1 2 * A 2 0) +
          omegaA4 ^ (k.1 * 2) * (A 0 2 * A 2 1 * A 1 0) := fun k => by
    rw [d_chi_H_eq, map_one, inv_one, one_mul]
    have hsum :
        (∑ β : alternatingGroup (Fin 3), (c3CharHom7 k) β * permProd A β.1) =
          (c3CharHom7 k) (c3Elem7 0) * permProd A (c3Elem7 0).1 +
          (c3CharHom7 k) (c3Elem7 1) * permProd A (c3Elem7 1).1 +
          (c3CharHom7 k) (c3Elem7 2) * permProd A (c3Elem7 2).1 := by
      have heq : (∑ β : alternatingGroup (Fin 3), (c3CharHom7 k) β * permProd A β.1) =
          ∑ i : Fin 3, (c3CharHom7 k) (c3Elem7 i) * permProd A (c3Elem7 i).1 := by
        refine (Fintype.sum_equiv ⟨c3Elem7, c3Idx7, c3Idx7_left, c3Idx7_right⟩ _ _ (fun _ => rfl)).symm
      rw [heq, Fin.sum_univ_three]
    rw [hsum]
    have hc0 : (c3CharHom7 k) (c3Elem7 0) = 1 := by simp [c3CharHom7, c3Idx7_left]
    have hc1 : (c3CharHom7 k) (c3Elem7 1) = omegaA4 ^ k.1 := by simp [c3CharHom7, c3Idx7_left]
    have hc2 : (c3CharHom7 k) (c3Elem7 2) = omegaA4 ^ (k.1 * 2) := by simp [c3CharHom7, c3Idx7_left]
    have hp0 : permProd A (c3Elem7 0).1 = A 0 0 * A 1 1 * A 2 2 := by
      simp [c3Elem7, permProd, Fin.prod_univ_three]
    have hp1 : permProd A (c3Elem7 1).1 = A 0 1 * A 1 2 * A 2 0 := by
      simp [c3Elem7, c3Perm7, permProd, Fin.prod_univ_three]
    have hp2 : permProd A (c3Elem7 2).1 = A 0 2 * A 2 1 * A 1 0 := by
      simp [c3Elem7, c3Perm7, permProd, Fin.prod_univ_three]; ring
    rw [hc0, hc1, hc2, hp0, hp1, hp2]; ring
  rw [hd_val 1, hd_val 2]
  have hom : omegaA4 + omegaA4 ^ 2 = -1 := by linear_combination omegaA4_cyclotomic
  have h4 : omegaA4 ^ 4 = omegaA4 := by
    calc omegaA4 ^ 4 = omegaA4 ^ 3 * omegaA4 := by ring
      _ = 1 * omegaA4 := by rw [omegaA4_cube]
      _ = omegaA4 := one_mul _
  simp only [std2Sum7, Fin.val_one, Fin.val_two, pow_one, one_mul]
  have hrhs :
      (1 / 2 : ℂ) *
        ((A 0 0 * A 1 1 * A 2 2 + omegaA4 * (A 0 1 * A 1 2 * A 2 0) +
            omegaA4 ^ 2 * (A 0 2 * A 2 1 * A 1 0)) +
         (A 0 0 * A 1 1 * A 2 2 + omegaA4 ^ 2 * (A 0 1 * A 1 2 * A 2 0) +
            omegaA4 ^ (2 * 2) * (A 0 2 * A 2 1 * A 1 0))) =
        A 0 0 * A 1 1 * A 2 2 + (1 / 2 : ℂ) * (omegaA4 + omegaA4 ^ 2) *
          (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0) := by
    have he4 : omegaA4 ^ (2 * 2) = omegaA4 := h4
    rw [he4]; ring
  rw [hrhs, hom]; ring

private lemma order3_s3_std2_bounds {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (std2Sum7 A).im = 0 ∧ 0 ≤ (std2Sum7 A).re ∧ (std2Sum7 A).re ≤ A.permanent.re := by
  have hi1 := order3_c3_char7_im_eq_zero 1 hA
  have hi2 := order3_c3_char7_im_eq_zero 2 hA
  have hr1 := order3_c3_char7_re_nonneg 1 hA
  have hr2 := order3_c3_char7_re_nonneg 2 hA
  have hd1 := order3_c3_char7_dominance 1 hA
  have hd2 := order3_c3_char7_dominance 2 hA
  rw [std2Sum7_eq_avg_c3]
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.mul_im, hi1, hi2]
  · simp [Complex.mul_re, Complex.add_re]; linarith
  · simp [Complex.mul_re, Complex.add_re]; linarith

private noncomputable def sgnHom3_7 : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℂ where
  toFun g := ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
  map_one' := by simp
  map_mul' a b := by simp

private lemma order3_det_bounds {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    A.det.im = 0 ∧ 0 ≤ A.det.re ∧ A.det.re ≤ A.permanent.re := by
  let ρ : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 1 → ℂ) := rep1D sgnHom3_7
  have hdet_eq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρ.character A = A.det := by
    rw [d_chi_H_eq]
    have hc1 : ρ.character 1 = 1 := by change (rep1D sgnHom3_7).character 1 = 1; rw [rep1D_character]; simp
    rw [hc1, inv_one, one_mul]
    have hch : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))),
        ρ.character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := fun g => by
      change (rep1D sgnHom3_7).character g = _; rw [rep1D_character]; rfl
    simp_rw [hch]
    rw [Fintype.sum_equiv Subgroup.topEquiv.toEquiv
      (fun g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) => ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * permProd A g.1)
      (fun x : Equiv.Perm (Fin 3) => ((Equiv.Perm.sign x : ℤ) : ℂ) * permProd A x)
      (fun _ => rfl)]
    rw [← Matrix.det_transpose A, Matrix.det_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [permProd, Units.smul_def]
  refine ⟨?_, ?_, order3_det_le_permanent hA⟩
  · rw [← hdet_eq]; exact d_chi_H_im_eq_zero ρ hA.isHermitian
  · rw [← hdet_eq]; exact d_chi_H_re_nonneg_of_finrank_pos ρ (by simp) hA

/-- **Subcase 3a-ii:** Direct product `H = H₁ × S₃` on `(4, 3)`. -/
private theorem dominance_of_direct_H1_S3
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (H1 : Subgroup (Equiv.Perm (Fin 4)))
    (hH : ∀ τ, τ ∈ H ↔ ∃ α ∈ H1, ∃ β : Equiv.Perm (Fin 3), embed43 α β = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let eP : H1 × Equiv.Perm (Fin 3) ≃* H :=
    { toFun := fun p => ⟨embed43 p.1.1 p.2, (hH _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
      invFun := fun g =>
        let h := (hH g.1).mp g.2
        (⟨Classical.choose h, (Classical.choose_spec h).1⟩,
         Classical.choose (Classical.choose_spec h).2)
      left_inv := fun p => by
        have h := (hH (embed43 p.1.1 p.2)).mp ((hH _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩)
        have hinj := embed43_injective (Classical.choose_spec (Classical.choose_spec h).2)
        exact Prod.ext (Subtype.ext hinj.1) hinj.2
      right_inv := fun g =>
        Subtype.ext (Classical.choose_spec (Classical.choose_spec ((hH g.1).mp g.2)).2)
      map_mul' := fun p q => Subtype.ext (embed43_mul p.1.1 q.1.1 p.2 q.2) }
  let ρP : Representation ℂ (H1 × Equiv.Perm (Fin 3)) V := transportRep eP ρ
  have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
  let C : V →ₗ[ℂ] V := ρP (1, c3Perm7)
  have hC_inv : C * C = ρP (1, c3Perm7⁻¹) := by
    rw [← map_mul ρP]; apply congr_arg ρP
    exact Prod.ext (one_mul 1) (by decide : c3Perm7 * c3Perm7 = c3Perm7⁻¹)
  have hC3 : C * C * C = 1 := by
    rw [← map_mul ρP, ← map_mul ρP, ← map_one ρP]; apply congr_arg ρP
    exact Prod.ext (by simp) (by decide : c3Perm7 * c3Perm7 * c3Perm7 = 1)
  have hcomm_C : ∀ p : H1 × Equiv.Perm (Fin 3), ρP p * (C + C * C) = (C + C * C) * ρP p := fun ⟨α, β⟩ => by
    rw [hC_inv, mul_add, add_mul, ← map_mul ρP, ← map_mul ρP, ← map_mul ρP, ← map_mul ρP]
    rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (α, (1 : Equiv.Perm (Fin 3))) * (1, c3Perm7) = (1, c3Perm7) * (α, 1) := by ext1 <;> simp
      have h2 : (α, (1 : Equiv.Perm (Fin 3))) * (1, c3Perm7⁻¹) = (1, c3Perm7⁻¹) * (α, 1) := by ext1 <;> simp
      rw [h1, h2]
    · have h1 : (α, c3Perm7) * (1, c3Perm7) = (1, c3Perm7) * (α, c3Perm7) := by ext1 <;> simp
      have h2 : (α, c3Perm7) * (1, c3Perm7⁻¹) = (1, c3Perm7⁻¹) * (α, c3Perm7) := by ext1 <;> simp
      rw [h1, h2]
    · have h1 : (α, c3Perm7⁻¹) * (1, c3Perm7) = (1, c3Perm7) * (α, c3Perm7⁻¹) := by ext1 <;> simp
      have h2 : (α, c3Perm7⁻¹) * (1, c3Perm7⁻¹) = (1, c3Perm7⁻¹) * (α, c3Perm7⁻¹) := by ext1 <;> simp
      rw [h1, h2]
    · have h1 : (α, sw01_7) * (1, c3Perm7) = (1, c3Perm7⁻¹) * (α, sw01_7) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7 = c3Perm7⁻¹ * sw01_7 by decide)
      have h2 : (α, sw01_7) * (1, c3Perm7⁻¹) = (1, c3Perm7) * (α, sw01_7) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7⁻¹ = c3Perm7 * sw01_7 by decide)
      rw [h1, h2, add_comm]
    · have h1 : (α, sw01_7 * c3Perm7) * (1, c3Perm7) = (1, c3Perm7⁻¹) * (α, sw01_7 * c3Perm7) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7 * c3Perm7 = c3Perm7⁻¹ * (sw01_7 * c3Perm7) by decide)
      have h2 : (α, sw01_7 * c3Perm7) * (1, c3Perm7⁻¹) = (1, c3Perm7) * (α, sw01_7 * c3Perm7) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7 * c3Perm7⁻¹ = c3Perm7 * (sw01_7 * c3Perm7) by decide)
      rw [h1, h2, add_comm]
    · have h1 : (α, sw01_7 * c3Perm7⁻¹) * (1, c3Perm7) = (1, c3Perm7⁻¹) * (α, sw01_7 * c3Perm7⁻¹) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7⁻¹ * c3Perm7 = c3Perm7⁻¹ * (sw01_7 * c3Perm7⁻¹) by decide)
      have h2 : (α, sw01_7 * c3Perm7⁻¹) * (1, c3Perm7⁻¹) = (1, c3Perm7) * (α, sw01_7 * c3Perm7⁻¹) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7⁻¹ * c3Perm7⁻¹ = c3Perm7 * (sw01_7 * c3Perm7⁻¹) by decide)
      rw [h1, h2, add_comm]
  let incl1 : H1 →* H1 × Equiv.Perm (Fin 3) := MonoidHom.inl H1 (Equiv.Perm (Fin 3))
  let ρ1 : Representation ℂ H1 V := ρP.comp incl1
  let A1 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![4, 5, 6] ![4, 5, 6]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2, 3]
  have hA2 : A2.PosSemidef := hA.submatrix ![4, 5, 6]
  have hposV : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρP
  have ⟨hd1_nn, hd1_dom⟩ := order4_any_rep_bounds_univ H1 ρ1 hposV hA1
  have hd1_im := d_chi_H_im_eq_zero ρ1 hA1.isHermitian
  have hA1_pnn := orderN_permanent_re_nonneg hA1
  have hA1_pim := permanent_im_eq_zero hA1.isHermitian
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hblk_re : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, hA1_pim, hA2_pim]
  have h1id : ρ.character 1 = ρ1.character 1 := by
    change ρ.character 1 = ρP.character (1, 1)
    have he1 : eP (1, 1) = 1 := map_one eP
    change ρ.character 1 = ρ.character (eP (1, 1))
    rw [he1]
  rcases s3_conj_sum_cases ρP C hC3 hcomm_C with hC1 | hCm1
  · have hCi : ρP (1, c3Perm7⁻¹) = 1 := by rw [← hC_inv, hC1, mul_one]
    let S : V →ₗ[ℂ] V := ρP (1, sw01_7)
    have hcomm_S : ∀ p : H1 × Equiv.Perm (Fin 3), ρP p * S = S * ρP p := fun ⟨α, β⟩ => by
      have hsplit : (α, β) = (α, 1) * (1, β) := by ext1 <;> simp
      have hαS : ρP (α, 1) * S = S * ρP (α, 1) := by
        rw [← map_mul ρP, ← map_mul ρP]; apply congr_arg ρP; ext1 <;> simp
      have hβS : ρP (1, β) * S = S * ρP (1, β) := by
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show ((1 : H1), (1 : Equiv.Perm (Fin 3))) = 1 from rfl, map_one ρP, one_mul, mul_one]
        · change C * S = S * C; rw [hC1, one_mul, mul_one]
        · rw [hCi, one_mul, mul_one]
        · rfl
        · have he : ((1 : H1), sw01_7 * c3Perm7) = (1, sw01_7) * (1, c3Perm7) := by ext1 <;> simp
          rw [he, map_mul ρP]; change (S * C) * S = S * (S * C); rw [hC1, mul_one]
        · have he : ((1 : H1), sw01_7 * c3Perm7⁻¹) = (1, sw01_7) * (1, c3Perm7⁻¹) := by ext1 <;> simp
          rw [he, map_mul ρP]; change (S * ρP (1, c3Perm7⁻¹)) * S = S * (S * ρP (1, c3Perm7⁻¹)); rw [hCi, mul_one]
      rw [hsplit, map_mul ρP, mul_assoc, hβS, ← mul_assoc, hαS, mul_assoc]
    obtain ⟨ε, hε⟩ := schur_linearMap_eq_smul ρP S hcomm_S
    have hS2 : S * S = 1 := by
      rw [← map_mul ρP, ← map_one ρP]; apply congr_arg ρP
      exact Prod.ext (one_mul 1) (by decide : sw01_7 * sw01_7 = 1)
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hposV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hε2 : (ε ^ 2 - 1) • v = 0 := by
      have hm : (ε • (1 : V →ₗ[ℂ] V)) * (ε • (1 : V →ₗ[ℂ] V)) = (ε ^ 2) • (1 : V →ₗ[ℂ] V) := by
        rw [smul_mul_smul_comm, one_mul, ← pow_two]
      have hv1 := congr_arg (fun f : V →ₗ[ℂ] V => f v) hS2
      have h1_lin : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
      rw [hε, h1_lin, hm] at hv1
      change (ε ^ 2) • v = v at hv1
      rw [sub_smul, one_smul, hv1, sub_self]
    have hε_cases : ε = 1 ∨ ε = -1 := by
      have h0 := (smul_eq_zero.mp hε2).resolve_right hv
      have hf : (ε - 1) * (ε + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hf with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hch_ev : ∀ α : H1, ∀ β : Equiv.Perm (Fin 3),
        ρ.character (eP (α, β)) = (if Equiv.Perm.sign β = 1 then 1 else ε) * ρ1.character α := by
      intro α β
      have hαβ : (α, β) = (α, 1) * (1, β) := by ext1 <;> simp
      change (LinearMap.trace ℂ V) (ρP (α, β)) = _
      rw [hαβ, map_mul ρP]
      have hid1 : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
      rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
      · change (LinearMap.trace ℂ V) (ρP (α, 1) * ρP 1) = _
        rw [map_one ρP, mul_one]; simp [ρ1, incl1]; rfl
      · change (LinearMap.trace ℂ V) (ρP (α, 1) * C) = _
        rw [hC1, mul_one]; change ρ1.character α = (if Equiv.Perm.sign c3Perm7 = 1 then 1 else ε) * ρ1.character α
        rw [if_pos (by decide), one_mul]
      · have hs : Equiv.Perm.sign c3Perm7⁻¹ = 1 := by decide
        change (LinearMap.trace ℂ V) (ρP (α, 1) * ρP (1, c3Perm7⁻¹)) = _
        rw [hCi, mul_one]; change ρ1.character α = (if Equiv.Perm.sign c3Perm7⁻¹ = 1 then 1 else ε) * ρ1.character α
        rw [if_pos hs, one_mul]
      · have hs : Equiv.Perm.sign sw01_7 = -1 := by decide
        rw [if_neg (by rw [hs]; decide)]
        change (LinearMap.trace ℂ V) (ρP (α, 1) * S) = _
        rw [hε, ← hid1, mul_smul_comm, mul_one, map_smul, smul_eq_mul]; rfl
      · have hs : Equiv.Perm.sign (sw01_7 * c3Perm7) = -1 := by decide
        rw [if_neg (by rw [hs]; decide)]
        have he : ((1 : H1), sw01_7 * c3Perm7) = (1, sw01_7) * (1, c3Perm7) := by ext1 <;> simp
        rw [he, map_mul ρP]; change (LinearMap.trace ℂ V) (ρP (α, 1) * (S * C)) = _
        rw [hC1, mul_one, hε, ← hid1, mul_smul_comm, mul_one, map_smul, smul_eq_mul]; rfl
      · have hs : Equiv.Perm.sign (sw01_7 * c3Perm7⁻¹) = -1 := by decide
        rw [if_neg (by rw [hs]; decide)]
        have he : ((1 : H1), sw01_7 * c3Perm7⁻¹) = (1, sw01_7) * (1, c3Perm7⁻¹) := by ext1 <;> simp
        rw [he, map_mul ρP]; change (LinearMap.trace ℂ V) (ρP (α, 1) * (S * ρP (1, c3Perm7⁻¹))) = _
        rw [hCi, mul_one, hε, ← hid1, mul_smul_comm, mul_one, map_smul, smul_eq_mul]; rfl
    rcases hε_cases with rfl | rfl
    · have hfact : d_chi_H H ρ.character A = d_chi_H H1 ρ1.character A1 * A2.permanent := by
        rw [d_chi_H_eq, d_chi_H_eq, h1id]
        have hsum :
            ∑ σ : H, ρ.character σ * permProd A σ.1 =
              (∑ α : H1, ρ1.character α * permProd A1 α.1) * A2.permanent := by
          rw [← Fintype.sum_equiv eP.toEquiv (fun p => ρ.character (eP p) * permProd A (eP p).1)
            (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl),
            Fintype.sum_prod_type, permanent_eq_sum_permProd, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          change ρ.character (eP (α, β)) * permProd A (embed43 α.1 β) = _
          rw [permProd_embed43 A α.1 β, hch_ev α β]
          rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hs | hs
          · rw [hs, if_pos rfl]; ring
          · rw [hs, if_neg (by decide)]; ring
        rw [hsum]; ring
      rw [hfact]
      have hre : (d_chi_H H1 ρ1.character A1 * A2.permanent).re =
          (d_chi_H H1 ρ1.character A1).re * A2.permanent.re := by simp [Complex.mul_re, hd1_im, hA2_pim]
      have hA2_pnn := orderN_permanent_re_nonneg hA2
      rw [hre]
      calc
        (d_chi_H H1 ρ1.character A1).re * A2.permanent.re
            ≤ A1.permanent.re * A2.permanent.re := mul_le_mul_of_nonneg_right hd1_dom hA2_pnn
        _ ≤ A.permanent.re := by rw [← hblk_re]; exact lieb_block_4_3 hA
    · have hfact : d_chi_H H ρ.character A = d_chi_H H1 ρ1.character A1 * A2.det := by
        rw [d_chi_H_eq, d_chi_H_eq, h1id]
        have hsum :
            ∑ σ : H, ρ.character σ * permProd A σ.1 =
              (∑ α : H1, ρ1.character α * permProd A1 α.1) * A2.det := by
          rw [← Fintype.sum_equiv eP.toEquiv (fun p => ρ.character (eP p) * permProd A (eP p).1)
            (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl),
            Fintype.sum_prod_type, ← Matrix.det_transpose A2, Matrix.det_apply, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          change ρ.character (eP (α, β)) * permProd A (embed43 α.1 β) = _
          rw [permProd_embed43 A α.1 β, hch_ev α β]
          have htp : ∏ i : Fin 3, A2ᵀ (β i) i = permProd A2 β := rfl
          rw [htp]
          rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hs | hs
          · rw [hs, if_pos rfl, one_smul, one_mul]; ring
          · rw [hs, if_neg (by decide), Units.smul_def]
            simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_one_mul]
            ring
        rw [hsum]; ring
      have ⟨hdet_im, hdet_nn, hdet_dom⟩ := order3_det_bounds hA2
      rw [hfact]
      have hre : (d_chi_H H1 ρ1.character A1 * A2.det).re =
          (d_chi_H H1 ρ1.character A1).re * A2.det.re := by simp [Complex.mul_re, hd1_im, hdet_im]
      rw [hre]
      calc
        (d_chi_H H1 ρ1.character A1).re * A2.det.re
            ≤ A1.permanent.re * A2.det.re := mul_le_mul_of_nonneg_right hd1_dom hdet_nn
        _ ≤ A1.permanent.re * A2.permanent.re := mul_le_mul_of_nonneg_left hdet_dom hA1_pnn
        _ ≤ A.permanent.re := by rw [← hblk_re]; exact lieb_block_4_3 hA
  · -- Case 2: `C + C * C = -LinearMap.id`
    have hsum0 : 1 + C + C * C = 0 := by
      have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
      rw [add_assoc, hCm1, h1id, add_neg_cancel]
    have hch_tr : ∀ α : H1, ∀ β : Equiv.Perm (Fin 3), Equiv.Perm.sign β = -1 →
        ρ.character (eP (α, β)) = 0 := fun α β hβ => by
      have hconj1 : (1, c3Perm7) * (α, β) * (1, c3Perm7⁻¹) = (α, β * c3Perm7) :=
        Prod.ext (by simp) (by
          change c3Perm7 * β * c3Perm7⁻¹ = β * c3Perm7
          rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hβ (by decide)
          · exact absurd hβ (by decide)
          · exact absurd hβ (by decide)
          · decide
          · decide
          · decide)
      have hconj2 : (1, c3Perm7) * (α, β * c3Perm7) * (1, c3Perm7⁻¹) = (α, β * (c3Perm7 * c3Perm7)) :=
        Prod.ext (by simp) (by
          change c3Perm7 * (β * c3Perm7) * c3Perm7⁻¹ = β * (c3Perm7 * c3Perm7)
          rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hβ (by decide)
          · exact absurd hβ (by decide)
          · exact absurd hβ (by decide)
          · decide
          · decide
          · decide)
      have htr1 : ρP.character (α, β * c3Perm7) = ρP.character (α, β) := by
        change (LinearMap.trace ℂ V) (ρP (α, β * c3Perm7)) = _
        rw [← hconj1, map_mul ρP, map_mul ρP, LinearMap.trace_mul_cycle]
        have hi : ρP (1, c3Perm7⁻¹) * ρP (1, c3Perm7) = 1 := by
          rw [← map_mul ρP, ← map_one ρP]; apply congr_arg ρP; ext1 <;> simp
        rw [hi, one_mul]; rfl
      have htr2 : ρP.character (α, β * (c3Perm7 * c3Perm7)) = ρP.character (α, β) := by
        change (LinearMap.trace ℂ V) (ρP (α, β * (c3Perm7 * c3Perm7))) = _
        rw [← hconj2, map_mul ρP, map_mul ρP, LinearMap.trace_mul_cycle]
        have hi : ρP (1, c3Perm7⁻¹) * ρP (1, c3Perm7) = 1 := by
          rw [← map_mul ρP, ← map_one ρP]; apply congr_arg ρP; ext1 <;> simp
        rw [hi, one_mul, ← htr1]; rfl
      have hlin0 : ρP (α, β) + ρP (α, β * c3Perm7) + ρP (α, β * (c3Perm7 * c3Perm7)) = 0 := by
        have h1 : (α, β * c3Perm7) = (α, β) * (1, c3Perm7) := by ext1 <;> simp
        have h2 : (α, β * (c3Perm7 * c3Perm7)) = (α, β) * (1, c3Perm7) * (1, c3Perm7) := by
          ext1 <;> simp [mul_assoc]
        rw [h1, h2, map_mul ρP, map_mul ρP, map_mul ρP]
        calc
          ρP (α, β) + ρP (α, β) * C + ρP (α, β) * C * C
              = ρP (α, β) * (1 + C + C * C) := by simp only [mul_add, mul_one, mul_assoc]
          _ = ρP (α, β) * 0 := by rw [hsum0]
          _ = 0 := mul_zero _
      have h3tr : (3 : ℂ) * ρ.character (eP (α, β)) = 0 := by
        have htr := congr_arg (LinearMap.trace ℂ V) hlin0
        simp only [map_add, map_zero] at htr
        change ρP.character (α, β) + ρP.character (α, β * c3Perm7) +
          ρP.character (α, β * (c3Perm7 * c3Perm7)) = 0 at htr
        rw [htr1, htr2] at htr
        change (3 : ℂ) * ρP.character (α, β) = 0
        linear_combination htr
      exact (mul_eq_zero.mp h3tr).resolve_left (by norm_num)
    have hch_c3 : ∀ α : H1,
        ρ.character (eP (α, c3Perm7)) = -(1 / 2 : ℂ) * ρ1.character α ∧
        ρ.character (eP (α, c3Perm7⁻¹)) = -(1 / 2 : ℂ) * ρ1.character α := fun α => by
      have hconj : (1, sw01_7) * (α, c3Perm7) * (1, sw01_7⁻¹) = (α, c3Perm7⁻¹) :=
        Prod.ext (by simp) (show sw01_7 * c3Perm7 * sw01_7⁻¹ = c3Perm7⁻¹ by decide)
      have hteq : ρP.character (α, c3Perm7⁻¹) = ρP.character (α, c3Perm7) := by
        change (LinearMap.trace ℂ V) (ρP (α, c3Perm7⁻¹)) = _
        rw [← hconj, map_mul ρP, map_mul ρP, LinearMap.trace_mul_cycle]
        have hi : ρP (1, sw01_7⁻¹) * ρP (1, sw01_7) = 1 := by
          rw [← map_mul ρP, ← map_one ρP]; apply congr_arg ρP; ext1 <;> simp
        rw [hi, one_mul]; rfl
      have hadd : ρP (α, c3Perm7) + ρP (α, c3Perm7⁻¹) = -ρP (α, 1) := by
        have h1 : (α, c3Perm7) = (α, 1) * (1, c3Perm7) := by ext1 <;> simp
        have h2 : (α, c3Perm7⁻¹) = (α, 1) * (1, c3Perm7⁻¹) := by ext1 <;> simp
        rw [h1, h2, map_mul ρP, map_mul ρP, ← mul_add]
        change ρP (α, 1) * (C + ρP (1, c3Perm7⁻¹)) = _
        have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
        rw [← hC_inv, hCm1, h1id, mul_neg, mul_one]
      have htr := congr_arg (LinearMap.trace ℂ V) hadd
      simp only [map_add, map_neg] at htr
      change ρP.character (α, c3Perm7) + ρP.character (α, c3Perm7⁻¹) = -ρ1.character α at htr
      rw [hteq] at htr
      have hv1 : ρP.character (α, c3Perm7) = -(1 / 2 : ℂ) * ρ1.character α := by linear_combination htr / 2
      exact ⟨hv1, hteq.trans hv1⟩
    have hfact : d_chi_H H ρ.character A = d_chi_H H1 ρ1.character A1 * std2Sum7 A2 := by
      rw [d_chi_H_eq, d_chi_H_eq, h1id]
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (∑ α : H1, ρ1.character α * permProd A1 α.1) * std2Sum7 A2 := by
        rw [← Fintype.sum_equiv eP.toEquiv (fun p => ρ.character (eP p) * permProd A (eP p).1)
          (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl),
          Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hs3 : ∀ f : Equiv.Perm (Fin 3) → ℂ,
            (∑ β : Equiv.Perm (Fin 3), f β) =
              f 1 + f c3Perm7 + f c3Perm7⁻¹ +
              f sw01_7 + f (sw01_7 * c3Perm7) + f (sw01_7 * c3Perm7⁻¹) := by
          intro f
          let e6 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
            ⟨![1, c3Perm7, c3Perm7⁻¹, sw01_7, sw01_7 * c3Perm7, sw01_7 * c3Perm7⁻¹],
             fun β => if β = 1 then 0 else if β = c3Perm7 then 1 else if β = c3Perm7⁻¹ then 2
               else if β = sw01_7 then 3 else if β = sw01_7 * c3Perm7 then 4 else 5,
             fun i => by fin_cases i <;> decide,
             fun β => by
               rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
          rw [← Fintype.sum_equiv e6 _ _ (fun _ => rfl), Fin.sum_univ_six]
          change f 1 + f c3Perm7 + f c3Perm7⁻¹ + f sw01_7 + f (sw01_7 * c3Perm7) +
            f (sw01_7 * c3Perm7⁻¹) = _
          rfl
        have heP_p : ∀ β : Equiv.Perm (Fin 3),
            permProd A (eP (α, β)).1 = permProd A1 α.1 * permProd A2 β := fun β =>
          permProd_embed43 A α.1 β
        simp_rw [heP_p]
        rw [hs3]
        rw [hch_tr α sw01_7 (by decide), hch_tr α (sw01_7 * c3Perm7) (by decide),
          hch_tr α (sw01_7 * c3Perm7⁻¹) (by decide), (hch_c3 α).1, (hch_c3 α).2]
        have hα1 : ρ.character (eP (α, 1)) = ρ1.character α := rfl
        have hp1 : permProd A2 1 = A2 0 0 * A2 1 1 * A2 2 2 := by simp [permProd, Fin.prod_univ_three]
        have hpc : permProd A2 c3Perm7 = A2 0 1 * A2 1 2 * A2 2 0 := by
          simp [c3Perm7, permProd, Fin.prod_univ_three]
        have hpci : permProd A2 c3Perm7⁻¹ = A2 0 2 * A2 2 1 * A2 1 0 := by
          have hc0 : c3Perm7⁻¹ 0 = 2 := by decide
          have hc1 : c3Perm7⁻¹ 1 = 0 := by decide
          have hc2 : c3Perm7⁻¹ 2 = 1 := by decide
          rw [permProd, Fin.prod_univ_three, hc0, hc1, hc2]; ring
        rw [hα1, hp1, hpc, hpci]
        simp only [std2Sum7]
        ring
      rw [hsum]; ring
    have ⟨hstd_im, hstd_nn, hstd_dom⟩ := order3_s3_std2_bounds hA2
    rw [hfact]
    have hre : (d_chi_H H1 ρ1.character A1 * std2Sum7 A2).re =
        (d_chi_H H1 ρ1.character A1).re * (std2Sum7 A2).re := by simp [Complex.mul_re, hd1_im, hstd_im]
    rw [hre]
    calc
      (d_chi_H H1 ρ1.character A1).re * (std2Sum7 A2).re
          ≤ A1.permanent.re * (std2Sum7 A2).re := mul_le_mul_of_nonneg_right hd1_dom hstd_nn
      _ ≤ A1.permanent.re * A2.permanent.re := mul_le_mul_of_nonneg_left hstd_dom hA1_pnn
      _ ≤ A.permanent.re := by rw [← hblk_re]; exact lieb_block_4_3 hA

/-- **Subcase 3b:** Index-2 subdirect product `H ≤ H₁ × S₃` with `[H₁ : K₁] = 2`, `N₂ = A₃`. -/
private theorem dominance_of_index2_H1_S3
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (H1 K1 : Subgroup (Equiv.Perm (Fin 4)))
    (hK1_le : K1 ≤ H1)
    (hK1_idx2 : ∀ a ∈ H1, ∀ b ∈ H1, (a * b ∈ K1 ↔ (a ∈ K1 ↔ b ∈ K1)))
    (hne_K1 : ∃ a0 ∈ H1, a0 ∉ K1)
    (hH : ∀ τ, τ ∈ H ↔ ∃ α ∈ H1, ∃ β : Equiv.Perm (Fin 3), embed43 α β = τ ∧
      ((α ∈ K1 ∧ Equiv.Perm.sign β = 1) ∨ (α ∉ K1 ∧ Equiv.Perm.sign β = -1)))
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  have hcH_mem : embed43 1 c3Perm7 ∈ H :=
    (hH _).mpr ⟨1, H1.one_mem, c3Perm7, rfl, Or.inl ⟨K1.one_mem, by decide⟩⟩
  have hciH_mem : embed43 1 c3Perm7⁻¹ ∈ H :=
    (hH _).mpr ⟨1, H1.one_mem, c3Perm7⁻¹, rfl, Or.inl ⟨K1.one_mem, by decide⟩⟩
  let cH : H := ⟨embed43 1 c3Perm7, hcH_mem⟩
  let ciH : H := ⟨embed43 1 c3Perm7⁻¹, hciH_mem⟩
  have hciH_eq : ciH = cH * cH := Subtype.ext (by
    change embed43 1 c3Perm7⁻¹ = embed43 1 c3Perm7 * embed43 1 c3Perm7
    rw [← embed43_mul, one_mul]; congr 1; decide)
  have hcH3 : cH * cH * cH = 1 := Subtype.ext (by
    change embed43 1 c3Perm7 * embed43 1 c3Perm7 * embed43 1 c3Perm7 = 1
    rw [← embed43_mul, ← embed43_mul, one_mul, one_mul, show c3Perm7 * c3Perm7 * c3Perm7 = 1 by decide,
      embed43_one])
  let C : V →ₗ[ℂ] V := ρ cH
  have hC_inv : C * C = ρ ciH := by rw [hciH_eq, map_mul ρ]
  have hC3 : C * C * C = 1 := by rw [← map_mul ρ, ← map_mul ρ, hcH3, map_one ρ]
  have hcomm_C : ∀ g : H, ρ g * (C + C * C) = (C + C * C) * ρ g := fun g => by
    rcases (hH g.1).mp g.2 with ⟨α, hα, β, hgβ, hpair⟩
    rw [hC_inv, mul_add, add_mul, ← map_mul ρ, ← map_mul ρ, ← map_mul ρ, ← map_mul ρ]
    rcases hpair with ⟨_, hs⟩ | ⟨_, hs⟩
    · have hc1 : g * cH = cH * g := Subtype.ext (by
        change g.1 * cH.1 = cH.1 * g.1
        rw [← hgβ]; change embed43 α β * embed43 1 c3Perm7 = embed43 1 c3Perm7 * embed43 α β
        rw [← embed43_mul, ← embed43_mul, mul_one, one_mul]
        congr 1
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · rfl
        · decide
        · exact absurd hs (by decide)
        · exact absurd hs (by decide)
        · exact absurd hs (by decide))
      have hc2 : g * ciH = ciH * g := Subtype.ext (by
        change g.1 * ciH.1 = ciH.1 * g.1
        rw [← hgβ]; change embed43 α β * embed43 1 c3Perm7⁻¹ = embed43 1 c3Perm7⁻¹ * embed43 α β
        rw [← embed43_mul, ← embed43_mul, mul_one, one_mul]
        congr 1
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · decide
        · rfl
        · exact absurd hs (by decide)
        · exact absurd hs (by decide)
        · exact absurd hs (by decide))
      rw [hc1, hc2]
    · have hsw1 : β * c3Perm7 = c3Perm7⁻¹ * β := by
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hs (by decide)
        · exact absurd hs (by decide)
        · exact absurd hs (by decide)
        · decide
        · decide
        · decide
      have hsw2 : β * c3Perm7⁻¹ = c3Perm7 * β := by
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hs (by decide)
        · exact absurd hs (by decide)
        · exact absurd hs (by decide)
        · decide
        · decide
        · decide
      have hc1 : g * cH = ciH * g := Subtype.ext (by
        change g.1 * cH.1 = ciH.1 * g.1
        rw [← hgβ]; change embed43 α β * embed43 1 c3Perm7 = embed43 1 c3Perm7⁻¹ * embed43 α β
        rw [← embed43_mul, ← embed43_mul, mul_one, one_mul, hsw1])
      have hc2 : g * ciH = cH * g := Subtype.ext (by
        change g.1 * ciH.1 = cH.1 * g.1
        rw [← hgβ]; change embed43 α β * embed43 1 c3Perm7⁻¹ = embed43 1 c3Perm7 * embed43 α β
        rw [← embed43_mul, ← embed43_mul, mul_one, one_mul, hsw2])
      rw [hc1, hc2, add_comm]
  let A1 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![4, 5, 6] ![4, 5, 6]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2, 3]
  have hA2 : A2.PosSemidef := hA.submatrix ![4, 5, 6]
  have hposV : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρ
  have hA1_pnn := orderN_permanent_re_nonneg hA1
  have hA1_pim := permanent_im_eq_zero hA1.isHermitian
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hblk_re : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, hA1_pim, hA2_pim]
  let toH : H1 → Fin 3 → H := fun α j =>
    ⟨embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * (c3Elem7 j).1),
      (hH _).mpr ⟨α.1, α.2, _, rfl, by
        by_cases hα : α.1 ∈ K1
        · left; refine ⟨hα, ?_⟩; simp [hα]; exact (c3Elem7 j).2
        · right; refine ⟨hα, ?_⟩
          simp only [if_neg hα, Equiv.Perm.sign_mul]
          have hs0 : Equiv.Perm.sign sw01_7 = -1 := by decide
          have hsj : Equiv.Perm.sign (c3Elem7 j).1 = 1 := (c3Elem7 j).2
          rw [hs0, hsj, mul_one]⟩⟩
  let fromH : H → H1 × Fin 3 := fun g =>
    let h := (hH g.1).mp g.2
    let α : H1 := ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    let β := Classical.choose (Classical.choose_spec h).2
    let β' : Equiv.Perm (Fin 3) := (if α.1 ∈ K1 then 1 else sw01_7) * β
    have hβ'_even : β' ∈ alternatingGroup (Fin 3) := by
      change Equiv.Perm.sign β' = 1
      have hspec := (Classical.choose_spec (Classical.choose_spec h).2).2
      change Equiv.Perm.sign ((if α.1 ∈ K1 then 1 else sw01_7) * β) = 1
      rw [Equiv.Perm.sign_mul]
      rcases hspec with ⟨hαK, hsβ⟩ | ⟨hαnK, hsβ⟩
      · have hmem : α.1 ∈ K1 := hαK
        rw [if_pos hmem, Equiv.Perm.sign_one, one_mul]; exact hsβ
      · have hnmem : α.1 ∉ K1 := hαnK
        rw [if_neg hnmem, show Equiv.Perm.sign sw01_7 = -1 by decide]; exact by
          have : (-1 : ℤˣ) * Equiv.Perm.sign β = 1 := by
            have h : Equiv.Perm.sign β = -1 := hsβ
            rw [h]; decide
          exact this
    (α, c3Idx7 ⟨β', hβ'_even⟩)
  let eB : H1 × Fin 3 ≃ H :=
    { toFun := fun p => toH p.1 p.2
      invFun := fromH
      left_inv := fun ⟨α, j⟩ => by
        dsimp only [fromH]
        have h := (hH (toH α j).1).mp (toH α j).2
        have hinj := embed43_injective (Classical.choose_spec (Classical.choose_spec h).2).1
        apply Prod.ext
        · exact Subtype.ext hinj.1
        · have hmem : (if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2 ∈ alternatingGroup (Fin 3) := by
            change Equiv.Perm.sign ((if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2) = 1
            rw [Equiv.Perm.sign_mul]
            rcases (Classical.choose_spec (Classical.choose_spec h).2).2 with ⟨hαK, hsβ⟩ | ⟨hαnK, hsβ⟩
            · rw [if_pos hαK, Equiv.Perm.sign_one, one_mul]; exact hsβ
            · rw [if_neg hαnK, show Equiv.Perm.sign sw01_7 = -1 by decide, hsβ]; decide
          have heq1 : (⟨(if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2, hmem⟩ : alternatingGroup (Fin 3)) =
              c3Elem7 j := by
            apply Subtype.ext
            change (if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2 = (c3Elem7 j).1
            rw [hinj.2]
            have he1 : (if Classical.choose h ∈ K1 then 1 else sw01_7) =
                (if α.1 ∈ K1 then 1 else sw01_7) := by rw [hinj.1]
            rw [he1]
            by_cases hα : α.1 ∈ K1
            · simp [hα]
            · simp only [if_neg hα, ← mul_assoc]
              rw [show sw01_7 * sw01_7 = 1 by decide, one_mul]
          change c3Idx7 ⟨(if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2, hmem⟩ = j
          rw [heq1, c3Idx7_left]
      right_inv := fun g => by
        dsimp only [fromH, toH]
        let h := (hH g.1).mp g.2
        apply Subtype.ext
        change embed43 (Classical.choose h)
          ((if Classical.choose h ∈ K1 then 1 else sw01_7) *
            (c3Elem7 (c3Idx7 ⟨(if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2, _⟩)).1) = g.1
        rw [c3Idx7_right]
        have hcancel : (if Classical.choose h ∈ K1 then 1 else sw01_7) *
            ((if Classical.choose h ∈ K1 then 1 else sw01_7) *
              Classical.choose (Classical.choose_spec h).2) =
            Classical.choose (Classical.choose_spec h).2 := by
          by_cases hα : Classical.choose h ∈ K1
          · simp [hα]
          · simp only [if_neg hα, ← mul_assoc]
            rw [show sw01_7 * sw01_7 = 1 by decide, one_mul]
        rw [hcancel]
        exact (Classical.choose_spec (Classical.choose_spec h).2).1 }
  have hP_even_odd : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      (∑ j : Fin 3, permProd M (c3Elem7 j).1) = (M.permanent + M.det) / 2 ∧
      (∑ j : Fin 3, permProd M (sw01_7 * (c3Elem7 j).1)) = (M.permanent - M.det) / 2 := fun M => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, permanent_fin_three, Matrix.det_fin_three]
    have hp0 : permProd M (c3Elem7 0).1 = M 0 0 * M 1 1 * M 2 2 := by simp [c3Elem7, permProd, Fin.prod_univ_three]
    have hp1 : permProd M (c3Elem7 1).1 = M 0 1 * M 1 2 * M 2 0 := by simp [c3Elem7, c3Perm7, permProd, Fin.prod_univ_three]
    have hp2 : permProd M (c3Elem7 2).1 = M 0 2 * M 2 1 * M 1 0 := by
      simp [c3Elem7, c3Perm7, permProd, Fin.prod_univ_three]; ring
    have hs0 : permProd M (sw01_7 * (c3Elem7 0).1) = M 0 1 * M 1 0 * M 2 2 := by
      have h0 : (sw01_7 * (c3Elem7 0).1) 0 = 1 := by decide
      have h1 : (sw01_7 * (c3Elem7 0).1) 1 = 0 := by decide
      have h2 : (sw01_7 * (c3Elem7 0).1) 2 = 2 := by decide
      rw [permProd, Fin.prod_univ_three, h0, h1, h2]
    have hs1 : permProd M (sw01_7 * (c3Elem7 1).1) = M 0 0 * M 1 2 * M 2 1 := by
      have h0 : (sw01_7 * (c3Elem7 1).1) 0 = 0 := by decide
      have h1 : (sw01_7 * (c3Elem7 1).1) 1 = 2 := by decide
      have h2 : (sw01_7 * (c3Elem7 1).1) 2 = 1 := by decide
      rw [permProd, Fin.prod_univ_three, h0, h1, h2]
    have hs2 : permProd M (sw01_7 * (c3Elem7 2).1) = M 0 2 * M 1 1 * M 2 0 := by
      have h0 : (sw01_7 * (c3Elem7 2).1) 0 = 2 := by decide
      have h1 : (sw01_7 * (c3Elem7 2).1) 1 = 1 := by decide
      have h2 : (sw01_7 * (c3Elem7 2).1) 2 = 0 := by decide
      rw [permProd, Fin.prod_univ_three, h0, h1, h2]
    rw [hp0, hp1, hp2, hs0, hs1, hs2]
    constructor <;> ring
  rcases s3_conj_sum_cases ρ C hC3 hcomm_C with hC1 | hCm1
  · -- Case 1: `C = 1`
    let φ : H1 →* H :=
      { toFun := fun α => toH α 0
        map_one' := Subtype.ext (by simp [toH, K1.one_mem, c3Elem7, embed43_one])
        map_mul' := fun a b => Subtype.ext (by
          change embed43 (a.1 * b.1) ((if a.1 * b.1 ∈ K1 then 1 else sw01_7) * 1) =
            embed43 a.1 ((if a.1 ∈ K1 then 1 else sw01_7) * 1) *
            embed43 b.1 ((if b.1 ∈ K1 then 1 else sw01_7) * 1)
          rw [← embed43_mul, mul_one, mul_one, mul_one]
          congr 1
          have hb := hK1_idx2 a.1 a.2 b.1 b.2
          by_cases ha : a.1 ∈ K1 <;> by_cases hbp : b.1 ∈ K1
          · simp [ha, hbp, hb.mpr (iff_of_true ha hbp)]
          · simp [ha, hbp, mt hb.mp (by simp [ha, hbp])]
          · simp [ha, hbp, mt hb.mp (by simp [ha, hbp])]
          · simp [ha, hbp, hb.mpr (iff_of_false ha hbp), show sw01_7 * sw01_7 = 1 by decide]) }
    let ρ1 : Representation ℂ H1 V := ρ.comp φ
    let sgnK1 : H1 →* ℂ :=
      { toFun := fun α => if α.1 ∈ K1 then 1 else -1
        map_one' := by simp [K1.one_mem]
        map_mul' := fun a b => by
          have hb := hK1_idx2 a.1 a.2 b.1 b.2
          by_cases ha : a.1 ∈ K1 <;> by_cases hbp : b.1 ∈ K1
          · simp [ha, hbp, hb.mpr (iff_of_true ha hbp)]
          · simp [ha, hbp, mt hb.mp (by simp [ha, hbp])]
          · simp [ha, hbp, mt hb.mp (by simp [ha, hbp])]
          · simp [ha, hbp, hb.mpr (iff_of_false ha hbp)] }
    let ρ1tw : Representation ℂ H1 V :=
      { toFun := fun α => sgnK1 α • ρ1 α
        map_one' := by
          apply LinearMap.ext; intro v
          change (sgnK1 1 • ρ1 1) v = v
          rw [map_one sgnK1, map_one ρ1, one_smul]; rfl
        map_mul' := fun a b => by
          apply LinearMap.ext; intro v
          change (sgnK1 (a * b) • ρ1 (a * b)) v = ((sgnK1 a • ρ1 a) * (sgnK1 b • ρ1 b)) v
          rw [map_mul sgnK1, map_mul ρ1, smul_mul_smul_comm, mul_smul] }
    have htw_char : ∀ α : H1, ρ1tw.character α = sgnK1 α * ρ1.character α := fun α => by
      simp [Representation.character, ρ1tw, map_smul, smul_eq_mul]
    have hρ_toH : ∀ α : H1, ∀ j : Fin 3, ρ (toH α j) = ρ1 α := fun α j => by
      have hmul : toH α j = φ α * (if j = 0 then 1 else if j = 1 then cH else cH * cH) := by
        apply Subtype.ext
        fin_cases j
        · exact (mul_one (φ α).1).symm
        · change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * c3Perm7) =
            embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * 1) * embed43 1 c3Perm7
          rw [← embed43_mul, mul_one, mul_one]
        · change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * (c3Perm7 * c3Perm7)) =
            embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * 1) * (embed43 1 c3Perm7 * embed43 1 c3Perm7)
          rw [← embed43_mul, ← embed43_mul, mul_one, mul_one, mul_one]
      rw [hmul, map_mul ρ]
      fin_cases j <;> dsimp
      · change ρ (φ α) * ρ 1 = ρ1 α; rw [map_one ρ, mul_one]; rfl
      · change ρ (φ α) * C = ρ1 α; rw [hC1, mul_one]; rfl
      · rw [map_mul ρ]; change ρ (φ α) * (C * C) = ρ1 α; rw [hC1, mul_one, mul_one]; rfl
    have h1_1 : ρ.character 1 = ρ1.character 1 := by simp [ρ1, Representation.character]
    have h1_tw : ρ.character 1 = ρ1tw.character 1 := by rw [htw_char 1, map_one, one_mul, h1_1]
    have hfact : d_chi_H H ρ.character A =
        (1 / 2 : ℂ) * (d_chi_H H1 ρ1.character A1 * A2.permanent) +
        (1 / 2 : ℂ) * (d_chi_H H1 ρ1tw.character A1 * A2.det) := by
      rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, ← h1_1, ← h1_tw]
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (1 / 2 : ℂ) * ((∑ α : H1, ρ1.character α * permProd A1 α.1) * A2.permanent) +
            (1 / 2 : ℂ) * ((∑ α : H1, ρ1tw.character α * permProd A1 α.1) * A2.det) := by
        rw [← Fintype.sum_equiv eB (fun p => ρ.character (eB p) * permProd A (eB p).1)
          (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl), Fintype.sum_prod_type]
        have hstep : ∀ α : H1,
            (∑ j : Fin 3, ρ.character (eB (α, j)) * permProd A (eB (α, j)).1) =
              (1 / 2 : ℂ) * (ρ1.character α * permProd A1 α.1 * A2.permanent) +
              (1 / 2 : ℂ) * (ρ1tw.character α * permProd A1 α.1 * A2.det) := fun α => by
          have hce : ∀ j : Fin 3, ρ.character (eB (α, j)) = ρ1.character α := fun j => by
            change (LinearMap.trace ℂ V) (ρ (toH α j)) = _; rw [hρ_toH α j]; rfl
          simp_rw [hce]
          change (∑ j : Fin 3, ρ1.character α * permProd A (embed43 α.1 _)) = _
          simp_rw [permProd_embed43, ← Finset.mul_sum]
          rw [htw_char α]
          by_cases hα : α.1 ∈ K1
          · simp only [if_pos hα, one_mul, sgnK1, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [(hP_even_odd A2).1]; ring
          · simp only [if_neg hα, sgnK1, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [(hP_even_odd A2).2]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hsum]; ring
    have ⟨hd1_nn, hd1_dom⟩ := order4_any_rep_bounds_univ H1 ρ1 hposV hA1
    have hd1_im := d_chi_H_im_eq_zero ρ1 hA1.isHermitian
    have ⟨hdtw_nn, hdtw_dom⟩ := order4_any_rep_bounds_univ H1 ρ1tw hposV hA1
    have hdtw_im := d_chi_H_im_eq_zero ρ1tw hA1.isHermitian
    have hA2_pnn := orderN_permanent_re_nonneg hA2
    have ⟨hdet_im, hdet_nn, hdet_dom⟩ := order3_det_bounds hA2
    rw [hfact]
    have hre : ((1 / 2 : ℂ) * (d_chi_H H1 ρ1.character A1 * A2.permanent) +
        (1 / 2 : ℂ) * (d_chi_H H1 ρ1tw.character A1 * A2.det)).re =
        ((d_chi_H H1 ρ1.character A1).re * A2.permanent.re +
         (d_chi_H H1 ρ1tw.character A1).re * A2.det.re) / 2 := by
      simp [Complex.add_re, Complex.mul_re, hd1_im, hA2_pim, hdtw_im, hdet_im]; ring
    rw [hre]
    have hm1 : (d_chi_H H1 ρ1.character A1).re * A2.permanent.re ≤ A1.permanent.re * A2.permanent.re :=
      mul_le_mul_of_nonneg_right hd1_dom hA2_pnn
    have hm2 : (d_chi_H H1 ρ1tw.character A1).re * A2.det.re ≤ A1.permanent.re * A2.permanent.re :=
      mul_le_mul hdtw_dom hdet_dom hdet_nn hA1_pnn
    linarith [lieb_block_4_3 hA]
  · -- Case 2: `C + C * C = -LinearMap.id`
    have hsum0 : 1 + C + C * C = 0 := by
      have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
      rw [add_assoc, hCm1, h1id, add_neg_cancel]
    have hch_odd : ∀ α : H1, α.1 ∉ K1 → ∀ j : Fin 3, ρ.character (toH α j) = 0 := fun α hα j => by
      have hc0 : toH α 1 = cH * toH α 0 * cH⁻¹ := Subtype.ext (by
        simp only [toH, hα, ite_false, c3Elem7, Subgroup.coe_mul, Subgroup.coe_inv, cH]
        rw [embed43_inv, inv_one, ← embed43_mul, ← embed43_mul, one_mul, mul_one]
        congr 1; decide)
      have hc1 : toH α 2 = cH * toH α 1 * cH⁻¹ := Subtype.ext (by
        simp only [toH, hα, ite_false, c3Elem7, Subgroup.coe_mul, Subgroup.coe_inv, cH]
        rw [embed43_inv, inv_one, ← embed43_mul, ← embed43_mul, one_mul, mul_one]
        congr 1; decide)
      have htr1 : ρ.character (toH α 1) = ρ.character (toH α 0) := by
        rw [hc0]; change (LinearMap.trace ℂ V) (ρ (cH * toH α 0 * cH⁻¹)) = _
        rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_cycle, ← map_mul ρ, inv_mul_cancel, map_one ρ, one_mul]; rfl
      have htr2 : ρ.character (toH α 2) = ρ.character (toH α 0) := by
        rw [hc1]; change (LinearMap.trace ℂ V) (ρ (cH * toH α 1 * cH⁻¹)) = _
        rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_cycle, ← map_mul ρ, inv_mul_cancel, map_one ρ, one_mul, ← htr1]; rfl
      have hmul1 : toH α 1 = toH α 0 * cH := Subtype.ext (by
        change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * c3Perm7) =
          embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * 1) * embed43 1 c3Perm7
        rw [← embed43_mul, mul_one, mul_one])
      have hmul2 : toH α 2 = toH α 0 * cH * cH := Subtype.ext (by
        change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * (c3Perm7 * c3Perm7)) =
          embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * 1) * embed43 1 c3Perm7 * embed43 1 c3Perm7
        rw [← embed43_mul, ← embed43_mul, mul_one, mul_one, mul_one, mul_assoc])
      have hlin0 : ρ (toH α 0) + ρ (toH α 1) + ρ (toH α 2) = 0 := by
        rw [hmul1, hmul2, map_mul ρ, map_mul ρ, map_mul ρ]
        calc
          ρ (toH α 0) + ρ (toH α 0) * C + ρ (toH α 0) * C * C
              = ρ (toH α 0) * (1 + C + C * C) := by simp only [mul_add, mul_one, mul_assoc]
          _ = ρ (toH α 0) * 0 := by rw [hsum0]
          _ = 0 := mul_zero _
      have h3tr : (3 : ℂ) * ρ.character (toH α 0) = 0 := by
        have htr := congr_arg (LinearMap.trace ℂ V) hlin0
        simp only [map_add, map_zero] at htr
        change ρ.character (toH α 0) + ρ.character (toH α 1) + ρ.character (toH α 2) = 0 at htr
        rw [htr1, htr2] at htr
        linear_combination htr
      have h0 : ρ.character (toH α 0) = 0 := (mul_eq_zero.mp h3tr).resolve_left (by norm_num)
      fin_cases j
      · exact h0
      · exact htr1.trans h0
      · exact htr2.trans h0
    let Pω : V →ₗ[ℂ] V := (1 / 3 : ℂ) • (1 + (omegaA4 ^ 2) • C + omegaA4 • (C * C))
    let Pωb : V →ₗ[ℂ] V := (1 / 3 : ℂ) • (1 + omegaA4 • C + (omegaA4 ^ 2) • (C * C))
    have hP_add : Pω + Pωb = 1 := by
      have hom : omegaA4 + omegaA4 ^ 2 = -1 := by linear_combination omegaA4_cyclotomic
      calc
        Pω + Pωb = (1 / 3 : ℂ) • ((2 : ℂ) • (1 : V →ₗ[ℂ] V) + (omegaA4 + omegaA4 ^ 2) • (C + C * C)) := by
            simp only [Pω, Pωb]; module
        _ = (1 / 3 : ℂ) • ((2 : ℂ) • 1 + (-1 : ℂ) • (-LinearMap.id)) := by rw [hom, hCm1]
        _ = (1 / 3 : ℂ) • ((3 : ℂ) • (1 : V →ₗ[ℂ] V)) := by
            have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl; rw [h1id]; module
        _ = 1 := by rw [smul_smul]; norm_num
    have hC_Pω : C * Pω = omegaA4 • Pω := by
      have hC3' : C * (C * C) = 1 := by rw [← mul_assoc, hC3]
      have h3 : omegaA4 * omegaA4 ^ 2 = 1 := by linear_combination omegaA4_cube
      have h2 : omegaA4 * omegaA4 = omegaA4 ^ 2 := (pow_two _).symm
      calc
        C * Pω = (1 / 3 : ℂ) • (C + (omegaA4 ^ 2) • (C * C) + omegaA4 • 1) := by
          simp only [Pω, mul_smul_comm, mul_add, mul_one, hC3']
        _ = (1 / 3 : ℂ) • (omegaA4 • (1 + (omegaA4 ^ 2) • C + omegaA4 • (C * C))) := by
          apply congr_arg ((1 / 3 : ℂ) • ·)
          rw [smul_add, smul_add, smul_smul, smul_smul, h3, one_smul, h2]; abel
        _ = omegaA4 • Pω := by simp only [Pω, smul_comm (1 / 3 : ℂ) omegaA4]
    have hC_Pωb : C * Pωb = (omegaA4 ^ 2) • Pωb := by
      have hC3' : C * (C * C) = 1 := by rw [← mul_assoc, hC3]
      have h3 : omegaA4 ^ 2 * omegaA4 = 1 := by linear_combination omegaA4_cube
      have h4 : omegaA4 ^ 2 * omegaA4 ^ 2 = omegaA4 := by
        calc omegaA4 ^ 2 * omegaA4 ^ 2 = omegaA4 ^ 3 * omegaA4 := by ring
          _ = 1 * omegaA4 := by rw [omegaA4_cube]
          _ = omegaA4 := one_mul _
      calc
        C * Pωb = (1 / 3 : ℂ) • (C + omegaA4 • (C * C) + (omegaA4 ^ 2) • 1) := by
          simp only [Pωb, mul_smul_comm, mul_add, mul_one, hC3']
        _ = (1 / 3 : ℂ) • ((omegaA4 ^ 2) • (1 + omegaA4 • C + (omegaA4 ^ 2) • (C * C))) := by
          apply congr_arg ((1 / 3 : ℂ) • ·)
          rw [smul_add, smul_add, smul_smul, smul_smul, h3, one_smul, h4]; abel
        _ = (omegaA4 ^ 2) • Pωb := by simp only [Pωb, smul_comm (1 / 3 : ℂ) (omegaA4 ^ 2)]
    have hPω_idem : Pω * Pω = Pω := by
      have hC2_Pω : (C * C) * Pω = (omegaA4 ^ 2) • Pω := by
        rw [mul_assoc, hC_Pω, mul_smul_comm, hC_Pω, smul_smul, ← pow_two]
      have h3a : omegaA4 ^ 2 * omegaA4 = 1 := by linear_combination omegaA4_cube
      have h3b : omegaA4 * omegaA4 ^ 2 = 1 := by linear_combination omegaA4_cube
      calc
        Pω * Pω = (1 / 3 : ℂ) • (1 * Pω + (omegaA4 ^ 2) • (C * Pω) + omegaA4 • ((C * C) * Pω)) := by
          simp only [Pω, smul_mul_assoc, add_mul]
        _ = (1 / 3 : ℂ) • ((3 : ℂ) • Pω) := by
          apply congr_arg ((1 / 3 : ℂ) • ·)
          have ht1 : (omegaA4 ^ 2) • (C * Pω) = Pω := by rw [hC_Pω, smul_smul, h3a, one_smul]
          have ht2 : omegaA4 • ((C * C) * Pω) = Pω := by rw [hC2_Pω, smul_smul, h3b, one_smul]
          rw [one_mul, ht1, ht2]; module
        _ = Pω := by rw [smul_smul]; norm_num
    have hPω_Pωb : Pω * Pωb = 0 := by
      have h4 : omegaA4 ^ 2 * omegaA4 ^ 2 = omegaA4 := by
        calc omegaA4 ^ 2 * omegaA4 ^ 2 = omegaA4 ^ 3 * omegaA4 := by ring
          _ = omegaA4 := by rw [omegaA4_cube, one_mul]
      have hC2_Pωb : (C * C) * Pωb = omegaA4 • Pωb := by
        rw [mul_assoc, hC_Pωb, mul_smul_comm, hC_Pωb, smul_smul, h4]
      have hom : 1 + omegaA4 + omegaA4 ^ 2 = 0 := by linear_combination omegaA4_cyclotomic
      calc
        Pω * Pωb = (1 / 3 : ℂ) • (1 * Pωb + (omegaA4 ^ 2) • (C * Pωb) + omegaA4 • ((C * C) * Pωb)) := by
          simp only [Pω, smul_mul_assoc, add_mul]
        _ = (1 / 3 : ℂ) • ((1 + omegaA4 + omegaA4 ^ 2) • Pωb) := by
          apply congr_arg ((1 / 3 : ℂ) • ·)
          have ht1 : (omegaA4 ^ 2) • (C * Pωb) = omegaA4 • Pωb := by rw [hC_Pωb, smul_smul, h4]
          have ht2 : omegaA4 • ((C * C) * Pωb) = (omegaA4 ^ 2) • Pωb := by
            rw [hC2_Pωb, smul_smul, ← pow_two]
          rw [one_mul, ht1, ht2]; module
        _ = 0 := by rw [hom, zero_smul, smul_zero]
    have hPωb_Pω : Pωb * Pω = 0 := by
      calc
        Pωb * Pω = (1 - Pω) * Pω := by rw [eq_sub_of_add_eq' hP_add]
        _ = Pω - Pω * Pω := by rw [sub_mul, one_mul]
        _ = 0 := by rw [hPω_idem, sub_self]
    have hPωb_idem : Pωb * Pωb = Pωb := by
      calc
        Pωb * Pωb = (1 - Pω) * Pωb := by rw [eq_sub_of_add_eq' hP_add]
        _ = Pωb - Pω * Pωb := by rw [sub_mul, one_mul]
        _ = Pωb := by rw [hPω_Pωb, sub_zero]
    let W1 : Submodule ℂ V := LinearMap.range Pω
    let W2 : Submodule ℂ V := LinearMap.range Pωb
    have hcompl : IsCompl W1 W2 := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor
      · rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
        rcases hv1 with ⟨x, rfl⟩
        rcases hv2 with ⟨y, hy⟩
        have h1 : Pωb (Pω x) = 0 := congr_arg (fun f : V →ₗ[ℂ] V => f x) hPωb_Pω
        have h2 : Pωb (Pωb y) = Pωb y := congr_arg (fun f : V →ₗ[ℂ] V => f y) hPωb_idem
        rw [← hy, h2] at h1
        change Pω x = 0; exact hy.symm.trans h1
      · rw [eq_top_iff]; intro v _
        exact Submodule.mem_sup.mpr ⟨Pω v, ⟨v, rfl⟩, Pωb v, ⟨v, rfl⟩,
          congr_arg (fun f : V →ₗ[ℂ] V => f v) hP_add⟩
    let inclK : K1 →* H :=
      { toFun := fun α => ⟨embed43 α.1 1, (hH _).mpr ⟨α.1, hK1_le α.2, 1, rfl, Or.inl ⟨α.2, by decide⟩⟩⟩
        map_one' := Subtype.ext embed43_one
        map_mul' := fun a b => Subtype.ext (by
          change embed43 (a.1 * b.1) 1 = embed43 a.1 1 * embed43 b.1 1
          rw [← embed43_mul, one_mul]) }
    have hcomm_K : ∀ α : K1, ρ (inclK α) * C = C * ρ (inclK α) := fun α => by
      rw [← map_mul ρ, ← map_mul ρ]; apply congr_arg ρ; apply Subtype.ext
      change embed43 α.1 1 * embed43 1 c3Perm7 = embed43 1 c3Perm7 * embed43 α.1 1
      rw [← embed43_mul, ← embed43_mul, mul_one, one_mul, mul_one, one_mul]
    have hcomm_Pω : ∀ α : K1, ρ (inclK α) * Pω = Pω * ρ (inclK α) := fun α => by
      have hc2 : ρ (inclK α) * (C * C) = (C * C) * ρ (inclK α) := by
        rw [← mul_assoc, hcomm_K α, mul_assoc, hcomm_K α, ← mul_assoc]
      simp only [Pω, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hcomm_K α, hc2]
    have hcomm_Pωb : ∀ α : K1, ρ (inclK α) * Pωb = Pωb * ρ (inclK α) := fun α => by
      have h1 : Pωb = 1 - Pω := eq_sub_of_add_eq' hP_add
      rw [h1, mul_sub, sub_mul, mul_one, one_mul, hcomm_Pω α]
    have hW1_inv : ∀ α : K1, ∀ v ∈ W1, ρ (inclK α) v ∈ W1 := by
      rintro α _ ⟨x, rfl⟩
      refine ⟨ρ (inclK α) x, ?_⟩
      exact congr_arg (fun f : V →ₗ[ℂ] V => f x) (hcomm_Pω α).symm
    have hW2_inv : ∀ α : K1, ∀ v ∈ W2, ρ (inclK α) v ∈ W2 := by
      rintro α _ ⟨x, rfl⟩
      refine ⟨ρ (inclK α) x, ?_⟩
      exact congr_arg (fun f : V →ₗ[ℂ] V => f x) (hcomm_Pωb α).symm
    let ρK1 : Representation ℂ K1 W1 := Representation.subrepresentation (ρ.comp inclK) W1 hW1_inv
    let ρK2 : Representation ℂ K1 W2 := Representation.subrepresentation (ρ.comp inclK) W2 hW2_inv
    have htr_swap : (LinearMap.trace ℂ V) Pω = (LinearMap.trace ℂ V) Pωb := by
      obtain ⟨a0, ha0H1, ha0nK1⟩ := hne_K1
      let S0_mem : embed43 a0 sw01_7 ∈ H :=
        (hH _).mpr ⟨a0, ha0H1, sw01_7, rfl, Or.inr ⟨ha0nK1, by decide⟩⟩
      let g0 : H := ⟨embed43 a0 sw01_7, S0_mem⟩
      let S0 : V →ₗ[ℂ] V := ρ g0
      let S0i : V →ₗ[ℂ] V := ρ g0⁻¹
      have hS0_inv : S0 * S0i = 1 := by rw [← map_mul ρ, mul_inv_cancel, map_one ρ]
      have hS0C : S0 * C = (C * C) * S0 := by
        rw [hC_inv, ← map_mul ρ, ← map_mul ρ]; apply congr_arg ρ; apply Subtype.ext
        change embed43 a0 sw01_7 * embed43 1 c3Perm7 = embed43 1 c3Perm7⁻¹ * embed43 a0 sw01_7
        rw [← embed43_mul, ← embed43_mul, mul_one, one_mul]; congr 1; decide
      have hS0C2 : S0 * (C * C) = C * S0 := by
        calc
          S0 * (C * C) = (S0 * C) * C := (mul_assoc _ _ _).symm
          _ = ((C * C) * S0) * C := by rw [hS0C]
          _ = (C * C) * (S0 * C) := mul_assoc _ _ _
          _ = (C * C) * ((C * C) * S0) := by rw [hS0C]
          _ = ((C * C * C) * C) * S0 := by simp only [mul_assoc]
          _ = C * S0 := by rw [hC3, one_mul]
      have hS0P : S0 * Pω = Pωb * S0 := by
        simp only [Pω, Pωb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hS0C, hS0C2]
        abel
      have hS0iS0 : S0i * S0 = 1 := by rw [← map_mul ρ, inv_mul_cancel, map_one ρ]
      calc
        (LinearMap.trace ℂ V) Pω = (LinearMap.trace ℂ V) ((S0i * S0) * Pω) := by rw [hS0iS0, one_mul]
        _ = (LinearMap.trace ℂ V) (S0i * (S0 * Pω)) := by rw [mul_assoc]
        _ = (LinearMap.trace ℂ V) ((S0 * Pω) * S0i) := by
          change (LinearMap.trace ℂ V) (S0i ∘ₗ (S0 * Pω)) = (LinearMap.trace ℂ V) ((S0 * Pω) ∘ₗ S0i)
          exact (LinearMap.trace_comp_comm' S0i (S0 * Pω)).symm
        _ = (LinearMap.trace ℂ V) ((Pωb * S0) * S0i) := by rw [hS0P]
        _ = (LinearMap.trace ℂ V) (Pωb * (S0 * S0i)) := by rw [mul_assoc]
        _ = (LinearMap.trace ℂ V) Pωb := by rw [hS0_inv, mul_one]
    -- Compute traces on `W1 × W2 ≃ₗ[ℂ] V` via `b12`
    let eW := Submodule.prodEquivOfIsCompl W1 W2 hcompl
    let d1 := Module.finrank ℂ W1
    let d2 := Module.finrank ℂ W2
    let b1 := Module.finBasis ℂ W1
    let b2 := Module.finBasis ℂ W2
    let b12 : Module.Basis (Fin d1 ⊕ Fin d2) ℂ V :=
      (Module.Basis.prod b1 b2).map eW
    have hPω_on1 : ∀ w : W1, Pω w.1 = w.1 := fun ⟨w, hw⟩ => by
      rcases hw with ⟨x, rfl⟩
      exact congr_arg (fun f : V →ₗ[ℂ] V => f x) hPω_idem
    have hPω_on2 : ∀ w : W2, Pω w.1 = 0 := fun ⟨w, hw⟩ => by
      rcases hw with ⟨y, rfl⟩
      exact congr_arg (fun f : V →ₗ[ℂ] V => f y) hPω_Pωb
    have hPωb_on1 : ∀ w : W1, Pωb w.1 = 0 := fun ⟨w, hw⟩ => by
      rcases hw with ⟨x, rfl⟩
      exact congr_arg (fun f : V →ₗ[ℂ] V => f x) hPωb_Pω
    have hPωb_on2 : ∀ w : W2, Pωb w.1 = w.1 := fun ⟨w, hw⟩ => by
      rcases hw with ⟨y, rfl⟩
      exact congr_arg (fun f : V →ₗ[ℂ] V => f y) hPωb_idem
    have htr_Pω_split : ∀ (f : V →ₗ[ℂ] V) (hf1 : ∀ v ∈ W1, f v ∈ W1),
        (LinearMap.trace ℂ V) (f * Pω) = (LinearMap.trace ℂ W1) (f.restrict hf1) := fun f hf1 => by
      rw [LinearMap.trace_eq_matrix_trace ℂ b12, LinearMap.trace_eq_matrix_trace ℂ b1]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
      have hL : ∀ i : Fin d1,
          b12.repr ((f * Pω) (b12 (Sum.inl i))) (Sum.inl i) =
            b1.repr ((f.restrict hf1) (b1 i)) i := fun i => by
        have hb : b12 (Sum.inl i) = (b1 i).1 := by simp [b12, eW]
        rw [hb, Module.End.mul_apply, hPω_on1 (b1 i)]
        have hew : f (b1 i).1 = eW ((f.restrict hf1) (b1 i), 0) := by
          simp [eW, LinearMap.restrict_apply]
        rw [hew, show b12 = (b1.prod b2).map eW from rfl, Module.Basis.map_repr]
        simp [Module.Basis.prod_repr_inl]
      have hR : ∀ j : Fin d2,
          b12.repr ((f * Pω) (b12 (Sum.inr j))) (Sum.inr j) = 0 := fun j => by
        have hb : b12 (Sum.inr j) = (b2 j).1 := by simp [b12, eW]
        rw [hb, Module.End.mul_apply, hPω_on2 (b2 j), map_zero, map_zero, Finsupp.zero_apply]
      simp_rw [hL, hR, Finset.sum_const_zero, add_zero]; rfl
    have htr_Pωb_split : ∀ (f : V →ₗ[ℂ] V) (hf2 : ∀ v ∈ W2, f v ∈ W2),
        (LinearMap.trace ℂ V) (f * Pωb) = (LinearMap.trace ℂ W2) (f.restrict hf2) := fun f hf2 => by
      rw [LinearMap.trace_eq_matrix_trace ℂ b12, LinearMap.trace_eq_matrix_trace ℂ b2]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
      have hL : ∀ i : Fin d1,
          b12.repr ((f * Pωb) (b12 (Sum.inl i))) (Sum.inl i) = 0 := fun i => by
        have hb : b12 (Sum.inl i) = (b1 i).1 := by simp [b12, eW]
        rw [hb, Module.End.mul_apply, hPωb_on1 (b1 i), map_zero, map_zero, Finsupp.zero_apply]
      have hR : ∀ j : Fin d2,
          b12.repr ((f * Pωb) (b12 (Sum.inr j))) (Sum.inr j) =
            b2.repr ((f.restrict hf2) (b2 j)) j := fun j => by
        have hb : b12 (Sum.inr j) = (b2 j).1 := by simp [b12, eW]
        rw [hb, Module.End.mul_apply, hPωb_on2 (b2 j)]
        have hew : f (b2 j).1 = eW (0, (f.restrict hf2) (b2 j)) := by
          simp [eW, LinearMap.restrict_apply]
        rw [hew, show b12 = (b1.prod b2).map eW from rfl, Module.Basis.map_repr]
        simp [Module.Basis.prod_repr_inr]
      simp_rw [hL, hR, Finset.sum_const_zero, zero_add]; rfl
    have hd1_eq_tr : (d1 : ℂ) = (LinearMap.trace ℂ V) Pω := by
      have hid := htr_Pω_split (1 : V →ₗ[ℂ] V) (fun v hv => hv)
      rw [one_mul] at hid
      rw [hid, show (1 : V →ₗ[ℂ] V).restrict (fun v hv => hv) = 1 from rfl]; simp [d1]
    have hd2_eq_tr : (d2 : ℂ) = (LinearMap.trace ℂ V) Pωb := by
      have hid := htr_Pωb_split (1 : V →ₗ[ℂ] V) (fun v hv => hv)
      rw [one_mul] at hid
      rw [hid, show (1 : V →ₗ[ℂ] V).restrict (fun v hv => hv) = 1 from rfl]; simp [d2]
    have hd1_d2 : d1 = d2 := by
      have hc : (d1 : ℂ) = (d2 : ℂ) := hd1_eq_tr.trans (htr_swap.trans hd2_eq_tr.symm)
      exact Nat.cast_injective hc
    have hsum_dim : d1 + d2 = Module.finrank ℂ V := by
      have hadd := map_add (LinearMap.trace ℂ V) Pω Pωb
      rw [hP_add, ← hd1_eq_tr, ← hd2_eq_tr] at hadd
      have hid : (LinearMap.trace ℂ V) (1 : V →ₗ[ℂ] V) = (Module.finrank ℂ V : ℂ) := by simp
      rw [hid] at hadd
      exact Nat.cast_injective (by push_cast; exact hadd.symm)
    have hd1_pos : 0 < d1 := by omega
    have hd2_pos : 0 < d2 := by omega
    have hV_two_d1 : (Module.finrank ℂ V : ℂ) = 2 * (d1 : ℂ) := by
      rw [← hsum_dim, ← hd1_d2]; push_cast; ring
    have hV_two_d2 : (Module.finrank ℂ V : ℂ) = 2 * (d2 : ℂ) := by
      rw [← hsum_dim, ← hd1_d2]; push_cast; ring
    have hρK1_char : ∀ α : K1, ρK1.character α = (LinearMap.trace ℂ V) (ρ (inclK α) * Pω) := fun α => by
      change (LinearMap.trace ℂ W1) ((ρ (inclK α)).restrict (hW1_inv α)) = _
      exact (htr_Pω_split (ρ (inclK α)) (hW1_inv α)).symm
    have hρK2_char : ∀ α : K1, ρK2.character α = (LinearMap.trace ℂ V) (ρ (inclK α) * Pωb) := fun α => by
      change (LinearMap.trace ℂ W2) ((ρ (inclK α)).restrict (hW2_inv α)) = _
      exact (htr_Pωb_split (ρ (inclK α)) (hW2_inv α)).symm
    have hC2_Pω : (C * C) * Pω = (omegaA4 ^ 2) • Pω := by
      rw [mul_assoc, hC_Pω, mul_smul_comm, hC_Pω, smul_smul, ← pow_two]
    have hC2_Pωb : (C * C) * Pωb = omegaA4 • Pωb := by
      rw [mul_assoc, hC_Pωb, mul_smul_comm, hC_Pωb, smul_smul]
      have h4 : omegaA4 ^ 2 * omegaA4 ^ 2 = omegaA4 := by
        calc omegaA4 ^ 2 * omegaA4 ^ 2 = omegaA4 ^ 3 * omegaA4 := by ring
          _ = omegaA4 := by rw [omegaA4_cube, one_mul]
      rw [h4]
    have hch_even : ∀ α : K1, ∀ j : Fin 3,
        ρ.character (toH ⟨α.1, hK1_le α.2⟩ j) =
          (c3CharHom7 1) (c3Elem7 j) * ρK1.character α +
          (c3CharHom7 2) (c3Elem7 j) * ρK2.character α := fun α j => by
      have hmul : toH ⟨α.1, hK1_le α.2⟩ j = inclK α * (if j = 0 then 1 else if j = 1 then cH else cH * cH) := by
        apply Subtype.ext
        fin_cases j
        · change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * 1) = embed43 α.1 1 * 1
          simp [α.2]
        · change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * c3Perm7) =
            embed43 α.1 1 * embed43 1 c3Perm7
          simp only [α.2, ite_true, one_mul]
          rw [← embed43_mul, mul_one, one_mul]
        · change embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * (c3Perm7 * c3Perm7)) =
            embed43 α.1 1 * (embed43 1 c3Perm7 * embed43 1 c3Perm7)
          simp only [α.2, ite_true, one_mul]
          rw [← embed43_mul, ← embed43_mul, mul_one, mul_one, one_mul]
      have hsp : ρ (toH ⟨α.1, hK1_le α.2⟩ j) =
          ρ (toH ⟨α.1, hK1_le α.2⟩ j) * Pω + ρ (toH ⟨α.1, hK1_le α.2⟩ j) * Pωb := by
        rw [← mul_add, hP_add, mul_one]
      change (LinearMap.trace ℂ V) (ρ (toH ⟨α.1, hK1_le α.2⟩ j)) = _
      rw [hsp, map_add, hmul, map_mul ρ]
      fin_cases j <;> dsimp
      · have hc01 : (c3CharHom7 1) (c3Elem7 0) = 1 := by simp [c3CharHom7, c3Idx7_left]
        have hc02 : (c3CharHom7 2) (c3Elem7 0) = 1 := by simp [c3CharHom7, c3Idx7_left]
        change (LinearMap.trace ℂ V) (ρ (inclK α) * ρ 1 * Pω) +
          (LinearMap.trace ℂ V) (ρ (inclK α) * ρ 1 * Pωb) =
          (c3CharHom7 1) (c3Elem7 0) * ρK1.character α + (c3CharHom7 2) (c3Elem7 0) * ρK2.character α
        rw [map_one ρ, mul_one, hρK1_char α, hρK2_char α, hc01, hc02, one_mul, one_mul]
      · have hc11 : (c3CharHom7 1) (c3Elem7 1) = omegaA4 := by simp [c3CharHom7, c3Idx7_left]
        have hc12 : (c3CharHom7 2) (c3Elem7 1) = omegaA4 ^ 2 := by simp [c3CharHom7, c3Idx7_left]
        change (LinearMap.trace ℂ V) (ρ (inclK α) * C * Pω) +
          (LinearMap.trace ℂ V) (ρ (inclK α) * C * Pωb) =
          (c3CharHom7 1) (c3Elem7 1) * ρK1.character α + (c3CharHom7 2) (c3Elem7 1) * ρK2.character α
        have h1 : (LinearMap.trace ℂ V) (ρ (inclK α) * C * Pω) = omegaA4 * ρK1.character α := by
          rw [mul_assoc, hC_Pω, mul_smul_comm, map_smul, smul_eq_mul, ← hρK1_char α]
        have h2 : (LinearMap.trace ℂ V) (ρ (inclK α) * C * Pωb) = (omegaA4 ^ 2) * ρK2.character α := by
          rw [mul_assoc, hC_Pωb, mul_smul_comm, map_smul, smul_eq_mul, ← hρK2_char α]
        rw [h1, h2, hc11, hc12]
      · have hc21 : (c3CharHom7 1) (c3Elem7 2) = omegaA4 ^ 2 := by simp [c3CharHom7, c3Idx7_left]
        have hc22 : (c3CharHom7 2) (c3Elem7 2) = omegaA4 := by
          simp only [c3CharHom7, MonoidHom.coe_mk, OneHom.coe_mk, c3Idx7_left, Fin.val_two]
          have h4 : omegaA4 ^ (2 * 2) = omegaA4 ^ 3 * omegaA4 := by ring
          rw [h4, omegaA4_cube, one_mul]
        rw [map_mul ρ cH cH]
        change (LinearMap.trace ℂ V) (ρ (inclK α) * (C * C) * Pω) +
          (LinearMap.trace ℂ V) (ρ (inclK α) * (C * C) * Pωb) =
          (c3CharHom7 1) (c3Elem7 2) * ρK1.character α + (c3CharHom7 2) (c3Elem7 2) * ρK2.character α
        have h1 : (LinearMap.trace ℂ V) (ρ (inclK α) * (C * C) * Pω) = (omegaA4 ^ 2) * ρK1.character α := by
          rw [mul_assoc, hC2_Pω, mul_smul_comm, map_smul, smul_eq_mul, ← hρK1_char α]
        have h2 : (LinearMap.trace ℂ V) (ρ (inclK α) * (C * C) * Pωb) = omegaA4 * ρK2.character α := by
          rw [mul_assoc, hC2_Pωb, mul_smul_comm, map_smul, smul_eq_mul, ← hρK2_char α]
        rw [h1, h2, hc21, hc22]
    have hfact : d_chi_H H ρ.character A =
        (1 / 2 : ℂ) * (d_chi_H K1 ρK1.character A1 * d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 1) A2) +
        (1 / 2 : ℂ) * (d_chi_H K1 ρK2.character A1 * d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 2) A2) := by
      rw [d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, d_chi_H_eq, d_chi_H_eq]
      have h1V : ρ.character 1 = (Module.finrank ℂ V : ℂ) := by simp [Representation.char_one]
      have h1K1 : ρK1.character 1 = (d1 : ℂ) := by simp [Representation.char_one, d1]
      have h1K2 : ρK2.character 1 = (d2 : ℂ) := by simp [Representation.char_one, d2]
      have hc11 : (c3CharHom7 1) 1 = 1 := map_one _
      have hc12 : (c3CharHom7 2) 1 = 1 := map_one _
      have hsum :
          ∑ σ : H, ρ.character σ * permProd A σ.1 =
            (∑ α : K1, ρK1.character α * permProd A1 α.1) *
              (∑ β : alternatingGroup (Fin 3), (c3CharHom7 1) β * permProd A2 β.1) +
            (∑ α : K1, ρK2.character α * permProd A1 α.1) *
              (∑ β : alternatingGroup (Fin 3), (c3CharHom7 2) β * permProd A2 β.1) := by
        rw [← Fintype.sum_equiv eB (fun p => ρ.character (eB p) * permProd A (eB p).1)
          (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl), Fintype.sum_prod_type]
        have hdrop :
            (∑ α : H1, ∑ j : Fin 3, ρ.character (eB (α, j)) * permProd A (eB (α, j)).1) =
              ∑ α : K1, ∑ j : Fin 3,
                ρ.character (toH ⟨α.1, hK1_le α.2⟩ j) * permProd A (toH ⟨α.1, hK1_le α.2⟩ j).1 := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset H1)) (p := fun α => α.1 ∈ K1)]
          have hzero :
              (∑ α ∈ Finset.univ.filter (fun α : H1 => ¬ α.1 ∈ K1),
                ∑ j : Fin 3, ρ.character (eB (α, j)) * permProd A (eB (α, j)).1) = 0 := by
            refine Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun j _ => ?_
            have hn : α.1 ∉ K1 := (Finset.mem_filter.mp hα).2
            change ρ.character (toH α j) * permProd A (toH α j).1 = 0
            rw [hch_odd α hn j, zero_mul]
          rw [hzero, add_zero]
          refine Finset.sum_bij'
            (fun α hα => (⟨α.1, (Finset.mem_filter.mp hα).2⟩ : K1))
            (fun α _ => (⟨α.1, hK1_le α.2⟩ : H1))
            (fun α hα => Finset.mem_univ _)
            (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩)
            (fun α _ => by ext; rfl)
            (fun α _ => by ext; rfl)
            (fun α _ => rfl)
        rw [hdrop]
        have hterm : ∀ α : K1, ∀ j : Fin 3,
            ρ.character (toH ⟨α.1, hK1_le α.2⟩ j) * permProd A (toH ⟨α.1, hK1_le α.2⟩ j).1 =
              (ρK1.character α * permProd A1 α.1) * ((c3CharHom7 1) (c3Elem7 j) * permProd A2 (c3Elem7 j).1) +
              (ρK2.character α * permProd A1 α.1) * ((c3CharHom7 2) (c3Elem7 j) * permProd A2 (c3Elem7 j).1) := fun α j => by
          rw [hch_even α j]
          have hp : permProd A (toH ⟨α.1, hK1_le α.2⟩ j).1 = permProd A1 α.1 * permProd A2 (c3Elem7 j).1 := by
            change permProd A (embed43 α.1 ((if α.1 ∈ K1 then 1 else sw01_7) * (c3Elem7 j).1)) = _
            simp only [α.2, ite_true, one_mul]
            exact permProd_embed43 A α.1 (c3Elem7 j).1
          rw [hp]; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
        let heC3 : Fin 3 ≃ alternatingGroup (Fin 3) := ⟨c3Elem7, c3Idx7, c3Idx7_left, c3Idx7_right⟩
        rw [Fintype.sum_equiv heC3 (fun j => (c3CharHom7 1) (c3Elem7 j) * permProd A2 (c3Elem7 j).1)
            (fun β => (c3CharHom7 1) β * permProd A2 β.1) (fun _ => rfl),
          Fintype.sum_equiv heC3 (fun j => (c3CharHom7 2) (c3Elem7 j) * permProd A2 (c3Elem7 j).1)
            (fun β => (c3CharHom7 2) β * permProd A2 β.1) (fun _ => rfl)]
      rw [hsum, h1V, h1K1, h1K2, hc11, hc12, inv_one, one_mul, one_mul, hV_two_d1]
      have hd1ne : (d1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
      have hd2ne : (d2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
      have hdeqC : (d2 : ℂ) = (d1 : ℂ) := by rw [hd1_d2]
      rw [hdeqC]
      field_simp [hd1ne]
    have ⟨hk1_nn, hk1_dom⟩ := order4_any_rep_bounds_univ K1 ρK1 hd1_pos hA1
    have hk1_im := d_chi_H_im_eq_zero ρK1 hA1.isHermitian
    have ⟨hk2_nn, hk2_dom⟩ := order4_any_rep_bounds_univ K1 ρK2 hd2_pos hA1
    have hk2_im := d_chi_H_im_eq_zero ρK2 hA1.isHermitian
    have hc1_nn := order3_c3_char7_re_nonneg 1 hA2
    have hc1_dom := order3_c3_char7_dominance 1 hA2
    have hc1_im := order3_c3_char7_im_eq_zero 1 hA2
    have hc2_nn := order3_c3_char7_re_nonneg 2 hA2
    have hc2_dom := order3_c3_char7_dominance 2 hA2
    have hc2_im := order3_c3_char7_im_eq_zero 2 hA2
    rw [hfact]
    have hre : ((1 / 2 : ℂ) * (d_chi_H K1 ρK1.character A1 * d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 1) A2) +
        (1 / 2 : ℂ) * (d_chi_H K1 ρK2.character A1 * d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 2) A2)).re =
        ((d_chi_H K1 ρK1.character A1).re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 1) A2).re +
         (d_chi_H K1 ρK2.character A1).re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 2) A2).re) / 2 := by
      simp [Complex.add_re, Complex.mul_re, hk1_im, hc1_im, hk2_im, hc2_im]; ring
    rw [hre]
    have hm1 : (d_chi_H K1 ρK1.character A1).re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 1) A2).re ≤
        A1.permanent.re * A2.permanent.re := mul_le_mul hk1_dom hc1_dom hc1_nn hA1_pnn
    have hm2 : (d_chi_H K1 ρK2.character A1).re * (d_chi_H (alternatingGroup (Fin 3)) (c3CharHom7 2) A2).re ≤
        A1.permanent.re * A2.permanent.re := mul_le_mul hk2_dom hc2_dom hc2_nn hA1_pnn
    linarith [lieb_block_4_3 hA]

/-! ### Subcase 3c: `N₂ = ⊥` (`#72` in `A₄ ⋉ ...` and `#76` in `S₄ ⋉ ...`) -/

private noncomputable def normalizeDiag3_7 (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    ((1 / Real.sqrt (A i i).re : ℝ) : ℂ) * A i j * ((1 / Real.sqrt (A j j).re : ℝ) : ℂ)

private lemma normalizeDiag3_7_posSemidef {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (normalizeDiag3_7 A).PosSemidef := by
  have hH : (normalizeDiag3_7 A).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, normalizeDiag3_7, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (A j i) = A i j from hA.isHermitian.apply i j]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  let y : Fin 3 → ℂ := fun i => ((1 / Real.sqrt (A i i).re : ℝ) : ℂ) * x i
  have hy := hA.dotProduct_mulVec_nonneg y
  have heq : star x ⬝ᵥ normalizeDiag3_7 A *ᵥ x = star y ⬝ᵥ A *ᵥ y := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, normalizeDiag3_7,
      Matrix.of_apply, y, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rwa [heq]

private lemma normalizeDiag3_7_diag {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    (hpos : ∀ i : Fin 3, 0 < (A i i).re) (i : Fin 3) :
    normalizeDiag3_7 A i i = 1 := by
  have him := psd_diag_im_eq_zero hA i
  set r : ℝ := (A i i).re
  have hAi : A i i = (r : ℂ) := Complex.ext rfl (by simp [him])
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (hpos i).le
  have hne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
  change ((1 / Real.sqrt r : ℝ) : ℂ) * A i i * ((1 / Real.sqrt r : ℝ) : ℂ) = 1
  rw [hAi, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  field_simp [hne]
  linarith [hsq]

private lemma permProd_normalizeDiag3_7 {A : Matrix (Fin 3) (Fin 3) ℂ} (_hA : A.PosSemidef)
    (hpos : ∀ i : Fin 3, 0 < (A i i).re) (β : Equiv.Perm (Fin 3)) :
    permProd A β =
      (((A 0 0).re * (A 1 1).re * (A 2 2).re : ℝ) : ℂ) * permProd (normalizeDiag3_7 A) β := by
  let B := normalizeDiag3_7 A
  have hscale : ∀ σ : Equiv.Perm (Fin 3),
      permProd B σ =
        (((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 *
          (1 / Real.sqrt (A 2 2).re : ℝ) ^ 2 : ℝ) : ℂ) * permProd A σ := fun σ => by
    unfold permProd
    rw [Fin.prod_univ_three]
    simp only [B, normalizeDiag3_7, Matrix.of_apply]
    have hinv : ∀ f : Fin 3 → ℂ, f 0 * f 1 * f 2 =
        f (σ 0) * f (σ 1) * f (σ 2) := fun f => by
      have hp : ∏ i : Fin 3, f (σ i) = ∏ i : Fin 3, f i :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at hp
      exact hp.symm
    have hs := hinv (fun i => ((1 / Real.sqrt (A i i).re : ℝ) : ℂ))
    have hre : (((1 / Real.sqrt (A 0 0).re : ℝ) : ℂ) * ((1 / Real.sqrt (A 1 1).re : ℝ) : ℂ) *
        ((1 / Real.sqrt (A 2 2).re : ℝ) : ℂ)) ^ 2 =
        (((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 *
          (1 / Real.sqrt (A 2 2).re : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [← hre]
    calc
      ((1 / Real.sqrt (A 0 0).re : ℝ) : ℂ) * A 0 (σ 0) * ((1 / Real.sqrt (A (σ 0) (σ 0)).re : ℝ) : ℂ) *
          (((1 / Real.sqrt (A 1 1).re : ℝ) : ℂ) * A 1 (σ 1) * ((1 / Real.sqrt (A (σ 1) (σ 1)).re : ℝ) : ℂ)) *
          (((1 / Real.sqrt (A 2 2).re : ℝ) : ℂ) * A 2 (σ 2) * ((1 / Real.sqrt (A (σ 2) (σ 2)).re : ℝ) : ℂ))
          = (((1 / Real.sqrt (A 0 0).re : ℝ) : ℂ) * ((1 / Real.sqrt (A 1 1).re : ℝ) : ℂ) *
              ((1 / Real.sqrt (A 2 2).re : ℝ) : ℂ)) *
            (((1 / Real.sqrt (A (σ 0) (σ 0)).re : ℝ) : ℂ) * ((1 / Real.sqrt (A (σ 1) (σ 1)).re : ℝ) : ℂ) *
              ((1 / Real.sqrt (A (σ 2) (σ 2)).re : ℝ) : ℂ)) *
            (A 0 (σ 0) * A 1 (σ 1) * A 2 (σ 2)) := by ring
      _ = _ := by rw [← hs, Fin.prod_univ_three]; ring
  have hB := hscale β
  have hsq : ∀ i : Fin 3, (1 / Real.sqrt (A i i).re) ^ 2 * (A i i).re = 1 := fun i => by
    have hpos_i := hpos i
    rw [one_div, inv_pow, Real.sq_sqrt hpos_i.le, inv_mul_cancel₀ hpos_i.ne']
  have hprod : ((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 *
      (1 / Real.sqrt (A 2 2).re : ℝ) ^ 2) * ((A 0 0).re * (A 1 1).re * (A 2 2).re) = 1 := by
    calc
      ((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 *
        (1 / Real.sqrt (A 2 2).re : ℝ) ^ 2) * ((A 0 0).re * (A 1 1).re * (A 2 2).re)
          = ((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (A 0 0).re) *
            ((1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 * (A 1 1).re) *
            ((1 / Real.sqrt (A 2 2).re : ℝ) ^ 2 * (A 2 2).re) := by ring
      _ = 1 * 1 * 1 := by rw [hsq 0, hsq 1, hsq 2]
      _ = 1 := by ring
  have hprodC : ((((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 *
      (1 / Real.sqrt (A 2 2).re : ℝ) ^ 2 : ℝ) : ℂ) *
      (((A 0 0).re * (A 1 1).re * (A 2 2).re : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, hprod, Complex.ofReal_one]
  calc
    permProd A β = 1 * permProd A β := (one_mul _).symm
    _ = ((((A 0 0).re * (A 1 1).re * (A 2 2).re : ℝ) : ℂ) *
          ((((1 / Real.sqrt (A 0 0).re : ℝ) ^ 2 * (1 / Real.sqrt (A 1 1).re : ℝ) ^ 2 *
            (1 / Real.sqrt (A 2 2).re : ℝ) ^ 2 : ℝ) : ℂ))) * permProd A β := by
          rw [mul_comm (((A 0 0).re * (A 1 1).re * (A 2 2).re : ℝ) : ℂ), hprodC]
    _ = (((A 0 0).re * (A 1 1).re * (A 2 2).re : ℝ) : ℂ) * permProd B β := by
          rw [mul_assoc, ← hB]

private lemma permProd_inv_star_of_isHermitian {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (σ : Equiv.Perm n) :
    permProd M σ⁻¹ = star (permProd M σ) := by
  unfold permProd
  have hprod : ∏ i : n, M i (σ⁻¹ i) = ∏ i : n, M (σ i) i :=
    Fintype.prod_equiv σ.symm (fun i => M i (σ⁻¹ i)) (fun i => M (σ i) i) fun i => by simp
  rw [hprod]
  change ∏ i : n, M (σ i) i = starRingEnd ℂ (∏ i : n, M i (σ i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (hM.apply (σ i) i).symm

private lemma triangle_norm_le_real {S₀ : ℝ} {w : ℂ} (hS0 : 0 ≤ S₀)
    (h0 : 0 ≤ S₀ + 2 * w.re)
    (h1 : 0 ≤ S₀ + 2 * (omegaA4 * w).re)
    (h2 : 0 ≤ S₀ + 2 * (omegaA4 ^ 2 * w).re) :
    ‖w‖ ≤ S₀ := by
  have hw1 : (omegaA4 * w).re = -w.re / 2 + Real.sqrt 3 / 2 * w.im := by
    simp [omegaA4, Complex.mul_re]; ring
  have hw2 : (omegaA4 ^ 2 * w).re = -w.re / 2 - Real.sqrt 3 / 2 * w.im := by
    have hsq : omegaA4 ^ 2 = -1 - omegaA4 := by linear_combination omegaA4_cyclotomic
    rw [hsq]
    simp [omegaA4, Complex.sub_re, Complex.mul_re]; ring
  rw [hw1] at h1
  rw [hw2] at h2
  have ha : 0 ≤ S₀ - w.re + Real.sqrt 3 * w.im := by linarith
  have hb : 0 ≤ S₀ - w.re - Real.sqrt 3 * w.im := by linarith
  have hab : 0 ≤ (S₀ - w.re + Real.sqrt 3 * w.im) * (S₀ - w.re - Real.sqrt 3 * w.im) :=
    mul_nonneg ha hb
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid1 : (S₀ - w.re + Real.sqrt 3 * w.im) * (S₀ - w.re - Real.sqrt 3 * w.im) =
      (S₀ - w.re) ^ 2 - 3 * w.im ^ 2 := by
    calc
      (S₀ - w.re + Real.sqrt 3 * w.im) * (S₀ - w.re - Real.sqrt 3 * w.im)
          = (S₀ - w.re) ^ 2 - (Real.sqrt 3) ^ 2 * w.im ^ 2 := by ring
      _ = (S₀ - w.re) ^ 2 - 3 * w.im ^ 2 := by rw [hsq3]
  have hc : 0 ≤ S₀ - w.re := by linarith
  have hcd : 0 ≤ (S₀ - w.re) * (S₀ + 2 * w.re) := mul_nonneg hc h0
  have hid2 : 3 * (S₀ ^ 2 - (w.re ^ 2 + w.im ^ 2)) =
      ((S₀ - w.re) ^ 2 - 3 * w.im ^ 2) + 2 * ((S₀ - w.re) * (S₀ + 2 * w.re)) := by ring
  have hns : w.re ^ 2 + w.im ^ 2 ≤ S₀ ^ 2 := by
    rw [← hid1] at hid2
    linarith
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [(Complex.normSq_eq_norm_sq w).symm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg w]

private lemma abs_diff_le_of_bounds {a b M : ℝ}
    (h1 : 0 ≤ a + b) (h2 : a + b ≤ M) (h3 : 0 ≤ a - b) (h4 : a - b ≤ M) :
    |b| ≤ M / 2 := by
  rw [abs_le]; constructor <;> linarith

private lemma convex_1d76_bound {P S₀ s₂ nz Bp : ℝ}
    (hS0_nn : 0 ≤ S₀) (hS0_le : S₀ ≤ P) (hs2_nn : 0 ≤ s₂) (hnz_nn : 0 ≤ nz)
    (h4 : 1 + 4 * nz ≤ Bp) (h23 : 1 + (2 / 3 : ℝ) * s₂ ≤ Bp) :
    S₀ + 2 * S₀ * nz + min S₀ (P - S₀) * s₂ ≤ P * Bp := by
  have hhalf : 1 / 2 + nz + s₂ / 2 ≤ Bp := by linarith
  have h12 : 1 + 2 * nz ≤ Bp := by linarith
  by_cases hcase : S₀ ≤ P / 2
  · have hmin : min S₀ (P - S₀) = S₀ := min_eq_left (by linarith)
    rw [hmin]
    have hP_pos : 0 ≤ P := by linarith
    have hfac : S₀ + 2 * S₀ * nz + S₀ * s₂ = (2 * S₀) * (1 / 2 + nz + s₂ / 2) := by ring
    have hbp_nn : 0 ≤ Bp := by linarith
    have hle1 : (2 * S₀) * (1 / 2 + nz + s₂ / 2) ≤ P * (1 / 2 + nz + s₂ / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hle2 : P * (1 / 2 + nz + s₂ / 2) ≤ P * Bp := mul_le_mul_of_nonneg_left hhalf hP_pos
    linarith
  · have hmin : min S₀ (P - S₀) = P - S₀ := min_eq_right (by linarith)
    rw [hmin]
    have ha : 0 ≤ 2 * (P - S₀) := by linarith
    have hb : 0 ≤ 2 * S₀ - P := by linarith
    have hcomb : S₀ + 2 * S₀ * nz + (P - S₀) * s₂ =
        (2 * (P - S₀)) * (1 / 2 + nz + s₂ / 2) + (2 * S₀ - P) * (1 + 2 * nz) := by ring
    have hm1 : (2 * (P - S₀)) * (1 / 2 + nz + s₂ / 2) ≤ (2 * (P - S₀)) * Bp :=
      mul_le_mul_of_nonneg_left hhalf ha
    have hm2 : (2 * S₀ - P) * (1 + 2 * nz) ≤ (2 * S₀ - P) * Bp :=
      mul_le_mul_of_nonneg_left h12 hb
    linarith

/-- Explicit Klein four-group elements in `S_4` and `S_3 →* S_4` section of `quotV4Hom`. -/
private def v1_4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def v2_4 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def v3_4 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

private def lift34 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 4) where
  toFun β :=
    { toFun := Fin.cases 0 (fun i => (β i).succ)
      invFun := Fin.cases 0 (fun i => (β⁻¹ i).succ)
      left_inv := fun x => Fin.cases rfl (fun i => by simp) x
      right_inv := fun x => Fin.cases rfl (fun i => by simp) x }
  map_one' := by apply Equiv.ext; intro x; refine Fin.cases rfl (fun _ => rfl) x
  map_mul' α β := by apply Equiv.ext; intro x; refine Fin.cases rfl (fun _ => rfl) x

private lemma quotV4Hom_lift34 (β : Equiv.Perm (Fin 3)) :
    quotV4Hom (lift34 β) = β := by
  rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private noncomputable def V4_sub : Subgroup (Equiv.Perm (Fin 4)) := quotV4Hom.ker

private lemma mem_V4_sub_iff (v : Equiv.Perm (Fin 4)) :
    v ∈ V4_sub ↔ v = 1 ∨ v = v1_4 ∨ v = v2_4 ∨ v = v3_4 := by
  have hd : ∀ x : Equiv.Perm (Fin 4),
      quotV4Hom x = 1 ↔ x = 1 ∨ x = v1_4 ∨ x = v2_4 ∨ x = v3_4 := by decide
  exact hd v

private lemma v4_even : ∀ v : Equiv.Perm (Fin 4), v ∈ V4_sub → Equiv.Perm.sign v = 1 := fun v hv => by
  rw [mem_V4_sub_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> decide

private lemma v1_4_sq : v1_4 * v1_4 = 1 := by decide
private lemma v2_4_sq : v2_4 * v2_4 = 1 := by decide
private lemma v3_4_sq : v3_4 * v3_4 = 1 := by decide
private lemma v12_4 : v1_4 * v2_4 = v3_4 := by decide
private lemma v21_4 : v2_4 * v1_4 = v3_4 := by decide
private lemma v23_4 : v2_4 * v3_4 = v1_4 := by decide
private lemma v32_4 : v3_4 * v2_4 = v1_4 := by decide
private lemma v31_4 : v3_4 * v1_4 = v2_4 := by decide
private lemma v13_4 : v1_4 * v3_4 = v2_4 := by decide

private lemma v4_sum_schur_cases {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (K : Subgroup (Equiv.Perm (Fin 4))) (hV4_le : V4_sub ≤ K)
    (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ] :
    (ρ ⟨v1_4, hV4_le ((mem_V4_sub_iff v1_4).mpr (Or.inr (Or.inl rfl)))⟩ = 1 ∧
     ρ ⟨v2_4, hV4_le ((mem_V4_sub_iff v2_4).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩ = 1 ∧
     ρ ⟨v3_4, hV4_le ((mem_V4_sub_iff v3_4).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩ = 1) ∨
    (ρ ⟨v1_4, hV4_le ((mem_V4_sub_iff v1_4).mpr (Or.inr (Or.inl rfl)))⟩ +
     ρ ⟨v2_4, hV4_le ((mem_V4_sub_iff v2_4).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩ +
     ρ ⟨v3_4, hV4_le ((mem_V4_sub_iff v3_4).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩ = -LinearMap.id) := by
  let g1 : K := ⟨v1_4, hV4_le ((mem_V4_sub_iff v1_4).mpr (Or.inr (Or.inl rfl)))⟩
  let g2 : K := ⟨v2_4, hV4_le ((mem_V4_sub_iff v2_4).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
  let g3 : K := ⟨v3_4, hV4_le ((mem_V4_sub_iff v3_4).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩
  let V1 : V →ₗ[ℂ] V := ρ g1
  let V2 : V →ₗ[ℂ] V := ρ g2
  let V3 : V →ₗ[ℂ] V := ρ g3
  let T : V →ₗ[ℂ] V := V1 + V2 + V3
  have hV12 : V1 * V1 = 1 := by
    rw [← map_mul ρ, ← map_one ρ]; exact congr_arg ρ (Subtype.ext v1_4_sq)
  have hV22 : V2 * V2 = 1 := by
    rw [← map_mul ρ, ← map_one ρ]; exact congr_arg ρ (Subtype.ext v2_4_sq)
  have hV32 : V3 * V3 = 1 := by
    rw [← map_mul ρ, ← map_one ρ]; exact congr_arg ρ (Subtype.ext v3_4_sq)
  have h12 : V1 * V2 = V3 := by rw [← map_mul ρ]; exact congr_arg ρ (Subtype.ext v12_4)
  have h21 : V2 * V1 = V3 := by rw [← map_mul ρ]; exact congr_arg ρ (Subtype.ext v21_4)
  have h23 : V2 * V3 = V1 := by rw [← map_mul ρ]; exact congr_arg ρ (Subtype.ext v23_4)
  have h32 : V3 * V2 = V1 := by rw [← map_mul ρ]; exact congr_arg ρ (Subtype.ext v32_4)
  have h31 : V3 * V1 = V2 := by rw [← map_mul ρ]; exact congr_arg ρ (Subtype.ext v31_4)
  have h13 : V1 * V3 = V2 := by rw [← map_mul ρ]; exact congr_arg ρ (Subtype.ext v13_4)
  have hcomm : ∀ g : K, ρ g * T = T * ρ g := fun ⟨α, hα⟩ => by
    have hconj : (α * v1_4 = v1_4 * α ∧ α * v2_4 = v2_4 * α ∧ α * v3_4 = v3_4 * α) ∨
        (α * v1_4 = v1_4 * α ∧ α * v2_4 = v3_4 * α ∧ α * v3_4 = v2_4 * α) ∨
        (α * v1_4 = v2_4 * α ∧ α * v2_4 = v1_4 * α ∧ α * v3_4 = v3_4 * α) ∨
        (α * v1_4 = v3_4 * α ∧ α * v2_4 = v2_4 * α ∧ α * v3_4 = v1_4 * α) ∨
        (α * v1_4 = v2_4 * α ∧ α * v2_4 = v3_4 * α ∧ α * v3_4 = v1_4 * α) ∨
        (α * v1_4 = v3_4 * α ∧ α * v2_4 = v1_4 * α ∧ α * v3_4 = v2_4 * α) := by
      have hd : ∀ x : Equiv.Perm (Fin 4),
          (x * v1_4 = v1_4 * x ∧ x * v2_4 = v2_4 * x ∧ x * v3_4 = v3_4 * x) ∨
          (x * v1_4 = v1_4 * x ∧ x * v2_4 = v3_4 * x ∧ x * v3_4 = v2_4 * x) ∨
          (x * v1_4 = v2_4 * x ∧ x * v2_4 = v1_4 * x ∧ x * v3_4 = v3_4 * x) ∨
          (x * v1_4 = v3_4 * x ∧ x * v2_4 = v2_4 * x ∧ x * v3_4 = v1_4 * x) ∨
          (x * v1_4 = v2_4 * x ∧ x * v2_4 = v3_4 * x ∧ x * v3_4 = v1_4 * x) ∨
          (x * v1_4 = v3_4 * x ∧ x * v2_4 = v1_4 * x ∧ x * v3_4 = v2_4 * x) := by decide
      exact hd α
    dsimp only [T, V1, V2, V3]
    simp only [mul_add, add_mul, ← map_mul ρ]
    rcases hconj with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [congr_arg ρ (Subtype.ext e1 : ⟨α, hα⟩ * g1 = g1 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e2 : ⟨α, hα⟩ * g2 = g2 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e3 : ⟨α, hα⟩ * g3 = g3 * ⟨α, hα⟩)]
    · rw [congr_arg ρ (Subtype.ext e1 : ⟨α, hα⟩ * g1 = g1 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e2 : ⟨α, hα⟩ * g2 = g3 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e3 : ⟨α, hα⟩ * g3 = g2 * ⟨α, hα⟩)]
      abel
    · rw [congr_arg ρ (Subtype.ext e1 : ⟨α, hα⟩ * g1 = g2 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e2 : ⟨α, hα⟩ * g2 = g1 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e3 : ⟨α, hα⟩ * g3 = g3 * ⟨α, hα⟩)]
      abel
    · rw [congr_arg ρ (Subtype.ext e1 : ⟨α, hα⟩ * g1 = g3 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e2 : ⟨α, hα⟩ * g2 = g2 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e3 : ⟨α, hα⟩ * g3 = g1 * ⟨α, hα⟩)]
      abel
    · rw [congr_arg ρ (Subtype.ext e1 : ⟨α, hα⟩ * g1 = g2 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e2 : ⟨α, hα⟩ * g2 = g3 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e3 : ⟨α, hα⟩ * g3 = g1 * ⟨α, hα⟩)]
      abel
    · rw [congr_arg ρ (Subtype.ext e1 : ⟨α, hα⟩ * g1 = g3 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e2 : ⟨α, hα⟩ * g2 = g1 * ⟨α, hα⟩),
        congr_arg ρ (Subtype.ext e3 : ⟨α, hα⟩ * g3 = g2 * ⟨α, hα⟩)]
      abel
  obtain ⟨μ, hμ⟩ := schur_linearMap_eq_smul ρ T hcomm
  have hT2 : T * T = (3 : ℂ) • (1 : V →ₗ[ℂ] V) + (2 : ℂ) • T := by
    calc
      T * T = (V1 * V1 + V2 * V2 + V3 * V3) +
          (V1 * V2 + V2 * V1) + (V2 * V3 + V3 * V2) + (V3 * V1 + V1 * V3) := by
            simp only [T, add_mul, mul_add]; abel
      _ = (1 + 1 + 1) + (V3 + V3) + (V1 + V1) + (V2 + V2) := by
            rw [hV12, hV22, hV32, h12, h21, h23, h32, h31, h13]
      _ = (3 : ℂ) • (1 : V →ₗ[ℂ] V) + (2 : ℂ) • T := by
            simp only [T]; module
  have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρ
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpoly : (μ ^ 2 - 2 * μ - 3) • v = 0 := by
    have hmul : (μ • (1 : V →ₗ[ℂ] V)) * (μ • (1 : V →ₗ[ℂ] V)) = (μ ^ 2) • (1 : V →ₗ[ℂ] V) := by
      rw [smul_mul_smul_comm, one_mul, ← pow_two]
    have hv1 := congr_arg (fun f : V →ₗ[ℂ] V => f v) hT2
    have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
    rw [hμ, h1id, hmul] at hv1
    change (μ ^ 2) • v = (3 : ℂ) • v + (2 : ℂ) • (μ • v) at hv1
    rw [sub_smul, sub_smul, hv1, smul_smul]; module
  have h0 := (smul_eq_zero.mp hpoly).resolve_right hv
  have hfac : (μ - 3) * (μ + 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp hfac with h3 | hm1
  · left
    have hμ3 : μ = 3 := sub_eq_zero.mp h3
    rw [hμ3] at hμ
    change V1 + V2 + V3 = (3 : ℂ) • (1 : V →ₗ[ℂ] V) at hμ
    have hsolve : ∀ X Y Z : V →ₗ[ℂ] V, X * X = 1 → X * Y = Z → X * Z = Y →
        X + Y + Z = (3 : ℂ) • (1 : V →ₗ[ℂ] V) → X = 1 := fun X Y Z hXX hXY hXZ hsum => by
      have hm : X * (X + Y + Z) = X * ((3 : ℂ) • (1 : V →ₗ[ℂ] V)) := congr_arg (X * ·) hsum
      rw [mul_add, mul_add, hXX, hXY, hXZ, mul_smul_comm, mul_one] at hm
      have h4X : (4 : ℂ) • X = (4 : ℂ) • (1 : V →ₗ[ℂ] V) := by
        calc
          (4 : ℂ) • X = (3 : ℂ) • X + X := by module
          _ = (1 + Z + Y) + X := by rw [← hm]
          _ = 1 + (X + Y + Z) := by abel
          _ = 1 + (3 : ℂ) • (1 : V →ₗ[ℂ] V) := by rw [hsum]
          _ = (4 : ℂ) • (1 : V →ₗ[ℂ] V) := by module
      have hdiv := congr_arg ((4 : ℂ)⁻¹ • ·) h4X
      simpa [smul_smul] using hdiv
    refine ⟨hsolve V1 V2 V3 hV12 h12 h13 hμ, hsolve V2 V1 V3 hV22 h21 h23 (by rw [← hμ]; abel),
      hsolve V3 V1 V2 hV32 h31 h32 (by rw [← hμ]; abel)⟩
  · right
    have hμm1 : μ = -1 := eq_neg_of_add_eq_zero_left hm1
    change V1 + V2 + V3 = μ • LinearMap.id at hμ
    rw [hμ, hμm1, neg_one_smul]

private noncomputable def eA4_equiv : V4_sub × Fin 3 ≃ alternatingGroup (Fin 4) where
  toFun p := ⟨p.1.1 * lift34 (c3Elem7 p.2).1, by
    change Equiv.Perm.sign (p.1.1 * lift34 (c3Elem7 p.2).1) = 1
    rw [Equiv.Perm.sign_mul, v4_even p.1.1 p.1.2, one_mul]
    have hd : ∀ j : Fin 3, Equiv.Perm.sign (lift34 (c3Elem7 j).1) = 1 := by decide
    exact hd p.2⟩
  invFun α :=
    let β : alternatingGroup (Fin 3) := ⟨quotV4Hom α.1, by
      change Equiv.Perm.sign (quotV4Hom α.1) = 1
      have hα := α.2; change Equiv.Perm.sign α.1 = 1 at hα
      have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
          Equiv.Perm.sign (quotV4Hom x) = 1 := by decide
      exact hd α.1 hα⟩
    let j := c3Idx7 β
    (⟨α.1 * (lift34 (c3Elem7 j).1)⁻¹, by
      dsimp only [V4_sub]
      rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34, c3Idx7_right]
      exact mul_inv_cancel _⟩, j)
  left_inv := fun ⟨v, j⟩ => by
    have hq : quotV4Hom (v.1 * lift34 (c3Elem7 j).1) = (c3Elem7 j).1 := by
      rw [map_mul, quotV4Hom_lift34, (quotV4Hom.mem_ker.mp v.2), one_mul]
    have hmem : quotV4Hom (v.1 * lift34 (c3Elem7 j).1) ∈ alternatingGroup (Fin 3) := by
      rw [hq]; exact (c3Elem7 j).2
    have hj : c3Idx7 ⟨quotV4Hom (v.1 * lift34 (c3Elem7 j).1), hmem⟩ = j := by
      calc
        c3Idx7 ⟨quotV4Hom (v.1 * lift34 (c3Elem7 j).1), hmem⟩
            = c3Idx7 (c3Elem7 j) := congr_arg c3Idx7 (Subtype.ext hq)
        _ = j := c3Idx7_left j
    apply Prod.ext
    · apply Subtype.ext
      change (v.1 * lift34 (c3Elem7 j).1) *
        (lift34 (c3Elem7 (c3Idx7 ⟨quotV4Hom (v.1 * lift34 (c3Elem7 j).1), hmem⟩)).1)⁻¹ = v.1
      rw [hj, mul_inv_cancel_right]
    · exact hj
  right_inv := fun α => by
    apply Subtype.ext
    change (α.1 * (lift34 (c3Elem7 _).1)⁻¹) * lift34 (c3Elem7 _).1 = α.1
    rw [inv_mul_cancel_right]

private lemma quotV4Hom_eA4 (v : V4_sub) (j : Fin 3) :
    quotV4Hom (eA4_equiv (v, j)).1 = (c3Elem7 j).1 := by
  change quotV4Hom (v.1 * lift34 (c3Elem7 j).1) = (c3Elem7 j).1
  rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul]

private lemma v4_coset_identities (A1 : Matrix (Fin 4) (Fin 4) ℂ) (hA1 : A1.PosSemidef) :
    let S0 := ∑ v : V4_sub, permProd A1 v.1
    let S1 := ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7)
    let S2 := ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7⁻¹)
    S0.im = 0 ∧ 0 ≤ S0.re ∧ S0.re ≤ A1.permanent.re ∧ S2 = star S1 ∧ ‖S1‖ ≤ S0.re := by
  intro S0 S1 S2
  have hS0_eq : S0 = d_chi_H V4_sub (rep1D (1 : V4_sub →* ℂ)).character A1 := by
    rw [d_chi_H_eq]
    have h1 : (rep1D (1 : V4_sub →* ℂ)).character 1 = 1 := by rw [rep1D_character]; rfl
    have hch : ∀ v : V4_sub, (rep1D (1 : V4_sub →* ℂ)).character v = 1 := fun v => by
      rw [rep1D_character]; rfl
    simp_rw [h1, inv_one, one_mul, hch]
    simp [S0]
  have ⟨hS0_nn, hS0_dom⟩ := order4_any_rep_bounds_univ V4_sub (rep1D (1 : V4_sub →* ℂ)) (by simp) hA1
  have hS0_im := d_chi_H_im_eq_zero (rep1D (1 : V4_sub →* ℂ)) hA1.isHermitian
  rw [← hS0_eq] at hS0_nn hS0_dom hS0_im
  have hS2_eq : S2 = star S1 := by
    have hinv1 : (lift34 c3Perm7)⁻¹ = lift34 c3Perm7⁻¹ := (map_inv lift34 c3Perm7).symm
    have hinv2 : (lift34 c3Perm7⁻¹)⁻¹ = lift34 c3Perm7 := by
      rw [← map_inv lift34 c3Perm7⁻¹, inv_inv]
    let eV : V4_sub ≃ V4_sub :=
      ⟨fun v => ⟨(v.1 * lift34 c3Perm7)⁻¹ * (lift34 c3Perm7⁻¹)⁻¹, by
          have h1 : (v.1 * lift34 c3Perm7)⁻¹ * (lift34 c3Perm7⁻¹)⁻¹ =
              lift34 c3Perm7⁻¹ * v.1⁻¹ * lift34 c3Perm7 := by
            rw [_root_.mul_inv_rev, hinv1, hinv2, mul_assoc]
          have hv := v.2
          rw [mem_V4_sub_iff] at hv ⊢
          rw [h1]
          rcases hv with h | h | h | h <;> rw [h] <;> decide⟩,
       fun u => ⟨(lift34 c3Perm7 * u.1 * lift34 c3Perm7⁻¹)⁻¹, by
          have hu := u.2
          rw [mem_V4_sub_iff] at hu ⊢
          rcases hu with h | h | h | h <;> rw [h] <;> decide⟩,
       fun v => Subtype.ext (by
         change (lift34 c3Perm7 * ((v.1 * lift34 c3Perm7)⁻¹ * (lift34 c3Perm7⁻¹)⁻¹) *
           lift34 c3Perm7⁻¹)⁻¹ = v.1
         rw [hinv2, ← hinv1]; group),
       fun u => Subtype.ext (by
         change ((lift34 c3Perm7 * u.1 * lift34 c3Perm7⁻¹)⁻¹ * lift34 c3Perm7)⁻¹ *
           (lift34 c3Perm7⁻¹)⁻¹ = u.1
         rw [hinv2, ← hinv1]; group)⟩
    have hsum_inv : S2 = ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7)⁻¹ := by
      refine (Fintype.sum_equiv eV (fun v => permProd A1 (v.1 * lift34 c3Perm7)⁻¹)
        (fun u => permProd A1 (u.1 * lift34 c3Perm7⁻¹)) fun v => ?_).symm
      congr 1
      change (v.1 * lift34 c3Perm7)⁻¹ =
        ((v.1 * lift34 c3Perm7)⁻¹ * (lift34 c3Perm7⁻¹)⁻¹) * lift34 c3Perm7⁻¹
      simp [mul_assoc]
    rw [hsum_inv]
    change ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7)⁻¹ = starRingEnd ℂ S1
    simp only [S1, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact permProd_inv_star_of_isHermitian hA1.isHermitian (v.1 * lift34 c3Perm7)
  have hA4_nn : ∀ k : Fin 3, 0 ≤ S0.re + 2 * (omegaA4 ^ k.1 * S1).re := fun k => by
    let φk : alternatingGroup (Fin 4) →* ℂ :=
      { toFun := fun α => c3CharHom7 k ⟨quotV4Hom α.1, by
          change Equiv.Perm.sign (quotV4Hom α.1) = 1
          have hα := α.2
          change Equiv.Perm.sign α.1 = 1 at hα
          have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
              Equiv.Perm.sign (quotV4Hom x) = 1 := by decide
          exact hd α.1 hα⟩
        map_one' := by
          change c3CharHom7 k ⟨quotV4Hom 1, _⟩ = 1
          have hsub : ∀ p, (⟨quotV4Hom 1, p⟩ : alternatingGroup (Fin 3)) = 1 := fun p =>
            Subtype.ext (map_one quotV4Hom)
          rw [hsub _, map_one]
        map_mul' := fun a b => by
          change c3CharHom7 k ⟨quotV4Hom (a.1 * b.1), _⟩ =
            c3CharHom7 k ⟨quotV4Hom a.1, _⟩ * c3CharHom7 k ⟨quotV4Hom b.1, _⟩
          rw [← map_mul (c3CharHom7 k)]
          congr 1; apply Subtype.ext; exact map_mul quotV4Hom a.1 b.1 }
    have hnn := d_chi_H_re_nonneg_of_finrank_pos (rep1D φk) (by simp) hA1
    have heq : d_chi_H (alternatingGroup (Fin 4)) (rep1D φk).character A1 =
        S0 + omegaA4 ^ k.1 * S1 + omegaA4 ^ (k.1 * 2) * S2 := by
      rw [d_chi_H_eq]
      have h1 : (rep1D φk).character 1 = 1 := by rw [rep1D_character]; exact map_one φk
      rw [h1, inv_one, one_mul]
      have hch : ∀ α : alternatingGroup (Fin 4), (rep1D φk).character α = φk α := fun α =>
        rep1D_character φk α
      simp_rw [hch]
      rw [← Fintype.sum_equiv eA4_equiv _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_three]
      have hc_all : ∀ (v : V4_sub) (j : Fin 3), φk (eA4_equiv (v, j)) = omegaA4 ^ (k.1 * j.1) := fun v j => by
        change c3CharHom7 k ⟨quotV4Hom (eA4_equiv (v, j)).1, _⟩ = omegaA4 ^ (k.1 * j.1)
        have hsub : ∀ p, (⟨quotV4Hom (eA4_equiv (v, j)).1, p⟩ : alternatingGroup (Fin 3)) = c3Elem7 j := fun p =>
          Subtype.ext (quotV4Hom_eA4 v j)
        rw [hsub _]
        simp [c3CharHom7, c3Idx7_left]
      have hterm0 : ∑ v : V4_sub, φk (eA4_equiv (v, 0)) * permProd A1 (eA4_equiv (v, 0)).1 = S0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hc_all v 0]; simp [eA4_equiv, c3Elem7]
      have hterm1 : ∑ v : V4_sub, φk (eA4_equiv (v, 1)) * permProd A1 (eA4_equiv (v, 1)).1 = omegaA4 ^ k.1 * S1 := by
        dsimp only [S1]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hc_all v 1, Fin.val_one, mul_one]; rfl
      have hterm2 : ∑ v : V4_sub, φk (eA4_equiv (v, 2)) * permProd A1 (eA4_equiv (v, 2)).1 = omegaA4 ^ (k.1 * 2) * S2 := by
        dsimp only [S2]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hc_all v 2, Fin.val_two]
        change omegaA4 ^ (k.1 * 2) * permProd A1 (v.1 * lift34 (c3Elem7 2).1) =
          omegaA4 ^ (k.1 * 2) * permProd A1 (v.1 * lift34 c3Perm7⁻¹)
        rw [show (c3Elem7 2).1 = c3Perm7⁻¹ by decide]
      rw [hterm0, hterm1, hterm2, add_assoc]
    rw [heq, hS2_eq, add_assoc] at hnn
    have hom_star1 : star omegaA4 = omegaA4 ^ 2 := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      apply Complex.ext
      · simp [omegaA4, pow_two, Complex.mul_re]; linarith
      · simp [omegaA4, pow_two, Complex.mul_im]; ring
    have hconj_eq : omegaA4 ^ (k.1 * 2) * star S1 = star (omegaA4 ^ k.1 * S1) := by
      rw [star_mul']
      have hom_star : star (omegaA4 ^ k.1) = omegaA4 ^ (k.1 * 2) := by
        fin_cases k
        · simp
        · simp [hom_star1]
        · rw [star_pow, hom_star1, ← pow_mul]
      rw [hom_star, mul_comm]
    rw [hconj_eq] at hnn
    have hre : (S0 + (omegaA4 ^ k.1 * S1 + star (omegaA4 ^ k.1 * S1))).re =
        S0.re + 2 * (omegaA4 ^ k.1 * S1).re := by
      change (S0 + (omegaA4 ^ k.1 * S1 + starRingEnd ℂ (omegaA4 ^ k.1 * S1))).re = _
      rw [Complex.add_re, Complex.add_re, Complex.conj_re]; ring
    linarith [hnn]
  have hnorm : ‖S1‖ ≤ S0.re := triangle_norm_le_real hS0_nn
    (by simpa using hA4_nn 0) (by simpa using hA4_nn 1) (by simpa using hA4_nn 2)
  exact ⟨hS0_im, hS0_nn, hS0_dom, hS2_eq, hnorm⟩

/-- **Subcase 3c-i (`#72`):** Canonical `A_4` graph `H = {embed43 α (quotV4Hom α) | α ∈ A_4}`. -/
private theorem dominance_of_canon72
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (hH : ∀ τ, τ ∈ H ↔ ∃ α ∈ alternatingGroup (Fin 4), embed43 α (quotV4Hom α) = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  by_cases hdiag0 : ∃ i : Fin 7, (A i i).re ≤ 0
  · rcases hdiag0 with ⟨i, hi⟩
    have hz : d_chi_H H ρ.character A = 0 := by
      rw [d_chi_H_eq]
      have hsum : ∑ σ : H, ρ.character σ * permProd A σ.1 = 0 :=
        Finset.sum_eq_zero fun σ _ => by rw [permProd_eq_zero_of_diag_re_zero hA hi σ.1, mul_zero]
      rw [hsum, mul_zero]
    rw [hz, Complex.zero_re]
    exact orderN_permanent_re_nonneg hA
  push Not at hdiag0
  let e72 : alternatingGroup (Fin 4) ≃* H :=
    { toFun := fun α => ⟨embed43 α.1 (quotV4Hom α.1), (hH _).mpr ⟨α.1, α.2, rfl⟩⟩
      invFun := fun g =>
        let h := (hH g.1).mp g.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      left_inv := fun α => Subtype.ext (by
        have h := (hH (embed43 α.1 (quotV4Hom α.1))).mp ((hH _).mpr ⟨α.1, α.2, rfl⟩)
        exact (embed43_injective (Classical.choose_spec h).2).1)
      right_inv := fun g => Subtype.ext (by
        have h := (hH g.1).mp g.2
        exact (Classical.choose_spec h).2)
      map_mul' := fun a b => Subtype.ext (by
        change embed43 (a.1 * b.1) (quotV4Hom (a.1 * b.1)) =
          embed43 a.1 (quotV4Hom a.1) * embed43 b.1 (quotV4Hom b.1)
        rw [map_mul quotV4Hom, embed43_mul]) }
  let ρA : Representation ℂ (alternatingGroup (Fin 4)) V := transportRep e72 ρ
  have : Representation.IsIrreducible ρA := transportRep_isIrreducible e72 ρ
  let A1 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![4, 5, 6] ![4, 5, 6]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2, 3]
  have hA2 : A2.PosSemidef := hA.submatrix ![4, 5, 6]
  have hposA2 : ∀ i : Fin 3, 0 < (A2 i i).re := fun i => by fin_cases i <;> simp [A2, hdiag0]
  let B2 := normalizeDiag3_7 A2
  have hB2 : B2.PosSemidef := normalizeDiag3_7_posSemidef hA2
  have hB2_diag : ∀ i : Fin 3, B2 i i = 1 := normalizeDiag3_7_diag hA2 hposA2
  let D2 : ℝ := (A2 0 0).re * (A2 1 1).re * (A2 2 2).re
  have hD2_pos : 0 < D2 := mul_pos (mul_pos (hposA2 0) (hposA2 1)) (hposA2 2)
  have hA2_perm : A2.permanent.re = D2 * B2.permanent.re := by
    have hpe : A2.permanent = (D2 : ℂ) * B2.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => permProd_normalizeDiag3_7 hA2 hposA2 β
    rw [hpe, Complex.re_ofReal_mul]
  have hblk := lieb_block_4_3 hA
  have hA1_pnn := orderN_permanent_re_nonneg hA1
  have hA1_pim := permanent_im_eq_zero hA1.isHermitian
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hblk_re : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, hA1_pim, hA2_pim]
  have hB2_perm4 := per3_unit_ge_four_norm_z hB2 hB2_diag
  have hV4_A4 : V4_sub ≤ alternatingGroup (Fin 4) := fun v hv => v4_even v hv
  rcases v4_sum_schur_cases (alternatingGroup (Fin 4)) hV4_A4 ρA with ⟨hv1, hv2, hv3⟩ | hT
  · -- Case 1: `V4_sub` acts trivially on `V`, so `ρA` is a 1D character of `A_4 / V_4 ≅ A_3`
    have hρA_V4 : ∀ v : V4_sub, ρA ⟨v.1, hV4_A4 v.2⟩ = 1 := fun ⟨v, hv⟩ => by
      rw [mem_V4_sub_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact map_one ρA
      · exact hv1
      · exact hv2
      · exact hv3
    have hc3_even : lift34 c3Perm7 ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    let cA4 : alternatingGroup (Fin 4) := ⟨lift34 c3Perm7, hc3_even⟩
    have hcomm_c : ∀ α : alternatingGroup (Fin 4), ρA α * ρA cA4 = ρA cA4 * ρA α := fun ⟨α, hα⟩ => by
      have hconj_v : (α * cA4.1) * (cA4.1 * α)⁻¹ ∈ V4_sub := by
        change quotV4Hom ((α * cA4.1) * (cA4.1 * α)⁻¹) = 1
        rw [map_mul, map_mul, map_inv, map_mul]
        have hc : quotV4Hom cA4.1 = c3Perm7 := quotV4Hom_lift34 c3Perm7
        have hq : Equiv.Perm.sign (quotV4Hom α) = 1 := by
          change Equiv.Perm.sign α = 1 at hα
          have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
              Equiv.Perm.sign (quotV4Hom x) = 1 := by decide
          exact hd α hα
        rcases perm3_cases_7 (quotV4Hom α) with h | h | h | h | h | h <;>
          first | (rw [h, hc]; decide) | (exfalso; rw [h] at hq; exact absurd hq (by decide))
      have h1 : ρA ((⟨α, hα⟩ * cA4) * (cA4 * ⟨α, hα⟩)⁻¹) = 1 :=
        hρA_V4 ⟨_, hconj_v⟩
      calc
        ρA ⟨α, hα⟩ * ρA cA4 = ρA (⟨α, hα⟩ * cA4) := (map_mul ρA _ _).symm
        _ = ρA (((⟨α, hα⟩ * cA4) * (cA4 * ⟨α, hα⟩)⁻¹) * (cA4 * ⟨α, hα⟩)) := by
              congr 1; simp [mul_assoc]
        _ = ρA ((⟨α, hα⟩ * cA4) * (cA4 * ⟨α, hα⟩)⁻¹) * ρA (cA4 * ⟨α, hα⟩) := map_mul ρA _ _
        _ = 1 * ρA (cA4 * ⟨α, hα⟩) := by rw [h1]
        _ = ρA cA4 * ρA ⟨α, hα⟩ := by rw [one_mul, map_mul ρA]
    obtain ⟨ζ, hζ⟩ := schur_linearMap_eq_smul ρA (ρA cA4) hcomm_c
    have hc3 : cA4 ^ 3 = 1 := Subtype.ext (by change (lift34 c3Perm7) ^ 3 = 1; decide)
    have hζ3 : ζ ^ 3 = 1 := by
      have hpow : ρA (cA4 ^ 3) = (ζ ^ 3) • LinearMap.id := by
        rw [map_pow, hζ]; ext1 v; simp [pow_succ, mul_smul]
      rw [hc3, map_one] at hpow
      have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρA
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hpow
      change v = (ζ ^ 3) • v at hv'
      have hsub : (ζ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
    have hζ_cases : ζ = 1 ∨ ζ = omegaA4 ∨ ζ = omegaA4 ^ 2 := by
      have hfac : (ζ - 1) * (ζ - omegaA4) * (ζ - omegaA4 ^ 2) = 0 := by
        linear_combination hζ3 - (ζ ^ 2 - ζ) * omegaA4_cyclotomic + (ζ - 1) * omegaA4_cube
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; left; exact sub_eq_zero.mp h2
      · right; right; exact sub_eq_zero.mp h3
    obtain ⟨hS0_im, hS0_nn, hS0_dom, hS2_eq, hnormS1⟩ := v4_coset_identities A1 hA1
    let S0 := ∑ v : V4_sub, permProd A1 v.1
    let S1 := ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7)
    let S2 := ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7⁻¹)
    let z := B2 0 1 * B2 1 2 * B2 2 0
    have hB2_1 : permProd B2 1 = 1 := by
      simp [permProd, hB2_diag]
    have hB2_c : permProd B2 c3Perm7 = z := by
      simp [c3Perm7, permProd, Fin.prod_univ_three, z]
    have hB2_ci : permProd B2 c3Perm7⁻¹ = star z := by
      rw [permProd_inv_star_of_isHermitian hB2.isHermitian c3Perm7, hB2_c]
    have hch_v0 : ∀ v : V4_sub, ρA.character (eA4_equiv (v, 0)) = ρA.character 1 := fun v => by
      have heq : eA4_equiv (v, 0) = ⟨v.1, hV4_A4 v.2⟩ := Subtype.ext (by simp [eA4_equiv, c3Elem7])
      rw [heq]; change (LinearMap.trace ℂ V) (ρA ⟨v.1, hV4_A4 v.2⟩) = _
      rw [hρA_V4 v, ← map_one ρA]; rfl
    have hch_v1 : ∀ v : V4_sub, ρA.character (eA4_equiv (v, 1)) = ζ * ρA.character 1 := fun v => by
      have heq : eA4_equiv (v, 1) = ⟨v.1, hV4_A4 v.2⟩ * cA4 := Subtype.ext (by simp [eA4_equiv, c3Elem7, cA4])
      change (LinearMap.trace ℂ V) (ρA (eA4_equiv (v, 1))) = _
      rw [heq, map_mul ρA, hρA_V4 v, one_mul, hζ, map_smul, smul_eq_mul, LinearMap.trace_id,
        Representation.char_one]
    have hch_v2 : ∀ v : V4_sub, ρA.character (eA4_equiv (v, 2)) = ζ ^ 2 * ρA.character 1 := fun v => by
      have heq : eA4_equiv (v, 2) = ⟨v.1, hV4_A4 v.2⟩ * (cA4 * cA4) := Subtype.ext (by
        simp [eA4_equiv, c3Elem7, cA4, lift34.map_mul])
      change (LinearMap.trace ℂ V) (ρA (eA4_equiv (v, 2))) = _
      rw [heq, map_mul ρA, hρA_V4 v, one_mul, map_mul ρA, hζ]
      have hmul : (ζ • (LinearMap.id : V →ₗ[ℂ] V)) * (ζ • LinearMap.id) = (ζ ^ 2) • LinearMap.id := by
        have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
        rw [h1id, smul_mul_smul_comm, one_mul, ← pow_two]
      rw [hmul, map_smul, smul_eq_mul, LinearMap.trace_id, Representation.char_one]
    have hfact : d_chi_H H ρ.character A = (D2 : ℂ) * (S0 + (ζ * S1 * z + star (ζ * S1 * z))) := by
      rw [d_chi_H_eq]
      have h1 : ρ.character 1 = ρA.character 1 := by
        change ρ.character 1 = ρ.character (e72 1); rw [map_one e72]
      rw [h1]
      rw [← Fintype.sum_equiv e72.toEquiv (fun α => ρA.character α * permProd A (e72 α).1)
        (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl)]
      rw [← Fintype.sum_equiv eA4_equiv (fun p => ρA.character (eA4_equiv p) * permProd A (e72 (eA4_equiv p)).1)
        (fun α => ρA.character α * permProd A (e72 α).1) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_three]
      have hpp : ∀ v : V4_sub, ∀ j : Fin 3,
          permProd A (e72 (eA4_equiv (v, j))).1 =
            (D2 : ℂ) * (permProd A1 (v.1 * lift34 (c3Elem7 j).1) * permProd B2 (c3Elem7 j).1) := fun v j => by
        change permProd A (embed43 (v.1 * lift34 (c3Elem7 j).1)
            (quotV4Hom (v.1 * lift34 (c3Elem7 j).1))) = _
        rw [permProd_embed43, map_mul quotV4Hom, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul,
          permProd_normalizeDiag3_7 hA2 hposA2]
        ring
      have hsum0 : ∑ v : V4_sub, ρA.character (eA4_equiv (v, 0)) * permProd A (e72 (eA4_equiv (v, 0))).1 =
          ρA.character 1 * (D2 : ℂ) * S0 := by
        dsimp only [S0]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hch_v0 v, hpp v 0, show (c3Elem7 0).1 = 1 from rfl, hB2_1]; simp; ring
      have hsum1 : ∑ v : V4_sub, ρA.character (eA4_equiv (v, 1)) * permProd A (e72 (eA4_equiv (v, 1))).1 =
          ρA.character 1 * (D2 : ℂ) * (ζ * S1 * z) := by
        rw [show ρA.character 1 * (D2 : ℂ) * (ζ * S1 * z) = (ρA.character 1 * (D2 : ℂ) * ζ * z) * S1 by ring]
        dsimp only [S1]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hch_v1 v, hpp v 1, show (c3Elem7 1).1 = c3Perm7 from rfl, hB2_c]; ring
      have hsum2 : ∑ v : V4_sub, ρA.character (eA4_equiv (v, 2)) * permProd A (e72 (eA4_equiv (v, 2))).1 =
          ρA.character 1 * (D2 : ℂ) * (ζ ^ 2 * S2 * star z) := by
        rw [show ρA.character 1 * (D2 : ℂ) * (ζ ^ 2 * S2 * star z) =
          (ρA.character 1 * (D2 : ℂ) * ζ ^ 2 * star z) * S2 by ring]
        dsimp only [S2]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hch_v2 v, hpp v 2, show (c3Elem7 2).1 = c3Perm7⁻¹ by decide, hB2_ci]; ring
      have hstar_term : ζ ^ 2 * S2 * star z = star (ζ * S1 * z) := by
        dsimp only [S1, S2]
        rw [hS2_eq]
        have hom_star1 : star omegaA4 = omegaA4 ^ 2 := by
          have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          apply Complex.ext
          · simp [omegaA4, pow_two, Complex.mul_re]; linarith
          · simp [omegaA4, pow_two, Complex.mul_im]; ring
        have hζ_star : star ζ = ζ ^ 2 := by
          rcases hζ_cases with rfl | rfl | rfl
          · simp
          · exact hom_star1
          · rw [star_pow, hom_star1]
        simp only [star_mul']
        rw [hζ_star]
        try ring
      rw [hsum0, hsum1, hsum2, hstar_term]
      have h1_ne : ρA.character 1 ≠ 0 := by
        have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρA
        simp [Representation.char_one, hpos.ne']
      field_simp [h1_ne]; ring
    rw [hfact]
    have hre : ((D2 : ℂ) * (S0 + (ζ * S1 * z + star (ζ * S1 * z)))).re =
        D2 * (S0.re + 2 * (ζ * S1 * z).re) := by
      change ((D2 : ℂ) * (S0 + (ζ * S1 * z + starRingEnd ℂ (ζ * S1 * z)))).re = _
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
    rw [hre]
    have hom_norm1 : ‖omegaA4‖ = 1 := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have h1 : ‖omegaA4‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [omegaA4, Complex.normSq_apply]
        linarith
      nlinarith [norm_nonneg omegaA4]
    have hζ_norm : ‖ζ‖ = 1 := by
      rcases hζ_cases with rfl | rfl | rfl
      · simp
      · exact hom_norm1
      · rw [norm_pow, hom_norm1, one_pow]
    have hre_bnd : (ζ * S1 * z).re ≤ ‖S1‖ * ‖z‖ := by
      calc
        (ζ * S1 * z).re ≤ ‖ζ * S1 * z‖ := Complex.re_le_norm _
        _ = ‖ζ‖ * ‖S1‖ * ‖z‖ := by rw [norm_mul, norm_mul]
        _ = ‖S1‖ * ‖z‖ := by rw [hζ_norm, one_mul]
    have hprod_bnd : S0.re + 2 * (ζ * S1 * z).re ≤ A1.permanent.re * B2.permanent.re := by
      calc
        S0.re + 2 * (ζ * S1 * z).re
            ≤ S0.re + 2 * (‖S1‖ * ‖z‖) := by linarith
        _ ≤ A1.permanent.re + 2 * (A1.permanent.re * ‖z‖) := by
              have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
              nlinarith [hS0_dom, hnormS1]
        _ ≤ A1.permanent.re * (1 + 4 * ‖z‖) := by
              have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
              nlinarith [hA1_pnn]
        _ ≤ A1.permanent.re * B2.permanent.re :=
              mul_le_mul_of_nonneg_left hB2_perm4 hA1_pnn
    have hfinal : D2 * (S0.re + 2 * (ζ * S1 * z).re) ≤ A1.permanent.re * (D2 * B2.permanent.re) := by
      have hm := mul_le_mul_of_nonneg_left hprod_bnd hD2_pos.le
      linarith
    rw [← hA2_perm] at hfinal
    linarith [hfinal, hblk, hblk_re]
  · -- Case 2: `T = -LinearMap.id`, so `ρA.character α = 0` for all `α ∉ V4_sub`
    have hsum0 : 1 + ρA ⟨v1_4, hV4_A4 ((mem_V4_sub_iff v1_4).mpr (Or.inr (Or.inl rfl)))⟩ +
        ρA ⟨v2_4, hV4_A4 ((mem_V4_sub_iff v2_4).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩ +
        ρA ⟨v3_4, hV4_A4 ((mem_V4_sub_iff v3_4).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩ = 0 := by
      have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
      rw [add_assoc, add_assoc, ← add_assoc (ρA _), hT, h1id, add_neg_cancel]
    have hvanish : ∀ α : alternatingGroup (Fin 4), α.1 ∉ V4_sub → ρA.character α = 0 := fun ⟨α, hα⟩ hn => by
      have hconj : (v1_4 * α * v1_4⁻¹ = v3_4 * α ∧ v2_4 * α * v2_4⁻¹ = v1_4 * α ∧
          v3_4 * α * v3_4⁻¹ = v2_4 * α) ∨
          (v1_4 * α * v1_4⁻¹ = v2_4 * α ∧ v2_4 * α * v2_4⁻¹ = v3_4 * α ∧
          v3_4 * α * v3_4⁻¹ = v1_4 * α) := by
        have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
            quotV4Hom x ≠ 1 →
            (v1_4 * x * v1_4⁻¹ = v3_4 * x ∧ v2_4 * x * v2_4⁻¹ = v1_4 * x ∧ v3_4 * x * v3_4⁻¹ = v2_4 * x) ∨
            (v1_4 * x * v1_4⁻¹ = v2_4 * x ∧ v2_4 * x * v2_4⁻¹ = v3_4 * x ∧ v3_4 * x * v3_4⁻¹ = v1_4 * x) := by
          decide
        exact hd α hα (fun hq => hn (quotV4Hom.mem_ker.mpr hq))
      let gv1 : alternatingGroup (Fin 4) := ⟨v1_4, hV4_A4 ((mem_V4_sub_iff v1_4).mpr (Or.inr (Or.inl rfl)))⟩
      let gv2 : alternatingGroup (Fin 4) := ⟨v2_4, hV4_A4 ((mem_V4_sub_iff v2_4).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
      let gv3 : alternatingGroup (Fin 4) := ⟨v3_4, hV4_A4 ((mem_V4_sub_iff v3_4).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩
      have htr_eq : ∀ g : alternatingGroup (Fin 4), ρA.character (g * ⟨α, hα⟩ * g⁻¹) = ρA.character ⟨α, hα⟩ := fun g => by
        change (LinearMap.trace ℂ V) (ρA (g * ⟨α, hα⟩ * g⁻¹)) = _
        rw [map_mul ρA, map_mul ρA, LinearMap.trace_mul_cycle, ← map_mul ρA, inv_mul_cancel, map_one ρA, one_mul]; rfl
      have hlin : (1 + ρA gv1 + ρA gv2 + ρA gv3) * ρA ⟨α, hα⟩ = 0 := by
        rw [hsum0, zero_mul]
      have hsum_tr := congr_arg (LinearMap.trace ℂ V) hlin
      simp only [add_mul, one_mul, map_add, map_zero, ← map_mul ρA] at hsum_tr
      have h4tr : (4 : ℂ) * ρA.character ⟨α, hα⟩ = 0 := by
        rcases hconj with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · have e1 : (gv1 * ⟨α, hα⟩ * gv1⁻¹) = gv3 * ⟨α, hα⟩ := Subtype.ext c1
          have e2 : (gv2 * ⟨α, hα⟩ * gv2⁻¹) = gv1 * ⟨α, hα⟩ := Subtype.ext c2
          have e3 : (gv3 * ⟨α, hα⟩ * gv3⁻¹) = gv2 * ⟨α, hα⟩ := Subtype.ext c3
          change ρA.character ⟨α, hα⟩ + ρA.character (gv1 * ⟨α, hα⟩) + ρA.character (gv2 * ⟨α, hα⟩) +
            ρA.character (gv3 * ⟨α, hα⟩) = 0 at hsum_tr
          have h41 : ρA.character (gv1 * ⟨α, hα⟩) = ρA.character ⟨α, hα⟩ := by rw [← e2, htr_eq gv2]
          have h42 : ρA.character (gv2 * ⟨α, hα⟩) = ρA.character ⟨α, hα⟩ := by rw [← e3, htr_eq gv3]
          have h43 : ρA.character (gv3 * ⟨α, hα⟩) = ρA.character ⟨α, hα⟩ := by rw [← e1, htr_eq gv1]
          rw [h41, h42, h43] at hsum_tr
          linear_combination hsum_tr
        · have e1 : (gv1 * ⟨α, hα⟩ * gv1⁻¹) = gv2 * ⟨α, hα⟩ := Subtype.ext c1
          have e2 : (gv2 * ⟨α, hα⟩ * gv2⁻¹) = gv3 * ⟨α, hα⟩ := Subtype.ext c2
          have e3 : (gv3 * ⟨α, hα⟩ * gv3⁻¹) = gv1 * ⟨α, hα⟩ := Subtype.ext c3
          change ρA.character ⟨α, hα⟩ + ρA.character (gv1 * ⟨α, hα⟩) + ρA.character (gv2 * ⟨α, hα⟩) +
            ρA.character (gv3 * ⟨α, hα⟩) = 0 at hsum_tr
          have h41 : ρA.character (gv1 * ⟨α, hα⟩) = ρA.character ⟨α, hα⟩ := by rw [← e3, htr_eq gv3]
          have h42 : ρA.character (gv2 * ⟨α, hα⟩) = ρA.character ⟨α, hα⟩ := by rw [← e1, htr_eq gv1]
          have h43 : ρA.character (gv3 * ⟨α, hα⟩) = ρA.character ⟨α, hα⟩ := by rw [← e2, htr_eq gv2]
          rw [h41, h42, h43] at hsum_tr
          linear_combination hsum_tr
      exact (mul_eq_zero.mp h4tr).resolve_left (by norm_num)
    let inclV4 : V4_sub →* alternatingGroup (Fin 4) := Subgroup.inclusion hV4_A4
    let ρV4 : Representation ℂ V4_sub V := ρA.comp inclV4
    have hfact : d_chi_H H ρ.character A = (D2 : ℂ) * d_chi_H V4_sub ρV4.character A1 := by
      rw [d_chi_H_eq, d_chi_H_eq]
      have h1 : ρ.character 1 = ρV4.character 1 := by
        change ρ.character 1 = ρ.character (e72 (inclV4 1)); rw [map_one inclV4, map_one e72]
      rw [h1]
      rw [← Fintype.sum_equiv e72.toEquiv (fun α => ρA.character α * permProd A (e72 α).1)
        (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl)]
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (alternatingGroup (Fin 4))))
        (p := fun α => α.1 ∈ V4_sub)]
      have hzero : (∑ α ∈ Finset.univ.filter (fun α : alternatingGroup (Fin 4) => ¬ α.1 ∈ V4_sub),
          ρA.character α * permProd A (e72 α).1) = 0 := Finset.sum_eq_zero fun α hα => by
        rw [hvanish α (Finset.mem_filter.mp hα).2, zero_mul]
      rw [hzero, add_zero]
      have hbij : (∑ α ∈ Finset.univ.filter (fun α : alternatingGroup (Fin 4) => α.1 ∈ V4_sub),
          ρA.character α * permProd A (e72 α).1) =
          (D2 : ℂ) * ∑ v : V4_sub, ρV4.character v * permProd A1 v.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij'
          (fun α hα => (⟨α.1, (Finset.mem_filter.mp hα).2⟩ : V4_sub))
          (fun v _ => inclV4 v)
          (fun _ _ => Finset.mem_univ _)
          (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
          (fun _ _ => Subtype.ext rfl)
          (fun _ _ => Subtype.ext rfl)
          fun α hα => ?_
        have hmem : α.1 ∈ V4_sub := (Finset.mem_filter.mp hα).2
        have hq : quotV4Hom α.1 = 1 := quotV4Hom.mem_ker.mpr hmem
        have hB1 : permProd B2 1 = 1 := by simp [permProd, hB2_diag]
        have hpp : permProd A (e72 α).1 = (D2 : ℂ) * permProd A1 α.1 := by
          change permProd A (embed43 α.1 (quotV4Hom α.1)) = _
          rw [permProd_embed43, hq, permProd_normalizeDiag3_7 hA2 hposA2, hB1, mul_one]; ring
        rw [hpp]; change ρA.character α * ((D2 : ℂ) * permProd A1 α.1) = _
        have hch : ρA.character α = ρV4.character ⟨α.1, hmem⟩ := rfl
        rw [hch]; ring
      rw [hbij]; ring
    have hposV : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρA
    have ⟨hv_nn, hv_dom⟩ := order4_any_rep_bounds_univ V4_sub ρV4 hposV hA1
    have hv_im := d_chi_H_im_eq_zero ρV4 hA1.isHermitian
    rw [hfact, Complex.re_ofReal_mul]
    have h1_le_B2 : 1 ≤ B2.permanent.re := by linarith [norm_nonneg (B2 0 1 * B2 1 2 * B2 2 0), hB2_perm4]
    have hm1 : D2 * (d_chi_H V4_sub ρV4.character A1).re ≤ D2 * A1.permanent.re :=
      mul_le_mul_of_nonneg_left hv_dom hD2_pos.le
    have hm2 : D2 * A1.permanent.re ≤ D2 * (A1.permanent.re * B2.permanent.re) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA1_pnn h1_le_B2) hD2_pos.le
    have hD2_perm : D2 * (A1.permanent.re * B2.permanent.re) = A1.permanent.re * A2.permanent.re := by
      rw [hA2_perm]; ring
    linarith [hm1, hm2, hD2_perm, hblk, hblk_re]

/-! ### Subcase 3c-ii (`#76`): Canonical `S_4` graph `H = {embed43 α (quotV4Hom α) | α ∈ S_4}` -/

private def sw3Fun (k : Fin 3) : Equiv.Perm (Fin 3) :=
  match k with
  | ⟨0, _⟩ => sw01_7
  | ⟨1, _⟩ => sw01_7 * c3Perm7
  | ⟨2, _⟩ => sw01_7 * c3Perm7⁻¹

private lemma sw3Fun_sq (k : Fin 3) : sw3Fun k * sw3Fun k = 1 := by
  fin_cases k <;> decide

private lemma sw3Fun_ne_one (k : Fin 3) : sw3Fun k ≠ 1 := by
  fin_cases k <;> decide

private lemma sw3Fun_cases (β : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign β = -1 ↔ β = sw3Fun 0 ∨ β = sw3Fun 1 ∨ β = sw3Fun 2 := by
  rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private noncomputable def D4_sub (k : Fin 3) : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {α | quotV4Hom α = 1 ∨ quotV4Hom α = sw3Fun k}
  one_mem' := Or.inl (map_one quotV4Hom)
  mul_mem' {a b} ha hb := by
    have hsq := sw3Fun_sq k
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      [left; right; right; left] <;>
      simp [map_mul, ha, hb, hsq]
  inv_mem' {a} ha := by
    have hinv : (sw3Fun k)⁻¹ = sw3Fun k := by
      rw [inv_eq_iff_mul_eq_one]; exact sw3Fun_sq k
    rcases ha with ha | ha <;> [left; right] <;> simp [map_inv, ha, hinv]

private lemma V4_le_D4_sub (k : Fin 3) : V4_sub ≤ D4_sub k := fun _ hv => Or.inl (quotV4Hom.mem_ker.mp hv)

private noncomputable def D4_sgnHom (k : Fin 3) : D4_sub k →* ℂ where
  toFun α := if quotV4Hom α.1 = 1 then 1 else -1
  map_one' := by simp [map_one]
  map_mul' a b := by
    have hne : sw3Fun k ≠ 1 := sw3Fun_ne_one k
    have hsq : sw3Fun k * sw3Fun k = 1 := sw3Fun_sq k
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;>
      simp [map_mul, ha, hb, hne, hsq]

private lemma trace_proj_restrict {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] V) (hP2 : P * P = P) :
    (LinearMap.trace ℂ V) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) ∧
    ∀ (f : V →ₗ[ℂ] V) (hf : ∀ v ∈ LinearMap.range P, f v ∈ LinearMap.range P),
      (LinearMap.trace ℂ V) (f * P) = (LinearMap.trace ℂ (LinearMap.range P)) (f.restrict hf) := by
  let Q : V →ₗ[ℂ] V := 1 - P
  have hPQ_add : P + Q = 1 := by simp [Q]
  have hQ2 : Q * Q = Q := by
    simp only [Q, mul_sub, sub_mul, one_mul, mul_one, hP2]; abel
  have hPQ0 : P * Q = 0 := by simp [Q, mul_sub, mul_one, hP2]
  have hQP0 : Q * P = 0 := by simp [Q, sub_mul, one_mul, hP2]
  let W1 := LinearMap.range P
  let W2 := LinearMap.range Q
  have hdisj : Disjoint W1 W2 := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rcases hv1 with ⟨x, rfl⟩
    rcases hv2 with ⟨y, hy⟩
    have h1 : P (Q y) = 0 := congr_arg (fun T : V →ₗ[ℂ] V => T y) hPQ0
    have h2 : P (P x) = P x := congr_arg (fun T : V →ₗ[ℂ] V => T x) hP2
    calc P x = P (P x) := h2.symm
      _ = P (Q y) := by rw [hy]
      _ = 0 := h1
  have hcod : W1 ⊔ W2 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = P v + Q v := by
      have h := congr_arg (fun T : V →ₗ[ℂ] V => T v) hPQ_add.symm
      simpa using h
    rw [hv]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hcompl : IsCompl W1 W2 := ⟨hdisj, codisjoint_iff.mpr hcod⟩
  let eW := Submodule.prodEquivOfIsCompl W1 W2 hcompl
  let d1 := Module.finrank ℂ W1
  let d2 := Module.finrank ℂ W2
  let b1 := Module.finBasis ℂ W1
  let b2 := Module.finBasis ℂ W2
  let b12 : Module.Basis (Fin d1 ⊕ Fin d2) ℂ V := (Module.Basis.prod b1 b2).map eW
  have hP_on1 : ∀ w : W1, P w.1 = w.1 := fun ⟨w, ⟨x, hx⟩⟩ => by
    subst hx; exact congr_arg (fun T : V →ₗ[ℂ] V => T x) hP2
  have hP_on2 : ∀ w : W2, P w.1 = 0 := fun ⟨w, ⟨y, hy⟩⟩ => by
    subst hy; exact congr_arg (fun T : V →ₗ[ℂ] V => T y) hPQ0
  have hsplit : ∀ (f : V →ₗ[ℂ] V) (hf : ∀ v ∈ W1, f v ∈ W1),
      (LinearMap.trace ℂ V) (f * P) = (LinearMap.trace ℂ W1) (f.restrict hf) := fun f hf => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b12, LinearMap.trace_eq_matrix_trace ℂ b1]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
    have hL : ∀ i : Fin d1,
        b12.repr ((f * P) (b12 (Sum.inl i))) (Sum.inl i) =
          b1.repr ((f.restrict hf) (b1 i)) i := fun i => by
      have hb : b12 (Sum.inl i) = (b1 i).1 := by simp [b12, eW]
      rw [hb, Module.End.mul_apply, hP_on1 (b1 i)]
      have hew : f (b1 i).1 = eW ((f.restrict hf) (b1 i), 0) := by
        simp [eW, LinearMap.restrict_apply]
      rw [hew, show b12 = (b1.prod b2).map eW from rfl, Module.Basis.map_repr]
      simp [Module.Basis.prod_repr_inl]
    have hR : ∀ j : Fin d2,
        b12.repr ((f * P) (b12 (Sum.inr j))) (Sum.inr j) = 0 := fun j => by
      have hb : b12 (Sum.inr j) = (b2 j).1 := by simp [b12, eW]
      rw [hb, Module.End.mul_apply, hP_on2 (b2 j), map_zero, map_zero, Finsupp.zero_apply]
    simp_rw [hL, hR, Finset.sum_const_zero, add_zero]; rfl
  refine ⟨?_, hsplit⟩
  have hid := hsplit (1 : V →ₗ[ℂ] V) (fun v hv => hv)
  rw [one_mul, show (1 : V →ₗ[ℂ] V).restrict (fun v hv => hv) = 1 from rfl] at hid
  rw [hid]; simp [W1]

private lemma s4_neg_transp_bound
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρS : Representation ℂ (Equiv.Perm (Fin 4)) V) [Representation.IsIrreducible ρS]
    (hT : ρS v1_4 + ρS v2_4 + ρS v3_4 = -LinearMap.id)
    (k : Fin 3) {A1 : Matrix (Fin 4) (Fin 4) ℂ} (hA1 : A1.PosSemidef) :
    |(((Module.finrank ℂ V : ℂ)⁻¹ *
        ∑ v : V4_sub, ρS.character (v.1 * lift34 (sw3Fun k)) *
          permProd A1 (v.1 * lift34 (sw3Fun k))).re)| ≤
      (1 / 6 : ℝ) * A1.permanent.re := by
  let vk : Equiv.Perm (Fin 4) := match k with | ⟨0, _⟩ => v3_4 | ⟨1, _⟩ => v1_4 | ⟨2, _⟩ => v2_4
  let va : Equiv.Perm (Fin 4) := match k with | ⟨0, _⟩ => v1_4 | ⟨1, _⟩ => v2_4 | ⟨2, _⟩ => v3_4
  let vb : Equiv.Perm (Fin 4) := match k with | ⟨0, _⟩ => v2_4 | ⟨1, _⟩ => v3_4 | ⟨2, _⟩ => v1_4
  have hvk_mem : vk ∈ V4_sub := by fin_cases k <;> rw [mem_V4_sub_iff] <;> simp [vk]
  have hva_mem : va ∈ V4_sub := by fin_cases k <;> rw [mem_V4_sub_iff] <;> simp [va]
  have hvb_mem : vb ∈ V4_sub := by fin_cases k <;> rw [mem_V4_sub_iff] <;> simp [vb]
  have hvk2 : vk * vk = 1 := by fin_cases k <;> decide
  have hva2 : va * va = 1 := by fin_cases k <;> decide
  have hvb2 : vb * vb = 1 := by fin_cases k <;> decide
  have hka : vk * va = vb := by fin_cases k <;> decide
  have hak : va * vk = vb := by fin_cases k <;> decide
  have hkb : vk * vb = va := by fin_cases k <;> decide
  have hbk : vb * vk = va := by fin_cases k <;> decide
  have hab : va * vb = vk := by fin_cases k <;> decide
  have hba : vb * va = vk := by fin_cases k <;> decide
  have hsk : lift34 (sw3Fun k) * vk = vk * lift34 (sw3Fun k) := by fin_cases k <;> decide
  have hsa : lift34 (sw3Fun k) * va = vb * lift34 (sw3Fun k) := by fin_cases k <;> decide
  have hsb : lift34 (sw3Fun k) * vb = va * lift34 (sw3Fun k) := by fin_cases k <;> decide
  have hck : lift34 c3Perm7 * vk = va * lift34 c3Perm7 := by fin_cases k <;> decide
  have hca : lift34 c3Perm7 * va = vb * lift34 c3Perm7 := by fin_cases k <;> decide
  have hcb : lift34 c3Perm7 * vb = vk * lift34 c3Perm7 := by fin_cases k <;> decide
  let Vk := ρS vk; let Va := ρS va; let Vb := ρS vb
  let S := ρS (lift34 (sw3Fun k))
  let C := ρS (lift34 c3Perm7); let Ci := ρS (lift34 c3Perm7)⁻¹
  have hVk2 : Vk * Vk = 1 := by rw [← map_mul ρS, hvk2, map_one]
  have hVa2 : Va * Va = 1 := by rw [← map_mul ρS, hva2, map_one]
  have hVb2 : Vb * Vb = 1 := by rw [← map_mul ρS, hvb2, map_one]
  have hKA : Vk * Va = Vb := by rw [← map_mul ρS, hka]
  have hAK : Va * Vk = Vb := by rw [← map_mul ρS, hak]
  have hKB : Vk * Vb = Va := by rw [← map_mul ρS, hkb]
  have hBK : Vb * Vk = Va := by rw [← map_mul ρS, hbk]
  have hAB : Va * Vb = Vk := by rw [← map_mul ρS, hab]
  have hBA : Vb * Va = Vk := by rw [← map_mul ρS, hba]
  have hSK : S * Vk = Vk * S := by rw [← map_mul ρS, ← map_mul ρS, hsk]
  have hSA : S * Va = Vb * S := by rw [← map_mul ρS, ← map_mul ρS, hsa]
  have hSB : S * Vb = Va * S := by rw [← map_mul ρS, ← map_mul ρS, hsb]
  have hCK : C * Vk = Va * C := by rw [← map_mul ρS, ← map_mul ρS, hck]
  have hCA : C * Va = Vb * C := by rw [← map_mul ρS, ← map_mul ρS, hca]
  have hCB : C * Vb = Vk * C := by rw [← map_mul ρS, ← map_mul ρS, hcb]
  have hsumV : Vk + Va + Vb = -LinearMap.id := by
    fin_cases k
    · change ρS v3_4 + ρS v1_4 + ρS v2_4 = -LinearMap.id; rw [← hT]; abel
    · exact hT
    · change ρS v2_4 + ρS v3_4 + ρS v1_4 = -LinearMap.id; rw [← hT]; abel
  let Pkeep : V →ₗ[ℂ] V := (1 / 4 : ℂ) • (1 + Vk - Va - Vb)
  let Pa : V →ₗ[ℂ] V := (1 / 4 : ℂ) • (1 - Vk + Va - Vb)
  let Pb : V →ₗ[ℂ] V := (1 / 4 : ℂ) • (1 - Vk - Va + Vb)
  have hP_sum : Pkeep + Pa + Pb = 1 := by
    have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
    calc
      Pkeep + Pa + Pb = (1 / 4 : ℂ) • ((3 : ℂ) • 1 - (Vk + Va + Vb)) := by
        simp only [Pkeep, Pa, Pb, ← smul_add]; congr 1; module
      _ = (1 / 4 : ℂ) • ((3 : ℂ) • 1 - (-LinearMap.id)) := by rw [hsumV]
      _ = (1 / 4 : ℂ) • ((4 : ℂ) • (1 : V →ₗ[ℂ] V)) := by rw [h1id]; congr 1; module
      _ = 1 := by rw [smul_smul]; norm_num
  have hPkeep2 : Pkeep * Pkeep = Pkeep := by
    simp only [Pkeep, smul_mul_smul_comm]
    have h4 : (1 / 4 : ℂ) * (1 / 4) = (1 / 16 : ℂ) := by norm_num
    have hexp : (1 + Vk - Va - Vb) * (1 + Vk - Va - Vb) = (4 : ℂ) • (1 + Vk - Va - Vb) := by
      simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
        hVk2, hVa2, hVb2, hKA, hAK, hKB, hBK, hAB, hBA]
      module
    rw [h4, hexp, smul_smul]; norm_num
  have hPa2 : Pa * Pa = Pa := by
    simp only [Pa, smul_mul_smul_comm]
    have hexp : (1 - Vk + Va - Vb) * (1 - Vk + Va - Vb) = (4 : ℂ) • (1 - Vk + Va - Vb) := by
      simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
        hVk2, hVa2, hVb2, hKA, hAK, hKB, hBK, hAB, hBA]
      module
    rw [hexp, smul_smul]; norm_num
  have hPb2 : Pb * Pb = Pb := by
    simp only [Pb, smul_mul_smul_comm]
    have hexp : (1 - Vk - Va + Vb) * (1 - Vk - Va + Vb) = (4 : ℂ) • (1 - Vk - Va + Vb) := by
      simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
        hVk2, hVa2, hVb2, hKA, hAK, hKB, hBK, hAB, hBA]
      module
    rw [hexp, smul_smul]; norm_num
  have hPaPb : Pa * Pb = 0 := by
    simp only [Pa, Pb, smul_mul_smul_comm]
    have hexp : (1 - Vk + Va - Vb) * (1 - Vk - Va + Vb) = 0 := by
      simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
        hVk2, hVa2, hVb2, hKA, hAK, hKB, hBK, hAB, hBA]
      module
    rw [hexp, smul_zero]
  have hPbPa : Pb * Pa = 0 := by
    simp only [Pa, Pb, smul_mul_smul_comm]
    have hexp : (1 - Vk - Va + Vb) * (1 - Vk + Va - Vb) = 0 := by
      simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
        hVk2, hVa2, hVb2, hKA, hAK, hKB, hBK, hAB, hBA]
      module
    rw [hexp, smul_zero]
  have hV4_comm_P : ∀ v ∈ V4_sub, ∀ P ∈ ({Pkeep, Pa, Pb} : Set (V →ₗ[ℂ] V)),
      ρS v * P = P * ρS v := fun v hv P hP => by
    have hv_comm : ρS v * Vk = Vk * ρS v ∧ ρS v * Va = Va * ρS v ∧ ρS v * Vb = Vb * ρS v := by
      rw [mem_V4_sub_iff] at hv
      have h1 : ∀ u ∈ V4_sub, ∀ w ∈ V4_sub, u * w = w * u := fun u hu w hw => by
        rw [mem_V4_sub_iff] at hu hw
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> decide
      exact ⟨by rw [← map_mul ρS, ← map_mul ρS, h1 v ((mem_V4_sub_iff v).mpr hv) vk hvk_mem],
        by rw [← map_mul ρS, ← map_mul ρS, h1 v ((mem_V4_sub_iff v).mpr hv) va hva_mem],
        by rw [← map_mul ρS, ← map_mul ρS, h1 v ((mem_V4_sub_iff v).mpr hv) vb hvb_mem]⟩
    rcases hP with rfl | rfl | rfl
    · simp only [Pkeep, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
        mul_one, one_mul, hv_comm.1, hv_comm.2.1, hv_comm.2.2]
    · simp only [Pa, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
        mul_one, one_mul, hv_comm.1, hv_comm.2.1, hv_comm.2.2]
    · simp only [Pb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
        mul_one, one_mul, hv_comm.1, hv_comm.2.1, hv_comm.2.2]
  have hSPkeep : S * Pkeep = Pkeep * S := by
    simp only [Pkeep, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, hSK, hSA, hSB]; congr 1; abel
  have hSPa : S * Pa = Pb * S := by
    simp only [Pa, Pb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, hSK, hSA, hSB]; congr 1; abel
  have hSPb : S * Pb = Pa * S := by
    simp only [Pa, Pb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, hSK, hSA, hSB]; congr 1; abel
  have hCPkeep : C * Pkeep = Pa * C := by
    simp only [Pkeep, Pa, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, hCK, hCA, hCB]; congr 1; abel
  have hCPa : C * Pa = Pb * C := by
    simp only [Pa, Pb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, hCK, hCA, hCB]; congr 1; abel
  have hCiC : Ci * C = 1 := by rw [← map_mul ρS, inv_mul_cancel, map_one]
  have hCCi : C * Ci = 1 := by rw [← map_mul ρS, mul_inv_cancel, map_one]
  have htr_ka : (LinearMap.trace ℂ V) Pkeep = (LinearMap.trace ℂ V) Pa := by
    calc
      (LinearMap.trace ℂ V) Pkeep = (LinearMap.trace ℂ V) ((Ci * C) * Pkeep) := by rw [hCiC, one_mul]
      _ = (LinearMap.trace ℂ V) (Ci * (C * Pkeep)) := by rw [mul_assoc]
      _ = (LinearMap.trace ℂ V) ((C * Pkeep) * Ci) := by
        change (LinearMap.trace ℂ V) (Ci ∘ₗ (C * Pkeep)) = (LinearMap.trace ℂ V) ((C * Pkeep) ∘ₗ Ci)
        exact (LinearMap.trace_comp_comm' Ci (C * Pkeep)).symm
      _ = (LinearMap.trace ℂ V) ((Pa * C) * Ci) := by rw [hCPkeep]
      _ = (LinearMap.trace ℂ V) (Pa * (C * Ci)) := by rw [mul_assoc]
      _ = (LinearMap.trace ℂ V) Pa := by rw [hCCi, mul_one]
  have htr_ab : (LinearMap.trace ℂ V) Pa = (LinearMap.trace ℂ V) Pb := by
    calc
      (LinearMap.trace ℂ V) Pa = (LinearMap.trace ℂ V) ((Ci * C) * Pa) := by rw [hCiC, one_mul]
      _ = (LinearMap.trace ℂ V) (Ci * (C * Pa)) := by rw [mul_assoc]
      _ = (LinearMap.trace ℂ V) ((C * Pa) * Ci) := by
        change (LinearMap.trace ℂ V) (Ci ∘ₗ (C * Pa)) = (LinearMap.trace ℂ V) ((C * Pa) ∘ₗ Ci)
        exact (LinearMap.trace_comp_comm' Ci (C * Pa)).symm
      _ = (LinearMap.trace ℂ V) ((Pb * C) * Ci) := by rw [hCPa]
      _ = (LinearMap.trace ℂ V) (Pb * (C * Ci)) := by rw [mul_assoc]
      _ = (LinearMap.trace ℂ V) Pb := by rw [hCCi, mul_one]
  let W := LinearMap.range Pkeep
  let d := Module.finrank ℂ W
  obtain ⟨hd_tr, hsplit⟩ := trace_proj_restrict Pkeep hPkeep2
  have hV_3d : (Module.finrank ℂ V : ℂ) = 3 * (d : ℂ) := by
    have htr1 : (LinearMap.trace ℂ V) (Pkeep + Pa + Pb) = (Module.finrank ℂ V : ℂ) := by
      rw [hP_sum]; simp
    rw [map_add, map_add, ← htr_ab, ← htr_ka, hd_tr] at htr1
    rw [← htr1]; ring
  have hd_pos : 0 < d := by
    have hV_pos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρS
    have hV_3d_nat : Module.finrank ℂ V = 3 * d := Nat.cast_injective (by
      have hc : ((3 * d : ℕ) : ℂ) = 3 * (d : ℂ) := by push_cast; rfl
      rw [hc]; exact hV_3d)
    omega
  have hD4_comm : ∀ α : D4_sub k, ρS α.1 * Pkeep = Pkeep * ρS α.1 := fun ⟨α, hα⟩ => by
    rcases hα with hq | hq
    · exact hV4_comm_P α (quotV4Hom.mem_ker.mpr hq) Pkeep (Or.inl rfl)
    · let v := α * (lift34 (sw3Fun k))⁻¹
      have hv_mem : v ∈ V4_sub := by
        dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34, hq, mul_inv_cancel]
      have hα_eq : α = v * lift34 (sw3Fun k) := by simp [v]
      change ρS α * Pkeep = Pkeep * ρS α
      rw [hα_eq, map_mul ρS, mul_assoc, hSPkeep, ← mul_assoc, hV4_comm_P v hv_mem Pkeep (Or.inl rfl), mul_assoc]
  have hW_inv : ∀ α : D4_sub k, ∀ w ∈ W, ρS α.1 w ∈ W := fun α w ⟨x, hx⟩ => by
    subst hx
    exact ⟨ρS α.1 x, by
      have h := congr_arg (fun T : V →ₗ[ℂ] V => T x) (hD4_comm α)
      simpa using h.symm⟩
  let ρW : Representation ℂ (D4_sub k) W :=
    { toFun := fun α => (ρS α.1).restrict (hW_inv α)
      map_one' := by
        ext1 ⟨w, hw⟩
        apply Subtype.ext
        change (ρS (1 : D4_sub k).1) w = w
        rw [OneMemClass.coe_one, map_one ρS]; rfl
      map_mul' a b := by
        ext1 ⟨w, hw⟩
        apply Subtype.ext
        change (ρS (a * b).1) w = (ρS a.1) ((ρS b.1) w)
        rw [Subgroup.coe_mul, map_mul ρS]; rfl }
  let ρW_tw : Representation ℂ (D4_sub k) W := twistPM7 (D4_sgnHom k) ρW
  have htr_vanish_a : ∀ v : V4_sub, (LinearMap.trace ℂ V) (ρS (v.1 * lift34 (sw3Fun k)) * Pa) = 0 := fun v => by
    have hvP : ρS v.1 * Pa = Pa * ρS v.1 := hV4_comm_P v.1 v.2 Pa (Or.inr (Or.inl rfl))
    calc
      (LinearMap.trace ℂ V) (ρS (v.1 * lift34 (sw3Fun k)) * Pa)
          = (LinearMap.trace ℂ V) (ρS v.1 * (S * (Pa * Pa))) := by rw [map_mul ρS, hPa2, mul_assoc]
      _ = (LinearMap.trace ℂ V) ((ρS v.1 * (S * Pa)) * Pa) := by simp only [mul_assoc]
      _ = (LinearMap.trace ℂ V) (Pa * (ρS v.1 * (S * Pa))) := by
        change (LinearMap.trace ℂ V) ((ρS v.1 * (S * Pa)) ∘ₗ Pa) =
          (LinearMap.trace ℂ V) (Pa ∘ₗ (ρS v.1 * (S * Pa)))
        exact LinearMap.trace_comp_comm' _ _
      _ = (LinearMap.trace ℂ V) ((Pa * ρS v.1) * (Pb * S)) := by rw [hSPa, mul_assoc]
      _ = (LinearMap.trace ℂ V) (ρS v.1 * ((Pa * Pb) * S)) := by rw [← hvP]; simp only [mul_assoc]
      _ = 0 := by rw [hPaPb, zero_mul, mul_zero, map_zero]
  have htr_vanish_b : ∀ v : V4_sub, (LinearMap.trace ℂ V) (ρS (v.1 * lift34 (sw3Fun k)) * Pb) = 0 := fun v => by
    have hvP : ρS v.1 * Pb = Pb * ρS v.1 := hV4_comm_P v.1 v.2 Pb (Or.inr (Or.inr rfl))
    calc
      (LinearMap.trace ℂ V) (ρS (v.1 * lift34 (sw3Fun k)) * Pb)
          = (LinearMap.trace ℂ V) (ρS v.1 * (S * (Pb * Pb))) := by rw [map_mul ρS, hPb2, mul_assoc]
      _ = (LinearMap.trace ℂ V) ((ρS v.1 * (S * Pb)) * Pb) := by simp only [mul_assoc]
      _ = (LinearMap.trace ℂ V) (Pb * (ρS v.1 * (S * Pb))) := by
        change (LinearMap.trace ℂ V) ((ρS v.1 * (S * Pb)) ∘ₗ Pb) =
          (LinearMap.trace ℂ V) (Pb ∘ₗ (ρS v.1 * (S * Pb)))
        exact LinearMap.trace_comp_comm' _ _
      _ = (LinearMap.trace ℂ V) ((Pb * ρS v.1) * (Pa * S)) := by rw [hSPb, mul_assoc]
      _ = (LinearMap.trace ℂ V) (ρS v.1 * ((Pb * Pa) * S)) := by rw [← hvP]; simp only [mul_assoc]
      _ = 0 := by rw [hPbPa, zero_mul, mul_zero, map_zero]
  have hodd_mem : ∀ v : V4_sub, v.1 * lift34 (sw3Fun k) ∈ D4_sub k := fun v =>
    Or.inr (by rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul])
  have hch_odd : ∀ v : V4_sub,
      ρS.character (v.1 * lift34 (sw3Fun k)) = ρW.character ⟨v.1 * lift34 (sw3Fun k), hodd_mem v⟩ := fun v => by
    change (LinearMap.trace ℂ V) (ρS (v.1 * lift34 (sw3Fun k))) =
      (LinearMap.trace ℂ W) ((ρS (v.1 * lift34 (sw3Fun k))).restrict (hW_inv ⟨v.1 * lift34 (sw3Fun k), hodd_mem v⟩))
    have hsp : ρS (v.1 * lift34 (sw3Fun k)) =
        ρS (v.1 * lift34 (sw3Fun k)) * Pkeep +
        ρS (v.1 * lift34 (sw3Fun k)) * Pa +
        ρS (v.1 * lift34 (sw3Fun k)) * Pb := by
      rw [← mul_add, ← mul_add, hP_sum, mul_one]
    conv_lhs => rw [hsp]
    rw [map_add, map_add, htr_vanish_a v, htr_vanish_b v, add_zero, add_zero]
    exact hsplit _ _
  let eD4 : V4_sub × Bool ≃ D4_sub k :=
    { toFun := fun p => if p.2 then ⟨p.1.1 * lift34 (sw3Fun k), hodd_mem p.1⟩ else ⟨p.1.1, V4_le_D4_sub k p.1.2⟩
      invFun := fun α =>
        if h1 : quotV4Hom α.1 = 1 then
          (⟨α.1, quotV4Hom.mem_ker.mpr h1⟩, false)
        else
          (⟨α.1 * (lift34 (sw3Fun k))⁻¹, by
            dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34]
            rcases α.2 with h | h
            · exact absurd h h1
            · rw [h, mul_inv_cancel]⟩, true)
      left_inv := fun ⟨v, b⟩ => by
        cases b
        · simp [quotV4Hom.mem_ker.mp v.2]
        · have hne : quotV4Hom (v.1 * lift34 (sw3Fun k)) ≠ 1 := by
            rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul]; exact sw3Fun_ne_one k
          simp only [ite_true, dif_neg hne, mul_inv_cancel_right, Subtype.eta]
      right_inv := fun α => by
        apply Subtype.ext
        by_cases h1 : quotV4Hom α.1 = 1
        · simp [h1]
        · simp [h1, inv_mul_cancel_right] }
  let A_even := ∑ v : V4_sub, ρW.character ⟨v.1, V4_le_D4_sub k v.2⟩ * permProd A1 v.1
  let B_odd := ∑ v : V4_sub, ρW.character ⟨v.1 * lift34 (sw3Fun k), hodd_mem v⟩ * permProd A1 (v.1 * lift34 (sw3Fun k))
  have h1W : ρW.character 1 = (d : ℂ) := by simp [Representation.char_one, d]
  have h1W_tw : ρW_tw.character 1 = (d : ℂ) := by simp [Representation.char_one, d]
  have hd_C_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd_R_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have heq_pos : d_chi_H (D4_sub k) ρW.character A1 = (d : ℂ)⁻¹ * (A_even + B_odd) := by
    rw [d_chi_H_eq, h1W]
    rw [← Fintype.sum_equiv eD4 (fun p => ρW.character (eD4 p) * permProd A1 (eD4 p).1)
      (fun α => ρW.character α * permProd A1 α.1) (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, add_comm]
    rfl
  have heq_neg : d_chi_H (D4_sub k) ρW_tw.character A1 = (d : ℂ)⁻¹ * (A_even - B_odd) := by
    rw [d_chi_H_eq, h1W_tw]
    rw [← Fintype.sum_equiv eD4 (fun p => ρW_tw.character (eD4 p) * permProd A1 (eD4 p).1)
      (fun α => ρW_tw.character α * permProd A1 α.1) (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, add_comm]
    have hte : ∀ v : V4_sub, ρW_tw.character (eD4 (v, false)) = ρW.character (eD4 (v, false)) := fun v => by
      rw [twistPM7_character]
      have hs : D4_sgnHom k (eD4 (v, false)) = 1 := by
        change (if quotV4Hom (eD4 (v, false)).1 = 1 then 1 else -1) = (1 : ℂ)
        simp [eD4, quotV4Hom.mem_ker.mp v.2]
      rw [hs, one_mul]
    have hto : ∀ v : V4_sub, ρW_tw.character (eD4 (v, true)) = -ρW.character (eD4 (v, true)) := fun v => by
      rw [twistPM7_character]
      have hne : quotV4Hom (v.1 * lift34 (sw3Fun k)) ≠ 1 := by
        rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul]; exact sw3Fun_ne_one k
      have hs : D4_sgnHom k (eD4 (v, true)) = -1 := by
        change (if quotV4Hom (v.1 * lift34 (sw3Fun k)) = 1 then 1 else -1) = (-1 : ℂ)
        rw [if_neg hne]
      rw [hs, neg_one_mul]
    simp_rw [hte, hto, neg_mul, Finset.sum_neg_distrib]; rfl
  have ⟨hpos_nn, hpos_dom⟩ := order4_any_rep_bounds_univ (D4_sub k) ρW hd_pos hA1
  have ⟨hneg_nn, hneg_dom⟩ := order4_any_rep_bounds_univ (D4_sub k) ρW_tw hd_pos hA1
  rw [heq_pos] at hpos_nn hpos_dom
  rw [heq_neg] at hneg_nn hneg_dom
  have hre_pos : ((d : ℂ)⁻¹ * (A_even + B_odd)).re = (d : ℝ)⁻¹ * A_even.re + (d : ℝ)⁻¹ * B_odd.re := by
    have : ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, Complex.add_re]; ring
  have hre_neg : ((d : ℂ)⁻¹ * (A_even - B_odd)).re = (d : ℝ)⁻¹ * A_even.re - (d : ℝ)⁻¹ * B_odd.re := by
    have : ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, Complex.sub_re]; ring
  rw [hre_pos] at hpos_nn hpos_dom
  rw [hre_neg] at hneg_nn hneg_dom
  have hB_abs := abs_diff_le_of_bounds hpos_nn hpos_dom hneg_nn hneg_dom
  have hsum_eq : ∑ v : V4_sub, ρS.character (v.1 * lift34 (sw3Fun k)) * permProd A1 (v.1 * lift34 (sw3Fun k)) = B_odd :=
    Finset.sum_congr rfl fun v _ => by rw [hch_odd v]
  rw [hsum_eq, hV_3d]
  have hscale : ((3 * (d : ℂ))⁻¹ * B_odd).re = (1 / 3 : ℝ) * ((d : ℝ)⁻¹ * B_odd.re) := by
    have : ((3 * (d : ℂ))⁻¹) = (((1 / 3 : ℝ) * (d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  rw [hscale, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  linarith

/-- **Subcase 3c-ii (`#76`):** Canonical `S_4` graph `H = {embed43 α (quotV4Hom α) | α : S_4}`. -/
private theorem dominance_of_canon76
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (hH : ∀ τ, τ ∈ H ↔ ∃ α : Equiv.Perm (Fin 4), embed43 α (quotV4Hom α) = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  by_cases hdiag0 : ∃ i : Fin 7, (A i i).re ≤ 0
  · rcases hdiag0 with ⟨i, hi⟩
    have hz : d_chi_H H ρ.character A = 0 := by
      rw [d_chi_H_eq]
      have hsum : ∑ σ : H, ρ.character σ * permProd A σ.1 = 0 :=
        Finset.sum_eq_zero fun σ _ => by rw [permProd_eq_zero_of_diag_re_zero hA hi σ.1, mul_zero]
      rw [hsum, mul_zero]
    rw [hz, Complex.zero_re]
    exact orderN_permanent_re_nonneg hA
  push Not at hdiag0
  let e76 : Equiv.Perm (Fin 4) ≃* H :=
    { toFun := fun α => ⟨embed43 α (quotV4Hom α), (hH _).mpr ⟨α, rfl⟩⟩
      invFun := fun g => Classical.choose ((hH g.1).mp g.2)
      left_inv := fun α => (embed43_injective (Classical.choose_spec ((hH _).mp ((hH _).mpr ⟨α, rfl⟩)))).1
      right_inv := fun g => Subtype.ext (Classical.choose_spec ((hH g.1).mp g.2))
      map_mul' := fun a b => Subtype.ext (by
        change embed43 (a * b) (quotV4Hom (a * b)) =
          embed43 a (quotV4Hom a) * embed43 b (quotV4Hom b)
        rw [map_mul quotV4Hom, embed43_mul]) }
  let ρS : Representation ℂ (Equiv.Perm (Fin 4)) V := transportRep e76 ρ
  have : Representation.IsIrreducible ρS := transportRep_isIrreducible e76 ρ
  let A1 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![4, 5, 6] ![4, 5, 6]
  have hA1 : A1.PosSemidef := hA.submatrix ![0, 1, 2, 3]
  have hA2 : A2.PosSemidef := hA.submatrix ![4, 5, 6]
  have hposA2 : ∀ i : Fin 3, 0 < (A2 i i).re := fun i => by fin_cases i <;> simp [A2, hdiag0]
  let B2 := normalizeDiag3_7 A2
  have hB2 : B2.PosSemidef := normalizeDiag3_7_posSemidef hA2
  have hB2_diag : ∀ i : Fin 3, B2 i i = 1 := normalizeDiag3_7_diag hA2 hposA2
  let D2 : ℝ := (A2 0 0).re * (A2 1 1).re * (A2 2 2).re
  have hD2_pos : 0 < D2 := mul_pos (mul_pos (hposA2 0) (hposA2 1)) (hposA2 2)
  have hA2_perm : A2.permanent.re = D2 * B2.permanent.re := by
    have hpe : A2.permanent = (D2 : ℂ) * B2.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => permProd_normalizeDiag3_7 hA2 hposA2 β
    rw [hpe, Complex.re_ofReal_mul]
  have hblk := lieb_block_4_3 hA
  have hA1_pnn := orderN_permanent_re_nonneg hA1
  have hA1_pim := permanent_im_eq_zero hA1.isHermitian
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hblk_re : (A1.permanent * A2.permanent).re = A1.permanent.re * A2.permanent.re := by
    simp [Complex.mul_re, hA1_pim, hA2_pim]
  have hB2_perm4 := per3_unit_ge_four_norm_z hB2 hB2_diag
  have hB2_perm23 := per3_unit_ge_two_thirds_7 hB2 hB2_diag
  let x1 := Complex.normSq (B2 0 1)
  let x2 := Complex.normSq (B2 1 2)
  let x3 := Complex.normSq (B2 2 0)
  have hx1_nn : 0 ≤ x1 := Complex.normSq_nonneg _
  have hx2_nn : 0 ≤ x2 := Complex.normSq_nonneg _
  have hx3_nn : 0 ≤ x3 := Complex.normSq_nonneg _
  let xFun : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => x1 | ⟨1, _⟩ => x2 | ⟨2, _⟩ => x3
  have hB2_sw : ∀ k : Fin 3, permProd B2 (sw3Fun k) = (xFun k : ℂ) := fun k => by
    have h10 : B2 1 0 = star (B2 0 1) := (hB2.isHermitian.apply 1 0).symm
    have h21 : B2 2 1 = star (B2 1 2) := (hB2.isHermitian.apply 2 1).symm
    have h02 : B2 0 2 = star (B2 2 0) := (hB2.isHermitian.apply 0 2).symm
    fin_cases k <;> simp only [permProd, Fin.prod_univ_three, sw3Fun]
    · have h0 : sw01_7 0 = 1 := by decide
      have h1 : sw01_7 1 = 0 := by decide
      have h2 : sw01_7 2 = 2 := by decide
      rw [h0, h1, h2, hB2_diag 2, mul_one, h10]
      change B2 0 1 * starRingEnd ℂ (B2 0 1) = (Complex.normSq (B2 0 1) : ℂ)
      rw [Complex.mul_conj]
    · have h0 : (sw01_7 * c3Perm7) 0 = 0 := by decide
      have h1 : (sw01_7 * c3Perm7) 1 = 2 := by decide
      have h2 : (sw01_7 * c3Perm7) 2 = 1 := by decide
      rw [h0, h1, h2, hB2_diag 0, one_mul, h21]
      change B2 1 2 * starRingEnd ℂ (B2 1 2) = (Complex.normSq (B2 1 2) : ℂ)
      rw [Complex.mul_conj]
    · have h0 : (sw01_7 * c3Perm7⁻¹) 0 = 2 := by decide
      have h1 : (sw01_7 * c3Perm7⁻¹) 1 = 1 := by decide
      have h2 : (sw01_7 * c3Perm7⁻¹) 2 = 0 := by decide
      rw [h0, h1, h2, hB2_diag 1, mul_one, h02, mul_comm]
      change B2 2 0 * starRingEnd ℂ (B2 2 0) = (Complex.normSq (B2 2 0) : ℂ)
      rw [Complex.mul_conj]
  let z := B2 0 1 * B2 1 2 * B2 2 0
  have hB2_1 : permProd B2 1 = 1 := by simp [permProd, hB2_diag]
  have hB2_c : permProd B2 c3Perm7 = z := by simp [c3Perm7, permProd, Fin.prod_univ_three, z]
  have hB2_ci : permProd B2 c3Perm7⁻¹ = star z := by
    rw [permProd_inv_star_of_isHermitian hB2.isHermitian c3Perm7, hB2_c]
  obtain ⟨hS0_im, hS0_nn, hS0_dom, hS2_eq, hnormS1⟩ := v4_coset_identities A1 hA1
  let S0 := ∑ v : V4_sub, permProd A1 v.1
  let S1 := ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7)
  let S2 := ∑ v : V4_sub, permProd A1 (v.1 * lift34 c3Perm7⁻¹)
  let eS4 : V4_sub × Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 4) :=
    { toFun := fun p => p.1.1 * lift34 p.2
      invFun := fun α =>
        (⟨α * (lift34 (quotV4Hom α))⁻¹, by
          dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34, mul_inv_cancel]⟩,
         quotV4Hom α)
      left_inv := fun ⟨v, β⟩ => by
        have hq : quotV4Hom (v.1 * lift34 β) = β := by
          rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul]
        apply Prod.ext
        · apply Subtype.ext; change (v.1 * lift34 β) * (lift34 (quotV4Hom (v.1 * lift34 β)))⁻¹ = v.1
          rw [hq, mul_inv_cancel_right]
        · exact hq
      right_inv := fun α => inv_mul_cancel_right _ _ }
  let ρTop : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) V :=
    ρS.comp (Subgroup.subtype ⊤)
  have hIrrTop : Representation.IsIrreducible ρTop := by
    let iso : Subrepresentation ρTop ≃o Subrepresentation ρS :=
      { toFun := fun s => ⟨s.toSubmodule, fun g v hv => s.apply_mem_toSubmodule ⟨g, trivial⟩ hv⟩
        invFun := fun s => ⟨s.toSubmodule, fun g v hv => s.apply_mem_toSubmodule g.1 hv⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl
        map_rel_iff' := by intro _ _; rfl }
    exact iso.isSimpleOrder_iff.mpr inferInstance
  rcases v4_sum_schur_cases (⊤ : Subgroup (Equiv.Perm (Fin 4))) le_top ρTop with ⟨hv1, hv2, hv3⟩ | hT
  · -- Case 1: `V4_sub` acts trivially on `V`, so `ρS` factors through `S_3`
    have hρS_V4 : ∀ v : V4_sub, ρS v.1 = 1 := fun ⟨v, hv⟩ => by
      rw [mem_V4_sub_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact map_one ρS
      · exact hv1
      · exact hv2
      · exact hv3
    let ρS3 : Representation ℂ (Equiv.Perm (Fin 3)) V := ρS.comp lift34
    have hρS_factor : ∀ α : Equiv.Perm (Fin 4), ρS α = ρS3 (quotV4Hom α) := fun α => by
      have hv_mem : α * (lift34 (quotV4Hom α))⁻¹ ∈ V4_sub := by
        dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34, mul_inv_cancel]
      have hα_eq : α = (α * (lift34 (quotV4Hom α))⁻¹) * lift34 (quotV4Hom α) := (inv_mul_cancel_right _ _).symm
      conv_lhs => rw [hα_eq, map_mul ρS]
      rw [hρS_V4 ⟨_, hv_mem⟩, one_mul]; rfl
    have hIrrS3 : Representation.IsIrreducible ρS3 := by
      let iso : Subrepresentation ρS3 ≃o Subrepresentation ρS :=
        { toFun := fun s => ⟨s.toSubmodule, fun α v hv => by
            rw [hρS_factor α]; exact s.apply_mem_toSubmodule (quotV4Hom α) hv⟩
          invFun := fun s => ⟨s.toSubmodule, fun β v hv => s.apply_mem_toSubmodule (lift34 β) hv⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl
          map_rel_iff' := by intro _ _; rfl }
      exact iso.isSimpleOrder_iff.mpr inferInstance
    let C := ρS3 c3Perm7
    have hC3 : C * C * C = 1 := by
      rw [← map_mul ρS3, ← map_mul ρS3, show c3Perm7 * c3Perm7 * c3Perm7 = 1 by decide, map_one]
    have hcommC : ∀ β : Equiv.Perm (Fin 3), ρS3 β * (C + C * C) = (C + C * C) * ρS3 β := fun β => by
      have h1 : β * c3Perm7 = c3Perm7 * β ∧ β * (c3Perm7 * c3Perm7) = (c3Perm7 * c3Perm7) * β ∨
          β * c3Perm7 = (c3Perm7 * c3Perm7) * β ∧ β * (c3Perm7 * c3Perm7) = c3Perm7 * β := by
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      dsimp only [C]; simp only [mul_add, add_mul, ← map_mul ρS3]
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb, add_comm]
    rcases s3_conj_sum_cases ρS3 C hC3 hcommC with hC1 | hCCm1
    · -- Subcase 1a: `C = 1`, so `ρS3` is a 1D sign character `ε ∈ {1, -1}`
      have hC2_1 : C * C = 1 := by rw [hC1, mul_one]
      have hcommSw : ∀ β : Equiv.Perm (Fin 3), ρS3 β * ρS3 sw01_7 = ρS3 sw01_7 * ρS3 β := fun β => by
        rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [map_one]
        · rw [show ρS3 c3Perm7 = C from rfl, hC1, one_mul, mul_one]
        · rw [show c3Perm7⁻¹ = c3Perm7 * c3Perm7 by decide, map_mul ρS3]
          change C * C * _ = _ * (C * C); rw [hC2_1, one_mul, mul_one]
        · rfl
        · rw [map_mul ρS3]; change _ * C * _ = _ * (_ * C); rw [hC1, mul_one]
        · rw [show c3Perm7⁻¹ = c3Perm7 * c3Perm7 by decide, map_mul ρS3, map_mul ρS3]
          change _ * (C * C) * _ = _ * (_ * (C * C)); rw [hC2_1, mul_one]
      obtain ⟨ε, hε⟩ := schur_linearMap_eq_smul ρS3 (ρS3 sw01_7) hcommSw
      have hε2 : ε ^ 2 = 1 := by
        have hsw2 : sw01_7 * sw01_7 = 1 := by decide
        have hpow : ρS3 sw01_7 * ρS3 sw01_7 = (ε ^ 2) • LinearMap.id := by
          have h1id : (LinearMap.id : V →ₗ[ℂ] V) = 1 := rfl
          rw [hε, h1id, smul_mul_smul_comm, one_mul, pow_two]
        rw [← map_mul ρS3, hsw2, map_one] at hpow
        have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρS3
        have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hpow
        change v = (ε ^ 2) • v at hv'
        have hsub : (ε ^ 2 - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
      have hε_cases : ε = 1 ∨ ε = -1 := by
        have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε2
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact eq_neg_of_add_eq_zero_left h
      have hch_even : ∀ β ∈ ({1, c3Perm7, c3Perm7⁻¹} : Set (Equiv.Perm (Fin 3))),
          ρS3.character β = ρS.character 1 := fun β hβ => by
        rcases hβ with rfl | rfl | rfl
        · change (LinearMap.trace ℂ V) (ρS3 1) = _; rw [map_one ρS3, ← map_one ρS]; rfl
        · change (LinearMap.trace ℂ V) C = _; rw [hC1, ← map_one ρS]; rfl
        · change (LinearMap.trace ℂ V) (ρS3 c3Perm7⁻¹) = _
          rw [show c3Perm7⁻¹ = c3Perm7 * c3Perm7 by decide, map_mul ρS3, hC2_1, ← map_one ρS]; rfl
      have hch_odd : ∀ k : Fin 3, ρS3.character (sw3Fun k) = ε * ρS.character 1 := fun k => by
        change (LinearMap.trace ℂ V) (ρS3 (sw3Fun k)) = _
        have hswk : ρS3 (sw3Fun k) = ρS3 sw01_7 := by
          fin_cases k
          · rfl
          · change ρS3 (sw01_7 * c3Perm7) = ρS3 sw01_7
            rw [map_mul ρS3]; change ρS3 sw01_7 * C = _; rw [hC1, mul_one]
          · change ρS3 (sw01_7 * c3Perm7⁻¹) = ρS3 sw01_7
            rw [map_mul ρS3, show c3Perm7⁻¹ = c3Perm7 * c3Perm7 by decide, map_mul ρS3]
            change ρS3 sw01_7 * (C * C) = _; rw [hC2_1, mul_one]
        rw [hswk, hε, map_smul, smul_eq_mul, LinearMap.trace_id, Representation.char_one]
      let WFun : Fin 3 → ℂ := fun k => ∑ v : V4_sub, permProd A1 (v.1 * lift34 (sw3Fun k))
      have hW_bnd : ∀ k : Fin 3, (WFun k).im = 0 ∧ |(WFun k).re| ≤ min S0.re (A1.permanent.re - S0.re) := fun k => by
        let eD : V4_sub × Bool ≃ D4_sub k :=
          { toFun := fun p => if p.2 then ⟨p.1.1 * lift34 (sw3Fun k),
              Or.inr (by rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp p.1.2, one_mul])⟩
              else ⟨p.1.1, V4_le_D4_sub k p.1.2⟩
            invFun := fun α =>
              if h1 : quotV4Hom α.1 = 1 then (⟨α.1, quotV4Hom.mem_ker.mpr h1⟩, false)
              else (⟨α.1 * (lift34 (sw3Fun k))⁻¹, by
                dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34]
                rcases α.2 with h | h
                · exact absurd h h1
                · rw [h, mul_inv_cancel]⟩, true)
            left_inv := fun ⟨v, b⟩ => by
              cases b
              · simp [quotV4Hom.mem_ker.mp v.2]
              · have hne : quotV4Hom (v.1 * lift34 (sw3Fun k)) ≠ 1 := by
                  rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul]; exact sw3Fun_ne_one k
                simp only [ite_true, dif_neg hne, mul_inv_cancel_right, Subtype.eta]
            right_inv := fun α => Subtype.ext (by by_cases h1 : quotV4Hom α.1 = 1 <;> simp [h1, inv_mul_cancel_right]) }
        have hp_re : (d_chi_H (D4_sub k) (rep1D (1 : D4_sub k →* ℂ)).character A1) = S0 + WFun k := by
          rw [d_chi_H_eq]
          have h1 : (rep1D (1 : D4_sub k →* ℂ)).character 1 = 1 := by rw [rep1D_character]; rfl
          rw [h1, inv_one, one_mul]
          have hch : ∀ α : D4_sub k, (rep1D (1 : D4_sub k →* ℂ)).character α = 1 := fun α => by
            rw [rep1D_character]; rfl
          simp_rw [hch, one_mul]
          rw [← Fintype.sum_equiv eD (fun p => permProd A1 (eD p).1) (fun α => permProd A1 α.1) (fun _ => rfl),
            Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, add_comm]
          rfl
        have hm_re : (d_chi_H (D4_sub k) (rep1D (D4_sgnHom k)).character A1) = S0 - WFun k := by
          rw [d_chi_H_eq]
          have h1 : (rep1D (D4_sgnHom k)).character 1 = 1 := by rw [rep1D_character]; exact map_one _
          rw [h1, inv_one, one_mul]
          have hch : ∀ α : D4_sub k, (rep1D (D4_sgnHom k)).character α = D4_sgnHom k α := fun α =>
            rep1D_character _ _
          simp_rw [hch]
          rw [← Fintype.sum_equiv eD (fun p => D4_sgnHom k (eD p) * permProd A1 (eD p).1)
            (fun α => D4_sgnHom k α * permProd A1 α.1) (fun _ => rfl),
            Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, add_comm]
          have hs0 : ∀ v : V4_sub, D4_sgnHom k (eD (v, false)) = 1 := fun v => by
            change (if quotV4Hom (eD (v, false)).1 = 1 then 1 else -1) = (1 : ℂ)
            simp [eD, quotV4Hom.mem_ker.mp v.2]
          have hs1 : ∀ v : V4_sub, D4_sgnHom k (eD (v, true)) = -1 := fun v => by
            have hne : quotV4Hom (v.1 * lift34 (sw3Fun k)) ≠ 1 := by
              rw [map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul]; exact sw3Fun_ne_one k
            change (if quotV4Hom (v.1 * lift34 (sw3Fun k)) = 1 then 1 else -1) = (-1 : ℂ)
            rw [if_neg hne]
          simp_rw [hs0, hs1, neg_mul, one_mul, Finset.sum_neg_distrib]; rfl
        have ⟨hp_nn, hp_dom⟩ := order4_any_rep_bounds_univ (D4_sub k) (rep1D (1 : D4_sub k →* ℂ)) (by simp) hA1
        have hp_im := d_chi_H_im_eq_zero (rep1D (1 : D4_sub k →* ℂ)) hA1.isHermitian
        have ⟨hm_nn, hm_dom⟩ := order4_any_rep_bounds_univ (D4_sub k) (rep1D (D4_sgnHom k)) (by simp) hA1
        rw [hp_re] at hp_nn hp_dom hp_im
        rw [hm_re] at hm_nn hm_dom
        have him : (WFun k).im = 0 := by
          rw [Complex.add_im, hS0_im, zero_add] at hp_im; exact hp_im
        rw [Complex.add_re] at hp_nn hp_dom
        rw [Complex.sub_re] at hm_nn hm_dom
        refine ⟨him, abs_le.mpr ⟨?_, ?_⟩⟩
        · exact neg_le.mp (le_min (by linarith) (by linarith))
        · exact le_min (by linarith) (by linarith)
      have hfact : d_chi_H H ρ.character A =
          (D2 : ℂ) * ((S0 + (S1 * z + star S1 * star z)) +
            ε * (WFun 0 * (xFun 0 : ℂ) + WFun 1 * (xFun 1 : ℂ) + WFun 2 * (xFun 2 : ℂ))) := by
        rw [d_chi_H_eq]
        have h1 : ρ.character 1 = ρS.character 1 := by
          change ρ.character 1 = ρ.character (e76 1); rw [map_one e76]
        rw [h1]
        rw [← Fintype.sum_equiv e76.toEquiv (fun α => ρS.character α * permProd A (e76 α).1)
          (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl)]
        rw [← Fintype.sum_equiv eS4 (fun p => ρS.character (eS4 p) * permProd A (e76 (eS4 p)).1)
          (fun α => ρS.character α * permProd A (e76 α).1) (fun _ => rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        let eS3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
          { toFun := fun i => match i with
              | ⟨0, _⟩ => 1 | ⟨1, _⟩ => c3Perm7 | ⟨2, _⟩ => c3Perm7⁻¹
              | ⟨3, _⟩ => sw3Fun 0 | ⟨4, _⟩ => sw3Fun 1 | ⟨5, _⟩ => sw3Fun 2
            invFun := fun β =>
              if β = 1 then 0 else if β = c3Perm7 then 1 else if β = c3Perm7⁻¹ then 2
              else if β = sw3Fun 0 then 3 else if β = sw3Fun 1 then 4 else 5
            left_inv := fun i => by fin_cases i <;> decide
            right_inv := fun β => by rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
        rw [← Fintype.sum_equiv eS3 _ _ (fun _ => rfl), Fin.sum_univ_six]
        have hterm : ∀ (β : Equiv.Perm (Fin 3)) (v : V4_sub),
            ρS.character (eS4 (v, β)) * permProd A (e76 (eS4 (v, β))).1 =
              ρS3.character β * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 β) * permProd B2 β)) := fun β v => by
          have hch : ρS.character (eS4 (v, β)) = ρS3.character β := by
            change (LinearMap.trace ℂ V) (ρS (v.1 * lift34 β)) = (LinearMap.trace ℂ V) (ρS3 β)
            rw [map_mul ρS, hρS_V4 v, one_mul]; rfl
          have hpp : permProd A (e76 (eS4 (v, β))).1 =
              (D2 : ℂ) * (permProd A1 (v.1 * lift34 β) * permProd B2 β) := by
            change permProd A (embed43 (v.1 * lift34 β) (quotV4Hom (v.1 * lift34 β))) = _
            rw [permProd_embed43, map_mul quotV4Hom, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul,
              permProd_normalizeDiag3_7 hA2 hposA2]; ring
          rw [hch, hpp]
        simp_rw [hterm]
        have hb0 : ∑ v : V4_sub, ρS3.character (eS3 0) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 0)) * permProd B2 (eS3 0))) =
            ρS.character 1 * (D2 : ℂ) * S0 := by
          dsimp only [S0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          change ρS3.character 1 * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 1) * permProd B2 1)) = _
          rw [hch_even 1 (Or.inl rfl), hB2_1]; simp; ring
        have hb1 : ∑ v : V4_sub, ρS3.character (eS3 1) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 1)) * permProd B2 (eS3 1))) =
            ρS.character 1 * (D2 : ℂ) * (S1 * z) := by
          rw [show ρS.character 1 * (D2 : ℂ) * (S1 * z) = (ρS.character 1 * (D2 : ℂ) * z) * S1 by ring]
          dsimp only [S1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          change ρS3.character c3Perm7 * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 c3Perm7) * permProd B2 c3Perm7)) = _
          rw [hch_even c3Perm7 (Or.inr (Or.inl rfl)), hB2_c]; ring
        have hb2 : ∑ v : V4_sub, ρS3.character (eS3 2) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 2)) * permProd B2 (eS3 2))) =
            ρS.character 1 * (D2 : ℂ) * (star S1 * star z) := by
          rw [← hS2_eq, show ρS.character 1 * (D2 : ℂ) * (S2 * star z) = (ρS.character 1 * (D2 : ℂ) * star z) * S2 by ring]
          dsimp only [S2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          change ρS3.character c3Perm7⁻¹ * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 c3Perm7⁻¹) * permProd B2 c3Perm7⁻¹)) = _
          rw [hch_even c3Perm7⁻¹ (Or.inr (Or.inr rfl)), hB2_ci]; ring
        have hbsw : ∀ k : Fin 3,
            ∑ v : V4_sub, ρS3.character (sw3Fun k) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (sw3Fun k)) * permProd B2 (sw3Fun k))) =
              ρS.character 1 * (D2 : ℂ) * (ε * (WFun k * (xFun k : ℂ))) := fun k => by
          rw [show ρS.character 1 * (D2 : ℂ) * (ε * (WFun k * (xFun k : ℂ))) =
            (ρS.character 1 * (D2 : ℂ) * ε * (xFun k : ℂ)) * WFun k by ring]
          dsimp only [WFun]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [hch_odd k, hB2_sw k]; ring
        change _ = _
        have h3 : ∑ v : V4_sub, ρS3.character (eS3 3) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 3)) * permProd B2 (eS3 3))) =
            ρS.character 1 * (D2 : ℂ) * (ε * (WFun 0 * (xFun 0 : ℂ))) := hbsw 0
        have h4 : ∑ v : V4_sub, ρS3.character (eS3 4) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 4)) * permProd B2 (eS3 4))) =
            ρS.character 1 * (D2 : ℂ) * (ε * (WFun 1 * (xFun 1 : ℂ))) := hbsw 1
        have h5 : ∑ v : V4_sub, ρS3.character (eS3 5) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 5)) * permProd B2 (eS3 5))) =
            ρS.character 1 * (D2 : ℂ) * (ε * (WFun 2 * (xFun 2 : ℂ))) := hbsw 2
        rw [hb0, hb1, hb2, h3, h4, h5]
        have h1_ne : ρS.character 1 ≠ 0 := by
          have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρS
          simp [Representation.char_one, hpos.ne']
        field_simp [h1_ne]; ring
      rw [hfact]
      have hre : ((D2 : ℂ) * ((S0 + (S1 * z + star S1 * star z)) +
          ε * (WFun 0 * (xFun 0 : ℂ) + WFun 1 * (xFun 1 : ℂ) + WFun 2 * (xFun 2 : ℂ)))).re =
          D2 * (S0.re + 2 * (S1 * z).re +
            ε.re * ((WFun 0).re * x1 + (WFun 1).re * x2 + (WFun 2).re * x3)) := by
        have hstar : star S1 * star z = starRingEnd ℂ (S1 * z) := by
          rw [mul_comm (star S1) (star z), ← star_mul', mul_comm z S1]; rfl
        have hε_im : ε.im = 0 := by rcases hε_cases with rfl | rfl <;> simp
        have hprod_re : (ε * (WFun 0 * (xFun 0 : ℂ) + WFun 1 * (xFun 1 : ℂ) + WFun 2 * (xFun 2 : ℂ))).re =
            ε.re * ((WFun 0).re * x1 + (WFun 1).re * x2 + (WFun 2).re * x3) := by
          rw [Complex.mul_re, hε_im, zero_mul, sub_zero, Complex.add_re, Complex.add_re]
          have hk : ∀ k : Fin 3, (WFun k * (xFun k : ℂ)).re = (WFun k).re * xFun k := fun k => by
            rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
          rw [hk 0, hk 1, hk 2]
        rw [hstar, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.conj_re, hprod_re]
        ring
      rw [hre]
      have hz_bnd : (S1 * z).re ≤ S0.re * ‖z‖ :=
        (Complex.re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hnormS1 (norm_nonneg z))
      have hw0 := (hW_bnd 0).2; have hw1 := (hW_bnd 1).2; have hw2 := (hW_bnd 2).2
      have h_abs_mul : ∀ {b M x : ℝ}, |b| ≤ M → 0 ≤ x → ε.re * (b * x) ≤ M * x := fun {b M x} hb hx => by
        have h1 : ε.re * b ≤ M := by
          rcases hε_cases with rfl | rfl
          · simp; exact (abs_le.mp hb).2
          · simp; linarith [(abs_le.mp hb).1]
        have := mul_le_mul_of_nonneg_right h1 hx
        linarith
      have hw_sum : ε.re * ((WFun 0).re * x1 + (WFun 1).re * x2 + (WFun 2).re * x3) ≤
          min S0.re (A1.permanent.re - S0.re) * (x1 + x2 + x3) := by
        have h1 := h_abs_mul hw0 hx1_nn
        have h2 := h_abs_mul hw1 hx2_nn
        have h3 := h_abs_mul hw2 hx3_nn
        linarith
      have hcv := convex_1d76_bound hS0_nn hS0_dom (by positivity : 0 ≤ x1 + x2 + x3) (norm_nonneg z) hB2_perm4 hB2_perm23
      have hprod : S0.re + 2 * (S1 * z).re +
          ε.re * ((WFun 0).re * x1 + (WFun 1).re * x2 + (WFun 2).re * x3) ≤
          A1.permanent.re * B2.permanent.re := by linarith
      have hfinal := mul_le_mul_of_nonneg_left hprod hD2_pos.le
      have hperm2 : D2 * (A1.permanent.re * B2.permanent.re) = A1.permanent.re * A2.permanent.re := by
        rw [hA2_perm]; ring
      linarith [hfinal, hperm2, hblk, hblk_re]
    · -- Subcase 1b: `C + C * C = -LinearMap.id`, so `std2` of `S_3`
      have hC_sum0 : 1 + C + C * C = 0 := by
        have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
        rw [add_assoc, hCCm1, h1id, add_neg_cancel]
      have htr_odd : ∀ k : Fin 3, ρS3.character (sw3Fun k) = 0 := fun k => by
        let g := sw3Fun k
        have hconj : g * c3Perm7 = (c3Perm7 * c3Perm7) * g := by fin_cases k <;> decide
        have htr_c : ρS3.character (c3Perm7 * g) = ρS3.character ((c3Perm7 * c3Perm7) * g) := by
          have heq : (c3Perm7 * g) = c3Perm7 * ((c3Perm7 * c3Perm7) * g) * c3Perm7⁻¹ := by
            fin_cases k <;> decide
          change (LinearMap.trace ℂ V) (ρS3 (c3Perm7 * g)) = (LinearMap.trace ℂ V) (ρS3 ((c3Perm7 * c3Perm7) * g))
          rw [heq, map_mul ρS3, map_mul ρS3, LinearMap.trace_mul_cycle, ← map_mul ρS3, inv_mul_cancel,
            map_one ρS3, one_mul]
        have hlin : (1 + C + C * C) * ρS3 g = 0 := by rw [hC_sum0, zero_mul]
        have hsum_tr := congr_arg (LinearMap.trace ℂ V) hlin
        dsimp only [C] at hsum_tr
        simp only [add_mul, one_mul, map_add, map_zero, ← map_mul ρS3] at hsum_tr
        have hsum_tr' : ρS3.character g + ρS3.character (c3Perm7 * g) + ρS3.character ((c3Perm7 * c3Perm7) * g) = 0 :=
          hsum_tr
        have h3tr : (3 : ℂ) * ρS3.character g = 0 := by
          have h1 : ρS3.character (c3Perm7 * g) = ρS3.character g := by
            have heq : c3Perm7 * g = (c3Perm7⁻¹) * g * (c3Perm7⁻¹)⁻¹ := by fin_cases k <;> decide
            change (LinearMap.trace ℂ V) (ρS3 (c3Perm7 * g)) = _
            rw [heq, map_mul ρS3, map_mul ρS3, LinearMap.trace_mul_cycle, ← map_mul ρS3, inv_mul_cancel,
              map_one ρS3, one_mul]; rfl
          have h2 : ρS3.character ((c3Perm7 * c3Perm7) * g) = ρS3.character g := htr_c.symm.trans h1
          rw [h1, h2] at hsum_tr'; linear_combination hsum_tr'
        exact (mul_eq_zero.mp h3tr).resolve_left (by norm_num)
      have htr_c3 : ρS3.character c3Perm7 = -(1 / 2 : ℂ) * ρS.character 1 ∧
          ρS3.character c3Perm7⁻¹ = -(1 / 2 : ℂ) * ρS.character 1 := by
        have hconj : sw01_7 * c3Perm7 * sw01_7⁻¹ = c3Perm7⁻¹ := by decide
        have htr_eq : ρS3.character c3Perm7 = ρS3.character c3Perm7⁻¹ := by
          change (LinearMap.trace ℂ V) (ρS3 c3Perm7) = (LinearMap.trace ℂ V) (ρS3 c3Perm7⁻¹)
          rw [← hconj, map_mul ρS3, map_mul ρS3, LinearMap.trace_mul_cycle, ← map_mul ρS3, inv_mul_cancel,
            map_one ρS3, one_mul]
        have htr_sum := congr_arg (LinearMap.trace ℂ V) hC_sum0
        rw [map_add, map_add, map_zero] at htr_sum
        have hc2 : (LinearMap.trace ℂ V) (C * C) = ρS3.character c3Perm7⁻¹ := by
          dsimp only [C]; rw [← map_mul ρS3, show c3Perm7 * c3Perm7 = c3Perm7⁻¹ by decide]; rfl
        have h1tr : (LinearMap.trace ℂ V) (1 : V →ₗ[ℂ] V) = ρS.character 1 := by
          change (LinearMap.trace ℂ V) (1 : V →ₗ[ℂ] V) = (LinearMap.trace ℂ V) (ρS 1); rw [map_one ρS]
        have hC_ch : (LinearMap.trace ℂ V) C = ρS3.character c3Perm7 := rfl
        rw [h1tr, hC_ch, hc2, ← htr_eq] at htr_sum
        constructor
        · linear_combination (1 / 2 : ℂ) * htr_sum
        · linear_combination (1 / 2 : ℂ) * htr_sum - htr_eq
      have hfact : d_chi_H H ρ.character A =
          (D2 : ℂ) * (S0 - (1 / 2 : ℂ) * (S1 * z + star S1 * star z)) := by
        rw [d_chi_H_eq]
        have h1 : ρ.character 1 = ρS.character 1 := by
          change ρ.character 1 = ρ.character (e76 1); rw [map_one e76]
        rw [h1]
        rw [← Fintype.sum_equiv e76.toEquiv (fun α => ρS.character α * permProd A (e76 α).1)
          (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl)]
        rw [← Fintype.sum_equiv eS4 (fun p => ρS.character (eS4 p) * permProd A (e76 (eS4 p)).1)
          (fun α => ρS.character α * permProd A (e76 α).1) (fun _ => rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        let eS3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
          { toFun := fun i => match i with
              | ⟨0, _⟩ => 1 | ⟨1, _⟩ => c3Perm7 | ⟨2, _⟩ => c3Perm7⁻¹
              | ⟨3, _⟩ => sw3Fun 0 | ⟨4, _⟩ => sw3Fun 1 | ⟨5, _⟩ => sw3Fun 2
            invFun := fun β =>
              if β = 1 then 0 else if β = c3Perm7 then 1 else if β = c3Perm7⁻¹ then 2
              else if β = sw3Fun 0 then 3 else if β = sw3Fun 1 then 4 else 5
            left_inv := fun i => by fin_cases i <;> decide
            right_inv := fun β => by rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
        rw [← Fintype.sum_equiv eS3 _ _ (fun _ => rfl), Fin.sum_univ_six]
        have hterm : ∀ (β : Equiv.Perm (Fin 3)) (v : V4_sub),
            ρS.character (eS4 (v, β)) * permProd A (e76 (eS4 (v, β))).1 =
              ρS3.character β * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 β) * permProd B2 β)) := fun β v => by
          have hch : ρS.character (eS4 (v, β)) = ρS3.character β := by
            change (LinearMap.trace ℂ V) (ρS (v.1 * lift34 β)) = (LinearMap.trace ℂ V) (ρS3 β)
            rw [map_mul ρS, hρS_V4 v, one_mul]; rfl
          have hpp : permProd A (e76 (eS4 (v, β))).1 =
              (D2 : ℂ) * (permProd A1 (v.1 * lift34 β) * permProd B2 β) := by
            change permProd A (embed43 (v.1 * lift34 β) (quotV4Hom (v.1 * lift34 β))) = _
            rw [permProd_embed43, map_mul quotV4Hom, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul,
              permProd_normalizeDiag3_7 hA2 hposA2]; ring
          rw [hch, hpp]
        simp_rw [hterm]
        have hb0 : ∑ v : V4_sub, ρS3.character (eS3 0) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 0)) * permProd B2 (eS3 0))) =
            ρS.character 1 * (D2 : ℂ) * S0 := by
          dsimp only [S0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          change ρS3.character 1 * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 1) * permProd B2 1)) = _
          rw [show ρS3.character 1 = ρS.character 1 from by change (LinearMap.trace ℂ V) (ρS3 1) = (LinearMap.trace ℂ V) (ρS 1); rw [map_one ρS3, map_one ρS],
            hB2_1]; simp; ring
        have hb1 : ∑ v : V4_sub, ρS3.character (eS3 1) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 1)) * permProd B2 (eS3 1))) =
            ρS.character 1 * (D2 : ℂ) * (-(1 / 2 : ℂ) * (S1 * z)) := by
          rw [show ρS.character 1 * (D2 : ℂ) * (-(1 / 2 : ℂ) * (S1 * z)) =
            (ρS.character 1 * (D2 : ℂ) * -(1 / 2 : ℂ) * z) * S1 by ring]
          dsimp only [S1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          change ρS3.character c3Perm7 * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 c3Perm7) * permProd B2 c3Perm7)) = _
          rw [htr_c3.1, hB2_c]; ring
        have hb2 : ∑ v : V4_sub, ρS3.character (eS3 2) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 2)) * permProd B2 (eS3 2))) =
            ρS.character 1 * (D2 : ℂ) * (-(1 / 2 : ℂ) * (star S1 * star z)) := by
          rw [← hS2_eq, show ρS.character 1 * (D2 : ℂ) * (-(1 / 2 : ℂ) * (S2 * star z)) =
            (ρS.character 1 * (D2 : ℂ) * -(1 / 2 : ℂ) * star z) * S2 by ring]
          dsimp only [S2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          change ρS3.character c3Perm7⁻¹ * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 c3Perm7⁻¹) * permProd B2 c3Perm7⁻¹)) = _
          rw [htr_c3.2, hB2_ci]; ring
        have hbsw : ∀ k : Fin 3,
            ∑ v : V4_sub, ρS3.character (sw3Fun k) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (sw3Fun k)) * permProd B2 (sw3Fun k))) = 0 := fun k =>
          Finset.sum_eq_zero fun v _ => by rw [htr_odd k, zero_mul]
        have h3 : ∑ v : V4_sub, ρS3.character (eS3 3) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 3)) * permProd B2 (eS3 3))) = 0 :=
          hbsw 0
        have h4 : ∑ v : V4_sub, ρS3.character (eS3 4) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 4)) * permProd B2 (eS3 4))) = 0 :=
          hbsw 1
        have h5 : ∑ v : V4_sub, ρS3.character (eS3 5) * ((D2 : ℂ) * (permProd A1 (v.1 * lift34 (eS3 5)) * permProd B2 (eS3 5))) = 0 :=
          hbsw 2
        rw [hb0, hb1, hb2, h3, h4, h5, add_zero, add_zero, add_zero]
        have h1_ne : ρS.character 1 ≠ 0 := by
          have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρS
          simp [Representation.char_one, hpos.ne']
        field_simp [h1_ne]; ring
      rw [hfact]
      have hre : ((D2 : ℂ) * (S0 - (1 / 2 : ℂ) * (S1 * z + star S1 * star z))).re =
          D2 * (S0.re - (S1 * z).re) := by
        have hstar : star S1 * star z = starRingEnd ℂ (S1 * z) := by
          rw [mul_comm (star S1) (star z), ← star_mul', mul_comm z S1]; rfl
        rw [hstar, Complex.re_ofReal_mul, Complex.sub_re]
        have h2re : ((1 / 2 : ℂ) * (S1 * z + starRingEnd ℂ (S1 * z))).re = (S1 * z).re := by
          have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hhalf, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]; ring
        rw [h2re]
      rw [hre]
      have hz_bnd : -(S1 * z).re ≤ S0.re * ‖z‖ := by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (S1 * z))).1
        have h2 : ‖S1 * z‖ ≤ S0.re * ‖z‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hnormS1 (norm_nonneg z)
        linarith
      have hprod : S0.re - (S1 * z).re ≤ A1.permanent.re * B2.permanent.re := by
        have hz_nn := norm_nonneg z
        have h1 : S0.re * (1 + ‖z‖) ≤ A1.permanent.re * (1 + ‖z‖) :=
          mul_le_mul_of_nonneg_right hS0_dom (by positivity)
        have h2 : A1.permanent.re * (1 + ‖z‖) ≤ A1.permanent.re * (1 + 4 * ‖z‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hA1_pnn
        have h3 := mul_le_mul_of_nonneg_left hB2_perm4 hA1_pnn
        linarith
      have hfinal := mul_le_mul_of_nonneg_left hprod hD2_pos.le
      have hperm2 : D2 * (A1.permanent.re * B2.permanent.re) = A1.permanent.re * A2.permanent.re := by
        rw [hA2_perm]; ring
      linarith [hfinal, hperm2, hblk, hblk_re]
  · -- Case 2: `V1 + V2 + V3 = -LinearMap.id`
    have hT' : ρS v1_4 + ρS v2_4 + ρS v3_4 = -LinearMap.id := hT
    have hsum0 : 1 + ρS v1_4 + ρS v2_4 + ρS v3_4 = 0 := by
      have h1id : (1 : V →ₗ[ℂ] V) = LinearMap.id := rfl
      rw [add_assoc, add_assoc, ← add_assoc (ρS v1_4), hT', h1id, add_neg_cancel]
    have hvanish_even : ∀ α : Equiv.Perm (Fin 4), Equiv.Perm.sign α = 1 → α ∉ V4_sub → ρS.character α = 0 :=
        fun α hα hn => by
      have hconj : (v1_4 * α * v1_4⁻¹ = v3_4 * α ∧ v2_4 * α * v2_4⁻¹ = v1_4 * α ∧
          v3_4 * α * v3_4⁻¹ = v2_4 * α) ∨
          (v1_4 * α * v1_4⁻¹ = v2_4 * α ∧ v2_4 * α * v2_4⁻¹ = v3_4 * α ∧
          v3_4 * α * v3_4⁻¹ = v1_4 * α) := by
        have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
            quotV4Hom x ≠ 1 →
            (v1_4 * x * v1_4⁻¹ = v3_4 * x ∧ v2_4 * x * v2_4⁻¹ = v1_4 * x ∧ v3_4 * x * v3_4⁻¹ = v2_4 * x) ∨
            (v1_4 * x * v1_4⁻¹ = v2_4 * x ∧ v2_4 * x * v2_4⁻¹ = v3_4 * x ∧ v3_4 * x * v3_4⁻¹ = v1_4 * x) := by
          decide
        exact hd α hα (fun hq => hn (quotV4Hom.mem_ker.mpr hq))
      have htr_eq : ∀ g : Equiv.Perm (Fin 4), ρS.character (g * α * g⁻¹) = ρS.character α := fun g => by
        change (LinearMap.trace ℂ V) (ρS (g * α * g⁻¹)) = _
        rw [map_mul ρS, map_mul ρS, LinearMap.trace_mul_cycle, ← map_mul ρS, inv_mul_cancel, map_one ρS, one_mul]; rfl
      have hlin : (1 + ρS v1_4 + ρS v2_4 + ρS v3_4) * ρS α = 0 := by rw [hsum0, zero_mul]
      have hsum_tr := congr_arg (LinearMap.trace ℂ V) hlin
      simp only [add_mul, one_mul, map_add, map_zero, ← map_mul ρS] at hsum_tr
      have h4tr : (4 : ℂ) * ρS.character α = 0 := by
        rcases hconj with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · have h41 : ρS.character (v1_4 * α) = ρS.character α := by rw [← c2, htr_eq v2_4]
          have h42 : ρS.character (v2_4 * α) = ρS.character α := by rw [← c3, htr_eq v3_4]
          have h43 : ρS.character (v3_4 * α) = ρS.character α := by rw [← c1, htr_eq v1_4]
          change ρS.character α + ρS.character (v1_4 * α) + ρS.character (v2_4 * α) +
            ρS.character (v3_4 * α) = 0 at hsum_tr
          rw [h41, h42, h43] at hsum_tr; linear_combination hsum_tr
        · have h41 : ρS.character (v1_4 * α) = ρS.character α := by rw [← c3, htr_eq v3_4]
          have h42 : ρS.character (v2_4 * α) = ρS.character α := by rw [← c1, htr_eq v1_4]
          have h43 : ρS.character (v3_4 * α) = ρS.character α := by rw [← c2, htr_eq v2_4]
          change ρS.character α + ρS.character (v1_4 * α) + ρS.character (v2_4 * α) +
            ρS.character (v3_4 * α) = 0 at hsum_tr
          rw [h41, h42, h43] at hsum_tr; linear_combination hsum_tr
      exact (mul_eq_zero.mp h4tr).resolve_left (by norm_num)
    let inclV4 : V4_sub →* Equiv.Perm (Fin 4) := Subgroup.subtype V4_sub
    let ρV4 : Representation ℂ V4_sub V := ρS.comp inclV4
    let Bodd : Fin 3 → ℂ := fun k =>
      (Module.finrank ℂ V : ℂ)⁻¹ *
        ∑ v : V4_sub, ρS.character (v.1 * lift34 (sw3Fun k)) * permProd A1 (v.1 * lift34 (sw3Fun k))
    have hfact : d_chi_H H ρ.character A =
        (D2 : ℂ) * (d_chi_H V4_sub ρV4.character A1 +
          (Bodd 0 * (xFun 0 : ℂ) + Bodd 1 * (xFun 1 : ℂ) + Bodd 2 * (xFun 2 : ℂ))) := by
      rw [d_chi_H_eq, d_chi_H_eq]
      have h1 : ρ.character 1 = ρS.character 1 := by
        change ρ.character 1 = ρ.character (e76 1); rw [map_one e76]
      have h1V4 : ρV4.character 1 = (Module.finrank ℂ V : ℂ) := by simp [Representation.char_one]
      have h1S : ρS.character 1 = (Module.finrank ℂ V : ℂ) := by simp [Representation.char_one]
      rw [h1, h1V4, h1S]
      rw [← Fintype.sum_equiv e76.toEquiv (fun α => ρS.character α * permProd A (e76 α).1)
        (fun σ => ρ.character σ * permProd A σ.1) (fun _ => rfl)]
      rw [← Fintype.sum_equiv eS4 (fun p => ρS.character (eS4 p) * permProd A (e76 (eS4 p)).1)
        (fun α => ρS.character α * permProd A (e76 α).1) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_comm]
      let eS3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
        { toFun := fun i => match i with
            | ⟨0, _⟩ => 1 | ⟨1, _⟩ => c3Perm7 | ⟨2, _⟩ => c3Perm7⁻¹
            | ⟨3, _⟩ => sw3Fun 0 | ⟨4, _⟩ => sw3Fun 1 | ⟨5, _⟩ => sw3Fun 2
          invFun := fun β =>
            if β = 1 then 0 else if β = c3Perm7 then 1 else if β = c3Perm7⁻¹ then 2
            else if β = sw3Fun 0 then 3 else if β = sw3Fun 1 then 4 else 5
          left_inv := fun i => by fin_cases i <;> decide
          right_inv := fun β => by rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
      rw [← Fintype.sum_equiv eS3 _ _ (fun _ => rfl), Fin.sum_univ_six]
      have hpp : ∀ (β : Equiv.Perm (Fin 3)) (v : V4_sub),
          permProd A (e76 (eS4 (v, β))).1 = (D2 : ℂ) * (permProd A1 (v.1 * lift34 β) * permProd B2 β) := fun β v => by
        change permProd A (embed43 (v.1 * lift34 β) (quotV4Hom (v.1 * lift34 β))) = _
        rw [permProd_embed43, map_mul quotV4Hom, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul,
          permProd_normalizeDiag3_7 hA2 hposA2]; ring
      have hb0 : ∑ v : V4_sub, ρS.character (eS4 (v, eS3 0)) * permProd A (e76 (eS4 (v, eS3 0))).1 =
          (D2 : ℂ) * ∑ v : V4_sub, ρV4.character v * permProd A1 v.1 := by
        have he0 : eS3 0 = 1 := rfl
        simp_rw [he0]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [hpp 1 v, hB2_1]
        have hch : ρS.character (eS4 (v, 1)) = ρV4.character v := by
          change (LinearMap.trace ℂ V) (ρS (v.1 * lift34 1)) = (LinearMap.trace ℂ V) (ρS v.1)
          rw [map_one lift34, mul_one]
        rw [hch, map_one lift34, mul_one]; ring
      have hb1 : ∑ v : V4_sub, ρS.character (eS4 (v, eS3 1)) * permProd A (e76 (eS4 (v, eS3 1))).1 = 0 :=
        Finset.sum_eq_zero fun v _ => by
          have hsign : Equiv.Perm.sign (v.1 * lift34 c3Perm7) = 1 := by
            rw [Equiv.Perm.sign_mul, v4_even v.1 v.2, one_mul]; decide
          have hnout : v.1 * lift34 c3Perm7 ∉ V4_sub := fun hm => by
            dsimp only [V4_sub] at hm
            rw [quotV4Hom.mem_ker, map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul] at hm
            exact absurd hm (by decide)
          change ρS.character (v.1 * lift34 c3Perm7) * _ = 0
          rw [hvanish_even _ hsign hnout, zero_mul]
      have hb2 : ∑ v : V4_sub, ρS.character (eS4 (v, eS3 2)) * permProd A (e76 (eS4 (v, eS3 2))).1 = 0 :=
        Finset.sum_eq_zero fun v _ => by
          have hsign : Equiv.Perm.sign (v.1 * lift34 c3Perm7⁻¹) = 1 := by
            rw [Equiv.Perm.sign_mul, v4_even v.1 v.2, one_mul]; decide
          have hnout : v.1 * lift34 c3Perm7⁻¹ ∉ V4_sub := fun hm => by
            dsimp only [V4_sub] at hm
            rw [quotV4Hom.mem_ker, map_mul, quotV4Hom_lift34, quotV4Hom.mem_ker.mp v.2, one_mul] at hm
            exact absurd hm (by decide)
          change ρS.character (v.1 * lift34 c3Perm7⁻¹) * _ = 0
          rw [hvanish_even _ hsign hnout, zero_mul]
      have hbsw : ∀ k : Fin 3,
          ∑ v : V4_sub, ρS.character (eS4 (v, sw3Fun k)) * permProd A (e76 (eS4 (v, sw3Fun k))).1 =
            (D2 : ℂ) * ((Module.finrank ℂ V : ℂ) * (Bodd k * (xFun k : ℂ))) := fun k => by
        have hV_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρS).ne'
        rw [show (D2 : ℂ) * ((Module.finrank ℂ V : ℂ) * (Bodd k * (xFun k : ℂ))) =
          ((D2 : ℂ) * (xFun k : ℂ)) * ∑ v : V4_sub, ρS.character (v.1 * lift34 (sw3Fun k)) * permProd A1 (v.1 * lift34 (sw3Fun k)) by
            dsimp only [Bodd]; field_simp [hV_ne]]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [hpp (sw3Fun k) v, hB2_sw k]; change ρS.character (v.1 * lift34 (sw3Fun k)) * _ = _; ring
      simp only [show eS3 3 = sw3Fun 0 from rfl, show eS3 4 = sw3Fun 1 from rfl, show eS3 5 = sw3Fun 2 from rfl]
      simp only [hb0, hb1, hb2, hbsw 0, hbsw 1, hbsw 2, add_zero]
      have hV_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρS).ne'
      field_simp [hV_ne]; ring
    rw [hfact]
    have hre : ((D2 : ℂ) * (d_chi_H V4_sub ρV4.character A1 +
        (Bodd 0 * (xFun 0 : ℂ) + Bodd 1 * (xFun 1 : ℂ) + Bodd 2 * (xFun 2 : ℂ)))).re =
        D2 * ((d_chi_H V4_sub ρV4.character A1).re +
          ((Bodd 0).re * x1 + (Bodd 1).re * x2 + (Bodd 2).re * x3)) := by
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.add_re]
      have hm : ∀ k : Fin 3, (Bodd k * (xFun k : ℂ)).re = (Bodd k).re * xFun k := fun k => by
        rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
      rw [hm 0, hm 1, hm 2]
    rw [hre]
    have hposV := finrank_pos_of_isIrreducible ρS
    have ⟨hv4_nn, hv4_dom⟩ := order4_any_rep_bounds_univ V4_sub ρV4 hposV hA1
    have h0 := s4_neg_transp_bound ρS hT' 0 hA1
    have h1 := s4_neg_transp_bound ρS hT' 1 hA1
    have h2 := s4_neg_transp_bound ρS hT' 2 hA1
    change |(Bodd 0).re| ≤ (1 / 6 : ℝ) * A1.permanent.re at h0
    change |(Bodd 1).re| ≤ (1 / 6 : ℝ) * A1.permanent.re at h1
    change |(Bodd 2).re| ≤ (1 / 6 : ℝ) * A1.permanent.re at h2
    have hprod : (d_chi_H V4_sub ρV4.character A1).re +
        ((Bodd 0).re * x1 + (Bodd 1).re * x2 + (Bodd 2).re * x3) ≤
        A1.permanent.re * B2.permanent.re := by
      have hbnd0 : (Bodd 0).re * x1 ≤ ((1 / 6 : ℝ) * A1.permanent.re) * x1 :=
        mul_le_mul_of_nonneg_right (abs_le.mp h0).2 hx1_nn
      have hbnd1 : (Bodd 1).re * x2 ≤ ((1 / 6 : ℝ) * A1.permanent.re) * x2 :=
        mul_le_mul_of_nonneg_right (abs_le.mp h1).2 hx2_nn
      have hbnd2 : (Bodd 2).re * x3 ≤ ((1 / 6 : ℝ) * A1.permanent.re) * x3 :=
        mul_le_mul_of_nonneg_right (abs_le.mp h2).2 hx3_nn
      have h16 : (1 : ℝ) + (1 / 6 : ℝ) * (x1 + x2 + x3) ≤ B2.permanent.re := by
        linarith [hB2_perm23]
      nlinarith [mul_le_mul_of_nonneg_left h16 hA1_pnn]
    have hfinal := mul_le_mul_of_nonneg_left hprod hD2_pos.le
    have hperm2 : D2 * (A1.permanent.re * B2.permanent.re) = A1.permanent.re * A2.permanent.re := by
      rw [hA2_perm]; ring
    linarith [hfinal, hperm2, hblk, hblk_re]

/-- Any subgroup of `S_4` with no fixed point on `Fin 4` and `3 ∣ |H1|` is `A_4` or `S_4`. -/
private lemma s4_nofix_3dvd_eq_A4_or_top
    (H1 : Subgroup (Equiv.Perm (Fin 4)))
    (hnofix : ∀ k : Fin 4, ∃ α ∈ H1, α k ≠ k)
    (h3 : 3 ∣ Fintype.card H1) :
    H1 = alternatingGroup (Fin 4) ∨ H1 = ⊤ := by
  have ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card 3 h3
  have ha1 : a.1 ≠ 1 := fun h => by
    have : a = 1 := Subtype.ext h; rw [this, orderOf_one] at ha_ord; omega
  have ha3 : a.1 ^ 3 = 1 := by
    have := pow_orderOf_eq_one a; rw [ha_ord] at this
    exact Subtype.ext_iff.mp this
  have hfix_a : ∃ k : Fin 4, a.1 k = k := by
    have hd : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → ∃ k : Fin 4, x k = k := by decide
    exact hd a.1 ha3 ha1
  rcases hfix_a with ⟨k, hk⟩
  rcases hnofix k with ⟨b, hb_mem, hbk⟩
  let c : Equiv.Perm (Fin 4) := b⁻¹ * a.1 * b
  have hc_mem : c ∈ H1 := H1.mul_mem (H1.mul_mem (H1.inv_mem hb_mem) a.2) hb_mem
  have hc1 : c ≠ 1 := fun h => ha1 (by
    simp only [c] at h
    calc a.1 = b * (b⁻¹ * a.1 * b) * b⁻¹ := by group
      _ = b * 1 * b⁻¹ := by rw [h]
      _ = 1 := by group)
  have hc3 : c ^ 3 = 1 := by
    calc c ^ 3 = b⁻¹ * a.1 ^ 3 * b := by simp [c, pow_three]; group
      _ = 1 := by rw [ha3]; group
  have hck : c k ≠ k := fun h => by
    have h1 : a.1 (b k) = b k := by
      have h2 := congr_arg b h
      dsimp only [c, Equiv.Perm.coe_mul, Function.comp_apply] at h2
      simpa using h2
    have hd : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → ∀ i j : Fin 4, x i = i → x j = j → i = j := by
      decide
    exact hbk (hd a.1 ha3 ha1 (b k) k h1 hk)
  have huniq_fix : ∀ i : Fin 4, a.1 i = i → c i ≠ i := fun i hi => by
    have hd : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → ∀ p q : Fin 4, x p = p → x q = q → p = q := by
      decide
    rw [hd a.1 ha3 ha1 i k hi hk]; exact hck
  have hV4_le : V4_sub ≤ H1 := by
    have hhit : a.1 * c ∈ V4_sub ∨ a.1⁻¹ * c ∈ V4_sub ∨ a.1 * c⁻¹ ∈ V4_sub ∨ a.1⁻¹ * c⁻¹ ∈ V4_sub := by
      have hd : ∀ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
          (∀ i, x i = i → y i ≠ i) →
          (quotV4Hom (x * y) = 1 ∨ quotV4Hom (x⁻¹ * y) = 1 ∨
           quotV4Hom (x * y⁻¹) = 1 ∨ quotV4Hom (x⁻¹ * y⁻¹) = 1) := by decide
      exact hd a.1 c ha3 ha1 hc3 hc1 huniq_fix
    have h1_mem : ∃ v ∈ H1, v ∈ V4_sub ∧ v ≠ 1 := by
      rcases hhit with h | h | h | h
      · exact ⟨a.1 * c, H1.mul_mem a.2 hc_mem, h, fun he => by
          have hd : ∀ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
              (∀ i, x i = i → y i ≠ i) → x * y ≠ 1 := by decide
          exact hd a.1 c ha3 ha1 hc3 hc1 huniq_fix he⟩
      · exact ⟨a.1⁻¹ * c, H1.mul_mem (H1.inv_mem a.2) hc_mem, h, fun he => by
          have hd : ∀ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
              (∀ i, x i = i → y i ≠ i) → x⁻¹ * y ≠ 1 := by decide
          exact hd a.1 c ha3 ha1 hc3 hc1 huniq_fix he⟩
      · exact ⟨a.1 * c⁻¹, H1.mul_mem a.2 (H1.inv_mem hc_mem), h, fun he => by
          have hd : ∀ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
              (∀ i, x i = i → y i ≠ i) → x * y⁻¹ ≠ 1 := by decide
          exact hd a.1 c ha3 ha1 hc3 hc1 huniq_fix he⟩
      · exact ⟨a.1⁻¹ * c⁻¹, H1.mul_mem (H1.inv_mem a.2) (H1.inv_mem hc_mem), h, fun he => by
          have hd : ∀ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
              (∀ i, x i = i → y i ≠ i) → x⁻¹ * y⁻¹ ≠ 1 := by decide
          exact hd a.1 c ha3 ha1 hc3 hc1 huniq_fix he⟩
    rcases h1_mem with ⟨v0, hv0_H, hv0_V, hv0_ne⟩
    have hv1 : a.1 * v0 * a.1⁻¹ ∈ H1 := H1.mul_mem (H1.mul_mem a.2 hv0_H) (H1.inv_mem a.2)
    have hv2 : a.1⁻¹ * v0 * a.1 ∈ H1 := H1.mul_mem (H1.mul_mem (H1.inv_mem a.2) hv0_H) a.2
    have hgen : ∀ w ∈ V4_sub, w = 1 ∨ w = v0 ∨ w = a.1 * v0 * a.1⁻¹ ∨ w = a.1⁻¹ * v0 * a.1 := by
      have hd : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 →
          ∀ v : Equiv.Perm (Fin 4), (v = v1_4 ∨ v = v2_4 ∨ v = v3_4) →
          ∀ w : Equiv.Perm (Fin 4), (w = v1_4 ∨ w = v2_4 ∨ w = v3_4) →
            w = v ∨ w = x * v * x⁻¹ ∨ w = x⁻¹ * v * x := by
        intro x hx3 hx1 v hv w hw
        rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          revert x hx3 hx1 <;> decide
      rw [mem_V4_sub_iff] at hv0_V
      have hv0_nz : v0 = v1_4 ∨ v0 = v2_4 ∨ v0 = v3_4 := hv0_V.resolve_left hv0_ne
      intro w hw
      rw [mem_V4_sub_iff] at hw
      rcases hw with rfl | hw_nz
      · exact Or.inl rfl
      · exact Or.inr (hd a.1 ha3 ha1 v0 hv0_nz w hw_nz)
    intro w hw
    rcases hgen w hw with rfl | rfl | rfl | rfl
    · exact H1.one_mem
    · exact hv0_H
    · exact hv1
    · exact hv2
  have hA4_le : alternatingGroup (Fin 4) ≤ H1 := by
    intro α hα
    have hgen : ∃ v ∈ V4_sub, α = v ∨ α = v * a.1 ∨ α = v * a.1⁻¹ := by
      have hd : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 → x ≠ 1 →
          ∀ α : Equiv.Perm (Fin 4), Equiv.Perm.sign α = 1 →
            quotV4Hom α = 1 ∨ quotV4Hom (α * x⁻¹) = 1 ∨ quotV4Hom (α * x) = 1 := by decide
      rcases hd a.1 ha3 ha1 α hα with h | h | h
      · exact ⟨α, h, Or.inl rfl⟩
      · exact ⟨α * a.1⁻¹, h, Or.inr (Or.inl (by group))⟩
      · exact ⟨α * a.1, h, Or.inr (Or.inr (by group))⟩
    rcases hgen with ⟨v, hv, rfl | rfl | rfl⟩
    · exact hV4_le hv
    · exact H1.mul_mem (hV4_le hv) a.2
    · exact H1.mul_mem (hV4_le hv) (H1.inv_mem a.2)
  by_cases heven : ∀ α ∈ H1, Equiv.Perm.sign α = 1
  · left; exact le_antisymm (fun α hα => heven α hα) hA4_le
  · right; rw [eq_top_iff]; intro σ _
    by_cases hs : Equiv.Perm.sign σ = 1
    · exact hA4_le hs
    · push Not at heven
      rcases heven with ⟨g0, hg0_mem, hg0_odd⟩
      have hprod_even : σ * g0⁻¹ ∈ alternatingGroup (Fin 4) := by
        change Equiv.Perm.sign (σ * g0⁻¹) = 1
        have hd : ∀ a b : Equiv.Perm (Fin 4), Equiv.Perm.sign a ≠ 1 → Equiv.Perm.sign b ≠ 1 →
            Equiv.Perm.sign (a * b⁻¹) = 1 := by decide
        exact hd σ g0 hs hg0_odd
      have hmem : (σ * g0⁻¹) * g0 ∈ H1 := H1.mul_mem (hA4_le hprod_even) hg0_mem
      simpa using hmem

/-- **Subcase 3c combined (`N₂ = ⊥`):** Conjugates any `S_4 ⋉ ...` Goursat graph to `#72` or `#76`. -/
private theorem dominance_of_N2_bot
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (H1 : Subgroup (Equiv.Perm (Fin 4)))
    (hnofix : ∀ k : Fin 4, ∃ α ∈ H1, α k ≠ k)
    (h3 : 3 ∣ Fintype.card H1)
    (φ : H1 →* Equiv.Perm (Fin 3))
    (hφ_surj : alternatingGroup (Fin 3) ≤ MonoidHom.range φ)
    (hH : ∀ τ, τ ∈ H ↔ ∃ α : H1, embed43 α.1 (φ α) = τ)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  rcases s4_nofix_3dvd_eq_A4_or_top H1 hnofix h3 with hEq | hEq
  · -- `H1 = A_4`: `V4_sub ≤ ker φ`, and `φ` maps `lift34 c3Perm7` to `c3Perm7` or `c3Perm7⁻¹`
    let φA : alternatingGroup (Fin 4) →* Equiv.Perm (Fin 3) :=
      φ.comp (MulEquiv.subgroupCongr hEq).symm.toMonoidHom
    have hφA_surj : alternatingGroup (Fin 3) ≤ MonoidHom.range φA := fun β hβ => by
      rcases hφ_surj hβ with ⟨a, ha⟩
      refine ⟨⟨a.1, hEq ▸ a.2⟩, ?_⟩
      change φ ⟨a.1, _⟩ = β; rw [← ha]
    have hV4_ker : ∀ (v : Equiv.Perm (Fin 4)) (hv : v ∈ V4_sub), φA ⟨v, v4_even v hv⟩ = 1 := fun v hv => by
      have hv2 : v * v = 1 := by
        rw [mem_V4_sub_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide
      let y := φA ⟨v, v4_even v hv⟩
      have hy2 : y * y = 1 := by
        rw [← map_mul φA]; exact (congr_arg φA (Subtype.ext hv2)).trans (map_one φA)
      rcases hφA_surj ((Equiv.Perm.mem_alternatingGroup).mpr (by decide : Equiv.Perm.sign c3Perm7 = 1)) with ⟨a, ha⟩
      have hV4_norm : a.1 * v * a.1⁻¹ ∈ V4_sub := by
        dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_mul, map_inv, quotV4Hom.mem_ker.mp hv, mul_one, mul_inv_cancel]
      have hconj_y : c3Perm7 * y * c3Perm7⁻¹ = φA ⟨a.1 * v * a.1⁻¹, v4_even _ hV4_norm⟩ := by
        rw [← ha, ← map_inv φA, ← map_mul φA, ← map_mul φA]; rfl
      have hprod2 : (v * (a.1 * v * a.1⁻¹)) * (v * (a.1 * v * a.1⁻¹)) = 1 := by
        have h1 : ∀ x ∈ V4_sub, ∀ z ∈ V4_sub, (x * z) * (x * z) = 1 := fun x hx z hz => by
          rw [mem_V4_sub_iff] at hx hz
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> decide
        exact h1 v hv _ hV4_norm
      have hy_prod : (y * (c3Perm7 * y * c3Perm7⁻¹)) ^ 2 = 1 := by
        rw [hconj_y, pow_two, ← map_mul φA, ← map_mul φA]
        exact (congr_arg φA (Subtype.ext hprod2)).trans (map_one φA)
      rcases perm3_cases_7 y with hy | hy | hy | hy | hy | hy
      · exact hy
      · exfalso; rw [hy] at hy2; exact absurd hy2 (by decide)
      · exfalso; rw [hy] at hy2; exact absurd hy2 (by decide)
      · exfalso; rw [hy] at hy_prod; exact absurd hy_prod (by decide)
      · exfalso; rw [hy] at hy_prod; exact absurd hy_prod (by decide)
      · exfalso; rw [hy] at hy_prod; exact absurd hy_prod (by decide)
    have hc3_even : lift34 c3Perm7 ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    let y3 := φA ⟨lift34 c3Perm7, hc3_even⟩
    have hy3_cube : y3 ^ 3 = 1 := by
      rw [← map_pow φA]; exact (congr_arg φA (Subtype.ext (by change lift34 c3Perm7 ^ 3 = 1; decide))).trans (map_one φA)
    have hy3_ne : y3 ≠ 1 := fun hy1 => by
      have hall : ∀ α : alternatingGroup (Fin 4), φA α = 1 := fun ⟨α, hα⟩ => by
        have hdec : ∃ v ∈ V4_sub, α = v ∨ α = v * lift34 c3Perm7 ∨ α = v * (lift34 c3Perm7)⁻¹ := by
          have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
              quotV4Hom x = 1 ∨ quotV4Hom (x * (lift34 c3Perm7)⁻¹) = 1 ∨
              quotV4Hom (x * lift34 c3Perm7) = 1 := by decide
          rcases hd α hα with h | h | h
          · exact ⟨α, h, Or.inl rfl⟩
          · exact ⟨α * (lift34 c3Perm7)⁻¹, h, Or.inr (Or.inl (by group))⟩
          · exact ⟨α * lift34 c3Perm7, h, Or.inr (Or.inr (by group))⟩
        rcases hdec with ⟨v, hv, hα_eq | hα_eq | hα_eq⟩
        · have heq : (⟨α, hα⟩ : alternatingGroup (Fin 4)) = ⟨v, v4_even v hv⟩ := Subtype.ext hα_eq
          rw [heq]; exact hV4_ker v hv
        · have heq : (⟨α, hα⟩ : alternatingGroup (Fin 4)) =
              ⟨v, v4_even v hv⟩ * ⟨lift34 c3Perm7, hc3_even⟩ := Subtype.ext hα_eq
          rw [heq, map_mul φA, hV4_ker v hv, show φA ⟨lift34 c3Perm7, hc3_even⟩ = y3 from rfl, hy1, mul_one]
        · have heq : (⟨α, hα⟩ : alternatingGroup (Fin 4)) =
              ⟨v, v4_even v hv⟩ * ⟨lift34 c3Perm7, hc3_even⟩⁻¹ := Subtype.ext hα_eq
          rw [heq, map_mul φA, map_inv φA, hV4_ker v hv, show φA ⟨lift34 c3Perm7, hc3_even⟩ = y3 from rfl, hy1, inv_one, mul_one]
      rcases hφA_surj ((Equiv.Perm.mem_alternatingGroup).mpr (by decide : Equiv.Perm.sign c3Perm7 = 1)) with ⟨a, ha⟩
      rw [hall a] at ha; exact absurd ha (by decide)
    have hy3_cases : y3 = c3Perm7 ∨ y3 = c3Perm7⁻¹ := by
      rcases perm3_cases_7 y3 with h | h | h | h | h | h
      · exact absurd h hy3_ne
      · left; exact h
      · right; exact h
      · exfalso; rw [h] at hy3_cube; exact absurd hy3_cube (by decide)
      · exfalso; rw [h] at hy3_cube; exact absurd hy3_cube (by decide)
      · exfalso; rw [h] at hy3_cube; exact absurd hy3_cube (by decide)
    have hconj_γ : ∃ γ : Equiv.Perm (Fin 3), γ * y3 * γ⁻¹ = c3Perm7 := by
      rcases hy3_cases with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨sw01_7, by rw [h]; decide⟩
    rcases hconj_γ with ⟨γ, hγ⟩
    let H' := conjSubgroup (embed43 1 γ) H
    refine dominance_of_conjSubgroup (embed43 1 γ) H (fun ρ' _ {B} hB => ?_) ρ hA
    refine dominance_of_canon72 H' (fun τ => ?_) ρ' hB
    have hφ_eq : ∀ α : alternatingGroup (Fin 4), γ * φA α * γ⁻¹ = quotV4Hom α.1 := fun ⟨α, hα⟩ => by
      have hdec : ∃ v ∈ V4_sub, α = v ∨ α = v * lift34 c3Perm7 ∨ α = v * (lift34 c3Perm7)⁻¹ := by
        have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
            quotV4Hom x = 1 ∨ quotV4Hom (x * (lift34 c3Perm7)⁻¹) = 1 ∨
            quotV4Hom (x * lift34 c3Perm7) = 1 := by decide
        rcases hd α hα with h | h | h
        · exact ⟨α, h, Or.inl rfl⟩
        · exact ⟨α * (lift34 c3Perm7)⁻¹, h, Or.inr (Or.inl (by group))⟩
        · exact ⟨α * lift34 c3Perm7, h, Or.inr (Or.inr (by group))⟩
      rcases hdec with ⟨v, hv, hα_eq | hα_eq | hα_eq⟩
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        have heq : (⟨α, hα⟩ : alternatingGroup (Fin 4)) = ⟨v, v4_even v hv⟩ := Subtype.ext hα_eq
        rw [heq, hv1, show (⟨v, v4_even v hv⟩ : alternatingGroup (Fin 4)).1 = v from rfl, hqv]
        group
      · have heq : (⟨α, hα⟩ : alternatingGroup (Fin 4)) =
            ⟨v, v4_even v hv⟩ * ⟨lift34 c3Perm7, hc3_even⟩ := Subtype.ext hα_eq
        rw [heq, map_mul φA, hV4_ker v hv, one_mul]
        change γ * y3 * γ⁻¹ = quotV4Hom (v * lift34 c3Perm7)
        rw [hγ, map_mul quotV4Hom, quotV4Hom_lift34, quotV4Hom.mem_ker.mp hv, one_mul]
      · have heq : (⟨α, hα⟩ : alternatingGroup (Fin 4)) =
            ⟨v, v4_even v hv⟩ * ⟨lift34 c3Perm7, hc3_even⟩⁻¹ := Subtype.ext hα_eq
        rw [heq, map_mul φA, map_inv φA, hV4_ker v hv, one_mul]
        have hγi : γ * y3⁻¹ * γ⁻¹ = c3Perm7⁻¹ := by
          calc γ * y3⁻¹ * γ⁻¹ = (γ * y3 * γ⁻¹)⁻¹ := by group
            _ = c3Perm7⁻¹ := by rw [hγ]
        change γ * y3⁻¹ * γ⁻¹ = quotV4Hom (v * (lift34 c3Perm7)⁻¹)
        rw [hγi, map_mul quotV4Hom, map_inv, quotV4Hom_lift34, quotV4Hom.mem_ker.mp hv, one_mul]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      rcases (hH σ).mp hσ with ⟨α, hα_eq⟩
      have hα_A : α.1 ∈ alternatingGroup (Fin 4) := hEq ▸ α.2
      refine ⟨α.1, hα_A, ?_⟩
      change embed43 α.1 (quotV4Hom α.1) = (MulAut.conj (embed43 1 γ)) σ
      rw [← hα_eq, MulAut.conj_apply, embed43_inv, ← embed43_mul, ← embed43_mul]
      have hpe : γ * φ α * γ⁻¹ = quotV4Hom α.1 := by
        have hsub : φ α = φA ⟨α.1, hα_A⟩ := by dsimp only [φA]; congr 1
        rw [hsub]; exact hφ_eq ⟨α.1, hα_A⟩
      simp [hpe]
    · rintro ⟨α, hα_mem, rfl⟩
      have hα_H1 : α ∈ H1 := hEq ▸ hα_mem
      have hmem : (embed43 1 γ)⁻¹ * embed43 α (quotV4Hom α) * embed43 1 γ ∈ H := by
        rw [hH]
        refine ⟨⟨α, hα_H1⟩, ?_⟩
        rw [embed43_inv, ← embed43_mul, ← embed43_mul]
        have hpe : γ⁻¹ * quotV4Hom α * γ = φ ⟨α, hα_H1⟩ := by
          have h1 : γ * φA ⟨α, hα_mem⟩ * γ⁻¹ = quotV4Hom α := hφ_eq ⟨α, hα_mem⟩
          have hsub : φ ⟨α, hα_H1⟩ = φA ⟨α, hα_mem⟩ := by dsimp only [φA]; congr 1
          rw [hsub, ← h1]; group
        simp [hpe]
      exact ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩
  · -- `H1 = ⊤`: `V4_sub ≤ ker φ`, `φ` induces automorphism of `S_3` (`φ α = γ⁻¹ * quotV4Hom α * γ`)
    let φT : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Equiv.Perm (Fin 3) :=
      φ.comp (MulEquiv.subgroupCongr hEq).symm.toMonoidHom
    have hφT_surj : alternatingGroup (Fin 3) ≤ MonoidHom.range φT := fun β hβ => by
      rcases hφ_surj hβ with ⟨a, ha⟩
      refine ⟨⟨a.1, trivial⟩, ?_⟩
      change φ ⟨a.1, _⟩ = β; rw [← ha]
    have hV4_ker : ∀ (v : Equiv.Perm (Fin 4)) (hv : v ∈ V4_sub), φT ⟨v, trivial⟩ = 1 := fun v hv => by
      have hv2 : v * v = 1 := by
        rw [mem_V4_sub_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide
      let y := φT ⟨v, trivial⟩
      have hy2 : y * y = 1 := by
        rw [← map_mul φT]; exact (congr_arg φT (Subtype.ext hv2)).trans (map_one φT)
      rcases hφT_surj ((Equiv.Perm.mem_alternatingGroup).mpr (by decide : Equiv.Perm.sign c3Perm7 = 1)) with ⟨a, ha⟩
      have hV4_norm : a.1 * v * a.1⁻¹ ∈ V4_sub := by
        dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_mul, map_inv, quotV4Hom.mem_ker.mp hv, mul_one, mul_inv_cancel]
      have hconj_y : c3Perm7 * y * c3Perm7⁻¹ = φT ⟨a.1 * v * a.1⁻¹, trivial⟩ := by
        rw [← ha, ← map_inv φT, ← map_mul φT, ← map_mul φT]; rfl
      have hprod2 : (v * (a.1 * v * a.1⁻¹)) * (v * (a.1 * v * a.1⁻¹)) = 1 := by
        have h1 : ∀ x ∈ V4_sub, ∀ z ∈ V4_sub, (x * z) * (x * z) = 1 := fun x hx z hz => by
          rw [mem_V4_sub_iff] at hx hz
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> decide
        exact h1 v hv _ hV4_norm
      have hy_prod : (y * (c3Perm7 * y * c3Perm7⁻¹)) ^ 2 = 1 := by
        rw [hconj_y, pow_two, ← map_mul φT, ← map_mul φT]
        exact (congr_arg φT (Subtype.ext hprod2)).trans (map_one φT)
      rcases perm3_cases_7 y with hy | hy | hy | hy | hy | hy
      · exact hy
      · exfalso; rw [hy] at hy2; exact absurd hy2 (by decide)
      · exfalso; rw [hy] at hy2; exact absurd hy2 (by decide)
      · exfalso; rw [hy] at hy_prod; exact absurd hy_prod (by decide)
      · exfalso; rw [hy] at hy_prod; exact absurd hy_prod (by decide)
      · exfalso; rw [hy] at hy_prod; exact absurd hy_prod (by decide)
    let y3 := φT ⟨lift34 c3Perm7, trivial⟩
    let ys := φT ⟨lift34 sw01_7, trivial⟩
    have hy3_cube : y3 ^ 3 = 1 := by
      rw [← map_pow φT]; exact (congr_arg φT (Subtype.ext (by change lift34 c3Perm7 ^ 3 = 1; decide))).trans (map_one φT)
    have hys_sq : ys ^ 2 = 1 := by
      rw [← map_pow φT]; exact (congr_arg φT (Subtype.ext (by change lift34 sw01_7 ^ 2 = 1; decide))).trans (map_one φT)
    have hconj_rel : ys * y3 * ys⁻¹ = y3⁻¹ := by
      have heq : (⟨lift34 sw01_7, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) *
          ⟨lift34 c3Perm7, trivial⟩ * ⟨lift34 sw01_7, trivial⟩⁻¹ =
          ⟨lift34 c3Perm7, trivial⟩⁻¹ := Subtype.ext (by decide)
      rw [← map_inv φT, ← map_mul φT, ← map_mul φT, heq, map_inv φT]
    have hy3_ne : y3 ≠ 1 := fun hy1 => by
      have hall : ∀ α : Equiv.Perm (Fin 4), Equiv.Perm.sign α = 1 → φT ⟨α, trivial⟩ = 1 := fun α hα => by
        have hdec : ∃ v ∈ V4_sub, α = v ∨ α = v * lift34 c3Perm7 ∨ α = v * (lift34 c3Perm7)⁻¹ := by
          have hd : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
              quotV4Hom x = 1 ∨ quotV4Hom (x * (lift34 c3Perm7)⁻¹) = 1 ∨
              quotV4Hom (x * lift34 c3Perm7) = 1 := by decide
          rcases hd α hα with h | h | h
          · exact ⟨α, h, Or.inl rfl⟩
          · exact ⟨α * (lift34 c3Perm7)⁻¹, h, Or.inr (Or.inl (by group))⟩
          · exact ⟨α * lift34 c3Perm7, h, Or.inr (Or.inr (by group))⟩
        rcases hdec with ⟨v, hv, hα_eq | hα_eq | hα_eq⟩
        · rw [hα_eq]; exact hV4_ker v hv
        · rw [hα_eq, show (⟨v * lift34 c3Perm7, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
            ⟨v, trivial⟩ * ⟨lift34 c3Perm7, trivial⟩ from rfl, map_mul φT, hV4_ker v hv,
            show φT ⟨lift34 c3Perm7, trivial⟩ = y3 from rfl, hy1, mul_one]
        · rw [hα_eq, show (⟨v * (lift34 c3Perm7)⁻¹, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
            ⟨v, trivial⟩ * ⟨lift34 c3Perm7, trivial⟩⁻¹ from rfl, map_mul φT, map_inv φT, hV4_ker v hv,
            show φT ⟨lift34 c3Perm7, trivial⟩ = y3 from rfl, hy1, inv_one, mul_one]
      rcases hφT_surj ((Equiv.Perm.mem_alternatingGroup).mpr (by decide : Equiv.Perm.sign c3Perm7 = 1)) with ⟨a, ha⟩
      have hsq : φT (a * a) = c3Perm7 * c3Perm7 := by rw [map_mul φT, ha]
      have heven : Equiv.Perm.sign (a.1 * a.1) = 1 := by simp [Equiv.Perm.sign_mul]
      rw [show a * a = ⟨a.1 * a.1, trivial⟩ from rfl, hall _ heven] at hsq
      exact absurd hsq (by decide)
    have hys_ne : ys ≠ 1 := fun hys1 => by
      have hc : y3 = y3⁻¹ := by rw [hys1, one_mul, inv_one, mul_one] at hconj_rel; exact hconj_rel
      have hd : ∀ x : Equiv.Perm (Fin 3), x ^ 3 = 1 → x ≠ 1 → x = x⁻¹ → False := by decide
      exact hd y3 hy3_cube hy3_ne hc
    have hconj_pair : ∃ γ : Equiv.Perm (Fin 3), γ * y3 * γ⁻¹ = c3Perm7 ∧ γ * ys * γ⁻¹ = sw01_7 := by
      have hy3_cases : y3 = c3Perm7 ∨ y3 = c3Perm7⁻¹ := by
        rcases perm3_cases_7 y3 with h | h | h | h | h | h
        · exact absurd h hy3_ne
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; rw [h] at hy3_cube; exact absurd hy3_cube (by decide)
        · exfalso; rw [h] at hy3_cube; exact absurd hy3_cube (by decide)
        · exfalso; rw [h] at hy3_cube; exact absurd hy3_cube (by decide)
      have hys_cases : ys = sw3Fun 0 ∨ ys = sw3Fun 1 ∨ ys = sw3Fun 2 := by
        rcases perm3_cases_7 ys with h | h | h | h | h | h
        · exact absurd h hys_ne
        · exfalso; rw [h] at hys_sq; exact absurd hys_sq (by decide)
        · exfalso; rw [h] at hys_sq; exact absurd hys_sq (by decide)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases hy3_cases with hy3 | hy3 <;> rcases hys_cases with hys | hys | hys
      · exact ⟨1, by rw [hy3]; decide, by rw [hys]; decide⟩
      · exact ⟨c3Perm7⁻¹, by rw [hy3]; decide, by rw [hys]; decide⟩
      · exact ⟨c3Perm7, by rw [hy3]; decide, by rw [hys]; decide⟩
      · exact ⟨sw3Fun 0, by rw [hy3]; decide, by rw [hys]; decide⟩
      · exact ⟨sw3Fun 2, by rw [hy3]; decide, by rw [hys]; decide⟩
      · exact ⟨sw3Fun 1, by rw [hy3]; decide, by rw [hys]; decide⟩
    rcases hconj_pair with ⟨γ, hγ3, hγs⟩
    let H' := conjSubgroup (embed43 1 γ) H
    refine dominance_of_conjSubgroup (embed43 1 γ) H (fun ρ' _ {B} hB => ?_) ρ hA
    refine dominance_of_canon76 H' (fun τ => ?_) ρ' hB
    have hφ_eq : ∀ α : Equiv.Perm (Fin 4), γ * φT ⟨α, trivial⟩ * γ⁻¹ = quotV4Hom α := fun α => by
      have hdec : ∃ v ∈ V4_sub,
          α = v ∨ α = v * lift34 c3Perm7 ∨ α = v * lift34 c3Perm7⁻¹ ∨
          α = v * lift34 sw01_7 ∨ α = v * lift34 (sw01_7 * c3Perm7) ∨
          α = v * lift34 (sw01_7 * c3Perm7⁻¹) := by
        let β := quotV4Hom α
        have hv : α * (lift34 β)⁻¹ ∈ V4_sub := by
          dsimp only [V4_sub]; rw [quotV4Hom.mem_ker, map_mul, map_inv, quotV4Hom_lift34, mul_inv_cancel]
        refine ⟨α * (lift34 β)⁻¹, hv, ?_⟩
        rcases perm3_cases_7 β with h | h | h | h | h | h
        · left; simp [β, h]
        · right; left; rw [show c3Perm7 = β from h.symm]; simp
        · right; right; left; rw [show c3Perm7⁻¹ = β from h.symm]; simp
        · right; right; right; left; rw [show sw01_7 = β from h.symm]; simp
        · right; right; right; right; left; rw [show sw01_7 * c3Perm7 = β from h.symm]; simp
        · right; right; right; right; right; rw [show sw01_7 * c3Perm7⁻¹ = β from h.symm]; simp
      rcases hdec with ⟨v, hv, hα | hα | hα | hα | hα | hα⟩
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        rw [hα, hv1, hqv]; group
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        rw [hα, show (⟨v * lift34 c3Perm7, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
          ⟨v, trivial⟩ * ⟨lift34 c3Perm7, trivial⟩ from rfl, map_mul φT, hv1, one_mul,
          map_mul quotV4Hom, quotV4Hom_lift34, hqv, one_mul]
        exact hγ3
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        rw [hα, show (⟨v * lift34 c3Perm7⁻¹, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
          ⟨v, trivial⟩ * ⟨lift34 c3Perm7, trivial⟩⁻¹ from Subtype.ext (by simp),
          map_mul φT, map_inv φT, hv1, one_mul, map_mul quotV4Hom, quotV4Hom_lift34, hqv, one_mul]
        calc γ * y3⁻¹ * γ⁻¹ = (γ * y3 * γ⁻¹)⁻¹ := by group
          _ = c3Perm7⁻¹ := by rw [hγ3]
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        rw [hα, show (⟨v * lift34 sw01_7, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
          ⟨v, trivial⟩ * ⟨lift34 sw01_7, trivial⟩ from rfl, map_mul φT, hv1, one_mul,
          map_mul quotV4Hom, quotV4Hom_lift34, hqv, one_mul]
        exact hγs
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        rw [hα, show (⟨v * lift34 (sw01_7 * c3Perm7), trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
          ⟨v, trivial⟩ * ⟨lift34 sw01_7, trivial⟩ * ⟨lift34 c3Perm7, trivial⟩ from Subtype.ext (by simp [mul_assoc]),
          map_mul φT, map_mul φT, hv1, one_mul, map_mul quotV4Hom, quotV4Hom_lift34, hqv, one_mul]
        calc γ * (ys * y3) * γ⁻¹ = (γ * ys * γ⁻¹) * (γ * y3 * γ⁻¹) := by group
          _ = sw01_7 * c3Perm7 := by rw [hγs, hγ3]
      · have hv1 := hV4_ker v hv
        have hqv : quotV4Hom v = 1 := quotV4Hom.mem_ker.mp hv
        rw [hα, show (⟨v * lift34 (sw01_7 * c3Perm7⁻¹), trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) =
          ⟨v, trivial⟩ * ⟨lift34 sw01_7, trivial⟩ * ⟨lift34 c3Perm7, trivial⟩⁻¹ from Subtype.ext (by simp [mul_assoc]),
          map_mul φT, map_mul φT, map_inv φT, hv1, one_mul, map_mul quotV4Hom, quotV4Hom_lift34, hqv, one_mul]
        calc γ * (ys * y3⁻¹) * γ⁻¹ = (γ * ys * γ⁻¹) * (γ * y3 * γ⁻¹)⁻¹ := by group
          _ = sw01_7 * c3Perm7⁻¹ := by rw [hγs, hγ3]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      rcases (hH σ).mp hσ with ⟨α, hα_eq⟩
      refine ⟨α.1, ?_⟩
      change embed43 α.1 (quotV4Hom α.1) = (MulAut.conj (embed43 1 γ)) σ
      rw [← hα_eq, MulAut.conj_apply, embed43_inv, ← embed43_mul, ← embed43_mul]
      have hpe : γ * φ α * γ⁻¹ = quotV4Hom α.1 := by
        have hsub : φ α = φT ⟨α.1, trivial⟩ := by dsimp only [φT]; congr 1
        rw [hsub]; exact hφ_eq α.1
      simp [hpe]
    · rintro ⟨α, rfl⟩
      have hα_H1 : α ∈ H1 := hEq ▸ trivial
      have hmem : (embed43 1 γ)⁻¹ * embed43 α (quotV4Hom α) * embed43 1 γ ∈ H := by
        rw [hH]
        refine ⟨⟨α, hα_H1⟩, ?_⟩
        rw [embed43_inv, ← embed43_mul, ← embed43_mul]
        have hpe : γ⁻¹ * quotV4Hom α * γ = φ ⟨α, hα_H1⟩ := by
          have h1 := hφ_eq α
          have hsub : φ ⟨α, hα_H1⟩ = φT ⟨α, trivial⟩ := by dsimp only [φT]; congr 1
          rw [hsub, ← h1]; group
        simp [hpe]
      exact ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩

/-! ## Section 6: Complete Order-7 Intransitive Dominance Theorem -/

private noncomputable def orbitFin (H : Subgroup (Equiv.Perm (Fin 7))) (x : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter fun y => ∃ g ∈ H, g x = y

private lemma mem_orbitFin_self (H : Subgroup (Equiv.Perm (Fin 7))) (x : Fin 7) :
    x ∈ orbitFin H x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, H.one_mem, rfl⟩

private lemma orbitFin_inv (H : Subgroup (Equiv.Perm (Fin 7))) (x : Fin 7) :
    ∀ g ∈ H, ∀ y : Fin 7, y ∈ orbitFin H x ↔ g y ∈ orbitFin H x := fun g hg y => by
  simp only [orbitFin, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨g * h, H.mul_mem hg hh, rfl⟩
  · rintro ⟨h, hh, hh_eq⟩
    exact ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hg) hh, by
      change g⁻¹ (h x) = y; rw [hh_eq]; simp⟩

private lemma orbitFin_eq_of_mem (H : Subgroup (Equiv.Perm (Fin 7))) {x y : Fin 7}
    (hy : y ∈ orbitFin H x) : orbitFin H y = orbitFin H x := by
  simp only [orbitFin, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨g0, hg0, rfl⟩
  ext z
  simp only [orbitFin, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨h * g0, H.mul_mem hh hg0, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨h * g0⁻¹, H.mul_mem hh (H.inv_mem hg0), by simp⟩

private lemma perm_map_finset_to_prefix (S : Finset (Fin 7)) :
    ∃ π : Equiv.Perm (Fin 7), ∀ x : Fin 7, x ∈ S ↔ (π x).1 < S.card := by
  let k := S.card
  let A := {x : Fin 7 // x ∈ S}
  let B := {y : Fin 7 // y.1 < k}
  let Ac := {x : Fin 7 // x ∉ S}
  let Bc := {y : Fin 7 // ¬ y.1 < k}
  have hB_card : Fintype.card B = k := by
    have hk_le : k ≤ 7 := by simpa using S.card_le_univ
    let f : {i : ℕ // i ∈ Finset.range k} ≃ B :=
      ⟨fun i => ⟨⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩, Finset.mem_range.mp i.2⟩,
       fun y => ⟨y.1.1, Finset.mem_range.mpr y.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.card_congr f, Fintype.card_coe, Finset.card_range]
  have hAB : Fintype.card A = Fintype.card B := by rw [Fintype.card_coe, hB_card]
  have hAcBc : Fintype.card Ac = Fintype.card Bc := by
    have hA_c : Fintype.card Ac = 7 - Fintype.card A := by
      dsimp only [Ac, A]; rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hB_c : Fintype.card Bc = 7 - Fintype.card B := by
      dsimp only [Bc, B]; rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hA_le : Fintype.card A ≤ 7 := by
      dsimp only [A]; simpa using Fintype.card_subtype_le (fun x : Fin 7 => x ∈ S)
    have hB_le : Fintype.card B ≤ 7 := by
      dsimp only [B]; simpa using Fintype.card_subtype_le (fun y : Fin 7 => y.1 < k)
    omega
  let e1 : A ≃ B := Fintype.equivOfCardEq hAB
  let e2 : Ac ≃ Bc := Fintype.equivOfCardEq hAcBc
  let π : Equiv.Perm (Fin 7) :=
    { toFun := fun x => if hx : x ∈ S then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
      invFun := fun y => if hy : y.1 < k then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · have hlt : (e1 ⟨x, hx⟩).1.1 < k := (e1 ⟨x, hx⟩).2
          simp [hx, hlt]
        · have hnlt : ¬ (e2 ⟨x, hx⟩).1.1 < k := (e2 ⟨x, hx⟩).2
          simp [hx, hnlt]
      right_inv := fun y => by
        by_cases hy : y.1 < k
        · have hm : (e1.symm ⟨y, hy⟩).1 ∈ S := (e1.symm ⟨y, hy⟩).2
          simp [hy, hm]
        · have hnm : (e2.symm ⟨y, hy⟩).1 ∉ S := (e2.symm ⟨y, hy⟩).2
          simp [hy, hnm] }
  refine ⟨π, fun x => ?_⟩
  by_cases hx : x ∈ S
  · simp only [π, Equiv.coe_fn_mk, hx, true_iff]
    exact (e1 ⟨x, hx⟩).2
  · simp only [π, Equiv.coe_fn_mk, hx, false_iff]
    exact (e2 ⟨x, hx⟩).2

private lemma embed43_of_preserves_4
    (τ : Equiv.Perm (Fin 7)) (hpres : ∀ i : Fin 7, i.1 < 4 ↔ (τ i).1 < 4) :
    ∃ (α : Equiv.Perm (Fin 4)) (β : Equiv.Perm (Fin 3)), embed43 α β = τ := by
  have h_inv_apply : ∀ y, τ (τ⁻¹ y) = y := Equiv.apply_symm_apply τ
  have h_apply_inv : ∀ y, τ⁻¹ (τ y) = y := Equiv.symm_apply_apply τ
  have h1 : ∀ i : Fin 4, (τ ⟨i.1, by omega⟩).1 < 4 := fun i => (hpres _).mp i.2
  have hi1 : ∀ i : Fin 4, (τ⁻¹ ⟨i.1, by omega⟩).1 < 4 := fun i => by
    by_contra h
    have hlt := (hpres (τ⁻¹ ⟨i.1, by omega⟩)).mpr
    rw [h_inv_apply] at hlt
    exact h (hlt i.2)
  have h2 : ∀ j : Fin 3, 4 ≤ (τ ⟨j.1 + 4, by omega⟩).1 := fun j => by
    by_contra h; push Not at h
    have hlt := (hpres ⟨j.1 + 4, by omega⟩).mpr h
    dsimp at hlt; omega
  have hi2 : ∀ j : Fin 3, 4 ≤ (τ⁻¹ ⟨j.1 + 4, by omega⟩).1 := fun j => by
    by_contra h; push Not at h
    have hlt := (hpres (τ⁻¹ ⟨j.1 + 4, by omega⟩)).mp h
    rw [h_inv_apply] at hlt
    dsimp at hlt; omega
  let α : Equiv.Perm (Fin 4) :=
    { toFun := fun i => ⟨(τ ⟨i.1, by omega⟩).1, h1 i⟩
      invFun := fun i => ⟨(τ⁻¹ ⟨i.1, by omega⟩).1, hi1 i⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun i => Fin.ext (by simp) }
  let β : Equiv.Perm (Fin 3) :=
    { toFun := fun j => ⟨(τ ⟨j.1 + 4, by omega⟩).1 - 4, by have := (τ ⟨j.1 + 4, by omega⟩).2; have := h2 j; omega⟩
      invFun := fun j => ⟨(τ⁻¹ ⟨j.1 + 4, by omega⟩).1 - 4, by have := (τ⁻¹ ⟨j.1 + 4, by omega⟩).2; have := hi2 j; omega⟩
      left_inv := fun j => Fin.ext (by
        have ha : (⟨(τ ⟨j.1 + 4, by omega⟩).1 - 4 + 4, by have := (τ ⟨j.1 + 4, by omega⟩).2; have := h2 j; omega⟩ : Fin 7) =
            τ ⟨j.1 + 4, by omega⟩ := Fin.ext (by change (τ ⟨j.1 + 4, by omega⟩).1 - 4 + 4 = _; have := h2 j; omega)
        change (τ⁻¹ ⟨(τ ⟨j.1 + 4, by omega⟩).1 - 4 + 4, _⟩).1 - 4 = j.1
        rw [ha, h_apply_inv]; dsimp; omega)
      right_inv := fun j => Fin.ext (by
        have ha : (⟨(τ⁻¹ ⟨j.1 + 4, by omega⟩).1 - 4 + 4, by have := (τ⁻¹ ⟨j.1 + 4, by omega⟩).2; have := hi2 j; omega⟩ : Fin 7) =
            τ⁻¹ ⟨j.1 + 4, by omega⟩ := Fin.ext (by change (τ⁻¹ ⟨j.1 + 4, by omega⟩).1 - 4 + 4 = _; have := hi2 j; omega)
        change (τ ⟨(τ⁻¹ ⟨j.1 + 4, by omega⟩).1 - 4 + 4, _⟩).1 - 4 = j.1
        rw [ha, h_inv_apply]; dsimp; omega) }
  refine ⟨α, β, Equiv.ext fun x => Fin.ext ?_⟩
  rcases Nat.lt_or_ge x.1 4 with hx | hx
  · simp [embed43, hx, α]
  · simp only [embed43, Equiv.coe_fn_mk, show ¬ x.1 < 4 by omega, dite_false]
    have hx_eq : (⟨x.1 - 4 + 4, by have := x.2; omega⟩ : Fin 7) = x := Fin.ext (by dsimp; omega)
    have hge := h2 ⟨x.1 - 4, by have := x.2; omega⟩
    dsimp only [β, Equiv.coe_fn_mk]
    rw [hx_eq] at hge ⊢; omega

private lemma embed25_of_preserves_2
    (τ : Equiv.Perm (Fin 7)) (hpres : ∀ i : Fin 7, i.1 < 2 ↔ (τ i).1 < 2) :
    ∃ (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 5)), embed25 α β = τ := by
  have h_inv_apply : ∀ y, τ (τ⁻¹ y) = y := Equiv.apply_symm_apply τ
  have h_apply_inv : ∀ y, τ⁻¹ (τ y) = y := Equiv.symm_apply_apply τ
  have h1 : ∀ i : Fin 2, (τ ⟨i.1, by omega⟩).1 < 2 := fun i => (hpres _).mp i.2
  have hi1 : ∀ i : Fin 2, (τ⁻¹ ⟨i.1, by omega⟩).1 < 2 := fun i => by
    by_contra h
    have hlt := (hpres (τ⁻¹ ⟨i.1, by omega⟩)).mpr
    rw [h_inv_apply] at hlt
    exact h (hlt i.2)
  have h2 : ∀ j : Fin 5, 2 ≤ (τ ⟨j.1 + 2, by omega⟩).1 := fun j => by
    by_contra h; push Not at h
    have hlt := (hpres ⟨j.1 + 2, by omega⟩).mpr h
    dsimp at hlt; omega
  have hi2 : ∀ j : Fin 5, 2 ≤ (τ⁻¹ ⟨j.1 + 2, by omega⟩).1 := fun j => by
    by_contra h; push Not at h
    have hlt := (hpres (τ⁻¹ ⟨j.1 + 2, by omega⟩)).mp h
    rw [h_inv_apply] at hlt
    dsimp at hlt; omega
  let α : Equiv.Perm (Fin 2) :=
    { toFun := fun i => ⟨(τ ⟨i.1, by omega⟩).1, h1 i⟩
      invFun := fun i => ⟨(τ⁻¹ ⟨i.1, by omega⟩).1, hi1 i⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun i => Fin.ext (by simp) }
  let β : Equiv.Perm (Fin 5) :=
    { toFun := fun j => ⟨(τ ⟨j.1 + 2, by omega⟩).1 - 2, by have := (τ ⟨j.1 + 2, by omega⟩).2; have := h2 j; omega⟩
      invFun := fun j => ⟨(τ⁻¹ ⟨j.1 + 2, by omega⟩).1 - 2, by have := (τ⁻¹ ⟨j.1 + 2, by omega⟩).2; have := hi2 j; omega⟩
      left_inv := fun j => Fin.ext (by
        have ha : (⟨(τ ⟨j.1 + 2, by omega⟩).1 - 2 + 2, by have := (τ ⟨j.1 + 2, by omega⟩).2; have := h2 j; omega⟩ : Fin 7) =
            τ ⟨j.1 + 2, by omega⟩ := Fin.ext (by change (τ ⟨j.1 + 2, by omega⟩).1 - 2 + 2 = _; have := h2 j; omega)
        change (τ⁻¹ ⟨(τ ⟨j.1 + 2, by omega⟩).1 - 2 + 2, _⟩).1 - 2 = j.1
        rw [ha, h_apply_inv]; dsimp; omega)
      right_inv := fun j => Fin.ext (by
        have ha : (⟨(τ⁻¹ ⟨j.1 + 2, by omega⟩).1 - 2 + 2, by have := (τ⁻¹ ⟨j.1 + 2, by omega⟩).2; have := hi2 j; omega⟩ : Fin 7) =
            τ⁻¹ ⟨j.1 + 2, by omega⟩ := Fin.ext (by change (τ⁻¹ ⟨j.1 + 2, by omega⟩).1 - 2 + 2 = _; have := hi2 j; omega)
        change (τ ⟨(τ⁻¹ ⟨j.1 + 2, by omega⟩).1 - 2 + 2, _⟩).1 - 2 = j.1
        rw [ha, h_inv_apply]; dsimp; omega) }
  refine ⟨α, β, Equiv.ext fun x => Fin.ext ?_⟩
  rcases Nat.lt_or_ge x.1 2 with hx | hx
  · have hle : x.1 ≤ 1 := by omega
    simp [embed25, hle, α]
  · simp only [embed25, Equiv.coe_fn_mk, show ¬ x.1 < 2 by omega, dite_false]
    change (τ ⟨(⟨x.1 - 2, by have := x.2; omega⟩ : Fin 5).1 + 2, by omega⟩).1 - 2 + 2 = (τ x).1
    have hsub : (⟨(⟨x.1 - 2, by have := x.2; omega⟩ : Fin 5).1 + 2, by omega⟩ : Fin 7) = x :=
      Fin.ext (by dsimp; omega)
    have hge := h2 ⟨x.1 - 2, by have := x.2; omega⟩
    rw [hsub] at hge ⊢; omega

/-- **Order-7 Intransitive Theorem:** Every intransitive subgroup `H ≤ S_7` satisfies
Lieb permanental dominance for every irreducible complex representation and PSD `7 × 7` matrix. -/
theorem order7_intransitive_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 7)))
    (hintrans : ¬ MulAction.IsPretransitive H (Fin 7))
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  have horb_lt7 : ∀ x : Fin 7, (orbitFin H x).card ≤ 6 := fun x => by
    by_contra hgt; push Not at hgt
    have hcard : (orbitFin H x).card = 7 := le_antisymm (by simpa using (orbitFin H x).card_le_univ) hgt
    have huniv : orbitFin H x = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
    apply hintrans
    refine ⟨fun a b => ?_⟩
    have ha := Finset.mem_filter.mp (huniv ▸ Finset.mem_univ a)
    have hb := Finset.mem_filter.mp (huniv ▸ Finset.mem_univ b)
    rcases ha.2 with ⟨g1, hg1, hg1_eq⟩
    rcases hb.2 with ⟨g2, hg2, hg2_eq⟩
    exact ⟨⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1)⟩, by change (g2 * g1⁻¹) a = b; rw [← hg1_eq]; simp [hg2_eq]⟩
  have horb_pos : ∀ x : Fin 7, 1 ≤ (orbitFin H x).card := fun x =>
    Finset.card_pos.mpr ⟨x, mem_orbitFin_self H x⟩
  by_cases h1 : ∃ x : Fin 7, (orbitFin H x).card = 1
  · rcases h1 with ⟨x, hx⟩
    have hs : orbitFin H x = {x} := Finset.card_eq_one.mp hx |> fun ⟨y, hy⟩ => by
      have hx_in : x ∈ orbitFin H x := mem_orbitFin_self H x
      rw [hy, Finset.mem_singleton] at hx_in; rw [hy, hx_in]
    have hfix : ∀ τ ∈ H, τ x = x := fun τ hτ => by
      have hm : τ x ∈ orbitFin H x := (orbitFin_inv H x τ hτ x).mp (mem_orbitFin_self H x)
      rw [hs, Finset.mem_singleton] at hm; exact hm
    let π := Equiv.swap (0 : Fin 7) x
    refine dominance_of_conjSubgroup π H (fun ρ' _ {B} hB => ?_) ρ hA
    refine dominance_of_fixes_zero_7 (conjSubgroup π H) (fun τ ⟨σ, hσ, hστ⟩ => ?_) ρ' hB
    rw [← hστ]; simp [MulAut.conj_apply, π, hfix σ hσ]
  · by_cases h6 : ∃ x : Fin 7, (orbitFin H x).card = 6
    · rcases h6 with ⟨x, hx⟩
      have hcompl_card : (orbitFin H x)ᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hx]
      rcases Finset.card_eq_one.mp hcompl_card with ⟨z, hz⟩
      have hz_mem : z ∉ orbitFin H x := by
        have := Finset.mem_compl.mp (hz ▸ Finset.mem_singleton_self z); exact this
      have hfix : ∀ τ ∈ H, τ z = z := fun τ hτ => by
        have hnc : τ z ∉ orbitFin H x := fun hm => by
          have hz_in : z ∈ orbitFin H x := (orbitFin_inv H x τ hτ z).mpr hm
          exact hz_mem hz_in
        have hmem : τ z ∈ ({z} : Finset (Fin 7)) := by
          rw [← hz, Finset.mem_compl]; exact hnc
        exact Finset.mem_singleton.mp hmem
      let π := Equiv.swap (0 : Fin 7) z
      refine dominance_of_conjSubgroup π H (fun ρ' _ {B} hB => ?_) ρ hA
      refine dominance_of_fixes_zero_7 (conjSubgroup π H) (fun τ ⟨σ, hσ, hστ⟩ => ?_) ρ' hB
      rw [← hστ]; simp [MulAut.conj_apply, π, hfix σ hσ]
    · by_cases h2 : ∃ x : Fin 7, (orbitFin H x).card = 2
      · rcases h2 with ⟨x, hx⟩
        let S := orbitFin H x
        obtain ⟨π, hπ⟩ := perm_map_finset_to_prefix S
        have h_inv_apply : ∀ y, π (π⁻¹ y) = y := Equiv.apply_symm_apply π
        rw [hx] at hπ
        refine dominance_of_conjSubgroup π H (fun ρ' _ {B} hB => ?_) ρ hA
        refine dominance_of_le_S2xS5 (conjSubgroup π H) (fun τ ⟨σ, hσ, hστ⟩ => ?_) ρ' hB
        refine embed25_of_preserves_2 τ fun i => ?_
        rw [← hστ]; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        change i.1 < 2 ↔ (π (σ (π⁻¹ i))).1 < 2
        rw [← hπ (σ (π⁻¹ i)), ← orbitFin_inv H x σ hσ (π⁻¹ i), hπ (π⁻¹ i), h_inv_apply]
      · by_cases h5 : ∃ x : Fin 7, (orbitFin H x).card = 5
        · rcases h5 with ⟨x, hx⟩
          let S := (orbitFin H x)ᶜ
          have hS_card : S.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hx]
          obtain ⟨π, hπ⟩ := perm_map_finset_to_prefix S
          have h_inv_apply : ∀ y, π (π⁻¹ y) = y := Equiv.apply_symm_apply π
          rw [hS_card] at hπ
          refine dominance_of_conjSubgroup π H (fun ρ' _ {B} hB => ?_) ρ hA
          refine dominance_of_le_S2xS5 (conjSubgroup π H) (fun τ ⟨σ, hσ, hστ⟩ => ?_) ρ' hB
          refine embed25_of_preserves_2 τ fun i => ?_
          rw [← hστ]; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          change i.1 < 2 ↔ (π (σ (π⁻¹ i))).1 < 2
          have hS_inv : ∀ y : Fin 7, y ∈ S ↔ σ y ∈ S := fun y => by
            simp only [S, Finset.mem_compl, orbitFin_inv H x σ hσ y]
          rw [← hπ (σ (π⁻¹ i)), ← hS_inv (π⁻¹ i), hπ (π⁻¹ i), h_inv_apply]
        · have horb34 : ∀ x : Fin 7, (orbitFin H x).card = 3 ∨ (orbitFin H x).card = 4 := fun x => by
            have hlt := horb_lt7 x; have hge := horb_pos x
            have hn1 : (orbitFin H x).card ≠ 1 := fun h => h1 ⟨x, h⟩
            have hn2 : (orbitFin H x).card ≠ 2 := fun h => h2 ⟨x, h⟩
            have hn5 : (orbitFin H x).card ≠ 5 := fun h => h5 ⟨x, h⟩
            have hn6 : (orbitFin H x).card ≠ 6 := fun h => h6 ⟨x, h⟩
            omega
          let S : Finset (Fin 7) := if (orbitFin H 0).card = 4 then orbitFin H 0 else (orbitFin H 0)ᶜ
          have hS_card : S.card = 4 := by
            by_cases h4 : (orbitFin H 0).card = 4
            · simp [S, h4]
            · have h3 : (orbitFin H 0).card = 3 := (horb34 0).resolve_right h4
              simp [S, Finset.card_compl, h3]
          have hS_inv : ∀ σ ∈ H, ∀ y : Fin 7, y ∈ S ↔ σ y ∈ S := fun σ hσ y => by
            by_cases h4 : (orbitFin H 0).card = 4
            · simp only [S, h4, ite_true]; exact orbitFin_inv H 0 σ hσ y
            · simp only [S, h4, ite_false, Finset.mem_compl, orbitFin_inv H 0 σ hσ y]
          have hS_trans : ∀ a ∈ S, ∀ b ∈ S, ∃ σ ∈ H, σ a = b := fun a ha b hb => by
            by_cases h4 : (orbitFin H 0).card = 4
            · simp only [S, h4, ite_true] at ha hb
              rcases (Finset.mem_filter.mp ha).2 with ⟨g1, hg1, rfl⟩
              rcases (Finset.mem_filter.mp hb).2 with ⟨g2, hg2, rfl⟩
              exact ⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1), by simp⟩
            · simp only [S, h4, ite_false, Finset.mem_compl] at ha hb
              have hsub : orbitFin H a ⊆ S := fun w hw => by
                rcases (Finset.mem_filter.mp hw).2 with ⟨g, hg, rfl⟩
                exact (hS_inv g hg a).mp (by simp only [S, h4, ite_false, Finset.mem_compl]; exact ha)
              have hle4 : (orbitFin H a).card ≤ 4 := by
                calc (orbitFin H a).card ≤ S.card := Finset.card_le_card hsub
                  _ = 4 := hS_card
              have heq4 : (orbitFin H a).card = 4 := by
                rcases horb34 a with hc3 | hc4
                · exfalso
                  have hdiff : (S \ orbitFin H a).card = 1 := by
                    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS_card, hc3]
                  rcases Finset.card_eq_one.mp hdiff with ⟨z, hz⟩
                  have hz_in : z ∈ S \ orbitFin H a := hz ▸ Finset.mem_singleton_self z
                  have hzS : z ∈ S := (Finset.mem_sdiff.mp hz_in).1
                  have hzna : z ∉ orbitFin H a := (Finset.mem_sdiff.mp hz_in).2
                  have hz_sub : orbitFin H z ⊆ S \ orbitFin H a := fun w hw => by
                    rcases (Finset.mem_filter.mp hw).2 with ⟨g, hg, rfl⟩
                    refine Finset.mem_sdiff.mpr ⟨(hS_inv g hg z).mp hzS, fun hm => ?_⟩
                    exact hzna ((orbitFin_inv H a g hg z).mpr hm)
                  have hle1 : (orbitFin H z).card ≤ 1 := by
                    calc (orbitFin H z).card ≤ (S \ orbitFin H a).card := Finset.card_le_card hz_sub
                      _ = 1 := hdiff
                  rcases horb34 z with h3 | h4' <;> omega
                · exact hc4
              have huniv : orbitFin H a = S := Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, heq4])
              have hb' : b ∈ orbitFin H a := by rw [huniv]; simpa only [S, h4, ite_false, Finset.mem_compl] using hb
              rcases (Finset.mem_filter.mp hb').2 with ⟨g, hg, rfl⟩
              exact ⟨g, hg, rfl⟩
          have hSc_trans : ∀ a ∉ S, ∀ b ∉ S, ∃ σ ∈ H, σ a = b := fun a ha b hb => by
            by_cases h4 : (orbitFin H 0).card = 4
            · simp only [S, h4, ite_true] at ha hb
              have hsub : orbitFin H a ⊆ (orbitFin H 0)ᶜ := fun w hw => by
                rcases (Finset.mem_filter.mp hw).2 with ⟨g, hg, rfl⟩
                rw [Finset.mem_compl, ← orbitFin_inv H 0 g hg a]; exact ha
              have hle3 : (orbitFin H a).card ≤ 3 := by
                calc (orbitFin H a).card ≤ (orbitFin H 0)ᶜ.card := Finset.card_le_card hsub
                  _ = 3 := by rw [Finset.card_compl, Fintype.card_fin, h4]
              have heq3 : (orbitFin H a).card = 3 := (horb34 a).resolve_right (by omega)
              have huniv : orbitFin H a = (orbitFin H 0)ᶜ :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_compl, Fintype.card_fin, h4, heq3])
              have hb' : b ∈ orbitFin H a := by rw [huniv, Finset.mem_compl]; exact hb
              rcases (Finset.mem_filter.mp hb').2 with ⟨g, hg, rfl⟩
              exact ⟨g, hg, rfl⟩
            · simp only [S, h4, ite_false, Finset.mem_compl, not_not] at ha hb
              rcases (Finset.mem_filter.mp ha).2 with ⟨g1, hg1, rfl⟩
              rcases (Finset.mem_filter.mp hb).2 with ⟨g2, hg2, rfl⟩
              exact ⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1), by simp⟩
          obtain ⟨π, hπ⟩ := perm_map_finset_to_prefix S
          have h_inv_apply : ∀ y, π (π⁻¹ y) = y := Equiv.apply_symm_apply π
          rw [hS_card] at hπ
          let H' := conjSubgroup π H
          refine dominance_of_conjSubgroup π H (fun ρ' _ {B} hB => ?_) ρ hA
          have hpres : ∀ τ ∈ H', ∀ i : Fin 7, i.1 < 4 ↔ (τ i).1 < 4 := fun τ ⟨σ, hσ, hστ⟩ i => by
            rw [← hστ]; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            change i.1 < 4 ↔ (π (σ (π⁻¹ i))).1 < 4
            rw [← hπ (σ (π⁻¹ i)), ← hS_inv σ hσ (π⁻¹ i), hπ (π⁻¹ i), h_inv_apply]
          have hH'_embed : ∀ τ ∈ H', ∃ (α : Equiv.Perm (Fin 4)) (β : Equiv.Perm (Fin 3)), embed43 α β = τ :=
            fun τ hτ => embed43_of_preserves_4 τ (hpres τ hτ)
          let H1 : Subgroup (Equiv.Perm (Fin 4)) :=
            { carrier := {α | ∃ β : Equiv.Perm (Fin 3), embed43 α β ∈ H'}
              one_mem' := ⟨1, by rw [embed43_one]; exact H'.one_mem⟩
              mul_mem' := fun ⟨βa, ha⟩ ⟨βb, hb⟩ => ⟨βa * βb, by rw [embed43_mul]; exact H'.mul_mem ha hb⟩
              inv_mem' := fun ⟨β, hβ⟩ => ⟨β⁻¹, by rw [← embed43_inv]; exact H'.inv_mem hβ⟩ }
          let H2 : Subgroup (Equiv.Perm (Fin 3)) :=
            { carrier := {β | ∃ α : Equiv.Perm (Fin 4), embed43 α β ∈ H'}
              one_mem' := ⟨1, by rw [embed43_one]; exact H'.one_mem⟩
              mul_mem' := fun ⟨αa, ha⟩ ⟨αb, hb⟩ => ⟨αa * αb, by rw [embed43_mul]; exact H'.mul_mem ha hb⟩
              inv_mem' := fun ⟨α, hα⟩ => ⟨α⁻¹, by rw [← embed43_inv]; exact H'.inv_mem hα⟩ }
          let N2 : Subgroup (Equiv.Perm (Fin 3)) :=
            { carrier := {β | embed43 1 β ∈ H'}
              one_mem' := by show embed43 1 1 ∈ H'; rw [embed43_one]; exact H'.one_mem
              mul_mem' := fun {a b} ha hb => by
                show embed43 1 (a * b) ∈ H'
                rw [show (1 : Equiv.Perm (Fin 4)) = 1 * 1 from (one_mul 1).symm, embed43_mul]
                exact H'.mul_mem ha hb
              inv_mem' := fun {a} ha => by
                show embed43 1 a⁻¹ ∈ H'
                rw [show (1 : Equiv.Perm (Fin 4)) = 1⁻¹ from inv_one.symm, ← embed43_inv]
                exact H'.inv_mem ha }
          have hH1_trans : ∀ i j : Fin 4, ∃ α ∈ H1, α i = j := fun i j => by
            have hi : π⁻¹ ⟨i.1, by omega⟩ ∈ S := by rw [hπ, h_inv_apply]; simp
            have hj : π⁻¹ ⟨j.1, by omega⟩ ∈ S := by rw [hπ, h_inv_apply]; simp
            rcases hS_trans _ hi _ hj with ⟨σ, hσ, hσ_eq⟩
            have hτ : (MulAut.conj π) σ ∈ H' := ⟨σ, hσ, rfl⟩
            rcases hH'_embed _ hτ with ⟨α, β, hαβ⟩
            refine ⟨α, ⟨β, hαβ ▸ hτ⟩, Fin.ext ?_⟩
            have h1 := congr_arg (fun f : Equiv.Perm (Fin 7) => f ⟨i.1, by omega⟩) hαβ
            have h2 : (embed43 α β) ⟨i.1, by omega⟩ = ⟨(α i).1, by omega⟩ := by simp [embed43, i.2]
            have h3 : ((MulAut.conj π) σ) ⟨i.1, by omega⟩ = ⟨j.1, by omega⟩ := by
              change π (σ (π⁻¹ ⟨i.1, by omega⟩)) = ⟨j.1, by omega⟩
              rw [hσ_eq, h_inv_apply]
            rw [h2, h3] at h1; exact congr_arg (Fin.val : Fin 7 → ℕ) h1
          have hH1_nofix : ∀ k : Fin 4, ∃ α ∈ H1, α k ≠ k := fun k => by
            let j : Fin 4 := if k = 0 then 1 else 0
            have hjk : j ≠ k := by fin_cases k <;> decide
            rcases hH1_trans k j with ⟨α, hα, hα_eq⟩
            exact ⟨α, hα, by rw [hα_eq]; exact hjk⟩
          have hH2_trans : ∀ i j : Fin 3, ∃ β ∈ H2, β i = j := fun i j => by
            have hi : π⁻¹ ⟨i.1 + 4, by omega⟩ ∉ S := by rw [hπ, h_inv_apply]; simp
            have hj : π⁻¹ ⟨j.1 + 4, by omega⟩ ∉ S := by rw [hπ, h_inv_apply]; simp
            rcases hSc_trans _ hi _ hj with ⟨σ, hσ, hσ_eq⟩
            have hτ : (MulAut.conj π) σ ∈ H' := ⟨σ, hσ, rfl⟩
            rcases hH'_embed _ hτ with ⟨α, β, hαβ⟩
            refine ⟨β, ⟨α, hαβ ▸ hτ⟩, Fin.ext ?_⟩
            have h1 := congr_arg (fun f : Equiv.Perm (Fin 7) => f ⟨i.1 + 4, by omega⟩) hαβ
            have h2 : (embed43 α β) ⟨i.1 + 4, by omega⟩ = ⟨(β i).1 + 4, by have := (β i).2; omega⟩ := by
              simp [embed43, show ¬ (i.1 + 4 < 4) by omega]
            have h3 : ((MulAut.conj π) σ) ⟨i.1 + 4, by omega⟩ = ⟨j.1 + 4, by omega⟩ := by
              change π (σ (π⁻¹ ⟨i.1 + 4, by omega⟩)) = ⟨j.1 + 4, by omega⟩
              rw [hσ_eq, h_inv_apply]
            rw [h2, h3] at h1; have hv := congr_arg (Fin.val : Fin 7 → ℕ) h1; dsimp at hv; omega
          have h3_H2 : 3 ∣ Fintype.card H2 := by
            have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H2 (0 : Fin 3)
            have hfull : Fintype.card (MulAction.orbit H2 (0 : Fin 3)) = 3 := by
              have hset : MulAction.orbit H2 (0 : Fin 3) = Set.univ := by
                ext j; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
                rcases hH2_trans 0 j with ⟨β, hβ, rfl⟩; exact ⟨⟨β, hβ⟩, rfl⟩
              rw [hset]; simp
            rw [hfull] at horb
            exact ⟨Fintype.card (MulAction.stabilizer H2 (0 : Fin 3)), horb.symm⟩
          have hc3_H2 : c3Perm7 ∈ H2 := by
            obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_H2
            have hc1 : c.1 ≠ 1 := fun h => by
              have : c = 1 := Subtype.ext h; rw [this, orderOf_one] at hc_ord; omega
            have hc3_sub : c ^ 3 = 1 := by
              have hp := pow_orderOf_eq_one c; rwa [hc_ord] at hp
            have hc3 : c.1 ^ 3 = 1 := Subtype.ext_iff.mp hc3_sub
            rcases perm3_cases_7 c.1 with h | h | h | h | h | h
            · exact absurd h hc1
            · rw [← h]; exact c.2
            · have hi : c3Perm7 = c.1⁻¹ := by rw [h, inv_inv]
              rw [hi]; exact H2.inv_mem c.2
            · exfalso; rw [h] at hc3; exact absurd hc3 (by decide)
            · exfalso; rw [h] at hc3; exact absurd hc3 (by decide)
            · exfalso; rw [h] at hc3; exact absurd hc3 (by decide)
          have hA3_le_H2 : alternatingGroup (Fin 3) ≤ H2 := fun β hβ => by
            rw [Equiv.Perm.mem_alternatingGroup] at hβ
            rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
            · exact H2.one_mem
            · exact hc3_H2
            · exact H2.inv_mem hc3_H2
            · exfalso; exact absurd hβ (by decide)
            · exfalso; exact absurd hβ (by decide)
            · exfalso; exact absurd hβ (by decide)
          by_cases hc3_N2 : c3Perm7 ∈ N2
          · have hA3_le_N2 : alternatingGroup (Fin 3) ≤ N2 := fun β hβ => by
              rw [Equiv.Perm.mem_alternatingGroup] at hβ
              rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
              · exact N2.one_mem
              · exact hc3_N2
              · exact N2.inv_mem hc3_N2
              · exfalso; exact absurd hβ (by decide)
              · exfalso; exact absurd hβ (by decide)
              · exfalso; exact absurd hβ (by decide)
            by_cases hsw_N2 : sw01_7 ∈ N2
            · -- Direct product `H1 × S_3`
              have hN2_top : ∀ β : Equiv.Perm (Fin 3), β ∈ N2 := fun β => by
                rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
                · exact N2.one_mem
                · exact hc3_N2
                · exact N2.inv_mem hc3_N2
                · exact hsw_N2
                · exact N2.mul_mem hsw_N2 hc3_N2
                · exact N2.mul_mem hsw_N2 (N2.inv_mem hc3_N2)
              refine dominance_of_direct_H1_S3 H' H1 (fun τ => ?_) ρ' hB
              constructor
              · intro hτ
                rcases hH'_embed τ hτ with ⟨α, β, rfl⟩
                exact ⟨α, ⟨β, hτ⟩, β, rfl⟩
              · rintro ⟨α, ⟨β0, h0⟩, β, rfl⟩
                have hdiff : embed43 1 (β0⁻¹ * β) ∈ H' := hN2_top (β0⁻¹ * β)
                have hmul := H'.mul_mem h0 hdiff
                rw [← embed43_mul, mul_one, mul_inv_cancel_left] at hmul
                exact hmul
            · by_cases hsw_H2 : sw01_7 ∈ H2
              · -- Index-2 subgroup in `H1 × S_3` (`N2 = A_3`, `H2 = S_3`)
                let K1 : Subgroup (Equiv.Perm (Fin 4)) :=
                  { carrier := {α | embed43 α 1 ∈ H'}
                    one_mem' := by show embed43 1 1 ∈ H'; rw [embed43_one]; exact H'.one_mem
                    mul_mem' := fun {a b} ha hb => by
                      show embed43 (a * b) 1 ∈ H'
                      rw [show (1 : Equiv.Perm (Fin 3)) = 1 * 1 from (one_mul 1).symm, embed43_mul]
                      exact H'.mul_mem ha hb
                    inv_mem' := fun {a} ha => by
                      show embed43 a⁻¹ 1 ∈ H'
                      rw [show (1 : Equiv.Perm (Fin 3)) = 1⁻¹ from inv_one.symm, ← embed43_inv]
                      exact H'.inv_mem ha }
                have hK1_le : K1 ≤ H1 := fun α hα => ⟨1, hα⟩
                rcases hsw_H2 with ⟨a0, ha0_mem⟩
                have ha0_H1 : a0 ∈ H1 := ⟨sw01_7, ha0_mem⟩
                have ha0_not : a0 ∉ K1 := fun hk => by
                  have h1 := H'.mul_mem (H'.inv_mem hk) ha0_mem
                  rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1
                  exact hsw_N2 h1
                have hcoset : ∀ a ∈ H1, a ∈ K1 ∨ embed43 a sw01_7 ∈ H' := fun a ⟨β, hβ⟩ => by
                  by_cases hs : Equiv.Perm.sign β = 1
                  · left
                    have hβ_in : embed43 1 β⁻¹ ∈ H' := hA3_le_N2 ((Equiv.Perm.mem_alternatingGroup).mpr (by simp [hs]))
                    have hm := H'.mul_mem hβ hβ_in
                    rw [← embed43_mul, mul_one, mul_inv_cancel] at hm; exact hm
                  · right
                    have hs' : Equiv.Perm.sign (β⁻¹ * sw01_7) = 1 := by
                      rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact absurd rfl hs
                      · exact absurd (by decide) hs
                      · exact absurd (by decide) hs
                      · decide
                      · decide
                      · decide
                    have hβ_in : embed43 1 (β⁻¹ * sw01_7) ∈ H' :=
                      hA3_le_N2 ((Equiv.Perm.mem_alternatingGroup).mpr hs')
                    have hm := H'.mul_mem hβ hβ_in
                    rw [← embed43_mul, mul_one, mul_inv_cancel_left] at hm; exact hm
                have hK1_idx2 : ∀ a ∈ H1, ∀ b ∈ H1, (a * b ∈ K1 ↔ (a ∈ K1 ↔ b ∈ K1)) := fun a ha b hb => by
                  rcases hcoset a ha with haK | haS <;> rcases hcoset b hb with hbK | hbS
                  · simp [haK, hbK, K1.mul_mem haK hbK]
                  · have hnK : a * b ∉ K1 := fun hab => by
                      have h1 := H'.mul_mem (H'.mul_mem (H'.inv_mem haK) hab) (H'.inv_mem hbS)
                      rw [embed43_inv, embed43_inv, ← embed43_mul, ← embed43_mul] at h1
                      have hinv : a⁻¹ * (a * b) * b⁻¹ = 1 := by group
                      have hsw : (1 : Equiv.Perm (Fin 3))⁻¹ * 1 * sw01_7⁻¹ = sw01_7 := by decide
                      rw [hinv, hsw] at h1; exact hsw_N2 h1
                    have hb_not : b ∉ K1 := fun hk => by
                      have h1 := H'.mul_mem (H'.inv_mem hk) hbS
                      rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1; exact hsw_N2 h1
                    simp [haK, hnK, hb_not]
                  · have hnK : a * b ∉ K1 := fun hab => by
                      have h1 := H'.mul_mem (H'.inv_mem haS) (H'.mul_mem hab (H'.inv_mem hbK))
                      rw [embed43_inv, embed43_inv, ← embed43_mul, ← embed43_mul, inv_one, mul_one, mul_one] at h1
                      have hinv : a⁻¹ * (a * b * b⁻¹) = 1 := by group
                      have hsw_inv : sw01_7⁻¹ = sw01_7 := by decide
                      rw [hinv, hsw_inv] at h1; exact hsw_N2 h1
                    have ha_not : a ∉ K1 := fun hk => by
                      have h1 := H'.mul_mem (H'.inv_mem hk) haS
                      rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1; exact hsw_N2 h1
                    simp [ha_not, hbK, hnK]
                  · have ha_not : a ∉ K1 := fun hk => by
                      have h1 := H'.mul_mem (H'.inv_mem hk) haS
                      rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1; exact hsw_N2 h1
                    have hb_not : b ∉ K1 := fun hk => by
                      have h1 := H'.mul_mem (H'.inv_mem hk) hbS
                      rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1; exact hsw_N2 h1
                    have hab_in : a * b ∈ K1 := by
                      have h1 := H'.mul_mem haS hbS
                      rw [← embed43_mul, show sw01_7 * sw01_7 = 1 by decide] at h1; exact h1
                    simp [ha_not, hb_not, hab_in]
                refine dominance_of_index2_H1_S3 H' H1 K1 hK1_le hK1_idx2 ⟨a0, ha0_H1, ha0_not⟩
                  (fun τ => ?_) ρ' hB
                constructor
                · intro hτ
                  rcases hH'_embed τ hτ with ⟨α, β, rfl⟩
                  have hα : α ∈ H1 := ⟨β, hτ⟩
                  rcases hcoset α hα with hαK | hαS
                  · refine ⟨α, hα, β, rfl, Or.inl ⟨hαK, ?_⟩⟩
                    have h1 := H'.mul_mem (H'.inv_mem hαK) hτ
                    rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1
                    by_contra hns
                    have hodd : ∃ k : Fin 3, β = sw3Fun k := by
                      rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact absurd rfl hns
                      · exact absurd (by decide) hns
                      · exact absurd (by decide) hns
                      · exact ⟨0, rfl⟩
                      · exact ⟨1, rfl⟩
                      · exact ⟨2, rfl⟩
                    rcases hodd with ⟨k, rfl⟩
                    have hsw : sw01_7 ∈ N2 := by
                      have heq : sw01_7 * (sw3Fun k)⁻¹ ∈ alternatingGroup (Fin 3) := by
                        rw [Equiv.Perm.mem_alternatingGroup]; fin_cases k <;> decide
                      have hprod : embed43 1 sw01_7 = embed43 1 (sw01_7 * (sw3Fun k)⁻¹) * embed43 1 (sw3Fun k) := by
                        rw [← embed43_mul, mul_one]; congr 1; group
                      rw [show (sw01_7 ∈ N2) = (embed43 1 sw01_7 ∈ H') from rfl, hprod]
                      exact H'.mul_mem (hA3_le_N2 heq) h1
                    exact hsw_N2 hsw
                  · have hα_not : α ∉ K1 := fun hk => by
                      have h1 := H'.mul_mem (H'.inv_mem hk) hαS
                      rw [embed43_inv, ← embed43_mul, inv_mul_cancel, inv_one, one_mul] at h1; exact hsw_N2 h1
                    refine ⟨α, hα, β, rfl, Or.inr ⟨hα_not, ?_⟩⟩
                    have h1 := H'.mul_mem (H'.inv_mem hαS) hτ
                    rw [embed43_inv, ← embed43_mul, inv_mul_cancel] at h1
                    by_contra hns
                    have hs1 : Equiv.Perm.sign β = 1 := by
                      rcases perm3_cases_7 β with rfl | rfl | rfl | rfl | rfl | rfl
                      · decide
                      · decide
                      · decide
                      · exact absurd rfl hns
                      · exact absurd rfl hns
                      · exact absurd rfl hns
                    have hsw : sw01_7 ∈ N2 := by
                      have hm2 := H'.mul_mem h1 (H'.inv_mem (hA3_le_N2 ((Equiv.Perm.mem_alternatingGroup).mpr hs1)))
                      rw [embed43_inv, ← embed43_mul, inv_one, mul_one, mul_inv_cancel_right] at hm2
                      rw [show sw01_7 = sw01_7⁻¹ by decide]; exact hm2
                    exact hsw_N2 hsw
                · rintro ⟨α, hα, β, rfl, ⟨hαK, hs⟩ | ⟨hα_not, hs⟩⟩
                  · have hm := H'.mul_mem hαK (hA3_le_N2 ((Equiv.Perm.mem_alternatingGroup).mpr hs))
                    rw [← embed43_mul, mul_one, one_mul] at hm; exact hm
                  · rcases hcoset α hα with hαK | hαS
                    · exact absurd hαK hα_not
                    · have heven : sw01_7⁻¹ * β ∈ alternatingGroup (Fin 3) := by
                        rw [Equiv.Perm.mem_alternatingGroup]
                        rcases perm3_cases_7 β with hβ | hβ | hβ | hβ | hβ | hβ
                        · rw [hβ] at hs; exact absurd hs (by decide)
                        · rw [hβ] at hs; exact absurd hs (by decide)
                        · rw [hβ] at hs; exact absurd hs (by decide)
                        · rw [hβ]; decide
                        · rw [hβ]; decide
                        · rw [hβ]; decide
                      have hm := H'.mul_mem hαS (hA3_le_N2 heven)
                      rw [← embed43_mul, mul_one, mul_inv_cancel_left] at hm; exact hm
              · -- Direct product `H1 × A_3` (`H2 = A_3`)
                refine dominance_of_direct_H1_C3 H' H1 (fun τ => ?_) ρ' hB
                constructor
                · intro hτ
                  rcases hH'_embed τ hτ with ⟨α, β, rfl⟩
                  refine ⟨α, ⟨β, hτ⟩, β, ?_, rfl⟩
                  rw [Equiv.Perm.mem_alternatingGroup]
                  rcases perm3_cases_7 β with hβ | hβ | hβ | hβ | hβ | hβ
                  · rw [hβ]; decide
                  · rw [hβ]; decide
                  · rw [hβ]; decide
                  all_goals
                    exfalso; apply hsw_H2
                    have hdisj : sw01_7 = β ∨ sw01_7 = β * c3Perm7 ∨ sw01_7 = β * c3Perm7⁻¹ := by rw [hβ]; decide
                    rcases hdisj with h | h | h
                    · rw [h]; exact ⟨α, hτ⟩
                    · rw [h]; exact H2.mul_mem ⟨α, hτ⟩ hc3_H2
                    · rw [h]; exact H2.mul_mem ⟨α, hτ⟩ (H2.inv_mem hc3_H2)
                · rintro ⟨α, ⟨β0, h0⟩, β, hβ, rfl⟩
                  have hβ0_even : β0 ∈ alternatingGroup (Fin 3) := by
                    rw [Equiv.Perm.mem_alternatingGroup]
                    rcases perm3_cases_7 β0 with hβ0 | hβ0 | hβ0 | hβ0 | hβ0 | hβ0
                    · rw [hβ0]; decide
                    · rw [hβ0]; decide
                    · rw [hβ0]; decide
                    all_goals
                      exfalso; apply hsw_H2
                      have hdisj : sw01_7 = β0 ∨ sw01_7 = β0 * c3Perm7 ∨ sw01_7 = β0 * c3Perm7⁻¹ := by rw [hβ0]; decide
                      rcases hdisj with h | h | h
                      · rw [h]; exact ⟨α, h0⟩
                      · rw [h]; exact H2.mul_mem ⟨α, h0⟩ hc3_H2
                      · rw [h]; exact H2.mul_mem ⟨α, h0⟩ (H2.inv_mem hc3_H2)
                  have hdiff : embed43 1 (β0⁻¹ * β) ∈ H' :=
                    hA3_le_N2 ((alternatingGroup (Fin 3)).mul_mem ((alternatingGroup (Fin 3)).inv_mem hβ0_even) hβ)
                  have hm := H'.mul_mem h0 hdiff
                  rw [← embed43_mul, mul_one, mul_inv_cancel_left] at hm; exact hm
          · -- `N2 = ⊥` (`c3Perm7 ∉ N2`): Goursat graph `dominance_of_N2_bot`
            have hN2_bot : ∀ β ∈ N2, β = 1 := fun β hβ => by
              have hc3i_N2 : c3Perm7⁻¹ ∉ N2 := fun h => hc3_N2 (by
                have := N2.inv_mem h; simpa using this)
              rcases perm3_cases_7 β with hβ_eq | hβ_eq | hβ_eq | hβ_eq | hβ_eq | hβ_eq
              · exact hβ_eq
              · exact absurd (hβ_eq ▸ hβ) hc3_N2
              · exact absurd (hβ_eq ▸ hβ) hc3i_N2
              all_goals
                exfalso
                rcases hc3_H2 with ⟨a3, ha3⟩
                have hconj : embed43 1 (c3Perm7 * β * c3Perm7⁻¹) ∈ H' := by
                  have hm := H'.mul_mem (H'.mul_mem ha3 hβ) (H'.inv_mem ha3)
                  rw [embed43_inv, ← embed43_mul, ← embed43_mul] at hm
                  simpa using hm
                have hprod : β * (c3Perm7 * β * c3Perm7⁻¹) ∈ N2 := N2.mul_mem hβ hconj
                have hne : β * (c3Perm7 * β * c3Perm7⁻¹) = c3Perm7 ∨
                    β * (c3Perm7 * β * c3Perm7⁻¹) = c3Perm7⁻¹ := by rw [hβ_eq]; decide
                rcases hne with h | h <;> rw [h] at hprod
                · exact hc3_N2 hprod
                · exact hc3i_N2 hprod
            have huniq : ∀ {α : Equiv.Perm (Fin 4)} {β1 β2 : Equiv.Perm (Fin 3)},
                embed43 α β1 ∈ H' → embed43 α β2 ∈ H' → β1 = β2 := fun {α β1 β2} h1 h2 => by
              have hm := H'.mul_mem (H'.inv_mem h1) h2
              rw [embed43_inv, ← embed43_mul, inv_mul_cancel] at hm
              exact eq_of_inv_mul_eq_one (hN2_bot _ hm)
            let φ : H1 →* Equiv.Perm (Fin 3) :=
              { toFun := fun α => Classical.choose α.2
                map_one' := huniq (Classical.choose_spec (H1.one_mem)) (by rw [embed43_one]; exact H'.one_mem)
                map_mul' := fun a b => huniq (Classical.choose_spec (H1.mul_mem a.2 b.2)) (by
                  rw [embed43_mul]; exact H'.mul_mem (Classical.choose_spec a.2) (Classical.choose_spec b.2)) }
            have hφ_surj : alternatingGroup (Fin 3) ≤ MonoidHom.range φ := fun β hβ => by
              rcases hA3_le_H2 hβ with ⟨α, hα⟩
              exact ⟨⟨α, ⟨β, hα⟩⟩, huniq (Classical.choose_spec (show α ∈ H1 from ⟨β, hα⟩)) hα⟩
            have h3_H1 : 3 ∣ Fintype.card H1 := by
              rcases hc3_H2 with ⟨a3, ha3⟩
              let x : H1 := ⟨a3, ⟨c3Perm7, ha3⟩⟩
              have hφx : φ x = c3Perm7 := huniq (Classical.choose_spec x.2) ha3
              have hpow : c3Perm7 ^ orderOf x = 1 := by
                rw [← hφx, ← map_pow φ, pow_orderOf_eq_one x, map_one φ]
              have h3x : 3 ∣ orderOf x := by
                have hc3_ord : orderOf c3Perm7 = 3 := by
                  have hd := orderOf_dvd_of_pow_eq_one (by decide : c3Perm7 ^ 3 = 1)
                  have hne1 : orderOf c3Perm7 ≠ 1 := fun h => by
                    have := orderOf_eq_one_iff.mp h; exact absurd this (by decide)
                  have hle := Nat.le_of_dvd (by norm_num) hd
                  interval_cases h : orderOf c3Perm7 <;> simp_all
                rw [← hc3_ord]; exact orderOf_dvd_of_pow_eq_one hpow
              exact dvd_trans h3x (orderOf_dvd_card (x := x))
            exact dominance_of_N2_bot H' H1 hH1_nofix h3_H1 φ hφ_surj (fun τ => by
              constructor
              · intro hτ; rcases hH'_embed τ hτ with ⟨α, β, rfl⟩
                have hα : α ∈ H1 := ⟨β, hτ⟩
                exact ⟨⟨α, hα⟩, congr_arg (embed43 α) (huniq (Classical.choose_spec hα) hτ)⟩
              · rintro ⟨α, rfl⟩; exact Classical.choose_spec α.2) ρ' hB

end LiebOrder7
