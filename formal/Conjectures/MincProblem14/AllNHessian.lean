import Conjectures.MincProblem14.AllNBoundaryKKT
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Minc Problem 14: Exact `S_{n-1} × ℤ_2` Isotypic Hessian Spectrum & Strict Local Minimality (Theorem 3)

For every `n ≥ 4` (`m = n - 1 ≥ 3`), this file proves:
1. Symmetric Hessian bilinear form `hessianBilin A U V`, its transpose invariance when `Aᵀ = A`,
   its expansion in terms of `cofactor2 A i₁ i₂ j₁ j₂`, and the second derivative formula
   `HasDerivAt (fun h => ∑ i j, cofactor (A + h • V) i j * V i j) (hessianQuad A V) 0`.
2. Exact closed-form formulas for all `S_m`-orbits of `cofactor2 (XStar (m + 1))` in terms of
   the principal minors `P_minor (m + 1) k` (`M_A, M_B, M_C, N_1, N_2` and row/col-0 minors).
3. Explicit 5-component `S_m × ℤ_2`-isotypic orthogonal decomposition of `TangentBrualdi n`:
   `(triv, std+, std-, skew0, sym0)` (with `sym0 = 0` at `n = 4`), proof that all off-diagonal
   cross-terms of `hessianBilin (XStar n)` vanish, and exact closed-form eigenvalues `> 0` for
   every `n ≥ 4`.
4. Strict local minimality of `XStar n` on `Ω(C_n)` (`XStar_strict_local_min`).
-/

namespace MincProblem14

open scoped BigOperators
open Matrix Finset

/-! ## 1. Hessian Bilinear Form, Second Cofactors, and Rank-1 Update Formula -/

/-- Symmetric bilinear form associated to `hessianQuad`. -/
noncomputable def hessianBilin {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
    U (σ p) p * V (σ q) q * ∏ r ∈ (Finset.univ.erase p).erase q, A (σ r) r

lemma hessianBilin_self {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A U U = hessianQuad A U := rfl

lemma hessianBilin_symm {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A U V = hessianBilin A V U := by
  unfold hessianBilin
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun ⟨p, q⟩ _ => ⟨q, p⟩)
    (fun ⟨q, p⟩ _ => ⟨p, q⟩)
    (fun ⟨p, q⟩ h => by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at h ⊢
      exact h.symm)
    (fun ⟨q, p⟩ h => by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at h ⊢
      exact h.symm)
    (fun ⟨p, q⟩ _ => rfl)
    (fun ⟨q, p⟩ _ => rfl)
    (fun ⟨p, q⟩ _ => by
      dsimp only
      have her : (Finset.univ.erase p).erase q = (Finset.univ.erase q).erase p := by
        ext x; simp [Finset.mem_erase, and_comm]
      rw [her]
      ring)

lemma hessianBilin_add_left {n : ℕ} (A U₁ U₂ V : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A (U₁ + U₂) V = hessianBilin A U₁ V + hessianBilin A U₂ V := by
  unfold hessianBilin
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma hessianBilin_add_right {n : ℕ} (A U V₁ V₂ : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A U (V₁ + V₂) = hessianBilin A U V₁ + hessianBilin A U V₂ := by
  rw [hessianBilin_symm, hessianBilin_add_left, hessianBilin_symm A V₁ U, hessianBilin_symm A V₂ U]

lemma hessianBilin_smul_left {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    hessianBilin A (c • U) V = c * hessianBilin A U V := by
  unfold hessianBilin
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => by ring

lemma hessianBilin_smul_right {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    hessianBilin A U (c • V) = c * hessianBilin A U V := by
  rw [hessianBilin_symm, hessianBilin_smul_left, hessianBilin_symm]

lemma hessianBilin_neg_right {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A U (-V) = -hessianBilin A U V := by
  simpa using hessianBilin_smul_right A U V (-1)

lemma hessianBilin_transpose {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin Aᵀ Uᵀ Vᵀ = hessianBilin A U V := by
  unfold hessianBilin
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun p _ => ?_
  symm
  refine Finset.sum_bij (fun q _ => σ q)
    (fun q hq => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
      exact σ.injective.ne hq)
    (fun _ _ _ _ h => σ.injective h)
    (fun l hl => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      refine ⟨σ.symm l, Finset.mem_erase.mpr
        ⟨fun h => hl (by rw [← σ.apply_symm_apply l, h]), Finset.mem_univ _⟩,
        σ.apply_symm_apply l⟩)
    (fun q _ => ?_)
  simp only [Equiv.inv_apply, Equiv.Perm.inv_def, Matrix.transpose_apply, Equiv.symm_apply_apply]
  congr 1
  symm
  refine Finset.prod_bij (fun r _ => σ.symm r)
    (fun r hr => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
      exact ⟨fun h => hr.1 (by rw [← σ.apply_symm_apply r, h]),
        fun h => hr.2 (by rw [← σ.apply_symm_apply r, h])⟩)
    (fun _ _ _ _ h => σ.symm.injective h)
    (fun l hl => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      exact ⟨σ l, Finset.mem_erase.mpr ⟨σ.injective.ne hl.1,
        Finset.mem_erase.mpr ⟨σ.injective.ne hl.2, Finset.mem_univ _⟩⟩,
        Equiv.symm_apply_apply σ l⟩)
    (fun r _ => by simp)

/-- Second-order cofactor `(i₁, i₂ | j₁, j₂)` of `A`: sum over `σ` with `σ j₁ = i₁` and
`σ j₂ = i₂` of `∏_{r ∉ {j₁, j₂}} A (σ r) r` (returns `0` if `i₁ = i₂` or `j₁ = j₂`). -/
noncomputable def cofactor2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₁ i₂ j₁ j₂ : Fin n) : ℝ :=
  if j₁ = j₂ ∨ i₁ = i₂ then 0
  else ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j₁ = i₁ ∧ σ j₂ = i₂),
    ∏ r ∈ (Finset.univ.erase j₁).erase j₂, A (σ r) r

lemma cofactor2_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₁ i₂ j₁ j₂ : Fin n) :
    cofactor2 Aᵀ i₁ i₂ j₁ j₂ = cofactor2 A j₁ j₂ i₁ i₂ := by
  unfold cofactor2
  by_cases h : j₁ = j₂ ∨ i₁ = i₂
  · have h' : i₁ = i₂ ∨ j₁ = j₂ := h.symm
    rw [if_pos h, if_pos h']
  · have h' : ¬(i₁ = i₂ ∨ j₁ = j₂) := fun hc => h hc.symm
    rw [if_neg h, if_neg h']
    push Not at h
    refine Finset.sum_bij (fun σ _ => σ.symm)
      (fun σ hσ => by
        have hs := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨σ.symm_apply_eq.mpr hs.1.symm, σ.symm_apply_eq.mpr hs.2.symm⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.symm_bijective.injective h)
      (fun τ hτ => by
        have ht := (Finset.mem_filter.mp hτ).2
        refine ⟨τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_symm τ⟩
        exact ⟨τ.symm_apply_eq.mpr ht.1.symm, τ.symm_apply_eq.mpr ht.2.symm⟩)
      (fun σ hσ => by
        have hs := (Finset.mem_filter.mp hσ).2
        refine Finset.prod_bij (fun r _ => σ r)
          (fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
            exact ⟨fun hc => hr.1 (σ.injective (hc.trans hs.2.symm)),
              fun hc => hr.2 (σ.injective (hc.trans hs.1.symm))⟩)
          (fun r₁ _ r₂ _ h => σ.injective h)
          (fun l hl => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
            refine ⟨σ.symm l, Finset.mem_erase.mpr
              ⟨fun hc => hl.1 (by rw [← σ.apply_symm_apply l, hc, hs.2]), Finset.mem_erase.mpr
                ⟨fun hc => hl.2 (by rw [← σ.apply_symm_apply l, hc, hs.1]), Finset.mem_univ _⟩⟩,
              σ.apply_symm_apply l⟩)
          (fun r _ => by simp))

lemma hessianBilin_eq_sum_cofactor2 {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A U V =
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := by
  unfold hessianBilin
  rw [Finset.sum_comm]
  have hswap1 : (∑ j₁ : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j₂ ∈ Finset.univ.erase j₁,
      U (σ j₁) j₁ * V (σ j₂) j₂ * ∏ r ∈ (Finset.univ.erase j₁).erase j₂, A (σ r) r) =
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ σ : Equiv.Perm (Fin n),
        U (σ j₁) j₁ * V (σ j₂) j₂ * ∏ r ∈ (Finset.univ.erase j₁).erase j₂, A (σ r) r := by
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
  have hj_ne : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂))]
  have hpair : ∀ s : Fin n × Fin n,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂) = s),
        U (σ j₁) j₁ * V (σ j₂) j₂ * ∏ r ∈ (Finset.univ.erase j₁).erase j₂, A (σ r) r) =
      if s.1 = s.2 then 0 else U s.1 j₁ * V s.2 j₂ * cofactor2 A s.1 s.2 j₁ j₂ := by
    intro ⟨i₁, i₂⟩
    dsimp only
    by_cases hi : i₁ = i₂
    · rw [if_pos hi]
      apply Finset.sum_eq_zero
      intro σ hσ
      have hfst : σ j₁ = i₁ := (Prod.ext_iff.mp (Finset.mem_filter.mp hσ).2).1
      have hsnd : σ j₂ = i₂ := (Prod.ext_iff.mp (Finset.mem_filter.mp hσ).2).2
      exact absurd (σ.injective (hfst.trans (hi.trans hsnd.symm))) hj_ne
    · rw [if_neg hi]
      unfold cofactor2
      rw [if_neg (by push Not; exact ⟨hj_ne, hi⟩)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by ext σ; simp [Prod.ext_iff]) fun σ hσ => ?_
      have hfst : σ j₁ = i₁ := (Finset.mem_filter.mp hσ).2.1
      have hsnd : σ j₂ = i₂ := (Finset.mem_filter.mp hσ).2.2
      rw [hfst, hsnd]
  simp_rw [hpair]
  have hprod_sum : (∑ s : Fin n × Fin n,
      if s.1 = s.2 then (0 : ℝ) else U s.1 j₁ * V s.2 j₂ * cofactor2 A s.1 s.2 j₁ j₂) =
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    have hite : ∀ i₂ : Fin n,
        (if (i₁, i₂).1 = (i₁, i₂).2 then (0 : ℝ) else
          U (i₁, i₂).1 j₁ * V (i₁, i₂).2 j₂ * cofactor2 A (i₁, i₂).1 (i₁, i₂).2 j₁ j₂) =
        if i₂ ≠ i₁ then U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ else 0 := by
      intro i₂
      by_cases h : i₁ = i₂ <;> simp [h, ne_comm]
    simp_rw [hite]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i₂; simp [Finset.mem_erase]) fun _ _ => rfl
  exact hprod_sum

/-- Second derivative of `h ↦ (A + h • V).permanent` via derivative of `∑ i j, cofactor (A + h • V) i j * V i j`. -/
lemma hasDerivAt_cofactor_entry {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (h₀ : ℝ) :
    HasDerivAt (fun h : ℝ => cofactor (A + h • V) i j)
      (∑ j₂ ∈ Finset.univ.erase j, ∑ i₂ ∈ Finset.univ.erase i,
        V i₂ j₂ * cofactor2 (A + h₀ • V) i i₂ j j₂) h₀ := by
  have heq : (fun h : ℝ => cofactor (A + h • V) i j) =
      fun h => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i),
        ∏ r ∈ Finset.univ.erase j, (A (σ r) r + h * V (σ r) r) := by
    ext h
    unfold cofactor
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun r _ => by simp
  rw [heq]
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i),
      HasDerivAt (fun h : ℝ => ∏ r ∈ Finset.univ.erase j, (A (σ r) r + h * V (σ r) r))
        (∑ j₂ ∈ Finset.univ.erase j,
          V (σ j₂) j₂ * ∏ r ∈ (Finset.univ.erase j).erase j₂, (A (σ r) r + h₀ * V (σ r) r)) h₀ := by
    intro σ _
    have hfac : ∀ r ∈ Finset.univ.erase j,
        HasDerivAt (fun h : ℝ => A (σ r) r + h * V (σ r) r) (V (σ r) r) h₀ := fun r _ => by
      simpa using (hasDerivAt_const h₀ (A (σ r) r)).fun_add
        ((hasDerivAt_id h₀).mul_const (V (σ r) r))
    have hp := HasDerivAt.finsetProd (u := Finset.univ.erase j) hfac
    have hpfun : (fun h : ℝ => ∏ r ∈ Finset.univ.erase j, (A (σ r) r + h * V (σ r) r)) =
        ∏ r ∈ Finset.univ.erase j, fun h : ℝ => A (σ r) r + h * V (σ r) r := by
      ext h; simp [Finset.prod_apply]
    rw [hpfun]
    refine hp.congr_deriv ?_
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i))
    hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
  have hj_ne : j ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i)
  rw [← Finset.sum_fiberwise S (fun σ : Equiv.Perm (Fin n) => σ j₂)]
  have hzero_self : (∑ σ ∈ S.filter (fun σ : Equiv.Perm (Fin n) => σ j₂ = i),
      V (σ j₂) j₂ * ∏ r ∈ (Finset.univ.erase j).erase j₂, (A (σ r) r + h₀ * V (σ r) r)) = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    have hs1 : σ j = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    have hs2 : σ j₂ = i := (Finset.mem_filter.mp hσ).2
    exact absurd (σ.injective (hs1.trans hs2.symm)) hj_ne
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hzero_self, zero_add]
  refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
  have hi_ne : i ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
  unfold cofactor2
  rw [if_neg (by push Not; exact ⟨hj_ne, hi_ne⟩), Finset.mul_sum]
  refine Finset.sum_congr (by ext σ; simp [S]) fun σ hσ => ?_
  have hs2 : σ j₂ = i₂ := (Finset.mem_filter.mp hσ).2.2
  rw [hs2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma hasDerivAt_permanent_second {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (h₀ : ℝ) :
    HasDerivAt (fun h : ℝ => ∑ i : Fin n, ∑ j : Fin n, cofactor (A + h • V) i j * V i j)
      (hessianQuad (A + h₀ • V) V) h₀ := by
  have h1 : ∀ i j : Fin n, HasDerivAt (fun h : ℝ => cofactor (A + h • V) i j * V i j)
      ((∑ j₂ ∈ Finset.univ.erase j, ∑ i₂ ∈ Finset.univ.erase i,
        V i j * V i₂ j₂ * cofactor2 (A + h₀ • V) i i₂ j j₂)) h₀ := by
    intro i j
    have hc := (hasDerivAt_cofactor_entry A V i j h₀).mul_const (V i j)
    refine hc.congr_deriv ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i₂ _ => by ring
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ => h1 i j
  refine hsum.congr_deriv ?_
  rw [← hessianBilin_self, hessianBilin_eq_sum_cofactor2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

/-- First derivative of `h ↦ (A + h • V).permanent` at arbitrary `h₀`. -/
lemma hasDerivAt_permanent_line_at {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (h₀ : ℝ) :
    HasDerivAt (fun h : ℝ => (A + h • V).permanent)
      (∑ i : Fin n, ∑ j : Fin n, cofactor (A + h₀ • V) i j * V i j) h₀ := by
  have heq : (fun h : ℝ => (A + h • V).permanent) =
      fun h => ((A + h₀ • V) + (h - h₀) • V).permanent := by
    ext h
    congr 1
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  let g : ℝ → ℝ := fun h => h - h₀
  have hlin : HasDerivAt g 1 h₀ := by
    simpa [g] using (hasDerivAt_id h₀).sub_const h₀
  let f : ℝ → ℝ := fun t => ((A + h₀ • V) + t • V).permanent
  have hbase : HasDerivAt f
      (∑ i : Fin n, ∑ j : Fin n, cofactor (A + h₀ • V) i j * V i j) (g h₀) := by
    dsimp only [f, g]
    rw [sub_self]
    exact hasDerivAt_permanent_line (A + h₀ • V) V
  have hcomp : HasDerivAt (fun h : ℝ => f (g h))
      ((∑ i : Fin n, ∑ j : Fin n, cofactor (A + h₀ • V) i j * V i j) * 1) h₀ :=
    hbase.comp h₀ hlin
  simpa only [f, g, mul_one] using hcomp

/-- Rank-1 entry update formula for permanent: updating `(r₀, c₀)` to `x` shifts permanent by
`(x - A r₀ c₀) * cofactor A r₀ c₀`. -/
lemma permanent_update_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r₀ c₀ : Fin n) (x : ℝ) :
    (Matrix.of fun r c => if r = r₀ ∧ c = c₀ then x else A r c).permanent =
      A.permanent + (x - A r₀ c₀) * cofactor A r₀ c₀ := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => if r = r₀ ∧ c = c₀ then x else A r c
  have hsplit : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      M.permanent =
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ c₀ = r₀),
          M (σ c₀) c₀ * ∏ k ∈ Finset.univ.erase c₀, M (σ k) k) +
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ c₀ ≠ r₀),
          ∏ k : Fin n, M (σ k) k) := by
    intro M
    unfold Matrix.permanent
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) => σ c₀ = r₀)]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (Finset.mul_prod_erase Finset.univ (fun k => M (σ k) k) (Finset.mem_univ c₀)).symm
  rw [hsplit B, hsplit A]
  have hnot : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ c₀ ≠ r₀),
      ∏ k : Fin n, B (σ k) k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ c₀ ≠ r₀),
        ∏ k : Fin n, A (σ k) k := by
    refine Finset.sum_congr rfl fun σ hσ => Finset.prod_congr rfl fun k _ => ?_
    have hne : σ c₀ ≠ r₀ := (Finset.mem_filter.mp hσ).2
    have hnot_pair : ¬ (σ k = r₀ ∧ k = c₀) := by
      rintro ⟨h1, rfl⟩
      exact hne h1
    simp [B, Matrix.of_apply, hnot_pair]
  have hyesB : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ c₀ = r₀),
      B (σ c₀) c₀ * ∏ k ∈ Finset.univ.erase c₀, B (σ k) k) =
      x * cofactor A r₀ c₀ := by
    unfold cofactor
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have heq : σ c₀ = r₀ := (Finset.mem_filter.mp hσ).2
    have hB0 : B (σ c₀) c₀ = x := by simp [B, heq]
    rw [hB0]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkc : k ≠ c₀ := (Finset.mem_erase.mp hk).1
    simp [B, hkc]
  have hyesA : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ c₀ = r₀),
      A (σ c₀) c₀ * ∏ k ∈ Finset.univ.erase c₀, A (σ k) k) =
      A r₀ c₀ * cofactor A r₀ c₀ := by
    unfold cofactor
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have heq : σ c₀ = r₀ := (Finset.mem_filter.mp hσ).2
    rw [heq]
  rw [hnot, hyesB, hyesA]
  ring

/-- `cofactor2 A i₁ i₂ j₁ j₂` equals the permanent of the `(n - 2) × (n - 2)` matrix obtained by
removing rows `{i₁, i₂}` and columns `{j₁, j₂}` via ANY row/col embeddings avoiding those pairs. -/
lemma cofactor2_eq_submatrix_permanent {n : ℕ} (_hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (eR : Fin (n - 2) ≃ { r : Fin n // r ≠ i₁ ∧ r ≠ i₂ })
    (eC : Fin (n - 2) ≃ { c : Fin n // c ≠ j₁ ∧ c ≠ j₂ }) :
    cofactor2 A i₁ i₂ j₁ j₂ =
      (Matrix.of fun a b => A (eR a).1 (eC b).1).permanent := by
  unfold cofactor2 Matrix.permanent
  rw [if_neg (by push Not; exact ⟨hj, hi⟩)]
  -- Extend τ : Perm (Fin (n - 2)) to σ : Perm (Fin n) sending j₁ ↦ i₁, j₂ ↦ i₂, (eC b).1 ↦ (eR (τ b)).1
  have hdecR : ∀ r : Fin n, Decidable (r = i₁ ∨ r = i₂) := fun r => inferInstance
  have hdecC : ∀ c : Fin n, Decidable (c = j₁ ∨ c = j₂) := fun c => inferInstance
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j₁ = i₁ ∧ σ j₂ = i₂)
  refine Finset.sum_bij'
    (fun σ hσ =>
      Equiv.ofBijective
        (fun b : Fin (n - 2) =>
          (eR.symm ⟨σ (eC b).1,
            ⟨fun h => (eC b).2.1 (σ.injective (h.trans (Finset.mem_filter.mp hσ).2.1.symm)),
             fun h => (eC b).2.2 (σ.injective (h.trans (Finset.mem_filter.mp hσ).2.2.symm))⟩⟩))
        ⟨fun b₁ b₂ h => by
          have := eR.symm.injective h
          exact eC.injective (Subtype.ext (σ.injective (congrArg Subtype.val this))),
         Finite.injective_iff_surjective.mp (fun b₁ b₂ h => by
          have := eR.symm.injective h
          exact eC.injective (Subtype.ext (σ.injective (congrArg Subtype.val this))))⟩)
    (fun τ _ =>
      Equiv.ofBijective
        (fun c : Fin n =>
          if hc1 : c = j₁ then i₁
          else if hc2 : c = j₂ then i₂
          else (eR (τ (eC.symm ⟨c, hc1, hc2⟩))).1)
        ⟨fun c₁ c₂ h => by
          by_cases h11 : c₁ = j₁ <;> by_cases h21 : c₂ = j₁
          · rw [h11, h21]
          · simp only [h11, ↓reduceDIte, h21] at h
            by_cases h22 : c₂ = j₂
            · simp only [h22, ↓reduceDIte] at h
              exact absurd h hi
            · simp only [h22, ↓reduceDIte] at h
              exact absurd h.symm (eR (τ _)).2.1
          · simp only [h11, ↓reduceDIte, h21] at h
            by_cases h12 : c₁ = j₂
            · simp only [h12, ↓reduceDIte] at h
              exact absurd h.symm hi
            · simp only [h12, ↓reduceDIte] at h
              exact absurd h (eR (τ _)).2.1
          · simp only [h11, ↓reduceDIte, h21] at h
            by_cases h12 : c₁ = j₂ <;> by_cases h22 : c₂ = j₂
            · rw [h12, h22]
            · simp only [h12, ↓reduceDIte, h22] at h
              exact absurd h.symm (eR (τ _)).2.2
            · simp only [h12, ↓reduceDIte, h22] at h
              exact absurd h (eR (τ _)).2.2
            · simp only [h12, ↓reduceDIte, h22] at h
              have := τ.injective (eR.injective (Subtype.ext h))
              have := congrArg Subtype.val (eC.symm.injective this)
              exact this,
         Finite.injective_iff_surjective.mp (fun c₁ c₂ h => by
          by_cases h11 : c₁ = j₁ <;> by_cases h21 : c₂ = j₁
          · rw [h11, h21]
          · simp only [h11, ↓reduceDIte, h21] at h
            by_cases h22 : c₂ = j₂
            · simp only [h22, ↓reduceDIte] at h; exact absurd h hi
            · simp only [h22, ↓reduceDIte] at h; exact absurd h.symm (eR (τ _)).2.1
          · simp only [h11, ↓reduceDIte, h21] at h
            by_cases h12 : c₁ = j₂
            · simp only [h12, ↓reduceDIte] at h; exact absurd h.symm hi
            · simp only [h12, ↓reduceDIte] at h; exact absurd h (eR (τ _)).2.1
          · simp only [h11, ↓reduceDIte, h21] at h
            by_cases h12 : c₁ = j₂ <;> by_cases h22 : c₂ = j₂
            · rw [h12, h22]
            · simp only [h12, ↓reduceDIte, h22] at h; exact absurd h.symm (eR (τ _)).2.2
            · simp only [h12, ↓reduceDIte, h22] at h; exact absurd h (eR (τ _)).2.2
            · simp only [h12, ↓reduceDIte, h22] at h
              exact congrArg Subtype.val (eC.symm.injective (τ.injective (eR.injective (Subtype.ext h)))))⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      constructor
      · change (if hc1 : j₁ = j₁ then i₁ else if hc2 : j₁ = j₂ then i₂ else _) = i₁
        simp
      · change (if hc1 : j₂ = j₁ then i₁ else if hc2 : j₂ = j₂ then i₂ else _) = i₂
        simp [hj.symm]⟩)
    (fun σ hσ => Equiv.ext fun c => by
      have hs := (Finset.mem_filter.mp hσ).2
      change (if hc1 : c = j₁ then i₁ else if hc2 : c = j₂ then i₂ else (eR _).1) = σ c
      by_cases hc1 : c = j₁
      · subst hc1; simp [hs.1]
      · by_cases hc2 : c = j₂
        · subst hc2; simp [hc1, hs.2]
        · simp only [hc1, ↓reduceDIte, hc2]
          change (eR ((eR.symm ⟨σ (eC (eC.symm ⟨c, hc1, hc2⟩)).1, _⟩))).1 = σ c
          simp)
    (fun τ _ => Equiv.ext fun b => by
      change eR.symm ⟨_, _⟩ = τ b
      apply eR.injective
      rw [eR.apply_symm_apply]
      apply Subtype.ext
      show (if hc1 : (eC b).1 = j₁ then i₁ else if hc2 : (eC b).1 = j₂ then i₂
        else (eR (τ (eC.symm ⟨(eC b).1, hc1, hc2⟩))).1) = (eR (τ b)).1
      rw [dif_neg (eC b).2.1, dif_neg (eC b).2.2]
      simp)
    (fun σ _ => by
      refine Finset.prod_bij (fun r hr => eC.symm ⟨r, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
          (Finset.mem_erase.mp hr).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ _ r₂ _ h => congrArg Subtype.val (eC.symm.injective h))
        (fun b _ => ⟨(eC b).1, Finset.mem_erase.mpr ⟨(eC b).2.2, Finset.mem_erase.mpr
          ⟨(eC b).2.1, Finset.mem_univ _⟩⟩, by simp⟩)
        (fun r hr => by
          have hr1 : r ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hr2 : r ≠ j₂ := (Finset.mem_erase.mp hr).1
          simp only [Matrix.of_apply]
          change A (σ r) r = A (eR (eR.symm ⟨σ (eC (eC.symm ⟨r, hr1, hr2⟩)).1, _⟩)).1
            (eC (eC.symm ⟨r, hr1, hr2⟩)).1
          simp))

/-! ## 2. Exact `cofactor2` Evaluations at `XStar (m + 1)` -/

/-- Principal `(k + 1) × (k + 1)` minor `P_k` of `XStar n`:
`P_0 = t*`, `P_k = (b*)^(k - 1) * (t* * b* * d_k + (a*)^2 * d_{k + 1})` for `k ≥ 1`. -/
noncomputable def P_minor (n k : ℕ) : ℝ :=
  if k = 0 then tStar n
  else (bStar n) ^ (k - 1) *
    (tStar n * bStar n * (derangement k : ℝ) + (aStar n) ^ 2 * (derangement (k + 1) : ℝ))

lemma aStar_pos {n : ℕ} (hn : 4 ≤ n) : 0 < aStar n := by
  rw [← aLine_tStar hn]
  unfold aLine
  have ht1 := tStar_lt_one hn
  have hm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  positivity

lemma bStar_pos {n : ℕ} (hn : 4 ≤ n) : 0 < bStar n := by
  rw [← bLine_tStar hn]
  exact bLine_pos (by omega) (tStar_pos hn).le

lemma P_minor_pos {n : ℕ} (hn : 4 ≤ n) (k : ℕ) : 0 < P_minor n k := by
  unfold P_minor
  by_cases hk : k = 0
  · simp [hk, tStar_pos hn]
  · rw [if_neg hk]
    have hb := bStar_pos hn
    have ht := tStar_pos hn
    have ha := aStar_pos hn
    have hd1 : 0 < derangement (k + 1) := derangement_pos (k + 1) (by omega)
    have hnonneg : 0 ≤ tStar n * bStar n * (derangement k : ℝ) := by positivity
    have hpos : 0 < (aStar n) ^ 2 * (derangement (k + 1) : ℝ) := by positivity
    positivity

lemma P_minor_eq_brualdiParam {n k : ℕ} (_hn : 4 ≤ n) :
    P_minor n k = (brualdiParam k (tStar n) (aStar n) (bStar n)).permanent := by
  by_cases hk : k = 0
  · subst hk
    rw [P_minor, if_pos rfl, brualdiParam_zero_permanent]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    rw [brualdiParam_permanent hk1]
    unfold P_minor
    rw [if_neg hk]
    have hrec := derangement_add_prev k hk1
    have hrec_r : (k : ℝ) * ((derangement (k - 1) : ℝ) + (derangement k : ℝ)) =
        (derangement (k + 1) : ℝ) := by
      exact_mod_cast (by rw [add_comm]; exact hrec)
    rw [show (k : ℝ) * (aStar n) ^ 2 * ((derangement (k - 1) : ℝ) + (derangement k : ℝ)) =
        (aStar n) ^ 2 * ((k : ℝ) * ((derangement (k - 1) : ℝ) + (derangement k : ℝ))) by ring,
      hrec_r]

/-- `S_m`-invariance of `cofactor2 (XStar (m + 1))` under permutations fixing `0`. -/
lemma cofactor2_XStar_perm_invariant {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (hπ0 : π 0 = 0)
    (i₁ i₂ j₁ j₂ : Fin (m + 1)) :
    cofactor2 (XStar (m + 1)) (π i₁) (π i₂) (π j₁) (π j₂) =
      cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
  have hinv : ∀ r c : Fin (m + 1), XStar (m + 1) (π r) (π c) = XStar (m + 1) r c := by
    intro r c
    have hr : π r = 0 ↔ r = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
    have hc : π c = 0 ↔ c = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
    simp only [XStar, brualdiLine_eq_brualdiParam, brualdiParam, Matrix.of_apply,
      hr, hc, π.injective.eq_iff]
  unfold cofactor2
  by_cases h : j₁ = j₂ ∨ i₁ = i₂
  · have h' : π j₁ = π j₂ ∨ π i₁ = π i₂ := by
      rcases h with rfl | rfl <;> simp
    rw [if_pos h, if_pos h']
  · have h' : ¬(π j₁ = π j₂ ∨ π i₁ = π i₂) := by
      rintro (hj | hi)
      · exact h (Or.inl (π.injective hj))
      · exact h (Or.inr (π.injective hi))
    rw [if_neg h, if_neg h']
    refine Finset.sum_bij (fun σ _ => π.symm * σ * π)
      (fun σ hσ => by
        have hs := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Equiv.Perm.mul_apply, hs.1, hs.2, Equiv.symm_apply_apply, and_self])
      (fun σ₁ _ σ₂ _ heq => by
        have h1 := congrArg (fun τ => π * τ * π.symm) heq
        simpa [mul_assoc] using h1)
      (fun τ hτ => by
        have ht := (Finset.mem_filter.mp hτ).2
        refine ⟨π * τ * π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Equiv.ext fun x => by simp⟩
        constructor
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, ht.1]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, ht.2])
      (fun σ _ => by
        refine Finset.prod_bij (fun r _ => π.symm r)
          (fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
            exact ⟨fun hc => hr.1 (π.symm.injective (hc.trans (Equiv.symm_apply_apply π j₂).symm)),
              fun hc => hr.2 (π.symm.injective (hc.trans (Equiv.symm_apply_apply π j₁).symm))⟩)
          (fun r₁ _ r₂ _ heq => π.symm.injective heq)
          (fun l hl => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
            refine ⟨π l, Finset.mem_erase.mpr
              ⟨fun hc => hl.1 (π.injective hc), Finset.mem_erase.mpr
                ⟨fun hc => hl.2 (π.injective hc), Finset.mem_univ _⟩⟩,
              Equiv.symm_apply_apply π l⟩)
          (fun r _ => by
            simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
            have heq := hinv (π.symm (σ r)) (π.symm r)
            simpa only [Equiv.apply_symm_apply] using heq))

/-- Updating entry `(0, 0)` of `zeroDiagScalar k b` to `b` gives permanent `b^k * (d_k + d_{k-1})`. -/
lemma zeroDiagScalar_update1_permanent {k : ℕ} (_hk : 1 ≤ k) (b : ℝ) :
    (Matrix.of fun r c : Fin k => if r.val = 0 ∧ c.val = 0 then b else zeroDiagScalar k b r c).permanent =
      b ^ k * ((derangement k : ℝ) + (derangement (k - 1) : ℝ)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hof : (Matrix.of fun r c : Fin (k' + 1) =>
        if r.val = 0 ∧ c.val = 0 then b else zeroDiagScalar (k' + 1) b r c) =
      Matrix.of fun r c : Fin (k' + 1) =>
        if r = 0 ∧ c = 0 then b else zeroDiagScalar (k' + 1) b r c := by
    ext r c; simp only [Fin.ext_iff, Fin.val_zero]
  rw [hof, permanent_update_entry]
  have h00 : zeroDiagScalar (k' + 1) b 0 0 = 0 := by simp [zeroDiagScalar]
  rw [h00, sub_zero, zeroDiagScalar_permanent]
  rw [Nat.add_sub_cancel]
  have hcof : cofactor (zeroDiagScalar (k' + 1) b) 0 0 = b ^ k' * (derangement k' : ℝ) := by
    rw [cofactor_eq_submatrix_permanent]
    have hsub : (zeroDiagScalar (k' + 1) b).submatrix Fin.succ Fin.succ = zeroDiagScalar k' b := by
      ext r c; simp [zeroDiagScalar]
    have hsucc : (0 : Fin (k' + 1)).succAbove = Fin.succ := rfl
    rw [hsucc, hsub, zeroDiagScalar_permanent]
  rw [hcof]
  have hpow : b ^ (k' + 1) = b * b ^ k' := pow_succ' b k'
  rw [hpow]
  ring

/-- Updating entries `(0, 0)` and `(1, 1)` of `zeroDiagScalar k b` (`2 ≤ k`) to `b` gives
permanent `b^k * (d_k + 2 * d_{k-1} + d_{k-2})`. -/
lemma zeroDiagScalar_update2_permanent {k : ℕ} (_hk : 2 ≤ k) (b : ℝ) :
    (Matrix.of fun r c : Fin k =>
        if (r.val = 0 ∧ c.val = 0) ∨ (r.val = 1 ∧ c.val = 1) then b
        else zeroDiagScalar k b r c).permanent =
      b ^ k * ((derangement k : ℝ) + 2 * (derangement (k - 1) : ℝ) + (derangement (k - 2) : ℝ)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  let A₁ : Matrix (Fin (k' + 2)) (Fin (k' + 2)) ℝ :=
    Matrix.of fun r c => if r.val = 0 ∧ c.val = 0 then b else zeroDiagScalar (k' + 2) b r c
  let p1 : Fin (k' + 2) := ⟨1, by omega⟩
  have heq_upd : (Matrix.of fun r c : Fin (k' + 2) =>
        if (r.val = 0 ∧ c.val = 0) ∨ (r.val = 1 ∧ c.val = 1) then b else zeroDiagScalar (k' + 2) b r c) =
      Matrix.of fun r c => if r = p1 ∧ c = p1 then b else A₁ r c := by
    ext r c
    simp only [A₁, Matrix.of_apply]
    have h1r : r = p1 ↔ r.val = 1 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    have h1c : c = p1 ↔ c.val = 1 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    simp only [h1r, h1c]
    by_cases h00 : r.val = 0 ∧ c.val = 0 <;> by_cases h11 : r.val = 1 ∧ c.val = 1 <;>
      simp [h00, h11]
  rw [heq_upd, permanent_update_entry]
  have hA11 : A₁ p1 p1 = 0 := by simp [A₁, p1, zeroDiagScalar]
  have hA1_perm : A₁.permanent = b ^ (k' + 2) *
      ((derangement (k' + 2) : ℝ) + (derangement (k' + 1) : ℝ)) := by
    simpa [A₁] using zeroDiagScalar_update1_permanent (by omega : 1 ≤ k' + 2) b
  have hcof11 : cofactor A₁ p1 p1 =
      b ^ (k' + 1) * ((derangement (k' + 1) : ℝ) + (derangement k' : ℝ)) := by
    rw [cofactor_eq_submatrix_permanent]
    have hsub : A₁.submatrix p1.succAbove p1.succAbove =
        Matrix.of fun r c : Fin (k' + 1) =>
          if r.val = 0 ∧ c.val = 0 then b else zeroDiagScalar (k' + 1) b r c := by
      ext r c
      have hp0 : p1.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt p1 0 (by simp [p1])
      have h0r : (p1.succAbove r).val = 0 ↔ r.val = 0 := by
        have h : p1.succAbove r = 0 ↔ r = 0 :=
          ⟨fun h => p1.succAbove_right_injective (h.trans hp0.symm), fun h => by rw [h, hp0]⟩
        simpa only [Fin.ext_iff, Fin.val_zero] using h
      have h0c : (p1.succAbove c).val = 0 ↔ c.val = 0 := by
        have h : p1.succAbove c = 0 ↔ c = 0 :=
          ⟨fun h => p1.succAbove_right_injective (h.trans hp0.symm), fun h => by rw [h, hp0]⟩
        simpa only [Fin.ext_iff, Fin.val_zero] using h
      simp only [Matrix.submatrix_apply, A₁, Matrix.of_apply, zeroDiagScalar, h0r, h0c,
        p1.succAbove_right_injective.eq_iff]
    rw [hsub]
    simpa using zeroDiagScalar_update1_permanent (by omega : 1 ≤ k' + 1) b
  rw [hA11, sub_zero, hA1_perm, hcof11]
  have hsub1 : k' + 2 - 1 = k' + 1 := rfl
  have hsub2 : k' + 2 - 2 = k' := rfl
  rw [hsub1, hsub2, show b ^ (k' + 2) = b * b ^ (k' + 1) from pow_succ' b (k' + 1)]
  ring

/-- Updating entry `(1, 1)` of `brualdiParam k t* a* b*` (`1 ≤ k`) to `b*` shifts permanent by
`b* * P_{k - 1}`. -/
lemma brualdiParam_update1_permanent {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    (Matrix.of fun r c : Fin (k + 1) =>
        if r.val = 1 ∧ c.val = 1 then bStar n
        else brualdiParam k (tStar n) (aStar n) (bStar n) r c).permanent =
      P_minor n k + bStar n * P_minor n (k - 1) := by
  let p1 : Fin (k + 1) := ⟨1, by omega⟩
  have heq : (Matrix.of fun r c : Fin (k + 1) =>
        if r.val = 1 ∧ c.val = 1 then bStar n
        else brualdiParam k (tStar n) (aStar n) (bStar n) r c) =
      Matrix.of fun r c =>
        if r = p1 ∧ c = p1 then bStar n else brualdiParam k (tStar n) (aStar n) (bStar n) r c := by
    ext r c
    have h1r : r = p1 ↔ r.val = 1 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    have h1c : c = p1 ↔ c.val = 1 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    simp [h1r, h1c]
  rw [heq, permanent_update_entry]
  have h0 : brualdiParam k (tStar n) (aStar n) (bStar n) p1 p1 = 0 := by
    simp only [brualdiParam, Matrix.of_apply, p1, Fin.ext_iff]
    norm_num
  have hcof : cofactor (brualdiParam k (tStar n) (aStar n) (bStar n)) p1 p1 =
      P_minor n (k - 1) := by
    rw [cofactor_eq_submatrix_permanent]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hsub : (brualdiParam (k' + 1) (tStar n) (aStar n) (bStar n)).submatrix
        p1.succAbove p1.succAbove = brualdiParam k' (tStar n) (aStar n) (bStar n) := by
      ext r c
      have hp0 : p1.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt p1 0 (by simp [p1])
      have h0r : p1.succAbove r = 0 ↔ r = 0 :=
        ⟨fun h => p1.succAbove_right_injective (h.trans hp0.symm), fun h => by rw [h, hp0]⟩
      have h0c : p1.succAbove c = 0 ↔ c = 0 :=
        ⟨fun h => p1.succAbove_right_injective (h.trans hp0.symm), fun h => by rw [h, hp0]⟩
      simp [Matrix.submatrix_apply, brualdiParam, h0r, h0c, p1.succAbove_right_injective.eq_iff]
    rw [hsub, ← P_minor_eq_brualdiParam hn]
  rw [h0, sub_zero, ← P_minor_eq_brualdiParam hn, hcof]

/-- Updating entries `(1, 1)` and `(2, 2)` of `brualdiParam k t* a* b*` (`2 ≤ k`) to `b*` gives
`P_k + 2 * b* * P_{k - 1} + (b*)^2 * P_{k - 2}`. -/
lemma brualdiParam_update2_permanent {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    (Matrix.of fun r c : Fin (k + 1) =>
        if (r.val = 1 ∧ c.val = 1) ∨ (r.val = 2 ∧ c.val = 2) then bStar n
        else brualdiParam k (tStar n) (aStar n) (bStar n) r c).permanent =
      P_minor n k + 2 * bStar n * P_minor n (k - 1) + (bStar n) ^ 2 * P_minor n (k - 2) := by
  let A₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun r c =>
    if r.val = 1 ∧ c.val = 1 then bStar n else brualdiParam k (tStar n) (aStar n) (bStar n) r c
  let p2 : Fin (k + 1) := ⟨2, by omega⟩
  have heq : (Matrix.of fun r c : Fin (k + 1) =>
        if (r.val = 1 ∧ c.val = 1) ∨ (r.val = 2 ∧ c.val = 2) then bStar n
        else brualdiParam k (tStar n) (aStar n) (bStar n) r c) =
      Matrix.of fun r c => if r = p2 ∧ c = p2 then bStar n else A₁ r c := by
    ext r c
    simp only [A₁, Matrix.of_apply]
    have h2r : r = p2 ↔ r.val = 2 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    have h2c : c = p2 ↔ c.val = 2 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    simp only [h2r, h2c]
    by_cases h11 : r.val = 1 ∧ c.val = 1 <;> by_cases h22 : r.val = 2 ∧ c.val = 2 <;>
      simp [h11, h22]
  rw [heq, permanent_update_entry]
  have h0 : A₁ p2 p2 = 0 := by
    simp only [A₁, p2, brualdiParam, Matrix.of_apply, Fin.ext_iff]
    norm_num
  have hA1_perm : A₁.permanent = P_minor n k + bStar n * P_minor n (k - 1) := by
    simpa [A₁] using brualdiParam_update1_permanent hn (by omega : 1 ≤ k)
  have hcof : cofactor A₁ p2 p2 = P_minor n (k - 1) + bStar n * P_minor n (k - 2) := by
    rw [cofactor_eq_submatrix_permanent]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hsub : A₁.submatrix p2.succAbove p2.succAbove =
        Matrix.of fun r c : Fin (k' + 1 + 1) =>
          if r.val = 1 ∧ c.val = 1 then bStar n
          else brualdiParam (k' + 1) (tStar n) (aStar n) (bStar n) r c := by
      ext r c
      have hp0 : p2.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt p2 0 (by simp [p2, Fin.lt_def])
      have hp1 : p2.succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt p2 ⟨1, by omega⟩ (by simp [p2, Fin.lt_def])
      have h0r : p2.succAbove r = 0 ↔ r = 0 :=
        ⟨fun h => p2.succAbove_right_injective (h.trans hp0.symm), fun h => by rw [h, hp0]⟩
      have h0c : p2.succAbove c = 0 ↔ c = 0 :=
        ⟨fun h => p2.succAbove_right_injective (h.trans hp0.symm), fun h => by rw [h, hp0]⟩
      have h1r : (p2.succAbove r).val = 1 ↔ r.val = 1 := by
        have h : p2.succAbove r = ⟨1, by omega⟩ ↔ r = ⟨1, by omega⟩ :=
          ⟨fun he => p2.succAbove_right_injective (he.trans hp1.symm), fun he => by rw [he, hp1]⟩
        simpa [Fin.ext_iff] using h
      have h1c : (p2.succAbove c).val = 1 ↔ c.val = 1 := by
        have h : p2.succAbove c = ⟨1, by omega⟩ ↔ c = ⟨1, by omega⟩ :=
          ⟨fun he => p2.succAbove_right_injective (he.trans hp1.symm), fun he => by rw [he, hp1]⟩
        simpa [Fin.ext_iff] using h
      simp [Matrix.submatrix_apply, A₁, brualdiParam, h0r, h0c, h1r, h1c,
        p2.succAbove_right_injective.eq_iff]
    rw [hsub]
    have := brualdiParam_update1_permanent hn (by omega : 1 ≤ k' + 1)
    simpa [show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega] using this
  rw [h0, sub_zero, hA1_perm, hcof]
  ring

/-- Helper: build `π : Equiv.Perm (Fin (m + 1))` with `π 0 = 0` mapping `⟨1, _⟩ ↦ a.succ`. -/
lemma exists_perm_fix0_1 {m : ℕ} (hm : 1 ≤ m) (a : Fin m) :
    ∃ π : Equiv.Perm (Fin (m + 1)), π 0 = 0 ∧ π ⟨1, by omega⟩ = a.succ := by
  refine ⟨Equiv.swap ⟨1, by omega⟩ a.succ, ?_, Equiv.swap_apply_left _ _⟩
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero a).symm

/-- Helper: build `π` with `π 0 = 0`, `π 1 = a.succ`, `π 2 = b.succ` when `a ≠ b`. -/
lemma exists_perm_fix0_2 {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin (m + 1)),
      π 0 = 0 ∧ π ⟨1, by omega⟩ = a.succ ∧ π ⟨2, by omega⟩ = b.succ := by
  let p1 : Fin (m + 1) := ⟨1, by omega⟩
  let p2 : Fin (m + 1) := ⟨2, by omega⟩
  let s1 : Equiv.Perm (Fin (m + 1)) := Equiv.swap p1 a.succ
  let b' : Fin (m + 1) := s1.symm b.succ
  let s2 : Equiv.Perm (Fin (m + 1)) := Equiv.swap p2 b'
  have hs10 : s1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [p1, Fin.ext_iff]) (Fin.succ_ne_zero a).symm
  have hb'0 : b' ≠ 0 := fun h => (Fin.succ_ne_zero b) (by simpa [b', hs10] using congrArg s1 h)
  have hb'1 : b' ≠ p1 := fun h => (Fin.succ_inj.ne.mpr hab.symm) (by
    simpa [b', s1, Equiv.swap_apply_left] using congrArg s1 h)
  have hs20 : s2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [p2, Fin.ext_iff]) hb'0.symm
  have hs21 : s2 p1 = p1 := Equiv.swap_apply_of_ne_of_ne (by simp [p1, p2, Fin.ext_iff]) hb'1.symm
  refine ⟨s1 * s2, by simp [Equiv.Perm.mul_apply, hs20, hs10],
    by rw [Equiv.Perm.mul_apply, hs21]; exact Equiv.swap_apply_left p1 a.succ,
    by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact Equiv.apply_symm_apply s1 b.succ⟩

/-- Helper: build `π` with `π 0 = 0`, `π 1 = a.succ`, `π 2 = b.succ`, `π 3 = c.succ` when distinct. -/
lemma exists_perm_fix0_3 {m : ℕ} (hm : 3 ≤ m) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ π : Equiv.Perm (Fin (m + 1)),
      π 0 = 0 ∧ π ⟨1, by omega⟩ = a.succ ∧ π ⟨2, by omega⟩ = b.succ ∧ π ⟨3, by omega⟩ = c.succ := by
  obtain ⟨π₀, h0, h1, h2⟩ := exists_perm_fix0_2 (by omega : 2 ≤ m) hab
  let p3 : Fin (m + 1) := ⟨3, by omega⟩
  let c' : Fin (m + 1) := π₀.symm c.succ
  let s3 : Equiv.Perm (Fin (m + 1)) := Equiv.swap p3 c'
  have hc'0 : c' ≠ 0 := fun h => (Fin.succ_ne_zero c) (by simpa [c', h0] using congrArg π₀ h)
  have hc'1 : c' ≠ ⟨1, by omega⟩ := fun h =>
    (Fin.succ_inj.ne.mpr hac.symm) (by simpa [c', h1] using congrArg π₀ h)
  have hc'2 : c' ≠ ⟨2, by omega⟩ := fun h =>
    (Fin.succ_inj.ne.mpr hbc.symm) (by simpa [c', h2] using congrArg π₀ h)
  have hs30 : s3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [p3, Fin.ext_iff]) hc'0.symm
  have hs31 : s3 ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [p3, Fin.ext_iff]) hc'1.symm
  have hs32 : s3 ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [p3, Fin.ext_iff]) hc'2.symm
  refine ⟨π₀ * s3, by simp [Equiv.Perm.mul_apply, hs30, h0],
    by simp [Equiv.Perm.mul_apply, hs31, h1],
    by simp [Equiv.Perm.mul_apply, hs32, h2],
    by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact Equiv.apply_symm_apply π₀ c.succ⟩

/-- Helper: build `π` fixing `0` and sending `1, 2, 3, 4` to 4 distinct elements in `Fin m`. -/
lemma exists_perm_fix0_4 {m : ℕ} (hm : 4 ≤ m) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ π : Equiv.Perm (Fin (m + 1)),
      π 0 = 0 ∧ π ⟨1, by omega⟩ = a.succ ∧ π ⟨2, by omega⟩ = b.succ ∧
      π ⟨3, by omega⟩ = c.succ ∧ π ⟨4, by omega⟩ = d.succ := by
  obtain ⟨π₀, h0, h1, h2, h3⟩ := exists_perm_fix0_3 (by omega : 3 ≤ m) hab hac hbc
  let p4 : Fin (m + 1) := ⟨4, by omega⟩
  let d' : Fin (m + 1) := π₀.symm d.succ
  let s4 : Equiv.Perm (Fin (m + 1)) := Equiv.swap p4 d'
  have hd'0 : d' ≠ 0 := fun h => (Fin.succ_ne_zero d) (by simpa [d', h0] using congrArg π₀ h)
  have hd'1 : d' ≠ ⟨1, by omega⟩ := fun h =>
    (Fin.succ_inj.ne.mpr had.symm) (by simpa [d', h1] using congrArg π₀ h)
  have hd'2 : d' ≠ ⟨2, by omega⟩ := fun h =>
    (Fin.succ_inj.ne.mpr hbd.symm) (by simpa [d', h2] using congrArg π₀ h)
  have hd'3 : d' ≠ ⟨3, by omega⟩ := fun h =>
    (Fin.succ_inj.ne.mpr hcd.symm) (by simpa [d', h3] using congrArg π₀ h)
  have hs40 : s4 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [p4, Fin.ext_iff]) hd'0.symm
  have hs41 : s4 ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [p4, Fin.ext_iff]) hd'1.symm
  have hs42 : s4 ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [p4, Fin.ext_iff]) hd'2.symm
  have hs43 : s4 ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [p4, Fin.ext_iff]) hd'3.symm
  refine ⟨π₀ * s4, by simp [Equiv.Perm.mul_apply, hs40, h0],
    by simp [Equiv.Perm.mul_apply, hs41, h1],
    by simp [Equiv.Perm.mul_apply, hs42, h2],
    by simp [Equiv.Perm.mul_apply, hs43, h3],
    by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact Equiv.apply_symm_apply π₀ d.succ⟩

/-- Row-0 × Col-0 minor: `cofactor2 (XStar (m + 1)) 0 i.succ j.succ 0`. -/
lemma cofactor2_XStar_row0_col0 {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    cofactor2 (XStar (m + 1)) 0 i.succ j.succ 0 =
      (bStar (m + 1)) ^ (m - 1) *
        if i = j then (derangement (m - 1) : ℝ)
        else (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ) := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    obtain ⟨π, hπ0, hπ1⟩ := exists_perm_fix0_1 (by omega : 1 ≤ m) i
    have hperm_eq := cofactor2_XStar_perm_invariant π hπ0 0 ⟨1, by omega⟩ ⟨1, by omega⟩ 0
    rw [hπ0, hπ1] at hperm_eq
    rw [hperm_eq]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
    have hp1v : p1.val = 1 := rfl
    let e : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ 0 ∧ r ≠ p1 } :=
      { toFun := fun a => ⟨⟨a.val + 2, by omega⟩,
          by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, Fin.val_zero] at hv; omega,
          by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp1v] at hv; omega⟩
        invFun := fun r => ⟨r.1.val - 2, by
          have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
          have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
          have hlt := r.1.isLt
          omega⟩
        left_inv := fun a => Fin.ext (by simp)
        right_inv := fun r => Subtype.ext (Fin.ext (by
          have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
          have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
          simp; omega)) }
    let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p1 ∧ c ≠ 0 } :=
      e.trans (Equiv.subtypeEquivRight fun _ => and_comm)
    rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
      (by simp only [ne_eq, p1, Fin.ext_iff]; norm_num)
      (by simp only [ne_eq, p1, Fin.ext_iff]; norm_num) e eC]
    have hsub : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (e a).1 (eC b).1) =
        zeroDiagScalar (m' + 2) (bStar (m' + 3 + 1)) := by
      ext a b
      simp only [Matrix.of_apply, zeroDiagScalar, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
        bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
      have he0 : ∀ x : Fin (m' + 2), (e x).1 ≠ 0 := fun x => (e x).2.1
      have hc0 : ∀ x : Fin (m' + 2), (eC x).1 ≠ 0 := fun x => (eC x).2.2
      have hce : (e a).1 = (eC b).1 ↔ a = b := by
        change (e a).1 = (e b).1 ↔ a = b
        simp only [Subtype.coe_inj, e.injective.eq_iff]
      simp only [he0, hc0, false_and, false_or, ↓reduceIte, hce]
    have hperm_sub : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (e a).1 (eC b).1).permanent =
        (bStar (m' + 3 + 1)) ^ (m' + 2) * (derangement (m' + 2) : ℝ) := by
      rw [hsub, zeroDiagScalar_permanent]
    exact hperm_sub
  · rw [if_neg hij]
    obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_fix0_2 (by omega : 2 ≤ m) hij
    have hperm_eq := cofactor2_XStar_perm_invariant π hπ0 0 ⟨1, by omega⟩ ⟨2, by omega⟩ 0
    rw [hπ0, hπ1, hπ2] at hperm_eq
    rw [hperm_eq]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
    let p2 : Fin (m' + 3 + 1) := ⟨2, by omega⟩
    have hp1v : p1.val = 1 := rfl
    have hp2v : p2.val = 2 := rfl
    let eR : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ 0 ∧ r ≠ p1 } :=
      { toFun := fun a => ⟨⟨a.val + 2, by omega⟩,
          by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, Fin.val_zero] at hv; omega,
          by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp1v] at hv; omega⟩
        invFun := fun r => ⟨r.1.val - 2, by
          have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
          have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
          have hlt := r.1.isLt
          omega⟩
        left_inv := fun a => Fin.ext (by simp)
        right_inv := fun r => Subtype.ext (Fin.ext (by
          have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
          have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
          simp; omega)) }
    let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p2 ∧ c ≠ 0 } :=
      { toFun := fun b =>
          if hb : b.val = 0 then ⟨p1,
            by intro h; have hv := congrArg Fin.val h; rw [hp1v, hp2v] at hv; omega,
            by intro h; have hv := congrArg Fin.val h; rw [hp1v, Fin.val_zero] at hv; omega⟩
          else ⟨⟨b.val + 2, by omega⟩,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp2v] at hv; omega,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, Fin.val_zero] at hv; omega⟩
        invFun := fun c =>
          if hc : c.1.val = 1 then ⟨0, by omega⟩
          else ⟨c.1.val - 2, by
            have hc2 : c.1.val ≠ 2 := fun h => c.2.1 (Fin.ext h)
            have hc0 : c.1.val ≠ 0 := fun h => c.2.2 (Fin.ext h)
            have hlt := c.1.isLt
            omega⟩
        left_inv := fun b => Fin.ext (by
          by_cases hb : b.val = 0
          · simp [hb, p1]
          · simp only [hb, ↓reduceDIte]; simp [show b.val + 2 ≠ 1 by omega])
        right_inv := fun c => Subtype.ext (Fin.ext (by
          by_cases hc : c.1.val = 1
          · simp [hc, p1]
          · have hc2 : c.1.val ≠ 2 := fun h => c.2.1 (Fin.ext h)
            have hc0 : c.1.val ≠ 0 := fun h => c.2.2 (Fin.ext h)
            simp [hc, show c.1.val - 2 ≠ 0 by omega]; omega)) }
    rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
      (by simp only [ne_eq, p1, Fin.ext_iff]; norm_num)
      (by simp only [ne_eq, p2, Fin.ext_iff]; norm_num) eR eC]
    have hsub : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (eR a).1 (eC b).1) =
        Matrix.of fun r c : Fin (m' + 2) =>
          if r.val = 0 ∧ c.val = 0 then bStar (m' + 3 + 1)
          else zeroDiagScalar (m' + 2) (bStar (m' + 3 + 1)) r c := by
      ext a b
      simp only [Matrix.of_apply, zeroDiagScalar, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
        bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
      have ha0 : (eR a).1 ≠ 0 := (eR a).2.1
      have hb0 : (eC b).1 ≠ 0 := (eC b).2.2
      simp only [ha0, hb0, false_and, false_or, ↓reduceIte]
      have hR_val : (eR a).1.val = a.val + 2 := rfl
      have hC_val : (eC b).1.val = if b.val = 0 then 1 else b.val + 2 := by
        by_cases hb : b.val = 0
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hb]; simp [hb, p1]
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hb]; simp [hb]
      have h_eq : (eR a).1 = (eC b).1 ↔ (¬(a.val = 0 ∧ b.val = 0) ∧ a = b) := by
        rw [Fin.ext_iff, hR_val, hC_val]
        by_cases hb : b.val = 0
        · simp [show b = 0 from Fin.ext hb]
        · simp only [hb, ↓reduceIte]
          constructor
          · intro h
            have hab : a = b := Fin.ext (by omega)
            refine ⟨fun hc => hb (by rw [← hab]; exact hc.1), hab⟩
          · intro h
            rw [h.2]
      by_cases hab0 : a.val = 0 ∧ b.val = 0
      · have hne : (eR a).1 ≠ (eC b).1 := by
          rw [ne_eq, h_eq]; intro hc; exact hc.1 hab0
        simp [hab0, hne]
      · simp only [hab0, ↓reduceIte, h_eq, not_false_eq_true, true_and]
    have hperm_sub : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (eR a).1 (eC b).1).permanent =
        (bStar (m' + 3 + 1)) ^ (m' + 2) *
          ((derangement (m' + 2) : ℝ) + (derangement (m' + 2 - 1) : ℝ)) := by
      rw [hsub]
      exact zeroDiagScalar_update1_permanent (by omega : 1 ≤ m' + 2) (bStar (m' + 3 + 1))
    exact hperm_sub

/-- Orbit A minor: `cofactor2 (XStar (m + 1)) i.succ j.succ j.succ i.succ = P_{m - 2}` for `i ≠ j`. -/
lemma cofactor2_XStar_orbitA {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    cofactor2 (XStar (m + 1)) i.succ j.succ j.succ i.succ = P_minor (m + 1) (m - 2) := by
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_fix0_2 (by omega : 2 ≤ m) hij
  have hperm_eq :=
    cofactor2_XStar_perm_invariant π hπ0 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩
  rw [hπ1, hπ2] at hperm_eq
  rw [hperm_eq]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
  let p2 : Fin (m' + 3 + 1) := ⟨2, by omega⟩
  let e : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ p1 ∧ r ≠ p2 } :=
    { toFun := fun a =>
        if ha : a.val = 0 then ⟨0, by simp [p1], by simp [p2]⟩
        else ⟨⟨a.val + 2, by omega⟩, by intro h; simp only [p1, Fin.ext_iff] at h; omega,
          by intro h; simp only [p2, Fin.ext_iff] at h; omega⟩
      invFun := fun r =>
        if hr : r.1.val = 0 then ⟨0, by omega⟩
        else ⟨r.1.val - 2, by
          have hr1 : r.1.val ≠ 1 := fun h => r.2.1 (Fin.ext h)
          have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
          have hlt := r.1.isLt
          omega⟩
      left_inv := fun a => Fin.ext (by
        by_cases ha : a.val = 0
        · simp [ha]
        · simp [ha])
      right_inv := fun r => Subtype.ext (Fin.ext (by
        by_cases hr : r.1.val = 0
        · simp [hr]
        · have hr1 : r.1.val ≠ 1 := fun h => r.2.1 (Fin.ext h)
          have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
          simp [hr, show r.1.val - 2 ≠ 0 by omega]; omega)) }
  let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p2 ∧ c ≠ p1 } :=
    e.trans (Equiv.subtypeEquivRight fun _ => and_comm)
  rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
    (by simp only [ne_eq, p1, p2, Fin.ext_iff]; norm_num)
    (by simp only [ne_eq, p1, p2, Fin.ext_iff]; norm_num) e eC]
  have hsub_eq : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (e a).1 (eC b).1) =
      brualdiParam (m' + 1) (tStar (m' + 3 + 1)) (aStar (m' + 3 + 1)) (bStar (m' + 3 + 1)) := by
    ext a b
    simp only [Matrix.of_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
      aLine_tStar (by omega : 4 ≤ m' + 3 + 1), bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
    have he0 : ∀ x : Fin (m' + 2), (e x).1 = 0 ↔ x = 0 := fun x => by
      by_cases hx : x.val = 0
      · have hx0 : x = 0 := Fin.ext hx
        rw [hx0]; simp only [e, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceDIte]
      · have hne : (e x).1.val = x.val + 2 := by
          simp only [e, Equiv.coe_fn_mk, hx, ↓reduceDIte, Fin.val_mk]
        constructor
        · intro h; exfalso; have := congrArg Fin.val h; rw [hne] at this; simp at this
        · intro h; exact absurd (congrArg Fin.val h) (by simpa using hx)
    have hc0 : ∀ x : Fin (m' + 2), (eC x).1 = 0 ↔ x = 0 := fun x => he0 x
    have hce : ∀ a b : Fin (m' + 2), (e a).1 = (eC b).1 ↔ a = b := fun a b => by
      change (e a).1 = (e b).1 ↔ a = b
      simp only [Subtype.coe_inj, e.injective.eq_iff]
    simp only [he0, hc0, hce]
  have hperm_sub : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (e a).1 (eC b).1).permanent =
      P_minor (m' + 3 + 1) (m' + 1) := by
    rw [hsub_eq, ← P_minor_eq_brualdiParam (by omega : 4 ≤ m' + 3 + 1)]
  exact hperm_sub

/-- Orbit B minor (case 1): `cofactor2 (XStar (m + 1)) i.succ j.succ j.succ l.succ = P_{m-2} + b* * P_{m-3}`
when `i, j, l` are pairwise distinct. -/
lemma cofactor2_XStar_orbitB1 {m : ℕ} (hm : 3 ≤ m) {i j l : Fin m}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    cofactor2 (XStar (m + 1)) i.succ j.succ j.succ l.succ =
      P_minor (m + 1) (m - 2) + bStar (m + 1) * P_minor (m + 1) (m - 3) := by
  obtain ⟨π, hπ0, hπ1, hπ2, hπ3⟩ := exists_perm_fix0_3 hm hij hil hjl
  have hperm_eq :=
    cofactor2_XStar_perm_invariant π hπ0 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
  rw [hπ1, hπ2, hπ3] at hperm_eq
  rw [hperm_eq]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
  let p2 : Fin (m' + 3 + 1) := ⟨2, by omega⟩
  let p3 : Fin (m' + 3 + 1) := ⟨3, by omega⟩
  let eR : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ p1 ∧ r ≠ p2 } :=
    { toFun := fun a =>
        if ha : a.val = 0 then ⟨0, by simp [p1], by simp [p2]⟩
        else ⟨⟨a.val + 2, by omega⟩, by intro h; simp only [p1, Fin.ext_iff] at h; omega,
          by intro h; simp only [p2, Fin.ext_iff] at h; omega⟩
      invFun := fun r =>
        if hr : r.1.val = 0 then ⟨0, by omega⟩
        else ⟨r.1.val - 2, by
          have hr1 : r.1.val ≠ 1 := fun h => r.2.1 (Fin.ext h)
          have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
          have hlt := r.1.isLt
          omega⟩
      left_inv := fun a => Fin.ext (by by_cases ha : a.val = 0 <;> simp [ha])
      right_inv := fun r => Subtype.ext (Fin.ext (by
        by_cases hr : r.1.val = 0
        · simp [hr]
        · have hr1 : r.1.val ≠ 1 := fun h => r.2.1 (Fin.ext h)
          have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
          simp [hr, show r.1.val - 2 ≠ 0 by omega]; omega)) }
  let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p2 ∧ c ≠ p3 } :=
    { toFun := fun b =>
        if hb0 : b.val = 0 then ⟨0, by simp [p2, Fin.ext_iff], by simp [p3, Fin.ext_iff]⟩
        else if hb1 : b.val = 1 then ⟨p1, by simp [p1, p2, Fin.ext_iff], by simp [p1, p3, Fin.ext_iff]⟩
        else ⟨⟨b.val + 2, by omega⟩, by intro h; simp only [p2, Fin.ext_iff] at h; omega,
          by intro h; simp only [p3, Fin.ext_iff] at h; omega⟩
      invFun := fun c =>
        if hc0 : c.1.val = 0 then ⟨0, by omega⟩
        else if hc1 : c.1.val = 1 then ⟨1, by omega⟩
        else ⟨c.1.val - 2, by
          have hc2 : c.1.val ≠ 2 := fun h => c.2.1 (Fin.ext h)
          have hc3 : c.1.val ≠ 3 := fun h => c.2.2 (Fin.ext h)
          have hlt := c.1.isLt
          omega⟩
      left_inv := fun b => Fin.ext (by
        by_cases hb0 : b.val = 0
        · simp [hb0]
        · by_cases hb1 : b.val = 1
          · simp [hb1, p1]
          · simp [hb0, hb1, show b.val + 2 ≠ 1 by omega])
      right_inv := fun c => Subtype.ext (Fin.ext (by
        by_cases hc0 : c.1.val = 0
        · simp [hc0]
        · by_cases hc1 : c.1.val = 1
          · simp [hc1, p1]
          · have hc2 : c.1.val ≠ 2 := fun h => c.2.1 (Fin.ext h)
            have hc3 : c.1.val ≠ 3 := fun h => c.2.2 (Fin.ext h)
            simp [hc0, hc1, show c.1.val - 2 ≠ 0 by omega, show c.1.val - 2 ≠ 1 by omega]; omega)) }
  rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
    (by simp [p1, p2, Fin.ext_iff]) (by simp [p2, p3, Fin.ext_iff]) eR eC]
  have hsub_eq : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (eR a).1 (eC b).1) =
      Matrix.of fun a b : Fin (m' + 2) =>
        if a.val = 1 ∧ b.val = 1 then bStar (m' + 3 + 1)
        else brualdiParam (m' + 1) (tStar (m' + 3 + 1)) (aStar (m' + 3 + 1)) (bStar (m' + 3 + 1)) a b := by
    ext a b
    simp only [Matrix.of_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
      aLine_tStar (by omega : 4 ≤ m' + 3 + 1), bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
    have hR_val : ∀ x : Fin (m' + 2), (eR x).1.val = if x.val = 0 then 0 else x.val + 2 := fun x => by
      by_cases hx : x.val = 0
      · simp only [eR, Equiv.coe_fn_mk]; rw [dif_pos hx]; simp [hx]
      · simp only [eR, Equiv.coe_fn_mk]; rw [dif_neg hx]; simp [hx]
    have hC_val : ∀ y : Fin (m' + 2), (eC y).1.val =
        if y.val = 0 then 0 else if y.val = 1 then 1 else y.val + 2 := fun y => by
      by_cases hy0 : y.val = 0
      · simp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hy0]; simp [hy0]
      · by_cases hy1 : y.val = 1
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_pos hy1]; simp [hy1, p1]
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_neg hy1]; simp [hy0, hy1]
    have ha0 : (eR a).1 = 0 ↔ a = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [hR_val, Fin.val_zero]
      by_cases h : a.val = 0 <;> simp [h]
    have hb0 : (eC b).1 = 0 ↔ b = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [hC_val, Fin.val_zero]
      by_cases h0 : b.val = 0 <;> by_cases h1 : b.val = 1 <;> simp [h0, h1]
    have hidx : ∀ (x y : Fin (m' + 2)), ¬(x.val = 1 ∧ y.val = 1) → ((eR x).1 = (eC y).1 ↔ x = y) := by
      intro x y hnot
      rw [Fin.ext_iff, Fin.ext_iff, hR_val, hC_val]
      by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0 <;> by_cases hy1 : y.val = 1
      · exfalso; omega
      · rw [if_pos hx0, if_pos hy0]; constructor <;> intro <;> omega
      · rw [if_pos hx0, if_neg hy0, if_pos hy1]; constructor <;> intro <;> omega
      · rw [if_pos hx0, if_neg hy0, if_neg hy1]; constructor <;> intro <;> omega
      · exfalso; omega
      · rw [if_neg hx0, if_pos hy0]; constructor <;> intro <;> omega
      · rw [if_neg hx0, if_neg hy0, if_pos hy1]; constructor <;> intro <;> omega
      · rw [if_neg hx0, if_neg hy0, if_neg hy1]; constructor <;> intro <;> omega
    by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
    · have ha_ne0 : (eR a).1 ≠ 0 := by
        rw [ne_eq, Fin.ext_iff, hR_val, Fin.val_zero]; simp [ha1]
      have hb_ne0 : (eC b).1 ≠ 0 := by
        rw [ne_eq, Fin.ext_iff, hC_val, Fin.val_zero]; simp [hb1]
      have hne : (eR a).1 ≠ (eC b).1 := by
        rw [ne_eq, Fin.ext_iff, hR_val, hC_val]; simp [ha1, hb1]
      simp [ha1, hb1, ha_ne0, hb_ne0, hne]
    · simp [ha1, hb1, ha0, hb0, hidx a b (by omega)]
    · simp [ha1, hb1, ha0, hb0, hidx a b (by omega)]
    · simp [ha1, hb1, ha0, hb0, hidx a b (by omega)]
  have hperm_sub : (Matrix.of fun a b : Fin (m' + 2) => XStar (m' + 3 + 1) (eR a).1 (eC b).1).permanent =
      P_minor (m' + 3 + 1) (m' + 1) + bStar (m' + 3 + 1) * P_minor (m' + 3 + 1) (m' + 1 - 1) := by
    rw [hsub_eq]
    exact brualdiParam_update1_permanent (by omega : 4 ≤ m' + 3 + 1) (by omega : 1 ≤ m' + 1)
  exact hperm_sub

/-- Orbit B minor (case 2, by transpose symmetry):
`cofactor2 (XStar (m + 1)) k.succ i.succ j.succ k.succ = P_{m-2} + b* * P_{m-3}`
when `k, i, j` are pairwise distinct. -/
lemma cofactor2_XStar_orbitB2 {m : ℕ} (hm : 3 ≤ m) {k i j : Fin m}
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    cofactor2 (XStar (m + 1)) k.succ i.succ j.succ k.succ =
      P_minor (m + 1) (m - 2) + bStar (m + 1) * P_minor (m + 1) (m - 3) := by
  have htr := cofactor2_transpose (XStar (m + 1)) j.succ k.succ k.succ i.succ
  have hsym : (XStar (m + 1))ᵀ = XStar (m + 1) := brualdiLine_transpose (m + 1) (tStar (m + 1))
  rw [hsym] at htr
  rw [← htr]
  exact cofactor2_XStar_orbitB1 hm hkj.symm hij.symm hki

/-- Orbit C minor (`4 ≤ m`): for 4 pairwise distinct indices `i₁, i₂, j₁, j₂ : Fin m`,
`cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ = P_{m-2} + 2*b* * P_{m-3} + (b*)^2 * P_{m-4}`. -/
lemma cofactor2_XStar_orbitC {m : ℕ} (hm : 4 ≤ m) {i₁ i₂ j₁ j₂ : Fin m}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ j₁) (h14 : i₁ ≠ j₂)
    (h23 : i₂ ≠ j₁) (h24 : i₂ ≠ j₂) (h34 : j₁ ≠ j₂) :
    cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ =
      P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
        (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4) := by
  obtain ⟨π, hπ0, hπ1, hπ2, hπ3, hπ4⟩ :=
    exists_perm_fix0_4 hm h12 h13 h14 h23 h24 h34
  -- Map (1, 2, 3, 4) ↦ (i₁.succ, i₂.succ, j₁.succ, j₂.succ)
  have hperm_eq := cofactor2_XStar_perm_invariant π hπ0
    ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
  rw [hπ1, hπ2, hπ3, hπ4] at hperm_eq
  rw [hperm_eq]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 4 := ⟨m - 4, by omega⟩
  let p1 : Fin (m' + 4 + 1) := ⟨1, by omega⟩
  let p2 : Fin (m' + 4 + 1) := ⟨2, by omega⟩
  let p3 : Fin (m' + 4 + 1) := ⟨3, by omega⟩
  let p4 : Fin (m' + 4 + 1) := ⟨4, by omega⟩
  let eR : Fin (m' + 3) ≃ { r : Fin (m' + 4 + 1) // r ≠ p1 ∧ r ≠ p2 } :=
    { toFun := fun a =>
        if ha0 : a.val = 0 then ⟨0, by simp [p1], by simp [p2]⟩
        else ⟨⟨a.val + 2, by omega⟩, by intro h; simp only [p1, Fin.ext_iff] at h; omega,
          by intro h; simp only [p2, Fin.ext_iff] at h; omega⟩
      invFun := fun r =>
        if hr0 : r.1.val = 0 then ⟨0, by omega⟩
        else ⟨r.1.val - 2, by
          have hr1 : r.1.val ≠ 1 := fun h => r.2.1 (Fin.ext h)
          have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
          have hlt := r.1.isLt
          omega⟩
      left_inv := fun a => Fin.ext (by by_cases ha : a.val = 0 <;> simp [ha])
      right_inv := fun r => Subtype.ext (Fin.ext (by
        by_cases hr : r.1.val = 0
        · simp [hr]
        · have hr1 : r.1.val ≠ 1 := fun h => r.2.1 (Fin.ext h)
          have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
          simp [hr, show r.1.val - 2 ≠ 0 by omega]; omega)) }
  let eC : Fin (m' + 3) ≃ { c : Fin (m' + 4 + 1) // c ≠ p3 ∧ c ≠ p4 } :=
    { toFun := fun b =>
        if hb0 : b.val = 0 then ⟨0, by simp [p3, Fin.ext_iff], by simp [p4, Fin.ext_iff]⟩
        else if hb1 : b.val = 1 then ⟨p1, by simp [p1, p3, Fin.ext_iff], by simp [p1, p4, Fin.ext_iff]⟩
        else if hb2 : b.val = 2 then ⟨p2, by simp [p2, p3, Fin.ext_iff], by simp [p2, p4, Fin.ext_iff]⟩
        else ⟨⟨b.val + 2, by omega⟩, by intro h; simp only [p3, Fin.ext_iff] at h; omega,
          by intro h; simp only [p4, Fin.ext_iff] at h; omega⟩
      invFun := fun c =>
        if hc0 : c.1.val = 0 then ⟨0, by omega⟩
        else if hc1 : c.1.val = 1 then ⟨1, by omega⟩
        else if hc2 : c.1.val = 2 then ⟨2, by omega⟩
        else ⟨c.1.val - 2, by
          have hc3 : c.1.val ≠ 3 := fun h => c.2.1 (Fin.ext h)
          have hc4 : c.1.val ≠ 4 := fun h => c.2.2 (Fin.ext h)
          have hlt := c.1.isLt
          omega⟩
      left_inv := fun b => Fin.ext (by
        by_cases hb0 : b.val = 0
        · simp [hb0]
        · by_cases hb1 : b.val = 1
          · simp [hb1, p1]
          · by_cases hb2 : b.val = 2
            · simp [hb2, p2]
            · simp [hb0, hb1, hb2, show b.val + 2 ≠ 1 by omega])
      right_inv := fun c => Subtype.ext (Fin.ext (by
        by_cases hc0 : c.1.val = 0
        · simp [hc0]
        · by_cases hc1 : c.1.val = 1
          · simp [hc1, p1]
          · by_cases hc2 : c.1.val = 2
            · simp [hc2, p2]
            · have hc3 : c.1.val ≠ 3 := fun h => c.2.1 (Fin.ext h)
              have hc4 : c.1.val ≠ 4 := fun h => c.2.2 (Fin.ext h)
              simp [hc0, hc1, hc2, show c.1.val - 2 ≠ 0 by omega, show c.1.val - 2 ≠ 1 by omega,
                show c.1.val - 2 ≠ 2 by omega]; omega)) }
  rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 4 + 1))
    (by simp [p1, p2, Fin.ext_iff]) (by simp [p3, p4, Fin.ext_iff]) eR eC]
  have hsub_eq : (Matrix.of fun a b : Fin (m' + 3) => XStar (m' + 4 + 1) (eR a).1 (eC b).1) =
      Matrix.of fun a b : Fin (m' + 3) =>
        if (a.val = 1 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 2) then bStar (m' + 4 + 1)
        else brualdiParam (m' + 2) (tStar (m' + 4 + 1)) (aStar (m' + 4 + 1)) (bStar (m' + 4 + 1)) a b := by
    ext a b
    simp only [Matrix.of_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
      aLine_tStar (by omega : 4 ≤ m' + 4 + 1), bLine_tStar (by omega : 4 ≤ m' + 4 + 1)]
    have hR_val : ∀ x : Fin (m' + 3), (eR x).1.val = if x.val = 0 then 0 else x.val + 2 := fun x => by
      by_cases hx : x.val = 0
      · simp only [eR, Equiv.coe_fn_mk]; rw [dif_pos hx]; simp [hx]
      · simp only [eR, Equiv.coe_fn_mk]; rw [dif_neg hx]; simp [hx]
    have hC_val : ∀ y : Fin (m' + 3), (eC y).1.val =
        if y.val = 0 then 0 else if y.val = 1 then 1 else if y.val = 2 then 2 else y.val + 2 := fun y => by
      by_cases hy0 : y.val = 0
      · simp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hy0]; simp [hy0]
      · by_cases hy1 : y.val = 1
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_pos hy1]; simp [hy1, p1]
        · by_cases hy2 : y.val = 2
          · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_neg hy1, dif_pos hy2]; simp [hy2, p2]
          · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_neg hy1, dif_neg hy2]; simp [hy0, hy1, hy2]
    have ha0 : (eR a).1 = 0 ↔ a = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [hR_val, Fin.val_zero]
      by_cases h : a.val = 0 <;> simp [h]
    have hb0 : (eC b).1 = 0 ↔ b = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [hC_val, Fin.val_zero]
      by_cases h0 : b.val = 0 <;> by_cases h1 : b.val = 1 <;> by_cases h2 : b.val = 2 <;>
        simp [h0, h1, h2]
    have heq_val : (eR a).1 = (eC b).1 ↔
        if (a.val = 1 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 2) then False else a = b := by
      by_cases h11 : a.val = 1 ∧ b.val = 1
      · simp only [h11, ↓reduceIte, ne_eq, Fin.ext_iff, hR_val, hC_val]
        simp
      · by_cases h22 : a.val = 2 ∧ b.val = 2
        · simp only [h22, ↓reduceIte, ne_eq, Fin.ext_iff, hR_val, hC_val]
          simp
        · rw [if_neg (not_or.mpr ⟨h11, h22⟩), Fin.ext_iff, Fin.ext_iff, hR_val, hC_val]
          by_cases ha0' : a.val = 0 <;> by_cases hb0' : b.val = 0
          · rw [if_pos ha0', if_pos hb0']; constructor <;> intro <;> omega
          · by_cases hb1' : b.val = 1
            · rw [if_pos ha0', if_neg hb0', if_pos hb1']; constructor <;> intro <;> omega
            · by_cases hb2' : b.val = 2
              · rw [if_pos ha0', if_neg hb0', if_neg hb1', if_pos hb2']; constructor <;> intro <;> omega
              · rw [if_pos ha0', if_neg hb0', if_neg hb1', if_neg hb2']; constructor <;> intro <;> omega
          · rw [if_neg ha0', if_pos hb0']; constructor <;> intro <;> omega
          · by_cases hb1' : b.val = 1
            · rw [if_neg ha0', if_neg hb0', if_pos hb1']; constructor <;> intro <;> omega
            · by_cases hb2' : b.val = 2
              · rw [if_neg ha0', if_neg hb0', if_neg hb1', if_pos hb2']; constructor <;> intro <;> omega
              · rw [if_neg ha0', if_neg hb0', if_neg hb1', if_neg hb2']; constructor <;> intro <;> omega
    by_cases hdiag : (a.val = 1 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 2)
    · have ha_ne : a ≠ 0 := by rcases hdiag with ⟨h, _⟩ | ⟨h, _⟩ <;> intro hz <;> simp [hz] at h
      have hb_ne : b ≠ 0 := by rcases hdiag with ⟨_, h⟩ | ⟨_, h⟩ <;> intro hz <;> simp [hz] at h
      have hRa : (eR a).1 ≠ 0 := fun h => ha_ne (ha0.mp h)
      have hCb : (eC b).1 ≠ 0 := fun h => hb_ne (hb0.mp h)
      have hneq : (eR a).1 ≠ (eC b).1 := by
        rw [ne_eq, Fin.ext_iff, hR_val, hC_val]
        rcases hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      simp [hdiag, hRa, hCb, hneq]
    · simp only [hdiag, ↓reduceIte, ha0, hb0, heq_val]
  have hperm_sub : (Matrix.of fun a b : Fin (m' + 3) => XStar (m' + 4 + 1) (eR a).1 (eC b).1).permanent =
      P_minor (m' + 4 + 1) (m' + 2) + 2 * bStar (m' + 4 + 1) * P_minor (m' + 4 + 1) (m' + 2 - 1) +
        (bStar (m' + 4 + 1)) ^ 2 * P_minor (m' + 4 + 1) (m' + 2 - 2) := by
    rw [hsub_eq]
    exact brualdiParam_update2_permanent (by omega : 4 ≤ m' + 4 + 1) (by omega : 2 ≤ m' + 2)
  exact hperm_sub

/-- Helper: permanent of `(m - 1) × (m - 1)` matrix with col `0` equal to `a`, row `0` (for cols `≥ 1`)
equal to `b`, and `(m - 2) × (m - 2)` lower-right block equal to `zeroDiagScalar (m - 2) b`. -/
lemma row0_W_eq_sub_perm {m : ℕ} (hm : 3 ≤ m) (a b : ℝ) :
    (Matrix.of fun r c : Fin (m - 1) =>
        if c.val = 0 then a
        else if r.val = 0 then b
        else if r = c then 0 else b).permanent =
      a * b ^ (m - 2) * ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  let M : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := Matrix.of fun r c =>
    if c.val = 0 then a else if r.val = 0 then b else if r = c then 0 else b
  change M.permanent = _
  rw [permanent_eq_sum_col_cofactor M (0 : Fin (m' + 2))]
  have hcol0 : ∀ r : Fin (m' + 2), M r 0 = a := fun r => by simp [M]
  have hsum_split : (∑ r : Fin (m' + 2), M r 0 * cofactor M r 0) =
      a * (cofactor M 0 0 + ∑ r ∈ Finset.univ.erase (0 : Fin (m' + 2)), cofactor M r 0) := by
    simp_rw [hcol0, ← Finset.mul_sum]
    congr 1
    exact (Finset.add_sum_erase Finset.univ (fun r => cofactor M r 0) (Finset.mem_univ 0)).symm
  have hc0 : cofactor M 0 0 = b ^ (m' + 1) * (derangement (m' + 1) : ℝ) := by
    rw [cofactor_eq_submatrix_permanent]
    have hsub : M.submatrix Fin.succ Fin.succ = zeroDiagScalar (m' + 1) b := by
      ext r c
      simp [M, zeroDiagScalar, Fin.succ_ne_zero]
    have hs0 : (0 : Fin (m' + 2)).succAbove = Fin.succ := rfl
    rw [hs0, hsub, zeroDiagScalar_permanent]
  let p1 : Fin (m' + 2) := ⟨1, by omega⟩
  have hc1 : cofactor M p1 0 =
      b ^ (m' + 1) * ((derangement (m' + 1) : ℝ) + (derangement m' : ℝ)) := by
    rw [cofactor_eq_submatrix_permanent]
    have hsub : M.submatrix p1.succAbove (0 : Fin (m' + 2)).succAbove =
        Matrix.of fun s c : Fin (m' + 1) =>
          if s.val = 0 ∧ c.val = 0 then b else zeroDiagScalar (m' + 1) b s c := by
      ext s c
      have hs0 : (0 : Fin (m' + 2)).succAbove c = c.succ := rfl
      rw [Matrix.submatrix_apply, hs0]
      simp only [M, Matrix.of_apply, zeroDiagScalar, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hs : s = 0
      · have hp0 : p1.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt p1 0 (by simp [p1])
        subst hs
        by_cases hc : c = 0
        · subst hc; simp [hp0]
        · have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
          have hne0c : (0 : Fin (m' + 1)) ≠ c := Ne.symm hc
          have hne : (0 : Fin (m' + 2)) ≠ c.succ := (Fin.succ_ne_zero c).symm
          simp [hp0, hc0, hne0c]
      · have hs0v : s.val ≠ 0 := fun h => hs (Fin.ext h)
        have hps : p1.succAbove s = s.succ := by
          have hge : ¬ s.castSucc < p1 := by
            have hs1 : 1 ≤ s.val := Fin.pos_of_ne_zero hs
            simp [p1, Fin.lt_def]; omega
          exact Fin.succAbove_of_le_castSucc p1 s (not_lt.mp hge)
        by_cases hc : c = 0
        · subst hc
          have hne : s.succ ≠ (1 : Fin (m' + 2)) := by
            rw [ne_eq, Fin.ext_iff]
            simp only [Fin.val_succ, Fin.val_one]
            omega
          simp [hps, hs0v, hs, hne]
        · simp [hps, hs0v, Fin.succ_inj]
    rw [hsub]
    exact zeroDiagScalar_update1_permanent (by omega : 1 ≤ m' + 1) b
  have hcr : ∀ r ∈ Finset.univ.erase (0 : Fin (m' + 2)), cofactor M r 0 = cofactor M p1 0 := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    let π : Equiv.Perm (Fin (m' + 2)) := Equiv.swap p1 r
    have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [p1]) hr0.symm
    have hinv : M.submatrix π π = M := by
      ext x y
      simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.val_eq_zero_iff]
      have hx0 : π x = 0 ↔ x = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
      have hy0 : π y = 0 ↔ y = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
      simp [hx0, hy0, π.injective.eq_iff]
    unfold cofactor
    refine (Equiv.sum_comp (Equiv.permCongr π) (fun σ =>
      if σ 0 = r then ∏ k ∈ Finset.univ.erase (0 : Fin (m' + 2)), M (σ k) k else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hπr : π.symm r = p1 := by
      apply π.injective; rw [Equiv.apply_symm_apply]; exact (Equiv.swap_apply_left p1 r).symm
    have hπp1 : π p1 = r := Equiv.swap_apply_left p1 r
    have hπ0' : π.symm 0 = 0 := by apply π.injective; rw [Equiv.apply_symm_apply, hπ0]
    have hcond : (Equiv.permCongr π σ 0 = r) ↔ (σ 0 = p1) := by
      simp only [Equiv.permCongr_apply, hπ0']
      exact ⟨fun h => by rw [← hπr, ← h, Equiv.symm_apply_apply], fun h => by rw [h, hπp1]⟩
    by_cases hσ : σ 0 = p1
    · rw [if_pos (hcond.mpr hσ), if_pos hσ]
      refine Finset.prod_bij (fun k _ => π.symm k)
        (fun k hk => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          exact fun h => hk (π.symm.injective (h.trans hπ0'.symm)))
        (fun k₁ _ k₂ _ h => π.symm.injective h)
        (fun l hl => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
          exact ⟨π l, Finset.mem_erase.mpr ⟨fun h => hl (π.injective (h.trans hπ0.symm)),
            Finset.mem_univ _⟩, Equiv.symm_apply_apply π l⟩)
        (fun k _ => by
          have := congrArg (fun N : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ =>
            N (σ (π.symm k)) (π.symm k)) hinv
          simpa [Matrix.submatrix_apply, Equiv.permCongr_apply] using this)
    · rw [if_neg (fun h => hσ (hcond.mp h)), if_neg hσ]
  rw [hsum_split, Finset.sum_congr rfl hcr, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hc0, hc1]
  have hsub1 : m' + 3 - 2 = m' + 1 := rfl
  have hsub2 : m' + 3 - 1 = m' + 2 := rfl
  have hrec := derangement_add_prev (m' + 1) (by omega)
  have hrec_r : ((m' + 1 : ℕ) : ℝ) * ((derangement (m' + 1) : ℝ) + (derangement m' : ℝ)) =
      (derangement (m' + 2) : ℝ) := by
    exact_mod_cast hrec
  rw [hsub1, hsub2, nsmul_eq_mul, show m' + 2 - 1 = m' + 1 by omega]
  calc
    a * (b ^ (m' + 1) * (derangement (m' + 1) : ℝ) +
        ((m' + 1 : ℕ) : ℝ) * (b ^ (m' + 1) * ((derangement (m' + 1) : ℝ) + (derangement m' : ℝ))))
        = a * b ^ (m' + 1) * ((derangement (m' + 1) : ℝ) +
            ((m' + 1 : ℕ) : ℝ) * ((derangement (m' + 1) : ℝ) + (derangement m' : ℝ))) := by ring
    _ = a * b ^ (m' + 1) * ((derangement (m' + 2) : ℝ) + (derangement (m' + 1) : ℝ)) := by
        rw [hrec_r]; ring

/-- Helper: permanent of `(m - 1) × (m - 1)` matrix with col `0` equal to `a`,
rows `0, 1` (cols `≥ 1`) equal to `b`, col `1` (rows `≥ 0`) equal to `b`, and
`(m - 3) × (m - 3)` lower-right block equal to `zeroDiagScalar (m - 3) b`. -/
lemma row0_W_ne_sub_perm {m : ℕ} (hm : 3 ≤ m) (a b : ℝ) :
    (Matrix.of fun r c : Fin (m - 1) =>
        if c.val = 0 then a
        else if r.val ≤ 1 ∨ c.val = 1 then b
        else if r = c then 0 else b).permanent =
      a * b ^ (m - 2) *
        ((derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) + (derangement (m - 3) : ℝ)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  let M : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := Matrix.of fun r c =>
    if c.val = 0 then a else if r.val ≤ 1 ∨ c.val = 1 then b else if r = c then 0 else b
  change M.permanent = _
  rw [permanent_eq_sum_col_cofactor M (0 : Fin (m' + 2))]
  have hcol0 : ∀ r : Fin (m' + 2), M r 0 = a := fun r => by simp [M]
  let p0 : Fin (m' + 2) := 0
  let p1 : Fin (m' + 2) := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1]
  have hc0 : cofactor M p0 0 =
      b ^ (m' + 1) * ((derangement (m' + 1) : ℝ) + (derangement m' : ℝ)) := by
    rw [cofactor_eq_submatrix_permanent]
    have hsub : M.submatrix p0.succAbove (0 : Fin (m' + 2)).succAbove =
        Matrix.of fun s c : Fin (m' + 1) =>
          if s.val = 0 ∧ c.val = 0 then b else zeroDiagScalar (m' + 1) b s c := by
      ext s c
      have hs0 : (0 : Fin (m' + 2)).succAbove c = c.succ := rfl
      have hp0' : p0.succAbove s = s.succ := rfl
      rw [Matrix.submatrix_apply, hs0, hp0']
      simp only [M, Matrix.of_apply, zeroDiagScalar, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hsc_iff : s.succ = c.succ ↔ s = c := Fin.succ_inj
      by_cases hs : s.val = 0 <;> by_cases hc : c.val = 0
      · simp [hs, hc]
      · have hne : s ≠ c := by rw [ne_eq, Fin.ext_iff]; omega
        simp [hs, hc, hne]
      · have hne : s ≠ c := by rw [ne_eq, Fin.ext_iff]; omega
        simp [hs, hc, hne]
      · simp [hs, hc, Fin.succ_inj, show ¬ s.val + 1 ≤ 1 by omega]
    rw [hsub]
    exact zeroDiagScalar_update1_permanent (by omega : 1 ≤ m' + 1) b
  have hc1 : cofactor M p1 0 = cofactor M p0 0 := by
    -- Swap row 0 and row 1; M is invariant under swapping row 0 and row 1
    let π : Equiv.Perm (Fin (m' + 2)) := Equiv.swap p0 p1
    have hinv_row : ∀ r c : Fin (m' + 2), M (π r) c = M r c := by
      intro r c
      simp only [M, Matrix.of_apply]
      by_cases hc0 : c.val = 0
      · simp [hc0]
      · have hr_le : (π r).val ≤ 1 ↔ r.val ≤ 1 := by
          by_cases hr0 : r = p0
          · subst hr0
            change (Equiv.swap p0 p1 p0).val ≤ 1 ↔ p0.val ≤ 1
            rw [Equiv.swap_apply_left]
            simp [p0, p1]
          · by_cases hr1 : r = p1
            · subst hr1
              change (Equiv.swap p0 p1 p1).val ≤ 1 ↔ p1.val ≤ 1
              rw [Equiv.swap_apply_right]
              simp [p0, p1]
            · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1]
        have heq_if : (¬ (r.val ≤ 1 ∨ c.val = 1)) → (π r = c ↔ r = c) := by
          intro hnot
          have hr_gt : 1 < r.val := by omega
          have hne0 : r ≠ p0 := by intro h; subst h; simp [p0] at hr_gt
          have hne1 : r ≠ p1 := by intro h; subst h; simp [p1] at hr_gt
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp only [hc0, ↓reduceIte, hr_le]
        by_cases h1 : r.val ≤ 1 ∨ c.val = 1
        · simp [h1]
        · simp only [if_neg h1, heq_if h1]
    unfold cofactor
    refine (Equiv.sum_comp (Equiv.mulLeft π) (fun σ =>
      if σ 0 = p1 then ∏ k ∈ Finset.univ.erase (0 : Fin (m' + 2)), M (σ k) k else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcond : ((π * σ) 0 = p1) ↔ (σ 0 = p0) := by
      simp only [Equiv.Perm.mul_apply]
      have hπ0 : π p0 = p1 := Equiv.swap_apply_left p0 p1
      exact ⟨fun h => by rw [← hπ0] at h; exact π.injective h, fun h => by rw [h, hπ0]⟩
    by_cases hσ : σ 0 = p0
    · have hml : (Equiv.mulLeft π σ) 0 = p1 := by
        change (π * σ) 0 = p1
        exact hcond.mpr hσ
      rw [if_pos hml, if_pos hσ]
      refine Finset.prod_congr rfl fun k _ => ?_
      change M ((π * σ) k) k = M (σ k) k
      rw [Equiv.Perm.mul_apply, hinv_row]
    · have hσ' : (Equiv.mulLeft π σ) 0 ≠ p1 := by
        change (π * σ) 0 ≠ p1
        exact fun h => hσ (hcond.mp h)
      rw [if_neg hσ', if_neg hσ]
  -- Evaluate cofactor M r 0 for r.val ≥ 2 when m' ≥ 1
  rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
  · -- m = 3 (`m' + 2 = 2`), so Fin 2 has only p0 and p1!
    have hsum2 : (∑ r : Fin 2, M r 0 * cofactor M r 0) =
        M p0 0 * cofactor M p0 0 + M p1 0 * cofactor M p1 0 := by
      rw [Fin.sum_univ_two]; rfl
    rw [hsum2, hcol0 p0, hcol0 p1, hc1, hc0]
    simp only [Nat.reduceSub, derangement_zero, derangement_one, derangement_two,
      Nat.cast_one, Nat.cast_zero, pow_one, zero_add]
    ring
  · obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    let p2 : Fin (m'' + 3) := ⟨2, by omega⟩
    have hc2 : cofactor M p2 0 =
        b ^ (m'' + 2) * ((derangement (m'' + 2) : ℝ) + 2 * (derangement (m'' + 1) : ℝ) +
          (derangement m'' : ℝ)) := by
      rw [cofactor_eq_submatrix_permanent]
      have hsub : M.submatrix p2.succAbove (0 : Fin (m'' + 3)).succAbove =
          Matrix.of fun s c : Fin (m'' + 2) =>
            if (s.val = 0 ∧ c.val = 0) ∨ (s.val = 1 ∧ c.val = 1) then b
            else zeroDiagScalar (m'' + 2) b s c := by
        ext s c
        have hs0 : (0 : Fin (m'' + 3)).succAbove c = c.succ := rfl
        rw [Matrix.submatrix_apply, hs0]
        simp only [M, Matrix.of_apply, zeroDiagScalar, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hle : s.val ≤ 1
        · have hps_lt : s.castSucc < p2 := by simp [p2, Fin.lt_def]; omega
          have hps_le : (p2.succAbove s).val ≤ 1 := by
            rw [Fin.succAbove_of_castSucc_lt p2 s hps_lt]; exact hle
          rw [if_pos (Or.inl hps_le)]
          by_cases h1 : (s.val = 0 ∧ c.val = 0) ∨ (s.val = 1 ∧ c.val = 1)
          · rw [if_pos h1]
          · rw [if_neg h1]
            have hne : s ≠ c := by
              intro heq; subst heq; omega
            rw [if_neg hne]
        · have hps_le_cast : p2 ≤ s.castSucc := by simp [p2, Fin.le_def]; omega
          have hps : p2.succAbove s = s.succ := Fin.succAbove_of_le_castSucc p2 s hps_le_cast
          have hnot_le : ¬ (p2.succAbove s).val ≤ 1 := by
            rw [hps]; simp only [Fin.val_succ]; omega
          have hnot_h1 : ¬ ((s.val = 0 ∧ c.val = 0) ∨ (s.val = 1 ∧ c.val = 1)) := by omega
          rw [if_neg hnot_h1]
          by_cases hc0' : c.val = 0
          · have hne : s ≠ c := by intro heq; subst heq; omega
            rw [if_pos (Or.inr (by omega)), if_neg hne]
          · rw [if_neg (not_or.mpr ⟨hnot_le, by omega⟩)]
            simp [hps, Fin.succ_inj]
      rw [hsub]
      exact zeroDiagScalar_update2_permanent (by omega : 2 ≤ m'' + 2) b
    have hcr : ∀ r ∈ (Finset.univ.erase p0).erase p1, cofactor M r 0 = cofactor M p2 0 := by
      intro r hr
      have hr1 : r ≠ p1 := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hr_gt : 1 < r.val := by
        have h0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
        omega
      let π : Equiv.Perm (Fin (m'' + 3)) := Equiv.swap p2 r
      have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [p2, Fin.ext_iff]) hr0.symm
      have hπ1 : π p1 = p1 := Equiv.swap_apply_of_ne_of_ne (by simp [p1, p2, Fin.ext_iff]) hr1.symm
      have hinv : M.submatrix π π = M := by
        ext x y
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply]
        have hx0 : (π x).val = 0 ↔ x.val = 0 := by
          have h : π x = 0 ↔ x = 0 :=
            ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
          simpa only [Fin.ext_iff, Fin.val_zero] using h
        have hy0 : (π y).val = 0 ↔ y.val = 0 := by
          have h : π y = 0 ↔ y = 0 :=
            ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
          simpa only [Fin.ext_iff, Fin.val_zero] using h
        have hx_le : (π x).val ≤ 1 ↔ x.val ≤ 1 := by
          have hpx0 : π x = 0 ↔ x = 0 :=
            ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
          have hpx1 : π x = p1 ↔ x = p1 :=
            ⟨fun h => π.injective (h.trans hπ1.symm), fun h => by rw [h, hπ1]⟩
          have hlt0 : ∀ z : Fin (m'' + 3), z.val ≤ 1 ↔ z = 0 ∨ z = p1 := fun z => by
            have hp1v : p1.val = 1 := rfl
            rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, hp1v]
            constructor <;> intro <;> omega
          rw [hlt0, hlt0, hpx0, hpx1]
        have hy1 : (π y).val = 1 ↔ y.val = 1 := by
          have hpy1 : π y = p1 ↔ y = p1 :=
            ⟨fun h => π.injective (h.trans hπ1.symm), fun h => by rw [h, hπ1]⟩
          have hp1v : p1.val = 1 := rfl
          rw [Fin.ext_iff, Fin.ext_iff, hp1v] at hpy1
          exact hpy1
        simp [hy0, hx_le, hy1, π.injective.eq_iff]
      unfold cofactor
      refine (Equiv.sum_comp (Equiv.permCongr π) (fun σ =>
        if σ 0 = r then ∏ k ∈ Finset.univ.erase (0 : Fin (m'' + 3)), M (σ k) k else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hπr : π.symm r = p2 := by
        apply π.injective; rw [Equiv.apply_symm_apply]; exact (Equiv.swap_apply_left p2 r).symm
      have hπp2 : π p2 = r := Equiv.swap_apply_left p2 r
      have hπ0' : π.symm 0 = 0 := by apply π.injective; rw [Equiv.apply_symm_apply, hπ0]
      have hcond : (Equiv.permCongr π σ 0 = r) ↔ (σ 0 = p2) := by
        simp only [Equiv.permCongr_apply, hπ0']
        exact ⟨fun h => by rw [← hπr, ← h, Equiv.symm_apply_apply], fun h => by rw [h, hπp2]⟩
      by_cases hσ : σ 0 = p2
      · rw [if_pos (hcond.mpr hσ), if_pos hσ]
        refine Finset.prod_bij (fun k _ => π.symm k)
          (fun k hk => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
            exact fun h => hk (π.symm.injective (h.trans hπ0'.symm)))
          (fun k₁ _ k₂ _ h => π.symm.injective h)
          (fun l hl => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
            exact ⟨π l, Finset.mem_erase.mpr ⟨fun h => hl (π.injective (h.trans hπ0.symm)),
              Finset.mem_univ _⟩, Equiv.symm_apply_apply π l⟩)
          (fun k _ => by
            have := congrArg (fun N : Matrix (Fin (m'' + 3)) (Fin (m'' + 3)) ℝ =>
              N (σ (π.symm k)) (π.symm k)) hinv
            simpa [Matrix.submatrix_apply, Equiv.permCongr_apply] using this)
      · rw [if_neg (fun h => hσ (hcond.mp h)), if_neg hσ]
    have hsplit : (∑ r : Fin (m'' + 3), M r 0 * cofactor M r 0) =
        a * (cofactor M p0 0 + cofactor M p1 0 +
          ∑ r ∈ (Finset.univ.erase p0).erase p1, cofactor M r 0) := by
      simp_rw [hcol0, ← Finset.mul_sum]
      congr 1
      have hp1_mem : p1 ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), ← Finset.add_sum_erase _ _ hp1_mem]
      ring
    rw [hsplit, Finset.sum_congr rfl hcr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
      hc1, hc0, hc2]
    have hm_sub1 : m'' + 1 + 3 - 1 = m'' + 3 := rfl
    have hm_sub2 : m'' + 1 + 3 - 2 = m'' + 2 := rfl
    have hm_sub3 : m'' + 1 + 3 - 3 = m'' + 1 := rfl
    rw [hm_sub1, hm_sub2, hm_sub3]
    have hrec1 : ((m'' + 2 : ℕ) : ℝ) * ((derangement (m'' + 2) : ℝ) + (derangement (m'' + 1) : ℝ)) =
        (derangement (m'' + 3) : ℝ) := by
      exact_mod_cast derangement_add_prev (m'' + 2) (by omega)
    have hrec2 : ((m'' + 1 : ℕ) : ℝ) * ((derangement (m'' + 1) : ℝ) + (derangement m'' : ℝ)) =
        (derangement (m'' + 2) : ℝ) := by
      exact_mod_cast derangement_add_prev (m'' + 1) (by omega)
    have hcard : (m'' + 3 - 1 - 1 : ℕ) = m'' + 1 := rfl
    rw [hcard]
    calc
      a * (b ^ (m'' + 2) * ((derangement (m'' + 2) : ℝ) + (derangement (m'' + 1) : ℝ)) +
          b ^ (m'' + 2) * ((derangement (m'' + 2) : ℝ) + (derangement (m'' + 1) : ℝ)) +
          ((m'' + 1 : ℕ) : ℝ) * (b ^ (m'' + 2) * ((derangement (m'' + 2) : ℝ) +
            2 * (derangement (m'' + 1) : ℝ) + (derangement m'' : ℝ))))
          = a * b ^ (m'' + 2) *
              (((m'' + 2 : ℕ) : ℝ) * ((derangement (m'' + 2) : ℝ) + (derangement (m'' + 1) : ℝ)) +
                ((m'' + 1 : ℕ) : ℝ) * ((derangement (m'' + 1) : ℝ) + (derangement m'' : ℝ)) +
                (derangement (m'' + 2) : ℝ) + (derangement (m'' + 1) : ℝ)) := by
              push_cast; ring
      _ = a * b ^ (m'' + 2) *
            ((derangement (m'' + 3) : ℝ) + 2 * (derangement (m'' + 2) : ℝ) +
              (derangement (m'' + 1) : ℝ)) := by
          rw [hrec1, hrec2]; ring

/-- Row-0 × W minor (`N₁` and `N₂` cases):
`cofactor2 (XStar (m + 1)) 0 k.succ j.succ l.succ` for `j ≠ l`. -/
lemma cofactor2_XStar_row0_W {m : ℕ} (hm : 3 ≤ m) {k j l : Fin m} (hjl : j ≠ l) :
    cofactor2 (XStar (m + 1)) 0 k.succ j.succ l.succ =
      aStar (m + 1) * (bStar (m + 1)) ^ (m - 2) *
        if k = j ∨ k = l then (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)
        else (derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) +
          (derangement (m - 3) : ℝ) := by
  by_cases hkj : k = j
  · subst hkj
    rw [if_pos (Or.inl rfl)]
    obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_fix0_2 (by omega : 2 ≤ m) hjl
    have hperm_eq := cofactor2_XStar_perm_invariant π hπ0 0 ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    rw [hπ0, hπ1, hπ2] at hperm_eq
    rw [hperm_eq]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
    let p2 : Fin (m' + 3 + 1) := ⟨2, by omega⟩
    have hp1v : p1.val = 1 := rfl
    have hp2v : p2.val = 2 := rfl
    let eR : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ 0 ∧ r ≠ p1 } :=
      { toFun := fun a => ⟨⟨a.val + 2, by omega⟩,
          by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, Fin.val_zero] at hv; omega,
          by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp1v] at hv; omega⟩
        invFun := fun r => ⟨r.1.val - 2, by
          have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
          have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
          have hlt := r.1.isLt; omega⟩
        left_inv := fun a => Fin.ext (by simp)
        right_inv := fun r => Subtype.ext (Fin.ext (by
          have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
          have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
          simp; omega)) }
    let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p1 ∧ c ≠ p2 } :=
      { toFun := fun b =>
          if hb : b.val = 0 then ⟨0,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, hp1v] at hv; omega,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, hp2v] at hv; omega⟩
          else ⟨⟨b.val + 2, by omega⟩,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp1v] at hv; omega,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp2v] at hv; omega⟩
        invFun := fun c =>
          if hc : c.1.val = 0 then ⟨0, by omega⟩
          else ⟨c.1.val - 2, by
            have hc1 : c.1.val ≠ 1 := fun h => c.2.1 (Fin.ext h)
            have hc2 : c.1.val ≠ 2 := fun h => c.2.2 (Fin.ext h)
            have hlt := c.1.isLt; omega⟩
        left_inv := fun b => Fin.ext (by by_cases hb : b.val = 0 <;> simp [hb])
        right_inv := fun c => Subtype.ext (Fin.ext (by
          by_cases hc : c.1.val = 0
          · simp [hc]
          · have hc1 : c.1.val ≠ 1 := fun h => c.2.1 (Fin.ext h)
            have hc2 : c.1.val ≠ 2 := fun h => c.2.2 (Fin.ext h)
            simp [hc, show c.1.val - 2 ≠ 0 by omega]; omega)) }
    rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
      (by simp only [ne_eq, p1, Fin.ext_iff]; norm_num)
      (by simp only [ne_eq, p1, p2, Fin.ext_iff]; norm_num) eR eC]
    have hsub : (Matrix.of fun r c : Fin (m' + 2) => XStar (m' + 3 + 1) (eR r).1 (eC c).1) =
        Matrix.of fun r c : Fin (m' + 2) =>
          if c.val = 0 then aStar (m' + 3 + 1)
          else if r.val = 0 then bStar (m' + 3 + 1)
          else if r = c then 0 else bStar (m' + 3 + 1) := by
      ext r c
      simp only [Matrix.of_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
        aLine_tStar (by omega : 4 ≤ m' + 3 + 1), bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
      have hC_val : ∀ y : Fin (m' + 2), (eC y).1.val = if y.val = 0 then 0 else y.val + 2 := fun y => by
        by_cases hy : y.val = 0
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hy]; simp [hy]
        · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy]; simp [hy]
      have hR_val : ∀ x : Fin (m' + 2), (eR x).1.val = x.val + 2 := fun _ => rfl
      have hr0 : (eR r).1 ≠ 0 := (eR r).2.1
      by_cases hc0 : c.val = 0
      · have hec0 : (eC c).1 = 0 := by rw [Fin.ext_iff, hC_val, Fin.val_zero]; simp [hc0]
        simp [hr0, hc0, hec0]
      · have hec0 : (eC c).1 ≠ 0 := by
          rw [ne_eq, Fin.ext_iff, hC_val, Fin.val_zero]; simp [hc0]
        by_cases hr0' : r.val = 0
        · have hne : (eR r).1 ≠ (eC c).1 := by
            rw [ne_eq, Fin.ext_iff, hR_val, hC_val]; simp [hr0', hc0]
          simp [hr0, hc0, hec0, hr0', hne]
        · have heq : (eR r).1 = (eC c).1 ↔ r = c := by
            rw [Fin.ext_iff, Fin.ext_iff, hR_val, hC_val]; simp [hc0]
          simp [hr0, hc0, hec0, hr0', heq]
    have hperm_sub : (Matrix.of fun r c : Fin (m' + 2) => XStar (m' + 3 + 1) (eR r).1 (eC c).1).permanent =
        aStar (m' + 3 + 1) * bStar (m' + 3 + 1) ^ (m' + 3 - 2) *
          ((derangement (m' + 3 - 1) : ℝ) + (derangement (m' + 3 - 2) : ℝ)) := by
      rw [hsub]
      exact row0_W_eq_sub_perm hm (aStar (m' + 3 + 1)) (bStar (m' + 3 + 1))
    exact hperm_sub
  · by_cases hkl : k = l
    · subst hkl
      rw [if_pos (Or.inr rfl)]
      obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_fix0_2 (by omega : 2 ≤ m) hjl
      have hperm_eq := cofactor2_XStar_perm_invariant π hπ0 0 ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      rw [hπ0, hπ1, hπ2] at hperm_eq
      rw [hperm_eq]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
      let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
      let p2 : Fin (m' + 3 + 1) := ⟨2, by omega⟩
      have hp1v : p1.val = 1 := rfl
      have hp2v : p2.val = 2 := rfl
      let eR : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ 0 ∧ r ≠ p2 } :=
        { toFun := fun a =>
            if ha : a.val = 0 then ⟨p1,
              by intro h; have hv := congrArg Fin.val h; rw [hp1v, Fin.val_zero] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [hp1v, hp2v] at hv; omega⟩
            else ⟨⟨a.val + 2, by omega⟩,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, Fin.val_zero] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp2v] at hv; omega⟩
          invFun := fun r =>
            if hr : r.1.val = 1 then ⟨0, by omega⟩
            else ⟨r.1.val - 2, by
              have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
              have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
              have hlt := r.1.isLt; omega⟩
          left_inv := fun a => Fin.ext (by
            by_cases ha : a.val = 0
            · simp [ha, p1]
            · simp [ha, show a.val + 2 ≠ 1 by omega])
          right_inv := fun r => Subtype.ext (Fin.ext (by
            by_cases hr : r.1.val = 1
            · simp [hr, p1]
            · have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
              have hr2 : r.1.val ≠ 2 := fun h => r.2.2 (Fin.ext h)
              simp [hr, show r.1.val - 2 ≠ 0 by omega]; omega)) }
      let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p1 ∧ c ≠ p2 } :=
        { toFun := fun b =>
            if hb : b.val = 0 then ⟨0,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, hp1v] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, hp2v] at hv; omega⟩
            else ⟨⟨b.val + 2, by omega⟩,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp1v] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp2v] at hv; omega⟩
          invFun := fun c =>
            if hc : c.1.val = 0 then ⟨0, by omega⟩
            else ⟨c.1.val - 2, by
              have hc1 : c.1.val ≠ 1 := fun h => c.2.1 (Fin.ext h)
              have hc2 : c.1.val ≠ 2 := fun h => c.2.2 (Fin.ext h)
              have hlt := c.1.isLt; omega⟩
          left_inv := fun b => Fin.ext (by by_cases hb : b.val = 0 <;> simp [hb])
          right_inv := fun c => Subtype.ext (Fin.ext (by
            by_cases hc : c.1.val = 0
            · simp [hc]
            · have hc1 : c.1.val ≠ 1 := fun h => c.2.1 (Fin.ext h)
              have hc2 : c.1.val ≠ 2 := fun h => c.2.2 (Fin.ext h)
              simp [hc, show c.1.val - 2 ≠ 0 by omega]; omega)) }
      rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
        (by simp only [ne_eq, p2, Fin.ext_iff]; norm_num)
        (by simp only [ne_eq, p1, p2, Fin.ext_iff]; norm_num) eR eC]
      have hsub : (Matrix.of fun r c : Fin (m' + 2) => XStar (m' + 3 + 1) (eR r).1 (eC c).1) =
          Matrix.of fun r c : Fin (m' + 2) =>
            if c.val = 0 then aStar (m' + 3 + 1)
            else if r.val = 0 then bStar (m' + 3 + 1)
            else if r = c then 0 else bStar (m' + 3 + 1) := by
        ext r c
        simp only [Matrix.of_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
          aLine_tStar (by omega : 4 ≤ m' + 3 + 1), bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
        have hR_val : ∀ x : Fin (m' + 2), (eR x).1.val = if x.val = 0 then 1 else x.val + 2 := fun x => by
          by_cases hx : x.val = 0
          · simp only [eR, Equiv.coe_fn_mk]; rw [dif_pos hx]; simp [hx, p1]
          · simp only [eR, Equiv.coe_fn_mk]; rw [dif_neg hx]; simp [hx]
        have hC_val : ∀ y : Fin (m' + 2), (eC y).1.val = if y.val = 0 then 0 else y.val + 2 := fun y => by
          by_cases hy : y.val = 0
          · simp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hy]; simp [hy]
          · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy]; simp [hy]
        have hr0 : (eR r).1 ≠ 0 := (eR r).2.1
        by_cases hc0 : c.val = 0
        · have hec0 : (eC c).1 = 0 := by rw [Fin.ext_iff, hC_val, Fin.val_zero]; simp [hc0]
          simp [hr0, hc0, hec0]
        · have hec0 : (eC c).1 ≠ 0 := by
            rw [ne_eq, Fin.ext_iff, hC_val, Fin.val_zero]; simp [hc0]
          by_cases hr0' : r.val = 0
          · have hne : (eR r).1 ≠ (eC c).1 := by
              rw [ne_eq, Fin.ext_iff, hR_val, hC_val]; simp [hr0', hc0]
            simp [hr0, hc0, hec0, hr0', hne]
          · have heq : (eR r).1 = (eC c).1 ↔ r = c := by
              rw [Fin.ext_iff, Fin.ext_iff, hR_val, hC_val]; simp [hr0', hc0]
            simp [hr0, hc0, hec0, hr0', heq]
      have hperm_sub : (Matrix.of fun r c : Fin (m' + 2) => XStar (m' + 3 + 1) (eR r).1 (eC c).1).permanent =
          aStar (m' + 3 + 1) * bStar (m' + 3 + 1) ^ (m' + 3 - 2) *
            ((derangement (m' + 3 - 1) : ℝ) + (derangement (m' + 3 - 2) : ℝ)) := by
        rw [hsub]
        exact row0_W_eq_sub_perm hm (aStar (m' + 3 + 1)) (bStar (m' + 3 + 1))
      exact hperm_sub
    · rw [if_neg (by push Not; exact ⟨hkj, hkl⟩)]
      obtain ⟨π, hπ0, hπ1, hπ2, hπ3⟩ := exists_perm_fix0_3 hm hkj hkl hjl
      have hperm_eq := cofactor2_XStar_perm_invariant π hπ0 0 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      rw [hπ0, hπ1, hπ2, hπ3] at hperm_eq
      rw [hperm_eq]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
      let p1 : Fin (m' + 3 + 1) := ⟨1, by omega⟩
      let p2 : Fin (m' + 3 + 1) := ⟨2, by omega⟩
      let p3 : Fin (m' + 3 + 1) := ⟨3, by omega⟩
      have hp1v : p1.val = 1 := rfl
      have hp2v : p2.val = 2 := rfl
      have hp3v : p3.val = 3 := rfl
      let eR : Fin (m' + 2) ≃ { r : Fin (m' + 3 + 1) // r ≠ 0 ∧ r ≠ p1 } :=
        { toFun := fun a => ⟨⟨a.val + 2, by omega⟩,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, Fin.val_zero] at hv; omega,
            by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp1v] at hv; omega⟩
          invFun := fun r => ⟨r.1.val - 2, by
            have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
            have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
            have hlt := r.1.isLt; omega⟩
          left_inv := fun a => Fin.ext (by simp)
          right_inv := fun r => Subtype.ext (Fin.ext (by
            have hr0 : r.1.val ≠ 0 := fun h => r.2.1 (Fin.ext h)
            have hr1 : r.1.val ≠ 1 := fun h => r.2.2 (Fin.ext h)
            simp; omega)) }
      let eC : Fin (m' + 2) ≃ { c : Fin (m' + 3 + 1) // c ≠ p2 ∧ c ≠ p3 } :=
        { toFun := fun b =>
            if hb0 : b.val = 0 then ⟨0,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, hp2v] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, hp3v] at hv; omega⟩
            else if hb1 : b.val = 1 then ⟨p1,
              by intro h; have hv := congrArg Fin.val h; rw [hp1v, hp2v] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [hp1v, hp3v] at hv; omega⟩
            else ⟨⟨b.val + 2, by omega⟩,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp2v] at hv; omega,
              by intro h; have hv := congrArg Fin.val h; rw [Fin.val_mk, hp3v] at hv; omega⟩
          invFun := fun c =>
            if hc0 : c.1.val = 0 then ⟨0, by omega⟩
            else if hc1 : c.1.val = 1 then ⟨1, by omega⟩
            else ⟨c.1.val - 2, by
              have hc2 : c.1.val ≠ 2 := fun h => c.2.1 (Fin.ext h)
              have hc3 : c.1.val ≠ 3 := fun h => c.2.2 (Fin.ext h)
              have hlt := c.1.isLt; omega⟩
          left_inv := fun b => Fin.ext (by
            by_cases hb0 : b.val = 0
            · simp [hb0]
            · by_cases hb1 : b.val = 1
              · simp [hb1, p1]
              · simp [hb0, hb1, show b.val + 2 ≠ 1 by omega])
          right_inv := fun c => Subtype.ext (Fin.ext (by
            by_cases hc0 : c.1.val = 0
            · simp [hc0]
            · by_cases hc1 : c.1.val = 1
              · simp [hc1, p1]
              · have hc2 : c.1.val ≠ 2 := fun h => c.2.1 (Fin.ext h)
                have hc3 : c.1.val ≠ 3 := fun h => c.2.2 (Fin.ext h)
                simp [hc0, hc1, show c.1.val - 2 ≠ 0 by omega, show c.1.val - 2 ≠ 1 by omega]; omega)) }
      rw [cofactor2_eq_submatrix_permanent (by omega) (XStar (m' + 3 + 1))
        (by simp only [ne_eq, p1, Fin.ext_iff]; norm_num)
        (by simp only [ne_eq, p2, p3, Fin.ext_iff]; norm_num) eR eC]
      have hsub : (Matrix.of fun r c : Fin (m' + 2) => XStar (m' + 3 + 1) (eR r).1 (eC c).1) =
          Matrix.of fun r c : Fin (m' + 2) =>
            if c.val = 0 then aStar (m' + 3 + 1)
            else if r.val ≤ 1 ∨ c.val = 1 then bStar (m' + 3 + 1)
            else if r = c then 0 else bStar (m' + 3 + 1) := by
        ext r c
        simp only [Matrix.of_apply, XStar, brualdiLine_eq_brualdiParam, brualdiParam,
          aLine_tStar (by omega : 4 ≤ m' + 3 + 1), bLine_tStar (by omega : 4 ≤ m' + 3 + 1)]
        have hR_val : ∀ x : Fin (m' + 2), (eR x).1.val = x.val + 2 := fun _ => rfl
        have hC_val : ∀ y : Fin (m' + 2), (eC y).1.val =
            if y.val = 0 then 0 else if y.val = 1 then 1 else y.val + 2 := fun y => by
          by_cases hy0 : y.val = 0
          · simp only [eC, Equiv.coe_fn_mk]; rw [dif_pos hy0]; simp [hy0]
          · by_cases hy1 : y.val = 1
            · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_pos hy1]; simp [hy1, p1]
            · simp only [eC, Equiv.coe_fn_mk]; rw [dif_neg hy0, dif_neg hy1]; simp [hy0, hy1]
        have hr0 : (eR r).1 ≠ 0 := (eR r).2.1
        by_cases hc0 : c.val = 0
        · have hec0 : (eC c).1 = 0 := by rw [Fin.ext_iff, hC_val, Fin.val_zero]; simp [hc0]
          simp [hr0, hc0, hec0]
        · have hec0 : (eC c).1 ≠ 0 := by
            rw [ne_eq, Fin.ext_iff, hC_val, Fin.val_zero]
            by_cases hc1 : c.val = 1
            · simp [hc1]
            · simp [hc0, hc1]
          by_cases hrc : r.val ≤ 1 ∨ c.val = 1
          · have hne : (eR r).1 ≠ (eC c).1 := by
              rw [ne_eq, Fin.ext_iff, hR_val, hC_val]
              rcases hrc with hr1 | hc1
              · by_cases hc1 : c.val = 1
                · simp [hc1]
                · simp [hc0, hc1]; omega
              · simp [hc1]
            simp [hr0, hc0, hec0, hrc, hne]
          · push Not at hrc
            have heq : (eR r).1 = (eC c).1 ↔ r = c := by
              rw [Fin.ext_iff, Fin.ext_iff, hR_val, hC_val, if_neg hc0, if_neg hrc.2]
              constructor <;> intro <;> omega
            simp [hr0, hc0, hec0, show ¬(r.val ≤ 1 ∨ c.val = 1) by omega, heq]
      have hperm_sub : (Matrix.of fun r c : Fin (m' + 2) => XStar (m' + 3 + 1) (eR r).1 (eC c).1).permanent =
          aStar (m' + 3 + 1) * bStar (m' + 3 + 1) ^ (m' + 3 - 2) *
            ((derangement (m' + 3 - 1) : ℝ) + 2 * (derangement (m' + 3 - 2) : ℝ) +
              (derangement (m' + 3 - 3) : ℝ)) := by
        rw [hsub]
        exact row0_W_ne_sub_perm hm (aStar (m' + 3 + 1)) (bStar (m' + 3 + 1))
      exact hperm_sub

/-! ## 3. `S_{n-1} × ℤ_2` Isotypic Decomposition & Strict Positivity (`4 ≤ n`) -/

/-- Frobenius inner product of two `n × n` matrices. -/
def frobInner {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, U i j * V i j

/-- Frobenius norm squared `‖V‖_F^2`. -/
def frobNormSq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner V V

lemma frobNormSq_eq_sum_sq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq V = ∑ i : Fin n, ∑ j : Fin n, V i j ^ 2 := by
  unfold frobNormSq frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (V i j)).symm

private lemma frobNormSq_nonneg {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq V := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq_eq_zero_iff {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq V = 0 ↔ V = 0 := by
  rw [frobNormSq_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, V i j' ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hj : V i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp

lemma frobInner_symm {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    frobInner U V = frobInner V U := by
  unfold frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma frobInner_add_left {n : ℕ} (U₁ U₂ V : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (U₁ + U₂) V = frobInner U₁ V + frobInner U₂ V := by
  unfold frobInner
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right {n : ℕ} (U V₁ V₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobInner U (V₁ + V₂) = frobInner U V₁ + frobInner U V₂ := by
  rw [frobInner_symm, frobInner_add_left, frobInner_symm V₁ U, frobInner_symm V₂ U]

lemma frobInner_smul_left {n : ℕ} (c : ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • U) V = c * frobInner U V := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma frobInner_smul_right {n : ℕ} (c : ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    frobInner U (c • V) = c * frobInner U V := by
  rw [frobInner_symm, frobInner_smul_left, frobInner_symm]

lemma frobInner_neg_right {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    frobInner U (-V) = -frobInner U V := by
  unfold frobInner
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma frobInner_transpose {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    frobInner Uᵀ Vᵀ = frobInner U V := by
  unfold frobInner
  rw [Finset.sum_comm]
  rfl

lemma frobInner_sym_skew {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = -V) : frobInner U V = 0 := by
  have h : frobInner U V = -frobInner U V := by
    calc frobInner U V = frobInner Uᵀ Vᵀ := (frobInner_transpose U V).symm
      _ = frobInner U (-V) := by rw [hU, hV]
      _ = -frobInner U V := frobInner_neg_right U V
  linarith

lemma hessianBilin_XStar_sym_skew {m : ℕ} {U V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = -V) : hessianBilin (XStar (m + 1)) U V = 0 := by
  have hsym : (XStar (m + 1))ᵀ = XStar (m + 1) := brualdiLine_transpose (m + 1) (tStar (m + 1))
  have h : hessianBilin (XStar (m + 1)) U V = -hessianBilin (XStar (m + 1)) U V := by
    calc hessianBilin (XStar (m + 1)) U V
        = hessianBilin (XStar (m + 1))ᵀ Uᵀ Vᵀ := (hessianBilin_transpose _ U V).symm
      _ = hessianBilin (XStar (m + 1)) U (-V) := by rw [hsym, hU, hV]
      _ = -hessianBilin (XStar (m + 1)) U V := hessianBilin_neg_right _ U V
  linarith

/-- `(m + 1) × (m + 1)` matrix built from corner `v00`, row-0 tail `r`, col-0 tail `c`, and
`m × m` lower-right block `W`. -/
def blockMat {m : ℕ} (v00 : ℝ) (r c : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases v00 r) (fun i => Fin.cases (c i) (fun j => W i j)))

@[simp] lemma blockMat_zero_zero {m : ℕ} (v00 : ℝ) (r c : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) : blockMat v00 r c W 0 0 = v00 := rfl

@[simp] lemma blockMat_zero_succ {m : ℕ} (v00 : ℝ) (r c : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : blockMat v00 r c W 0 j.succ = r j := rfl

@[simp] lemma blockMat_succ_zero {m : ℕ} (v00 : ℝ) (r c : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : blockMat v00 r c W i.succ 0 = c i := rfl

@[simp] lemma blockMat_succ_succ {m : ℕ} (v00 : ℝ) (r c : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    blockMat v00 r c W i.succ j.succ = W i j := rfl

lemma blockMat_transpose {m : ℕ} (v00 : ℝ) (r c : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ) :
    (blockMat v00 r c W)ᵀ = blockMat v00 c r Wᵀ := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  | succ i =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl

lemma frobInner_blockMat_left {m : ℕ} (v₁ : ℝ) (r₁ c₁ : Fin m → ℝ)
    (W₁ : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    frobInner (blockMat v₁ r₁ c₁ W₁) V =
      v₁ * V 0 0 + (∑ j : Fin m, r₁ j * V 0 j.succ) + (∑ i : Fin m, c₁ i * V i.succ 0) +
        ∑ i : Fin m, ∑ j : Fin m, W₁ i j * V i.succ j.succ := by
  unfold frobInner
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, blockMat_zero_zero, blockMat_zero_succ,
    blockMat_succ_zero, blockMat_succ_succ, Finset.sum_add_distrib]
  ring

lemma hessianBilin_eq_full_sum_cofactor2 {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) :
    hessianBilin A U V =
      ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n,
        U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := by
  rw [hessianBilin_eq_sum_cofactor2]
  have hz_i : ∀ j₁ j₂ i₁ : Fin n,
      (∑ i₂ ∈ Finset.univ.erase i₁, U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂) =
        ∑ i₂ : Fin n, U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := fun j₁ j₂ i₁ => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have h0 : U i₁ j₁ * V i₁ j₂ * cofactor2 A i₁ i₁ j₁ j₂ = 0 := by simp [cofactor2]
    rw [h0, zero_add]
  have hz_j : ∀ j₁ : Fin n,
      (∑ j₂ ∈ Finset.univ.erase j₁, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂) =
        ∑ j₂ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := fun j₁ => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
    have h0 : ∑ i₁ : Fin n, ∑ i₂ : Fin n, U i₁ j₁ * V i₂ j₁ * cofactor2 A i₁ i₂ j₁ j₁ = 0 :=
      Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => by simp [cofactor2]
    rw [h0, zero_add]
  simp_rw [hz_i, hz_j]
  -- Swap j₁ with i₁ and j₂ with i₂
  calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂
      = ∑ j₁ : Fin n, ∑ i₁ : Fin n, ∑ j₂ : Fin n, ∑ i₂ : Fin n,
          U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    _ = ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₂ : Fin n,
          U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := Finset.sum_comm
    _ = ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n,
          U i₁ j₁ * V i₂ j₂ * cofactor2 A i₁ i₂ j₁ j₂ := by
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm

lemma frobInner_blockMat {m : ℕ} (v₁ v₂ : ℝ) (r₁ r₂ c₁ c₂ : Fin m → ℝ)
    (W₁ W₂ : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (blockMat v₁ r₁ c₁ W₁) (blockMat v₂ r₂ c₂ W₂) =
      v₁ * v₂ + (∑ j : Fin m, r₁ j * r₂ j) + (∑ i : Fin m, c₁ i * c₂ i) +
        ∑ i : Fin m, ∑ j : Fin m, W₁ i j * W₂ i j := by
  unfold frobInner
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, blockMat_zero_zero, blockMat_zero_succ,
    blockMat_succ_zero, blockMat_succ_succ, Finset.sum_add_distrib]
  ring

/-- Generator `V₁` of the 1D `S_m`-trivial irrep (`X(t* + h) = X*(m+1) + h • V₁ m`). -/
noncomputable def V1 (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  blockMat 1 (fun _ => -1 / (m : ℝ)) (fun _ => -1 / (m : ℝ))
    (Matrix.of fun i j => if i = j then 0 else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))

lemma V1_transpose (m : ℕ) : (V1 m)ᵀ = V1 m := by
  unfold V1
  rw [blockMat_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]

/-- Parameterized `std` block `VStdParam α β p q u`. -/
def VStdParam {m : ℕ} (α β p q : ℝ) (u : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  blockMat 0 (fun j => α * u j) (fun i => β * u i)
    (Matrix.of fun i j => if i = j then 0 else p * u i + q * u j)

/-- `std^+` irrep element for `u : Fin m → ℝ` (`∑ u = 0`). -/
def VStdPos {m : ℕ} (u : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  VStdParam (-((m : ℝ) - 2)) (-((m : ℝ) - 2)) 1 1 u

/-- `std^-` irrep element for `u : Fin m → ℝ` (`∑ u = 0`). -/
def VStdNeg {m : ℕ} (u : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  VStdParam (m : ℝ) (-(m : ℝ)) 1 (-1) u

/-- Pure lower-right block `VWOnly W`. -/
def VWOnly {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  blockMat 0 0 0 W

/-- Zero diagonal, zero row sums, and zero column sums on `Fin m`. -/
def IsZeroRowColDiag {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i : Fin m, W i i = 0) ∧
  (∀ i : Fin m, ∑ j : Fin m, W i j = 0) ∧
  (∀ j : Fin m, ∑ i : Fin m, W i j = 0)

lemma VStdPos_transpose {m : ℕ} (u : Fin m → ℝ) : (VStdPos u)ᵀ = VStdPos u := by
  unfold VStdPos VStdParam
  rw [blockMat_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  split_ifs <;> ring

lemma VStdNeg_transpose {m : ℕ} (u : Fin m → ℝ) : (VStdNeg u)ᵀ = -VStdNeg u := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [VStdNeg, VStdParam]
    | succ j => simp [VStdNeg, VStdParam]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [VStdNeg, VStdParam]
    | succ j =>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, VStdNeg, VStdParam,
        blockMat_succ_succ, Matrix.of_apply, eq_comm]
      split_ifs <;> ring

lemma VWOnly_transpose {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (VWOnly W)ᵀ = VWOnly Wᵀ := by
  unfold VWOnly
  rw [blockMat_transpose]

lemma VWOnly_neg {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    VWOnly (-W) = -VWOnly W := by
  ext i j
  induction i using Fin.cases with
  | zero => induction j using Fin.cases <;> simp [VWOnly]
  | succ i => induction j using Fin.cases <;> simp [VWOnly]

lemma sym0_eq_zero_of_three {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Wᵀ = W) (hW : IsZeroRowColDiag W) : W = 0 := by
  have hdiag := hW.1
  have hrow := hW.2.1
  have h01 : W 0 1 = W 1 0 := by simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hsym
  have h02 : W 0 2 = W 2 0 := by simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) hsym
  have h12 : W 1 2 = W 2 1 := by simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) hsym
  have r0 : W 0 0 + W 0 1 + W 0 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hrow 0
  have r1 : W 1 0 + W 1 1 + W 1 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hrow 1
  have r2 : W 2 0 + W 2 1 + W 2 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hrow 2
  have d0 := hdiag 0
  have d1 := hdiag 1
  have d2 := hdiag 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Explicit `5`-irrep orthogonal decomposition of any tangent vector `V ∈ TangentBrualdi (m + 1)`. -/
lemma tangent_decomp {m : ℕ} (hm : 3 ≤ m) {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hV : TangentBrualdi (m + 1) V) :
    ∃ (v00 : ℝ) (uPos uNeg : Fin m → ℝ) (Wsym Wskew : Matrix (Fin m) (Fin m) ℝ),
      (∑ i : Fin m, uPos i = 0) ∧
      (∑ i : Fin m, uNeg i = 0) ∧
      IsZeroRowColDiag Wsym ∧ Wsymᵀ = Wsym ∧
      IsZeroRowColDiag Wskew ∧ Wskewᵀ = -Wskew ∧
      V = v00 • V1 m + VStdPos uPos + VStdNeg uNeg + VWOnly Wsym + VWOnly Wskew := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
  have hm2_ne : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let v00 : ℝ := V 0 0
  let r' : Fin m → ℝ := fun j => V 0 j.succ + v00 / (m : ℝ)
  let c' : Fin m → ℝ := fun i => V i.succ 0 + v00 / (m : ℝ)
  let uPos : Fin m → ℝ := fun i => -(r' i + c' i) / (2 * ((m : ℝ) - 2))
  let uNeg : Fin m → ℝ := fun i => (r' i - c' i) / (2 * (m : ℝ))
  let Wrem : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    V i.succ j.succ -
      (if i = j then 0
       else v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j))
  let Wsym : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (Wrem + Wremᵀ)
  let Wskew : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (Wrem - Wremᵀ)
  have hr_sum : ∑ j : Fin m, r' j = 0 := by
    have h0 := hV.1 0
    rw [Fin.sum_univ_succ] at h0
    have hr' : ∑ j : Fin m, r' j = (∑ j : Fin m, V 0 j.succ) + ∑ _j : Fin m, (v00 / (m : ℝ)) :=
      Finset.sum_add_distrib
    rw [hr', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_mul : (m : ℝ) * (v00 / (m : ℝ)) = v00 := mul_div_cancel₀ v00 hm_ne
    rw [hm_mul]
    linarith
  have hc_sum : ∑ i : Fin m, c' i = 0 := by
    have h0 := hV.2.1 0
    rw [Fin.sum_univ_succ] at h0
    have hc' : ∑ i : Fin m, c' i = (∑ i : Fin m, V i.succ 0) + ∑ _i : Fin m, (v00 / (m : ℝ)) :=
      Finset.sum_add_distrib
    rw [hc', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_mul : (m : ℝ) * (v00 / (m : ℝ)) = v00 := mul_div_cancel₀ v00 hm_ne
    rw [hm_mul]
    linarith
  have huPos_sum : ∑ i : Fin m, uPos i = 0 := by
    simp only [uPos, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, hr_sum, hc_sum, add_zero, neg_zero, zero_mul]
  have huNeg_sum : ∑ i : Fin m, uNeg i = 0 := by
    simp only [uNeg, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hr_sum, hc_sum, sub_zero, zero_mul]
  have hW_diag : ∀ i : Fin m, Wrem i i = 0 := fun i => by
    have hdiag := hV.2.2 i.succ (by simp)
    simp [Wrem, hdiag]
  have hW_row : ∀ i : Fin m, ∑ j : Fin m, Wrem i j = 0 := fun i => by
    have hri := hV.1 i.succ
    rw [Fin.sum_univ_succ] at hri
    have hVsum : ∑ j : Fin m, V i.succ j.succ = v00 / (m : ℝ) - c' i := by
      simp only [c']; linarith
    have hsum_ite : ∑ j : Fin m, (if i = j then (0 : ℝ) else
          v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j)) =
        ∑ j ∈ Finset.univ.erase i,
          (v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Finset.mem_erase.mp hj).1.symm]
    have hcard : ((Finset.univ.erase i : Finset (Fin m)).card : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have huPos_er : ∑ j ∈ Finset.univ.erase i, uPos j = -uPos i := by
      have := Finset.add_sum_erase Finset.univ uPos (Finset.mem_univ i)
      linarith [huPos_sum]
    have huNeg_er : ∑ j ∈ Finset.univ.erase i, uNeg j = -uNeg i := by
      have := Finset.add_sum_erase Finset.univ uNeg (Finset.mem_univ i)
      linarith [huNeg_sum]
    have hsub_sum : ∑ j : Fin m, Wrem i j = (∑ j : Fin m, V i.succ j.succ) -
        ∑ j : Fin m, (if i = j then (0 : ℝ) else
          v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j)) := by
      simp only [Wrem, Matrix.of_apply, Finset.sum_sub_distrib]
    rw [hsub_sum, hVsum, hsum_ite]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, huPos_er, huNeg_er]
    have hm_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ m)
    have hm_sub1_ne : (m : ℝ) - 1 ≠ 0 := by rwa [← hm_rel]
    simp only [uPos, uNeg]
    rw [hm_rel]
    field_simp [hm_ne, hm_sub1_ne, hm2_ne]
    ring
  have hW_col : ∀ j : Fin m, ∑ i : Fin m, Wrem i j = 0 := fun j => by
    have hcj := hV.2.1 j.succ
    rw [Fin.sum_univ_succ] at hcj
    have hVsum : ∑ i : Fin m, V i.succ j.succ = v00 / (m : ℝ) - r' j := by
      simp only [r']; linarith
    have hsum_ite : ∑ i : Fin m, (if i = j then (0 : ℝ) else
          v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j)) =
        ∑ i ∈ Finset.univ.erase j,
          (v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_erase.mp hi).1]
    have hcard : ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have huPos_er : ∑ i ∈ Finset.univ.erase j, uPos i = -uPos j := by
      have := Finset.add_sum_erase Finset.univ uPos (Finset.mem_univ j)
      linarith [huPos_sum]
    have huNeg_er : ∑ i ∈ Finset.univ.erase j, uNeg i = -uNeg j := by
      have := Finset.add_sum_erase Finset.univ uNeg (Finset.mem_univ j)
      linarith [huNeg_sum]
    have hsub_sum : ∑ i : Fin m, Wrem i j = (∑ i : Fin m, V i.succ j.succ) -
        ∑ i : Fin m, (if i = j then (0 : ℝ) else
          v00 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) + (uPos i + uPos j) + (uNeg i - uNeg j)) := by
      simp only [Wrem, Matrix.of_apply, Finset.sum_sub_distrib]
    rw [hsub_sum, hVsum, hsum_ite]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, huPos_er, huNeg_er]
    have hm_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ m)
    have hm_sub1_ne : (m : ℝ) - 1 ≠ 0 := by rwa [← hm_rel]
    simp only [uPos, uNeg]
    rw [hm_rel]
    field_simp [hm_ne, hm_sub1_ne, hm2_ne]
    ring
  refine ⟨v00, uPos, uNeg, Wsym, Wskew, huPos_sum, huNeg_sum, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => by simp [Wsym, hW_diag i],
      fun i => by simp only [Wsym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hW_row i, hW_col i, add_zero, mul_zero],
      fun j => by simp only [Wsym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hW_col j, hW_row j, add_zero, mul_zero]⟩
  · ext i j; simp [Wsym]; ring
  · refine ⟨fun i => by simp [Wskew, hW_diag i],
      fun i => by simp only [Wskew, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hW_row i, hW_col i, sub_zero, mul_zero],
      fun j => by simp only [Wskew, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hW_col j, hW_row j, sub_zero, mul_zero]⟩
  · ext i j; simp [Wskew]; ring
  · ext i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [V1, VStdPos, VStdNeg, VStdParam, VWOnly, v00]
      | succ j =>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, V1, VStdPos, VStdNeg,
          VStdParam, VWOnly, blockMat_zero_succ, Pi.zero_apply, add_zero]
        simp only [uPos, uNeg, r', c']
        field_simp [hm_ne, hm2_ne]
        ring
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, V1, VStdPos, VStdNeg,
          VStdParam, VWOnly, blockMat_succ_zero, Pi.zero_apply, add_zero]
        simp only [uPos, uNeg, r', c']
        field_simp [hm_ne, hm2_ne]
        ring
      | succ j =>
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, V1,
          VStdPos, VStdNeg, VStdParam, VWOnly, blockMat_succ_succ, Matrix.of_apply, Wsym, Wskew,
          Matrix.transpose_apply]
        by_cases hij : i = j
        · subst hij
          have hdiag := hV.2.2 i.succ (by simp)
          simp [Wrem, hdiag]
        · simp only [hij, Ne.symm hij, ↓reduceIte, Wrem, Matrix.of_apply]
          ring

/-- Frobenius orthogonality of `(V1 m)` against any zero-corner, zero-row0-sum, zero-col0-sum,
zero-diagonal-W matrix. -/
lemma frobInner_V1_orth {m : ℕ} {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h00 : V 0 0 = 0) (hr : ∑ j : Fin m, V 0 j.succ = 0) (hc : ∑ i : Fin m, V i.succ 0 = 0)
    (hdiag : ∀ i : Fin m, V i.succ i.succ = 0) (hW : ∑ i : Fin m, ∑ j : Fin m, V i.succ j.succ = 0) :
    frobInner (V1 m) V = 0 := by
  rw [V1, frobInner_blockMat_left]
  have h1 : ∑ j : Fin m, (-1 / (m : ℝ)) * V 0 j.succ = 0 := by
    rw [← Finset.mul_sum, hr, mul_zero]
  have h2 : ∑ i : Fin m, (-1 / (m : ℝ)) * V i.succ 0 = 0 := by
    rw [← Finset.mul_sum, hc, mul_zero]
  have h3 : ∑ i : Fin m, ∑ j : Fin m,
      (Matrix.of fun i j : Fin m => if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) i j *
        V i.succ j.succ = 0 := by
    have heq : ∀ i j : Fin m,
        (Matrix.of fun i j : Fin m => if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) i j *
          V i.succ j.succ =
          (1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * V i.succ j.succ := fun i j => by
      simp only [Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [hdiag i]
      · simp [hij]
    simp_rw [heq, ← Finset.mul_sum, hW, mul_zero]
  rw [h00, mul_zero, h1, h2, h3]
  ring

/-- Frobenius orthogonality between `VStdParam α β p q u` and `VWOnly W` when `IsZeroRowColDiag W`. -/
lemma frobInner_VStdParam_VWOnly {m : ℕ} (α β p q : ℝ) {u : Fin m → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsZeroRowColDiag W) :
    frobInner (VStdParam α β p q u) (VWOnly W) = 0 := by
  unfold VStdParam VWOnly
  rw [frobInner_blockMat]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have hterm : ∀ i j : Fin m,
      (Matrix.of fun i j : Fin m => if i = j then (0 : ℝ) else p * u i + q * u j) i j * W i j =
        p * (u i * W i j) + q * (u j * W i j) := fun i j => by
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hW.1 i]
    · simp [hij]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : ∑ i : Fin m, u i * ∑ j : Fin m, W i j = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hW.2.1 i, mul_zero]
  have hq : ∑ i : Fin m, ∑ j : Fin m, u j * W i j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, hW.2.2 j, mul_zero]
  rw [hp, hq]
  ring

/-- `hessianBilin (XStar (m + 1)) (V1 m) V = 0` for any zero-corner, zero-row0/col0-sum,
zero-diag-W, zero-W-total-sum matrix `V` (kills `(V1, VStdPos)` and `(V1, VWOnly Wsym)`). -/
lemma hessianBilin_XStar_V1_orth {m : ℕ} (hm : 3 ≤ m)
    {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h00 : V 0 0 = 0) (hr : ∑ j : Fin m, V 0 j.succ = 0) (hc : ∑ i : Fin m, V i.succ 0 = 0)
    (hdiag : ∀ i : Fin m, V i.succ i.succ = 0) (hW : ∑ i : Fin m, ∑ j : Fin m, V i.succ j.succ = 0) :
    hessianBilin (XStar (m + 1)) (V1 m) V = 0 := by
  rw [hessianBilin_eq_full_sum_cofactor2]
  let S : Fin (m + 1) → Fin (m + 1) → ℝ := fun i₂ j₂ =>
    ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), V1 m i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂
  have hS_inv : ∀ (π : Equiv.Perm (Fin (m + 1))) (_hπ0 : π 0 = 0) (i₂ j₂ : Fin (m + 1)),
      S (π i₂) (π j₂) = S i₂ j₂ := fun π hπ0 i₂ j₂ => by
    dsimp only [S]
    refine (Equiv.sum_comp π (fun i₁ => ∑ j₁, V1 m i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ (π i₂) j₁ (π j₂))).symm.trans ?_
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    refine (Equiv.sum_comp π (fun j₁ => V1 m (π i₁) j₁ * cofactor2 (XStar (m + 1)) (π i₁) (π i₂) j₁ (π j₂))).symm.trans ?_
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hV1 : V1 m (π i₁) (π j₁) = V1 m i₁ j₁ := by
      have hi0 : π i₁ = 0 ↔ i₁ = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
      have hj0 : π j₁ = 0 ↔ j₁ = 0 := ⟨fun h => π.injective (h.trans hπ0.symm), fun h => by rw [h, hπ0]⟩
      induction i₁ using Fin.cases with
      | zero =>
        induction j₁ using Fin.cases with
        | zero => rw [hπ0]
        | succ j₁ =>
          simp only [Fin.succ_ne_zero, iff_false] at hj0
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hj0
          rw [hπ0, ← hk]
          simp [V1]
      | succ i₁ =>
        induction j₁ using Fin.cases with
        | zero =>
          simp only [Fin.succ_ne_zero, iff_false] at hi0
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hi0
          rw [← hk, hπ0]
          simp [V1]
        | succ j₁ =>
          simp only [Fin.succ_ne_zero, iff_false] at hi0 hj0
          obtain ⟨k₁, hk₁⟩ := Fin.exists_succ_eq.mpr hi0
          obtain ⟨k₂, hk₂⟩ := Fin.exists_succ_eq.mpr hj0
          rw [← hk₁, ← hk₂]
          simp only [V1, blockMat_succ_succ, Matrix.of_apply]
          by_cases h12 : k₁ = k₂
          · have hk12 : π i₁.succ = π j₁.succ := hk₁.symm.trans (congrArg Fin.succ h12 |>.trans hk₂)
            have hij : i₁ = j₁ := Fin.succ_inj.mp (π.injective hk12)
            simp [h12, hij]
          · have hk12 : k₁.succ ≠ k₂.succ := Fin.succ_inj.ne.mpr h12
            have hpk : π i₁.succ ≠ π j₁.succ := by
              rw [← hk₁, ← hk₂]; exact hk12
            have hij : i₁ ≠ j₁ := fun h => hpk (by rw [h])
            simp [h12, hij]
    rw [hV1, cofactor2_XStar_perm_invariant π hπ0 i₁ i₂ j₁ j₂]
  have hS_r : ∀ j : Fin m, S 0 j.succ = S 0 ⟨1, by omega⟩ := fun j => by
    obtain ⟨π, hπ0, hπ1⟩ := exists_perm_fix0_1 (by omega : 1 ≤ m) j
    conv_lhs => rw [← hπ0, ← hπ1]
    exact hS_inv π hπ0 0 ⟨1, by omega⟩
  have hS_c : ∀ i : Fin m, S i.succ 0 = S ⟨1, by omega⟩ 0 := fun i => by
    obtain ⟨π, hπ0, hπ1⟩ := exists_perm_fix0_1 (by omega : 1 ≤ m) i
    conv_lhs => rw [← hπ0, ← hπ1]
    exact hS_inv π hπ0 ⟨1, by omega⟩ 0
  have hS_w : ∀ i j : Fin m, i ≠ j → S i.succ j.succ = S ⟨1, by omega⟩ ⟨2, by omega⟩ := fun i j hij => by
    obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_fix0_2 (by omega : 2 ≤ m) hij
    conv_lhs => rw [← hπ1, ← hπ2]
    exact hS_inv π hπ0 ⟨1, by omega⟩ ⟨2, by omega⟩
  have hreord : (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
        V1 m i₁ j₁ * V i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂) =
      ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), V i₂ j₂ * S i₂ j₂ := by
    calc (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
          V1 m i₁ j₁ * V i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂)
        = ∑ i₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
            V1 m i₁ j₁ * V i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
            V1 m i₁ j₁ * V i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            V1 m i₁ j₁ * V i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            V1 m i₁ j₁ * V i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), V i₂ j₂ * S i₂ j₂ := by
          refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          simp only [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => by ring
  rw [hreord]
  rw [Fin.sum_univ_succ]
  have hrow0 : ∑ j₂ : Fin (m + 1), V 0 j₂ * S 0 j₂ = 0 := by
    rw [Fin.sum_univ_succ, h00, zero_mul, zero_add]
    have : ∀ j : Fin m, V 0 j.succ * S 0 j.succ = V 0 j.succ * S 0 ⟨1, by omega⟩ := fun j => by
      rw [hS_r j]
    simp_rw [this, ← Finset.sum_mul, hr, zero_mul]
  have h2 : ∑ i : Fin m, V i.succ 0 * S i.succ 0 = 0 := by
    have : ∀ i : Fin m, V i.succ 0 * S i.succ 0 = V i.succ 0 * S ⟨1, by omega⟩ 0 := fun i => by
      rw [hS_c i]
    simp_rw [this, ← Finset.sum_mul, hc, zero_mul]
  have h3 : ∑ i : Fin m, ∑ j : Fin m, V i.succ j.succ * S i.succ j.succ = 0 := by
    have : ∀ i j : Fin m, V i.succ j.succ * S i.succ j.succ =
        V i.succ j.succ * S ⟨1, by omega⟩ ⟨2, by omega⟩ := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [hdiag i]
      · rw [hS_w i j hij]
    simp_rw [this, ← Finset.sum_mul, hW, zero_mul]
  rw [hrow0, zero_add]
  simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
  rw [h2, h3, add_zero]

/-- Frobenius norms squared of the 5 irrep components. -/
lemma frobNormSq_V1 {m : ℕ} (hm : 3 ≤ m) :
    frobNormSq (V1 m) = ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ m)
  unfold frobNormSq
  rw [V1, frobInner_blockMat]
  have hr : ∑ _j : Fin m, (-1 / (m : ℝ)) * (-1 / (m : ℝ)) = 1 / (m : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hw : ∑ i : Fin m, ∑ j : Fin m,
      (Matrix.of fun i j : Fin m => if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) i j *
        (Matrix.of fun i j : Fin m => if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) i j =
      1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    simp only [Matrix.of_apply]
    have hin : ∀ i : Fin m, ∑ j : Fin m,
        (if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) *
          (if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) =
        ((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) ^ 2 := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, mul_zero, zero_add]
      have hc : ∀ j ∈ Finset.univ.erase i,
          (if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) *
            (if i = j then (0 : ℝ) else 1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) =
          (1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) ^ 2 := fun j hj => by
        rw [if_neg (Finset.mem_erase.mp hj).1.symm, sq]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, nsmul_eq_mul]
    simp_rw [hin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm_rel]
    field_simp [hm_ne, hm1_ne]
  rw [one_mul, hr, hw]
  field_simp [hm_ne, hm1_ne]
  ring

lemma sum_offdiag_stdParam_sq {m : ℕ} (_hm : 3 ≤ m) (p q : ℝ) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) :
    ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else p * u i + q * u j) ^ 2 =
      (((m : ℝ) - 1) * (p ^ 2 + q ^ 2) - 2 * p * q) * ∑ i : Fin m, u i ^ 2 := by
  have h1 : ∀ i j : Fin m, (if i = j then (0 : ℝ) else p * u i + q * u j) ^ 2 =
      (p * u i + q * u j) ^ 2 - (if i = j then (p + q) ^ 2 * u i ^ 2 else 0) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  simp_rw [h1, Finset.sum_sub_distrib]
  have hfull : ∑ i : Fin m, ∑ j : Fin m, (p * u i + q * u j) ^ 2 =
      (m : ℝ) * (p ^ 2 + q ^ 2) * ∑ i : Fin m, u i ^ 2 := by
    have hexp : ∀ i j : Fin m, (p * u i + q * u j) ^ 2 =
        p ^ 2 * u i ^ 2 + 2 * p * q * (u i * u j) + q ^ 2 * u j ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have s1 : ∑ i : Fin m, ∑ _j : Fin m, p ^ 2 * u i ^ 2 =
        (m : ℝ) * p ^ 2 * ∑ i : Fin m, u i ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have s2 : ∑ i : Fin m, ∑ j : Fin m, 2 * p * q * (u i * u j) = 0 := by
      have hi : ∀ i : Fin m, ∑ j : Fin m, 2 * p * q * (u i * u j) = 0 := fun i => by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hu, mul_zero, mul_zero]
      simp [hi]
    have s3 : ∑ _i : Fin m, ∑ j : Fin m, q ^ 2 * u j ^ 2 =
        (m : ℝ) * q ^ 2 * ∑ j : Fin m, u j ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [s1, s2, s3]; ring
  have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (p + q) ^ 2 * u i ^ 2 else 0) =
      (p + q) ^ 2 * ∑ i : Fin m, u i ^ 2 := by
    have hi : ∀ i : Fin m, ∑ j : Fin m, (if i = j then (p + q) ^ 2 * u i ^ 2 else 0) =
        (p + q) ^ 2 * u i ^ 2 := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
      have hz : ∑ j ∈ Finset.univ.erase i, (if i = j then (p + q) ^ 2 * u i ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
      rw [hz, add_zero]
    simp_rw [hi, ← Finset.mul_sum]
  rw [hfull, hdiag]
  ring

lemma frobNormSq_VStdPos {m : ℕ} (hm : 3 ≤ m) {u : Fin m → ℝ} (hu : ∑ i : Fin m, u i = 0) :
    frobNormSq (VStdPos u) = 2 * ((m : ℝ) - 2) * ((m : ℝ) - 1) * ∑ i : Fin m, u i ^ 2 := by
  unfold frobNormSq VStdPos VStdParam
  rw [frobInner_blockMat]
  simp only [Matrix.of_apply]
  have hrc : ∑ j : Fin m, (-((m : ℝ) - 2) * u j) * (-((m : ℝ) - 2) * u j) =
      ((m : ℝ) - 2) ^ 2 * ∑ i : Fin m, u i ^ 2 := by
    have : ∀ j : Fin m, (-((m : ℝ) - 2) * u j) * (-((m : ℝ) - 2) * u j) =
        ((m : ℝ) - 2) ^ 2 * u j ^ 2 := fun j => by ring
    simp_rw [this, ← Finset.mul_sum]
  have hw' : ∑ i : Fin m, ∑ j : Fin m,
      (if i = j then (0 : ℝ) else 1 * u i + 1 * u j) *
        (if i = j then (0 : ℝ) else 1 * u i + 1 * u j) =
      (((m : ℝ) - 1) * (1 ^ 2 + 1 ^ 2) - 2 * 1 * 1) * ∑ i : Fin m, u i ^ 2 := by
    simp_rw [← sq]
    exact sum_offdiag_stdParam_sq hm 1 1 hu
  rw [zero_mul, zero_add, hrc, hw']
  ring

lemma frobNormSq_VStdNeg {m : ℕ} (hm : 3 ≤ m) {u : Fin m → ℝ} (hu : ∑ i : Fin m, u i = 0) :
    frobNormSq (VStdNeg u) = 2 * (m : ℝ) * ((m : ℝ) + 1) * ∑ i : Fin m, u i ^ 2 := by
  unfold frobNormSq VStdNeg VStdParam
  rw [frobInner_blockMat]
  simp only [Matrix.of_apply]
  have hr : ∑ j : Fin m, ((m : ℝ) * u j) * ((m : ℝ) * u j) = (m : ℝ) ^ 2 * ∑ i : Fin m, u i ^ 2 := by
    have : ∀ j : Fin m, ((m : ℝ) * u j) * ((m : ℝ) * u j) = (m : ℝ) ^ 2 * u j ^ 2 := fun j => by ring
    simp_rw [this, ← Finset.mul_sum]
  have hc : ∑ j : Fin m, (-(m : ℝ) * u j) * (-(m : ℝ) * u j) = (m : ℝ) ^ 2 * ∑ i : Fin m, u i ^ 2 := by
    have : ∀ j : Fin m, (-(m : ℝ) * u j) * (-(m : ℝ) * u j) = (m : ℝ) ^ 2 * u j ^ 2 := fun j => by ring
    simp_rw [this, ← Finset.mul_sum]
  have hw' : ∑ i : Fin m, ∑ j : Fin m,
      (if i = j then (0 : ℝ) else 1 * u i + (-1) * u j) *
        (if i = j then (0 : ℝ) else 1 * u i + (-1) * u j) =
      (((m : ℝ) - 1) * (1 ^ 2 + (-1) ^ 2) - 2 * 1 * (-1)) * ∑ i : Fin m, u i ^ 2 := by
    simp_rw [← sq]
    exact sum_offdiag_stdParam_sq hm 1 (-1) hu
  rw [zero_mul, zero_add, hr, hc, hw']
  ring

lemma frobNormSq_VWOnly {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq (VWOnly W) = ∑ i : Fin m, ∑ j : Fin m, W i j ^ 2 := by
  unfold frobNormSq VWOnly
  rw [frobInner_blockMat]
  simp [sq]

/-- Eigenvalue `Q_full(V₁ m)` along the 1D `S_m`-trivial direction via second derivative of `X(t)`. -/
lemma hessianQuad_XStar_V1 {m : ℕ} (hm : 3 ≤ m) :
    hessianQuad (XStar (m + 1)) (V1 m) =
      (bStar (m + 1)) ^ (m - 2) *
        ((derangement m : ℝ) + 2 * (derangement (m - 1) : ℝ)) /
          ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
  have hline : ∀ h : ℝ, brualdiLine (m + 1) (tStar (m + 1) + h) = XStar (m + 1) + h • V1 m := by
    intro h
    ext i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [XStar, brualdiLine, V1]
      | succ j =>
        simp only [XStar, brualdiLine, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, V1, blockMat_zero_succ, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
          and_false, true_or, ↓reduceIte, aLine]
        have hm1_eq : (((m + 1 - 1 : ℕ) : ℝ)) = (m : ℝ) := by exact_mod_cast (by omega : m + 1 - 1 = m)
        rw [hm1_eq]
        ring
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [XStar, brualdiLine, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, V1, blockMat_succ_zero, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
          false_and, or_true, ↓reduceIte, aLine]
        have hm1_eq : (((m + 1 - 1 : ℕ) : ℝ)) = (m : ℝ) := by exact_mod_cast (by omega : m + 1 - 1 = m)
        rw [hm1_eq]
        ring
      | succ j =>
        simp only [XStar, brualdiLine, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, V1, blockMat_succ_succ, Fin.val_succ, Nat.succ_ne_zero, and_self,
          or_self, ↓reduceIte, Fin.succ_inj, bLine]
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          have hm1_eq : (((m + 1 - 1 : ℕ) : ℝ)) = (m : ℝ) := by exact_mod_cast (by omega : m + 1 - 1 = m)
          have hm2_eq : (((m + 1 - 2 : ℕ) : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + 1 - 2 = m - 1)
          rw [hm1_eq, hm2_eq]
          ring
  let F' : ℝ → ℝ := fun h =>
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), cofactor (XStar (m + 1) + h • V1 m) i j * V1 m i j
  let G : ℝ → ℝ := fun t =>
    (((m + 1 : ℕ) : ℝ) * t + ((m - 1 : ℕ) : ℝ)) / (((m - 1 : ℕ) : ℝ) + t) *
      (bLine (m + 1) t) ^ (m - 1) *
      (bLine (m + 1) t * (derangement m : ℝ) -
        aLine (m + 1) t * ((derangement (m - 1) : ℝ) + (derangement m : ℝ)))
  have hF_eq : ∀ h : ℝ, |h| < tStar (m + 1) → F' h = G (tStar (m + 1) + h) := by
    intro h hh
    have ht_nonneg : 0 ≤ tStar (m + 1) + h := by linarith [(abs_lt.mp hh).1]
    have hd1 : HasDerivAt (fun x : ℝ => (XStar (m + 1) + x • V1 m).permanent) (F' h) h :=
      hasDerivAt_permanent_line_at (XStar (m + 1)) (V1 m) h
    have hd_b := hasDerivAt_brualdiLine_permanent (by omega : 4 ≤ m + 1) ht_nonneg
    have hshift : HasDerivAt (fun x : ℝ => tStar (m + 1) + x) 1 h := by
      simpa using (hasDerivAt_const h (tStar (m + 1))).fun_add (hasDerivAt_id h)
    have hd2' := hd_b.comp h hshift
    have hfun_eq : ((fun x => (brualdiLine (m + 1) x).permanent) ∘ HAdd.hAdd (tStar (m + 1))) =
        fun x : ℝ => (XStar (m + 1) + x • V1 m).permanent :=
      funext fun x => congrArg Matrix.permanent (hline x)
    rw [hfun_eq] at hd2'
    have heq := hd1.unique hd2'
    rw [heq]
    simp only [G, mul_one, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
  have hL0 : bLine (m + 1) (tStar (m + 1)) * (derangement m : ℝ) -
      aLine (m + 1) (tStar (m + 1)) * ((derangement (m - 1) : ℝ) + (derangement m : ℝ)) = 0 := by
    rw [aLine_tStar (by omega), bLine_tStar (by omega)]
    unfold aStar aStarQ bStar bStarQ
    have hD_pos : 0 < D_denom m := D_denom_pos hm
    have hD_ne : ((D_denom m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    push_cast
    have hrec : ((m : ℕ) : ℝ) * ((derangement (m - 1) : ℝ) + (derangement m : ℝ)) =
        (derangement (m + 1) : ℝ) := by
      exact_mod_cast (by rw [add_comm]; exact derangement_add_prev m (by omega))
    have hrec' : ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) * (derangement m : ℝ) -
        (derangement m : ℝ) * ((derangement (m - 1) : ℝ) + (derangement m : ℝ)) = 0 := by ring
    field_simp [hD_ne]
    ring
  let L : ℝ → ℝ := fun t =>
    bLine (m + 1) t * (derangement m : ℝ) -
      aLine (m + 1) t * ((derangement (m - 1) : ℝ) + (derangement m : ℝ))
  let P : ℝ → ℝ := fun t =>
    (((m + 1 : ℕ) : ℝ) * t + ((m - 1 : ℕ) : ℝ)) / (((m - 1 : ℕ) : ℝ) + t) *
      (bLine (m + 1) t) ^ (m - 1)
  have hL_deriv : HasDerivAt L
      ((D_denom m : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) (tStar (m + 1)) := by
    have ha := hasDerivAt_aLine (by omega : 4 ≤ m + 1) (tStar (m + 1))
    have hb := hasDerivAt_bLine (by omega : 4 ≤ m + 1) (tStar (m + 1))
    have hm_sub1 : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : m + 1 - 1 = m)
    have hm_sub2 : ((m + 1 - 2 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 - 2 = m - 1)
    rw [hm_sub1] at ha
    rw [hm_sub1, hm_sub2] at hb
    have hcomb := (hb.mul_const (derangement m : ℝ)).sub
      (ha.mul_const ((derangement (m - 1) : ℝ) + (derangement m : ℝ)))
    refine hcomb.congr_deriv ?_
    unfold D_denom
    have hm1_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ m)
    push_cast
    field_simp [hm_ne, hm1_ne]
    rw [hm1_rel]
    ring
  have hF_deriv2 : HasDerivAt (fun h : ℝ => G (tStar (m + 1) + h))
      (P (tStar (m + 1)) * ((D_denom m : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))) 0 := by
    have hdenom : (((m - 1 : ℕ) : ℝ) + tStar (m + 1)) ≠ 0 := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have ht := tStar_pos (by omega : 4 ≤ m + 1)
      linarith
    have ha_s : HasDerivAt (fun h : ℝ => aLine (m + 1) (tStar (m + 1) + h)) (-1 / (m : ℝ)) 0 := by
      have h0 : HasDerivAt (fun h : ℝ => (1 - (tStar (m + 1) + h)) / ((m + 1 - 1 : ℕ) : ℝ))
          ((-1) / ((m + 1 - 1 : ℕ) : ℝ)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (tStar (m + 1))).const_sub 1).div_const _
      refine h0.congr_deriv ?_
      rw [show m + 1 - 1 = m by omega]
    have hb_s : HasDerivAt (fun h : ℝ => bLine (m + 1) (tStar (m + 1) + h))
        (1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) 0 := by
      have h0 : HasDerivAt (fun h : ℝ =>
          (((m + 1 - 2 : ℕ) : ℝ) + (tStar (m + 1) + h)) /
            (((m + 1 - 1 : ℕ) : ℝ) * ((m + 1 - 2 : ℕ) : ℝ)))
          (1 / (((m + 1 - 1 : ℕ) : ℝ) * ((m + 1 - 2 : ℕ) : ℝ))) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (tStar (m + 1))).const_add _).div_const _
      rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at h0
      exact h0
    have hL_s : HasDerivAt (fun h : ℝ => L (tStar (m + 1) + h))
        ((D_denom m : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) 0 := by
      have hcomb := (hb_s.mul_const (derangement m : ℝ)).sub
        (ha_s.mul_const ((derangement (m - 1) : ℝ) + (derangement m : ℝ)))
      refine hcomb.congr_deriv ?_
      unfold D_denom
      have hm1_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ m)
      push_cast
      field_simp [hm_ne, hm1_ne]
      rw [hm1_rel]
      ring
    have hP1_s : HasDerivAt (fun h : ℝ => ((m + 1 : ℕ) : ℝ) * (tStar (m + 1) + h) + ((m - 1 : ℕ) : ℝ))
        ((m + 1 : ℕ) : ℝ) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (tStar (m + 1))).const_mul
        ((m + 1 : ℕ) : ℝ)).add_const (((m - 1 : ℕ) : ℝ)))
    have hP2_s : HasDerivAt (fun h : ℝ => ((m - 1 : ℕ) : ℝ) + (tStar (m + 1) + h)) 1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (tStar (m + 1))).const_add (((m - 1 : ℕ) : ℝ)))
    have hden0 : ((m - 1 : ℕ) : ℝ) + (tStar (m + 1) + 0) ≠ 0 := by simpa only [add_zero] using hdenom
    have hP_s : ∃ dP : ℝ, HasDerivAt (fun h : ℝ => P (tStar (m + 1) + h)) dP 0 :=
      ⟨_, (HasDerivAt.div hP1_s hP2_s hden0).mul (hb_s.pow (m - 1))⟩
    obtain ⟨dP, hdP⟩ := hP_s
    have hmul := hdP.fun_mul hL_s
    have hL0' : L (tStar (m + 1) + 0) = 0 := by simpa only [add_zero] using hL0
    rw [hL0', mul_zero, zero_add] at hmul
    simpa only [add_zero] using hmul
  have hEv : F' =ᶠ[nhds (0 : ℝ)] fun h => G (tStar (m + 1) + h) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (tStar_pos (by omega : 4 ≤ m + 1))] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    exact hF_eq h hh
  have hF_deriv1 : HasDerivAt F' (hessianQuad (XStar (m + 1)) (V1 m)) 0 := by
    simpa using hasDerivAt_permanent_second (XStar (m + 1)) (V1 m) 0
  have hF_deriv2' := hF_deriv2.congr_of_eventuallyEq hEv
  rw [hF_deriv1.unique hF_deriv2']
  have ht_eq : (((m + 1 : ℕ) : ℝ) * tStar (m + 1) + ((m - 1 : ℕ) : ℝ)) /
        (((m - 1 : ℕ) : ℝ) + tStar (m + 1)) =
      ((derangement m : ℝ) + 2 * (derangement (m - 1) : ℝ)) /
        ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) := by
    unfold tStar tStarQ D_denom
    have hsub : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    have hD_pos : 0 < D_denom m := D_denom_pos hm
    have hD_ne : ((D_denom m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hsum_pos : (0 : ℝ) < (derangement m : ℝ) + (derangement (m - 1) : ℝ) := by
      have hd := derangement_pos m (by omega)
      positivity
    rw [hsub, hsub2]
    unfold D_denom at hD_ne
    push_cast at hD_ne ⊢
    have hm_rel : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
    have hm1_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ m)
    rw [hm1_rel] at hD_ne ⊢
    have hprod_ne : ((m : ℝ) - 1) * (m : ℝ) * ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) ≠ 0 := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      positivity
    have hden1 : (m : ℝ) - 1 + ((m : ℝ) - 1) * (derangement (m - 1) : ℝ) /
        ((m : ℝ) * (derangement m : ℝ) + ((m : ℝ) - 1) * (derangement (m - 1) : ℝ)) =
        (((m : ℝ) - 1) * (m : ℝ) * ((derangement m : ℝ) + (derangement (m - 1) : ℝ))) /
          ((m : ℝ) * (derangement m : ℝ) + ((m : ℝ) - 1) * (derangement (m - 1) : ℝ)) := by
      field_simp [hD_ne]; ring
    have hnum1 : ((m : ℝ) + 1) * (((m : ℝ) - 1) * (derangement (m - 1) : ℝ) /
        ((m : ℝ) * (derangement m : ℝ) + ((m : ℝ) - 1) * (derangement (m - 1) : ℝ))) +
        ((m : ℝ) - 1) =
        (((m : ℝ) - 1) * (m : ℝ) * ((derangement m : ℝ) + 2 * (derangement (m - 1) : ℝ))) /
          ((m : ℝ) * (derangement m : ℝ) + ((m : ℝ) - 1) * (derangement (m - 1) : ℝ)) := by
      field_simp [hD_ne]; ring
    rw [hnum1, hden1, div_div_div_cancel_right₀ hD_ne]
    have hm_sub1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    field_simp [hm_ne, hm_sub1_ne, hsum_pos.ne']
  have hb_split : bStar (m + 1) ^ (m - 1) = bStar (m + 1) * bStar (m + 1) ^ (m - 2) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hb_prod : bStar (m + 1) * (D_denom m : ℝ) = (derangement m : ℝ) + (derangement (m - 1) : ℝ) := by
    unfold bStar bStarQ
    have hsub : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    have hD_ne : ((D_denom m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D_denom_pos hm).ne'
    rw [hsub, hsub2]
    push_cast
    exact div_mul_cancel₀ _ hD_ne
  dsimp only [P]
  rw [bLine_tStar (by omega), ht_eq, hb_split]
  have hsum_ne : ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) ≠ 0 := by
    have hd := derangement_pos m (by omega)
    positivity
  calc ((derangement m : ℝ) + 2 * (derangement (m - 1) : ℝ)) /
        ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) *
        (bStar (m + 1) * bStar (m + 1) ^ (m - 2)) *
        ((D_denom m : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))
      = ((derangement m : ℝ) + 2 * (derangement (m - 1) : ℝ)) /
          ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) *
          (bStar (m + 1) * (D_denom m : ℝ)) *
          (bStar (m + 1) ^ (m - 2) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) := by ring
    _ = (bStar (m + 1)) ^ (m - 2) *
          ((derangement m : ℝ) + 2 * (derangement (m - 1) : ℝ)) /
            ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
        rw [hb_prod]; field_simp [hsum_ne, hm_ne, hm1_ne]

lemma hessianQuad_XStar_V1_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < hessianQuad (XStar (m + 1)) (V1 m) := by
  rw [hessianQuad_XStar_V1 hm]
  have hb := bStar_pos (by omega : 4 ≤ m + 1)
  have hd := derangement_pos m (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  positivity

/-- Lower-right block `Q_full(VWOnly W)` exact formula in terms of `‖W‖_F^2` and `tr(W^2)`. -/
lemma hessianQuad_XStar_VWOnly {m : ℕ} (hm : 3 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsZeroRowColDiag W) :
    let MA := P_minor (m + 1) (m - 2)
    let MB := P_minor (m + 1) (m - 2) + bStar (m + 1) * P_minor (m + 1) (m - 3)
    let MC := if 4 ≤ m then
      P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
        (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4)
      else 0
    hessianQuad (XStar (m + 1)) (VWOnly W) =
      (∑ i : Fin m, ∑ j : Fin m, W i j ^ 2) * MC +
        (∑ i : Fin m, ∑ j : Fin m, W i j * W j i) * (MA - 2 * MB + MC) := by
  intro MA MB MC
  rw [← hessianBilin_self, hessianBilin_eq_full_sum_cofactor2]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, VWOnly, blockMat_zero_zero, blockMat_zero_succ,
    blockMat_succ_zero, blockMat_succ_succ, Pi.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  have hinner : ∀ i₁ j₁ : Fin m, i₁ ≠ j₁ →
      (∑ i₂ : Fin m, ∑ j₂ : Fin m,
        W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ) =
      W j₁ i₁ * MA - 2 * W j₁ i₁ * MB + (W i₁ j₁ + W j₁ i₁) * MC := by
    intro i₁ j₁ h11
    have hsum_all : ∑ i₂ : Fin m, ∑ j₂ : Fin m, W i₂ j₂ = 0 :=
      Finset.sum_eq_zero fun i₂ _ => hW.2.1 i₂
    -- Compute Orbit A + Orbit B1 + Orbit B2 + Orbit C by classifying (i₂, j₂)
    have hclass : ∀ i₂ j₂ : Fin m,
        W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ =
          (if i₂ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MA else 0) +
          (if i₂ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MB else 0) +
          (if j₂ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MB else 0) +
          (if i₂ ≠ j₁ ∧ j₂ ≠ i₁ ∧ i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ≠ j₂ then W i₂ j₂ * MC else 0) := by
      intro i₂ j₂
      by_cases hi₂₁ : i₂ = i₁
      · rw [hi₂₁, hW.1 i₁]; simp [cofactor2, h11]
      · by_cases hj₂₁ : j₂ = j₁
        · rw [hj₂₁, hW.1 j₁]; simp [cofactor2, h11.symm]
        · by_cases hij₂ : i₂ = j₂
          · rw [hij₂, hW.1 j₂]; simp [hj₂₁]
          · by_cases hi₂j₁ : i₂ = j₁ <;> by_cases hj₂i₁ : j₂ = i₁
            · have hc := cofactor2_XStar_orbitA hm h11
              rw [hi₂j₁, hj₂i₁]
              dsimp only [MA]; rw [hc]
              simp [h11, h11.symm]
            · have hc := cofactor2_XStar_orbitB1 hm h11 (Ne.symm hj₂i₁) (Ne.symm hj₂₁)
              rw [hi₂j₁]
              dsimp only [MB]; rw [hc]
              simp [h11.symm, hj₂₁, hj₂i₁]
            · have hc := cofactor2_XStar_orbitB2 hm (Ne.symm hi₂₁) h11 hi₂j₁
              rw [hj₂i₁]
              dsimp only [MB]; rw [hc]
              simp [h11, hi₂₁, hi₂j₁]
            · have hm4 : 4 ≤ m := by
                have hc4 := Fintype.card_le_of_injective
                  (fun k : Fin 4 => ![i₁, i₂, j₁, j₂] k) (fun a b hab => by
                    fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
                simpa using hc4
              have hc := cofactor2_XStar_orbitC hm4 (Ne.symm hi₂₁) h11 (Ne.symm hj₂i₁)
                hi₂j₁ hij₂ (Ne.symm hj₂₁)
              dsimp only [MC]; rw [if_pos hm4, hc]
              simp [hi₂₁, hj₂₁, hi₂j₁, hj₂i₁, hij₂]
    simp_rw [hclass, Finset.sum_add_distrib]
    have sA : ∑ i₂ : Fin m, ∑ j₂ : Fin m, (if i₂ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MA else 0) =
        W j₁ i₁ * MA := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
      have hz1 : ∑ i₂ ∈ Finset.univ.erase j₁, ∑ j₂ : Fin m,
          (if i₂ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MA else 0) = 0 :=
        Finset.sum_eq_zero fun i₂ hi₂ => Finset.sum_eq_zero fun j₂ _ => by
          rw [if_neg]; exact fun h => (Finset.mem_erase.mp hi₂).1 h.1
      rw [hz1, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), if_pos ⟨rfl, rfl⟩]
      have hz2 : ∑ j₂ ∈ Finset.univ.erase i₁,
          (if j₁ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MA else 0) = 0 :=
        Finset.sum_eq_zero fun j₂ hj₂ => by
          rw [if_neg]; exact fun h => (Finset.mem_erase.mp hj₂).1 h.2
      rw [hz2, add_zero]
    have sB1 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (if i₂ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MB else 0) = -W j₁ i₁ * MB := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
      have hz1 : ∑ i₂ ∈ Finset.univ.erase j₁, ∑ j₂ : Fin m,
          (if i₂ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MB else 0) = 0 :=
        Finset.sum_eq_zero fun i₂ hi₂ => Finset.sum_eq_zero fun j₂ _ => by
          rw [if_neg]; exact fun h => (Finset.mem_erase.mp hi₂).1 h.1
      rw [hz1, add_zero]
      have hrowj₁ := hW.2.1 j₁
      have hrow_split : ∑ j₂ : Fin m, W j₁ j₂ =
          W j₁ i₁ + W j₁ j₁ + ∑ j₂ ∈ (Finset.univ.erase i₁).erase j₁, W j₁ j₂ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hj₁_mem : j₁ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj₁_mem]
        ring
      rw [hW.1 j₁, add_zero] at hrow_split
      have her : ∑ j₂ ∈ (Finset.univ.erase i₁).erase j₁, W j₁ j₂ = -W j₁ i₁ := by linarith
      have hsub_eq : ∑ j₂ : Fin m, (if j₁ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MB else 0) =
          ∑ j₂ ∈ (Finset.univ.erase i₁).erase j₁, W j₁ j₂ * MB := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hj₁_mem : j₁ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj₁_mem]
        simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
        have h2 := Finset.mem_erase.mp hj₂
        have h1 := Finset.mem_erase.mp h2.2
        rw [if_pos ⟨h1.1, h2.1⟩]
      rw [hsub_eq, ← Finset.sum_mul, her]
    have sB2 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (if j₂ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MB else 0) = -W j₁ i₁ * MB := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
      have hz1 : ∑ j₂ ∈ Finset.univ.erase i₁, ∑ i₂ : Fin m,
          (if j₂ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MB else 0) = 0 :=
        Finset.sum_eq_zero fun j₂ hj₂ => Finset.sum_eq_zero fun i₂ _ => by
          rw [if_neg]; exact fun h => (Finset.mem_erase.mp hj₂).1 h.1
      rw [hz1, add_zero]
      have hcoli₁ := hW.2.2 i₁
      have hcol_split : ∑ i₂ : Fin m, W i₂ i₁ =
          W i₁ i₁ + W j₁ i₁ + ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ i₁ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hj₁_mem : j₁ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj₁_mem]
        ring
      rw [hW.1 i₁, zero_add] at hcol_split
      have her : ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ i₁ = -W j₁ i₁ := by linarith
      have hsub_eq : ∑ i₂ : Fin m, (if i₁ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MB else 0) =
          ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ i₁ * MB := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hj₁_mem : j₁ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj₁_mem]
        simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
        have h2 := Finset.mem_erase.mp hi₂
        have h1 := Finset.mem_erase.mp h2.2
        rw [if_pos ⟨h2.1, h1.1⟩]
      rw [hsub_eq, ← Finset.sum_mul, her]
    have sC : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (if i₂ ≠ j₁ ∧ j₂ ≠ i₁ ∧ i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ≠ j₂ then W i₂ j₂ * MC else 0) =
        (W i₁ j₁ + W j₁ i₁) * MC := by
      have hsplit : ∀ i₂ j₂ : Fin m,
          (if i₂ ≠ j₁ ∧ j₂ ≠ i₁ ∧ i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ≠ j₂ then W i₂ j₂ * MC else 0) =
          W i₂ j₂ * MC -
            ((if i₂ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MC else 0) +
             (if i₂ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MC else 0) +
             (if j₂ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MC else 0) +
             (if i₂ = i₁ ∧ j₂ ≠ i₁ then W i₁ j₂ * MC else 0) +
             (if j₂ = j₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ j₁ * MC else 0)) := fun i₂ j₂ => by
        by_cases hij₂ : i₂ = j₂
        · rw [hij₂, hW.1 j₂, zero_mul, zero_sub]
          by_cases h1 : j₂ = i₁ <;> by_cases h2 : j₂ = j₁ <;>
            simp [h1, h2, h11, h11.symm]
        · by_cases hi₂₁ : i₂ = i₁
          · by_cases hj₂₁ : j₂ = j₁
            · subst hi₂₁; subst hj₂₁; simp [h11, h11.symm]
            · have hj₂i₁ : j₂ ≠ i₁ := by rw [← hi₂₁]; exact Ne.symm hij₂
              simp [hi₂₁, hj₂₁, hj₂i₁, h11]
          · by_cases hj₂₁ : j₂ = j₁
            · have hi₂j₁ : i₂ ≠ j₁ := by rw [← hj₂₁]; exact hij₂
              simp [hi₂₁, hj₂₁, hi₂j₁, h11.symm]
            · by_cases hi₂j₁ : i₂ = j₁ <;> by_cases hj₂i₁ : j₂ = i₁
              · simp [hi₂j₁, hj₂i₁]
              · simp [hi₂j₁, hj₂i₁, h11.symm, hj₂₁]
              · simp [hi₂j₁, hj₂i₁, h11, hi₂₁]
              · simp [hi₂₁, hj₂₁, hi₂j₁, hj₂i₁, hij₂]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s_all : ∑ i₂ : Fin m, ∑ j₂ : Fin m, W i₂ j₂ * MC = 0 := by
        simp_rw [← Finset.sum_mul, hsum_all, zero_mul]
      have sC1 : ∑ i₂ : Fin m, ∑ j₂ : Fin m, (if i₂ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MC else 0) =
          W j₁ i₁ * MC := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
        have hz1 : ∑ i₂ ∈ Finset.univ.erase j₁, ∑ j₂ : Fin m,
            (if i₂ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MC else 0) = 0 :=
          Finset.sum_eq_zero fun i₂ hi₂ => Finset.sum_eq_zero fun _ _ =>
            if_neg fun h => (Finset.mem_erase.mp hi₂).1 h.1
        rw [hz1, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), if_pos ⟨rfl, rfl⟩]
        have hz2 : ∑ j₂ ∈ Finset.univ.erase i₁, (if j₁ = j₁ ∧ j₂ = i₁ then W j₁ i₁ * MC else 0) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ => if_neg fun h => (Finset.mem_erase.mp hj₂).1 h.2
        rw [hz2, add_zero]
      have sC2 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (if i₂ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MC else 0) = -W j₁ i₁ * MC := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
        have hz1 : ∑ i₂ ∈ Finset.univ.erase j₁, ∑ j₂ : Fin m,
            (if i₂ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MC else 0) = 0 :=
          Finset.sum_eq_zero fun i₂ hi₂ => Finset.sum_eq_zero fun _ _ =>
            if_neg fun h => (Finset.mem_erase.mp hi₂).1 h.1
        rw [hz1, add_zero]
        have hrowj₁ := hW.2.1 j₁
        have hrow_split : ∑ j₂ : Fin m, W j₁ j₂ =
            W j₁ i₁ + W j₁ j₁ + ∑ j₂ ∈ (Finset.univ.erase i₁).erase j₁, W j₁ j₂ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩)]
          ring
        rw [hW.1 j₁, add_zero] at hrow_split
        have her : ∑ j₂ ∈ (Finset.univ.erase i₁).erase j₁, W j₁ j₂ = -W j₁ i₁ := by linarith
        have hsub_eq : ∑ j₂ : Fin m, (if j₁ = j₁ ∧ j₂ ≠ i₁ ∧ j₂ ≠ j₁ then W j₁ j₂ * MC else 0) =
            ∑ j₂ ∈ (Finset.univ.erase i₁).erase j₁, W j₁ j₂ * MC := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩)]
          simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j₂ hj₂ =>
            if_pos ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1, (Finset.mem_erase.mp hj₂).1⟩
        rw [hsub_eq, ← Finset.sum_mul, her]
      have sC3 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (if j₂ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MC else 0) = -W j₁ i₁ * MC := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hz1 : ∑ j₂ ∈ Finset.univ.erase i₁, ∑ i₂ : Fin m,
            (if j₂ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MC else 0) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ => Finset.sum_eq_zero fun _ _ =>
            if_neg fun h => (Finset.mem_erase.mp hj₂).1 h.1
        rw [hz1, add_zero]
        have hcoli₁ := hW.2.2 i₁
        have hcol_split : ∑ i₂ : Fin m, W i₂ i₁ =
            W i₁ i₁ + W j₁ i₁ + ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ i₁ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩)]
          ring
        rw [hW.1 i₁, zero_add] at hcol_split
        have her : ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ i₁ = -W j₁ i₁ := by linarith
        have hsub_eq : ∑ i₂ : Fin m, (if i₁ = i₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ i₁ * MC else 0) =
            ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ i₁ * MC := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩)]
          simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun i₂ hi₂ =>
            if_pos ⟨(Finset.mem_erase.mp hi₂).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1⟩
        rw [hsub_eq, ← Finset.sum_mul, her]
      have sC4 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (if i₂ = i₁ ∧ j₂ ≠ i₁ then W i₁ j₂ * MC else 0) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hz1 : ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin m,
            (if i₂ = i₁ ∧ j₂ ≠ i₁ then W i₁ j₂ * MC else 0) = 0 :=
          Finset.sum_eq_zero fun i₂ hi₂ => Finset.sum_eq_zero fun _ _ =>
            if_neg fun h => (Finset.mem_erase.mp hi₂).1 h.1
        rw [hz1, add_zero]
        have hsub_eq : ∑ j₂ : Fin m, (if i₁ = i₁ ∧ j₂ ≠ i₁ then W i₁ j₂ * MC else 0) =
            ∑ j₂ : Fin m, W i₁ j₂ * MC := by
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          by_cases hj : j₂ = i₁
          · rw [hj, hW.1 i₁]; simp
          · simp [hj]
        rw [hsub_eq, ← Finset.sum_mul, hW.2.1 i₁, zero_mul]
      have sC5 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (if j₂ = j₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ j₁ * MC else 0) = -W i₁ j₁ * MC := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
        have hz1 : ∑ j₂ ∈ Finset.univ.erase j₁, ∑ i₂ : Fin m,
            (if j₂ = j₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ j₁ * MC else 0) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ => Finset.sum_eq_zero fun _ _ =>
            if_neg fun h => (Finset.mem_erase.mp hj₂).1 h.1
        rw [hz1, add_zero]
        have hcolj₁ := hW.2.2 j₁
        have hcol_split : ∑ i₂ : Fin m, W i₂ j₁ =
            W i₁ j₁ + W j₁ j₁ + ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ j₁ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩)]
          ring
        rw [hW.1 j₁, add_zero] at hcol_split
        have her : ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ j₁ = -W i₁ j₁ := by linarith
        have hsub_eq : ∑ i₂ : Fin m, (if j₁ = j₁ ∧ i₂ ≠ j₁ ∧ i₂ ≠ i₁ then W i₂ j₁ * MC else 0) =
            ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, W i₂ j₁ * MC := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩)]
          simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun i₂ hi₂ =>
            if_pos ⟨(Finset.mem_erase.mp hi₂).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1⟩
        rw [hsub_eq, ← Finset.sum_mul, her]
      rw [s_all, sC1, sC2, sC3, sC4, sC5]
      ring
    rw [sA, sB1, sB2, sC]
    ring
  have houter : ∀ i₁ j₁ : Fin m,
      (∑ i₂ : Fin m, ∑ j₂ : Fin m,
        W i₁ j₁ * W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ) =
      W i₁ j₁ ^ 2 * MC + W i₁ j₁ * W j₁ i₁ * (MA - 2 * MB + MC) := fun i₁ j₁ => by
    have hfac : (∑ i₂ : Fin m, ∑ j₂ : Fin m,
        W i₁ j₁ * W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ) =
        W i₁ j₁ * ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [hfac]
    by_cases h11 : i₁ = j₁
    · subst h11; simp [hW.1 i₁]
    · rw [hinner i₁ j₁ h11]; ring
  calc ∑ i₁ : Fin m, ∑ j₁ : Fin m,
        ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          W i₁ j₁ * W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ
      = ∑ i₁ : Fin m, ∑ j₁ : Fin m,
          (W i₁ j₁ ^ 2 * MC + W i₁ j₁ * W j₁ i₁ * (MA - 2 * MB + MC)) :=
        Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => houter i₁ j₁
    _ = (∑ i₁ : Fin m, ∑ j₁ : Fin m, W i₁ j₁ ^ 2 * MC) +
          (∑ i₁ : Fin m, ∑ j₁ : Fin m, W i₁ j₁ * W j₁ i₁ * (MA - 2 * MB + MC)) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i₁ : Fin m, ∑ j₁ : Fin m, W i₁ j₁ ^ 2) * MC +
          (∑ i₁ : Fin m, ∑ j₁ : Fin m, W i₁ j₁ * W j₁ i₁) * (MA - 2 * MB + MC) := by
        congr 1 <;> simp_rw [← Finset.sum_mul]

/-- `skew0` block eigenvalue (`3 ≤ m`, `Wᵀ = -W`): `P_{m-2} + 2 * b* * P_{m-3} > 0`. -/
lemma hessianQuad_XStar_skew0 {m : ℕ} (hm : 3 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsZeroRowColDiag W) (hskew : Wᵀ = -W) :
    hessianQuad (XStar (m + 1)) (VWOnly W) =
      (P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3)) *
        frobNormSq (VWOnly W) := by
  have htr : ∑ i : Fin m, ∑ j : Fin m, W i j * W j i =
      -(∑ i : Fin m, ∑ j : Fin m, W i j ^ 2) := by
    have hneg : ∀ i j : Fin m, W i j * W j i = -(W i j ^ 2) := fun i j => by
      have hij : W j i = -W i j := by
        simpa using congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hskew
      rw [hij]; ring
    simp_rw [hneg, Finset.sum_neg_distrib]
  rw [hessianQuad_XStar_VWOnly hm hW, htr, frobNormSq_VWOnly]
  ring

lemma skew0_coeff_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) := by
  have hb := bStar_pos (by omega : 4 ≤ m + 1)
  have hp1 := P_minor_pos (by omega : 4 ≤ m + 1) (m - 2)
  have hp2 := P_minor_pos (by omega : 4 ≤ m + 1) (m - 3)
  positivity

/-- `sym0` block eigenvalue (`4 ≤ m`, `Wᵀ = W`): `P_{m-2} + 2 * b* * P_{m-3} + 2 * (b*)^2 * P_{m-4} > 0`. -/
lemma hessianQuad_XStar_sym0 {m : ℕ} (hm : 4 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsZeroRowColDiag W) (hsym : Wᵀ = W) :
    hessianQuad (XStar (m + 1)) (VWOnly W) =
      (P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
        2 * (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4)) *
        frobNormSq (VWOnly W) := by
  have htr : ∑ i : Fin m, ∑ j : Fin m, W i j * W j i =
      ∑ i : Fin m, ∑ j : Fin m, W i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : W j i = W i j := by
      simpa using congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hsym
    rw [hij]; ring
  have h := hessianQuad_XStar_VWOnly (by omega : 3 ≤ m) hW
  dsimp only at h
  rw [if_pos hm] at h
  rw [h, htr, frobNormSq_VWOnly]
  ring

lemma sym0_coeff_pos {m : ℕ} (hm : 4 ≤ m) :
    0 < P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
      2 * (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4) := by
  have hb := bStar_pos (by omega : 4 ≤ m + 1)
  have hp1 := P_minor_pos (by omega : 4 ≤ m + 1) (m - 2)
  have hp2 := P_minor_pos (by omega : 4 ≤ m + 1) (m - 3)
  have hp3 := P_minor_pos (by omega : 4 ≤ m + 1) (m - 4)
  positivity

/-- Swapping `(i₁, i₂)` and `(j₁, j₂)` simultaneously leaves `cofactor2` invariant. -/
lemma cofactor2_swap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₁ i₂ j₁ j₂ : Fin n) :
    cofactor2 A i₂ i₁ j₂ j₁ = cofactor2 A i₁ i₂ j₁ j₂ := by
  unfold cofactor2
  by_cases h : j₁ = j₂ ∨ i₁ = i₂
  · have h' : j₂ = j₁ ∨ i₂ = i₁ := by tauto
    rw [if_pos h', if_pos h]
  · have h' : ¬(j₂ = j₁ ∨ i₂ = i₁) := by tauto
    rw [if_neg h', if_neg h]
    refine Finset.sum_congr (Finset.ext fun σ => by simp [Finset.mem_filter, and_comm]) fun σ _ => ?_
    rw [show (Finset.univ.erase j₂).erase j₁ = (Finset.univ.erase j₁).erase j₂ from
      Finset.ext fun r => by simp [Finset.mem_erase]; tauto]

lemma cofactor2_XStar_col0_row0 {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    cofactor2 (XStar (m + 1)) i.succ 0 0 j.succ =
      (bStar (m + 1)) ^ (m - 1) *
        if i = j then (derangement (m - 1) : ℝ)
        else (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ) := by
  rw [cofactor2_swap]
  exact cofactor2_XStar_row0_col0 hm i j

lemma cofactor2_XStar_row0_W_sym {m : ℕ} (hm : 3 ≤ m) {k j l : Fin m} (hjl : j ≠ l) :
    cofactor2 (XStar (m + 1)) k.succ 0 j.succ l.succ =
      aStar (m + 1) * (bStar (m + 1)) ^ (m - 2) *
        if k = l ∨ k = j then (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)
        else (derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) +
          (derangement (m - 3) : ℝ) := by
  rw [cofactor2_swap]
  exact cofactor2_XStar_row0_W hm hjl.symm

lemma cofactor2_XStar_col0_W {m : ℕ} (hm : 3 ≤ m) {k i l : Fin m} (hil : i ≠ l) :
    cofactor2 (XStar (m + 1)) i.succ l.succ 0 k.succ =
      aStar (m + 1) * (bStar (m + 1)) ^ (m - 2) *
        if k = i ∨ k = l then (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)
        else (derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) +
          (derangement (m - 3) : ℝ) := by
  have htr := cofactor2_transpose (XStar (m + 1)) 0 k.succ i.succ l.succ
  have hsym : (XStar (m + 1))ᵀ = XStar (m + 1) := brualdiLine_transpose (m + 1) (tStar (m + 1))
  rw [hsym] at htr
  rw [← htr]
  exact cofactor2_XStar_row0_W hm hil

noncomputable def stdR1 (m : ℕ) : ℝ := (bStar (m + 1)) ^ (m - 1) * (derangement (m - 1) : ℝ)
noncomputable def stdR2 (m : ℕ) : ℝ :=
  (bStar (m + 1)) ^ (m - 1) * ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))
noncomputable def stdN1 (m : ℕ) : ℝ :=
  aStar (m + 1) * (bStar (m + 1)) ^ (m - 2) *
    ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))
noncomputable def stdN2 (m : ℕ) : ℝ :=
  aStar (m + 1) * (bStar (m + 1)) ^ (m - 2) *
    ((derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) + (derangement (m - 3) : ℝ))
noncomputable def stdMA (m : ℕ) : ℝ := P_minor (m + 1) (m - 2)
noncomputable def stdMB (m : ℕ) : ℝ :=
  P_minor (m + 1) (m - 2) + bStar (m + 1) * P_minor (m + 1) (m - 3)
noncomputable def stdMC (m : ℕ) : ℝ :=
  if 4 ≤ m then
    P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
      (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4)
  else 0

noncomputable def stdCRow (m : ℕ) (_α β p q : ℝ) : ℝ :=
  β * (stdR1 m - stdR2 m) + (((m : ℝ) - 1) * stdN1 m - ((m : ℝ) - 2) * stdN2 m) * p -
    (stdN1 m + ((m : ℝ) - 2) * stdN2 m) * q

noncomputable def stdCCol (m : ℕ) (α β p q : ℝ) : ℝ := stdCRow m β α q p

noncomputable def stdCW1 (m : ℕ) (α β p q : ℝ) : ℝ :=
  α * (stdN1 m - stdN2 m) - β * stdN2 m + q * stdMA m +
    (((m : ℝ) - 2) * q - (p + q)) * stdMB m - ((m : ℝ) - 3) * (p + q) * stdMC m

noncomputable def stdCW2 (m : ℕ) (α β p q : ℝ) : ℝ := stdCW1 m β α q p

lemma cofactor2_sum_VStdParam_row0 {m : ℕ} (hm : 3 ≤ m) (α β p q : ℝ) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) (j₂ : Fin m) :
    ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
      VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ 0 j₁ j₂.succ =
      stdCRow m α β p q * u j₂ := by
  rw [Fin.sum_univ_succ]
  have h0_row : ∑ j₁ : Fin (m + 1),
      VStdParam α β p q u 0 j₁ * cofactor2 (XStar (m + 1)) 0 0 j₁ j₂.succ = 0 :=
    Finset.sum_eq_zero fun j₁ _ => by simp [cofactor2]
  rw [h0_row, zero_add]
  simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
  have s_col0 : ∑ i₁ : Fin m,
      VStdParam α β p q u i₁.succ 0 * cofactor2 (XStar (m + 1)) i₁.succ 0 0 j₂.succ =
      β * (stdR1 m - stdR2 m) * u j₂ := by
    have heq' : ∀ i₁ : Fin m,
        VStdParam α β p q u i₁.succ 0 * cofactor2 (XStar (m + 1)) i₁.succ 0 0 j₂.succ =
        β * stdR2 m * u i₁ + (if i₁ = j₂ then β * (stdR1 m - stdR2 m) * u j₂ else 0) := fun i₁ => by
      simp only [VStdParam, blockMat_succ_zero]
      rw [cofactor2_XStar_col0_row0 hm i₁ j₂]
      by_cases hij : i₁ = j₂
      · subst hij; simp only [↓reduceIte, stdR1, stdR2]; ring
      · simp only [hij, ↓reduceIte, stdR2, add_zero]; ring
    simp_rw [heq', Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero, zero_add]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂), if_pos rfl]
    have hz : (∑ i₁ ∈ Finset.univ.erase j₂,
        (if i₁ = j₂ then β * (stdR1 m - stdR2 m) * u j₂ else 0)) = 0 :=
      Finset.sum_eq_zero fun i₁ hi₁ => if_neg (Finset.mem_erase.mp hi₁).1
    rw [hz, add_zero]
  have s_W : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
      VStdParam α β p q u i₁.succ j₁.succ * cofactor2 (XStar (m + 1)) i₁.succ 0 j₁.succ j₂.succ =
      ((((m : ℝ) - 1) * stdN1 m - ((m : ℝ) - 2) * stdN2 m) * p -
        (stdN1 m + ((m : ℝ) - 2) * stdN2 m) * q) * u j₂ := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
    have hzj : ∑ i₁ : Fin m,
        VStdParam α β p q u i₁.succ j₂.succ * cofactor2 (XStar (m + 1)) i₁.succ 0 j₂.succ j₂.succ = 0 :=
      Finset.sum_eq_zero fun i₁ _ => by simp [cofactor2]
    rw [hzj, zero_add]
    have hinner : ∀ j₁ ∈ Finset.univ.erase j₂,
        (∑ i₁ : Fin m,
          VStdParam α β p q u i₁.succ j₁.succ * cofactor2 (XStar (m + 1)) i₁.succ 0 j₁.succ j₂.succ) =
        p * (stdN1 m - stdN2 m) * u j₂ + (q * stdN1 m + ((m : ℝ) - 2) * q * stdN2 m - p * stdN2 m) * u j₁ :=
      fun j₁ hj₁ => by
        have hjl : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₁).1
        have hterm : ∀ i₁ : Fin m,
            VStdParam α β p q u i₁.succ j₁.succ * cofactor2 (XStar (m + 1)) i₁.succ 0 j₁.succ j₂.succ =
            (p * u i₁ + q * u j₁) * stdN2 m +
              (if i₁ = j₂ then (p * u j₂ + q * u j₁) * (stdN1 m - stdN2 m) else 0) -
              (if i₁ = j₁ then (p * u j₁ + q * u j₁) * stdN2 m else 0) := fun i₁ => by
          simp only [VStdParam, blockMat_succ_succ, Matrix.of_apply,
            cofactor2_XStar_row0_W_sym hm hjl]
          by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₁ = j₂
          · exfalso; exact hjl (h1.symm.trans h2)
          · subst h1; rw [if_pos rfl, if_neg h2, if_pos rfl]; ring
          · subst h2; rw [if_neg hjl.symm, if_pos (by left; rfl), if_pos rfl, if_neg hjl.symm]
            dsimp only [stdN1, stdN2]; ring
          · rw [if_neg h1, if_neg (by tauto), if_neg h2, if_neg h1]
            dsimp only [stdN1, stdN2]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : ∑ i₁ : Fin m, (p * u i₁ + q * u j₁) * stdN2 m = (m : ℝ) * q * stdN2 m * u j₁ := by
          have hex : ∀ i₁ : Fin m, (p * u i₁ + q * u j₁) * stdN2 m =
              p * stdN2 m * u i₁ + q * stdN2 m * u j₁ := fun i₁ => by ring
          simp_rw [hex, Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero, zero_add,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
        have s2 : ∑ i₁ : Fin m, (if i₁ = j₂ then (p * u j₂ + q * u j₁) * (stdN1 m - stdN2 m) else 0) =
            (p * u j₂ + q * u j₁) * (stdN1 m - stdN2 m) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂), if_pos rfl]
          have hz : (∑ i₁ ∈ Finset.univ.erase j₂,
              (if i₁ = j₂ then (p * u j₂ + q * u j₁) * (stdN1 m - stdN2 m) else 0)) = 0 :=
            Finset.sum_eq_zero fun i₁ hi₁ => if_neg (Finset.mem_erase.mp hi₁).1
          rw [hz, add_zero]
        have s3 : ∑ i₁ : Fin m, (if i₁ = j₁ then (p * u j₁ + q * u j₁) * stdN2 m else 0) =
            (p * u j₁ + q * u j₁) * stdN2 m := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁), if_pos rfl]
          have hz : (∑ i₁ ∈ Finset.univ.erase j₁,
              (if i₁ = j₁ then (p * u j₁ + q * u j₁) * stdN2 m else 0)) = 0 :=
            Finset.sum_eq_zero fun i₁ hi₁ => if_neg (Finset.mem_erase.mp hi₁).1
          rw [hz, add_zero]
        rw [s1, s2, s3]
        ring
    rw [Finset.sum_congr rfl fun j₁ hj₁ => hinner j₁ hj₁, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₂), Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have her : ∑ j₁ ∈ Finset.univ.erase j₂, u j₁ = -u j₂ := by
      have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j₂)
      linarith [hu]
    have hm1_rel : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ m)
    rw [her, hm1_rel]
    ring
  rw [s_col0, s_W]
  simp only [stdCRow]
  ring

lemma cofactor2_sum_VStdParam_col0 {m : ℕ} (hm : 3 ≤ m) (α β p q : ℝ) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) (i₂ : Fin m) :
    ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
      VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0 =
      stdCCol m α β p q * u i₂ := by
  have htr : ∀ i₁ j₁ : Fin (m + 1),
      VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0 =
      VStdParam β α q p u j₁ i₁ * cofactor2 (XStar (m + 1)) j₁ 0 i₁ i₂.succ := fun i₁ j₁ => by
    have hV : VStdParam α β p q u i₁ j₁ = VStdParam β α q p u j₁ i₁ := by
      induction i₁ using Fin.cases with
      | zero => induction j₁ using Fin.cases <;> simp [VStdParam]
      | succ i₁ =>
        induction j₁ using Fin.cases with
        | zero => simp [VStdParam]
        | succ j₁ =>
          simp only [VStdParam, blockMat_succ_succ, Matrix.of_apply, eq_comm]
          by_cases hij : i₁ = j₁ <;> simp [hij]; ring
    have hc : cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0 =
        cofactor2 (XStar (m + 1)) j₁ 0 i₁ i₂.succ := by
      have h := cofactor2_transpose (XStar (m + 1)) j₁ 0 i₁ i₂.succ
      have hsym : (XStar (m + 1))ᵀ = XStar (m + 1) := brualdiLine_transpose (m + 1) (tStar (m + 1))
      rw [hsym] at h
      exact h.symm
    rw [hV, hc]
  simp_rw [htr]
  rw [Finset.sum_comm]
  exact cofactor2_sum_VStdParam_row0 hm β α q p hu i₂

lemma cofactor2_sum_VStdParam_W {m : ℕ} (hm : 3 ≤ m) (α β p q : ℝ) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) {i₂ j₂ : Fin m} (h11 : i₂ ≠ j₂) :
    ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
      VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂.succ =
      stdCW1 m α β p q * u i₂ + stdCW2 m α β p q * u j₂ := by
  rw [Fin.sum_univ_succ]
  have h00 : VStdParam α β p q u 0 0 * cofactor2 (XStar (m + 1)) 0 i₂.succ 0 j₂.succ = 0 := by
    simp [VStdParam]
  have s_row0 : ∑ j₁ : Fin (m + 1),
      VStdParam α β p q u 0 j₁ * cofactor2 (XStar (m + 1)) 0 i₂.succ j₁ j₂.succ =
      α * (stdN1 m - stdN2 m) * u i₂ - α * stdN2 m * u j₂ := by
    rw [Fin.sum_univ_succ, h00, zero_add]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
    have hzj : VStdParam α β p q u 0 j₂.succ *
        cofactor2 (XStar (m + 1)) 0 i₂.succ j₂.succ j₂.succ = 0 := by simp [cofactor2]
    rw [hzj, zero_add]
    have heq : ∀ j₁ ∈ Finset.univ.erase j₂,
        VStdParam α β p q u 0 j₁.succ * cofactor2 (XStar (m + 1)) 0 i₂.succ j₁.succ j₂.succ =
        α * stdN2 m * u j₁ + (if j₁ = i₂ then α * (stdN1 m - stdN2 m) * u i₂ else 0) :=
      fun j₁ hj₁ => by
        have hjl : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₁).1
        simp only [VStdParam, blockMat_zero_succ]
        rw [cofactor2_XStar_row0_W hm hjl]
        by_cases hi : i₂ = j₁
        · subst hi; rw [if_pos (by left; rfl), if_pos rfl]; dsimp only [stdN1, stdN2]; ring
        · rw [if_neg (by tauto), if_neg (Ne.symm hi)]; dsimp only [stdN1, stdN2]; ring
    rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have her : ∑ j₁ ∈ Finset.univ.erase j₂, u j₁ = -u j₂ := by
      have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j₂)
      linarith [hu]
    have hi₂_mem : i₂ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨h11, Finset.mem_univ _⟩
    have hsplit_if : (∑ j₁ ∈ Finset.univ.erase j₂,
        (if j₁ = i₂ then α * (stdN1 m - stdN2 m) * u i₂ else 0)) =
        α * (stdN1 m - stdN2 m) * u i₂ := by
      rw [← Finset.add_sum_erase _ _ hi₂_mem, if_pos rfl]
      have hz : (∑ j₁ ∈ (Finset.univ.erase j₂).erase i₂,
          (if j₁ = i₂ then α * (stdN1 m - stdN2 m) * u i₂ else 0)) = 0 :=
        Finset.sum_eq_zero fun j₁ hj₁ => if_neg (Finset.mem_erase.mp hj₁).1
      rw [hz, add_zero]
    rw [her, hsplit_if]
    ring
  have s_col0 : ∑ i₁ : Fin m,
      VStdParam α β p q u i₁.succ 0 * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ 0 j₂.succ =
      β * (stdN1 m - stdN2 m) * u j₂ - β * stdN2 m * u i₂ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
    have hzi : VStdParam α β p q u i₂.succ 0 *
        cofactor2 (XStar (m + 1)) i₂.succ i₂.succ 0 j₂.succ = 0 := by simp [cofactor2]
    rw [hzi, zero_add]
    have heq : ∀ i₁ ∈ Finset.univ.erase i₂,
        VStdParam α β p q u i₁.succ 0 * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ 0 j₂.succ =
        β * stdN2 m * u i₁ + (if i₁ = j₂ then β * (stdN1 m - stdN2 m) * u j₂ else 0) :=
      fun i₁ hi₁ => by
        have hil : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₁).1
        simp only [VStdParam, blockMat_succ_zero]
        rw [cofactor2_XStar_col0_W hm hil]
        by_cases hj : j₂ = i₁
        · subst hj; rw [if_pos (by left; rfl), if_pos rfl]; dsimp only [stdN1, stdN2]; ring
        · rw [if_neg (by tauto), if_neg (Ne.symm hj)]; dsimp only [stdN1, stdN2]; ring
    rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have her : ∑ i₁ ∈ Finset.univ.erase i₂, u i₁ = -u i₂ := by
      have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₂)
      linarith [hu]
    have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
    have hsplit_if : (∑ i₁ ∈ Finset.univ.erase i₂,
        (if i₁ = j₂ then β * (stdN1 m - stdN2 m) * u j₂ else 0)) =
        β * (stdN1 m - stdN2 m) * u j₂ := by
      rw [← Finset.add_sum_erase _ _ hj₂_mem, if_pos rfl]
      have hz : (∑ i₁ ∈ (Finset.univ.erase i₂).erase j₂,
          (if i₁ = j₂ then β * (stdN1 m - stdN2 m) * u j₂ else 0)) = 0 :=
        Finset.sum_eq_zero fun i₁ hi₁ => if_neg (Finset.mem_erase.mp hi₁).1
      rw [hz, add_zero]
    rw [her, hsplit_if]
    ring
  have s_W : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
      VStdParam α β p q u i₁.succ j₁.succ * cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ =
      (q * stdMA m + (((m : ℝ) - 2) * q - (p + q)) * stdMB m - ((m : ℝ) - 3) * (p + q) * stdMC m) * u i₂ +
        (p * stdMA m + (((m : ℝ) - 2) * p - (p + q)) * stdMB m - ((m : ℝ) - 3) * (p + q) * stdMC m) * u j₂ := by
    let W : Fin m → Fin m → ℝ := fun i₁ j₁ => if i₁ = j₁ then 0 else p * u i₁ + q * u j₁
    have hW_diag : ∀ i : Fin m, W i i = 0 := fun i => if_pos rfl
    have hW_all : ∑ i₁ : Fin m, ∑ j₁ : Fin m, W i₁ j₁ = 0 := by
      have hterm : ∀ i₁ j₁ : Fin m, W i₁ j₁ =
          (p * u i₁ + q * u j₁) - (if i₁ = j₁ then (p + q) * u i₁ else 0) := fun i₁ j₁ => by
        by_cases hij : i₁ = j₁
        · subst hij; simp [W]; ring
        · simp [W, hij]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ i₁ : Fin m, ∑ _j₁ : Fin m, p * u i₁ = 0 := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hu, mul_zero]
      have s2 : ∑ _i₁ : Fin m, ∑ j₁ : Fin m, q * u j₁ = 0 := by
        simp only [← Finset.mul_sum, hu, mul_zero, Finset.sum_const_zero]
      have s3 : ∑ i₁ : Fin m, ∑ j₁ : Fin m, (if i₁ = j₁ then (p + q) * u i₁ else 0) = 0 := by
        have hi : ∀ i₁ : Fin m, ∑ j₁ : Fin m, (if i₁ = j₁ then (p + q) * u i₁ else 0) =
            (p + q) * u i₁ := fun i₁ => by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), if_pos rfl]
          have hz : (∑ j₁ ∈ Finset.univ.erase i₁,
              (if i₁ = j₁ then (p + q) * u i₁ else 0)) = 0 :=
            Finset.sum_eq_zero fun j₁ hj₁ => if_neg (Finset.mem_erase.mp hj₁).1.symm
          rw [hz, add_zero]
        simp_rw [hi, ← Finset.mul_sum, hu, mul_zero]
      rw [s1, s2, s3, add_zero, sub_zero]
    have hclass : ∀ i₁ j₁ : Fin m,
        VStdParam α β p q u i₁.succ j₁.succ *
            cofactor2 (XStar (m + 1)) i₁.succ i₂.succ j₁.succ j₂.succ =
          (if i₁ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMA m else 0) +
          (if i₁ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMB m else 0) +
          (if j₁ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMB m else 0) +
          (if i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ≠ j₁ then W i₁ j₁ * stdMC m else 0) := by
      intro i₁ j₁
      rw [cofactor2_swap]
      have hV : VStdParam α β p q u i₁.succ j₁.succ = W i₁ j₁ := by
        simp [VStdParam, W]
      rw [hV]
      by_cases hi₁₂ : i₁ = i₂
      · rw [hi₁₂, hW_diag i₂]; simp [cofactor2, h11]
      · by_cases hj₁₂ : j₁ = j₂
        · rw [hj₁₂, hW_diag j₂]; simp [cofactor2, h11.symm]
        · by_cases hij₁ : i₁ = j₁
          · rw [hij₁, hW_diag j₁]; simp [hj₁₂]
          · by_cases hi₁j₂ : i₁ = j₂ <;> by_cases hj₁i₂ : j₁ = i₂
            · have hc := cofactor2_XStar_orbitA hm h11
              rw [hi₁j₂, hj₁i₂]
              change W j₂ i₂ * cofactor2 (XStar (m + 1)) i₂.succ j₂.succ j₂.succ i₂.succ = _
              rw [hc]
              simp [h11, h11.symm, stdMA]
            · have hc := cofactor2_XStar_orbitB1 hm h11 (Ne.symm hj₁i₂) (Ne.symm hj₁₂)
              rw [hi₁j₂]
              change W j₂ j₁ * cofactor2 (XStar (m + 1)) i₂.succ j₂.succ j₂.succ j₁.succ = _
              rw [hc]
              simp [h11.symm, hj₁₂, hj₁i₂, stdMB]
            · have hc := cofactor2_XStar_orbitB2 hm (Ne.symm hi₁₂) h11 hi₁j₂
              rw [hj₁i₂]
              change W i₁ i₂ * cofactor2 (XStar (m + 1)) i₂.succ i₁.succ j₂.succ i₂.succ = _
              rw [hc]
              simp [h11, hi₁₂, hi₁j₂, stdMB]
            · have hm4 : 4 ≤ m := by
                have hc4 := Fintype.card_le_of_injective
                  (fun k : Fin 4 => ![i₂, i₁, j₂, j₁] k) (fun a b hab => by
                    fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
                simpa using hc4
              have hc := cofactor2_XStar_orbitC hm4 (Ne.symm hi₁₂) h11 (Ne.symm hj₁i₂)
                hi₁j₂ hij₁ (Ne.symm hj₁₂)
              dsimp only [stdMC]; rw [if_pos hm4, hc]
              simp [hi₁₂, hj₁₂, hi₁j₂, hj₁i₂, hij₁]
    simp_rw [hclass, Finset.sum_add_distrib]
    have her_both : ∑ x ∈ (Finset.univ.erase i₂).erase j₂, u x = -(u i₂ + u j₂) := by
      have h1 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₂)
      have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₂) u hj₂_mem
      linarith [hu]
    have hcard_both : (((Finset.univ.erase i₂).erase j₂ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 2 := by
      have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₂),
        Finset.card_fin, show m - 1 - 1 = m - 2 by omega]
      simpa using Nat.cast_sub (by omega : 2 ≤ m)
    have sA : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
        (if i₁ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMA m else 0) =
        (p * u j₂ + q * u i₂) * stdMA m := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
      have hz1 : ∑ i₁ ∈ Finset.univ.erase j₂, ∑ j₁ : Fin m,
          (if i₁ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMA m else 0) = 0 :=
        Finset.sum_eq_zero fun i₁ hi₁ => Finset.sum_eq_zero fun _ _ =>
          if_neg fun h => (Finset.mem_erase.mp hi₁).1 h.1
      rw [hz1, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂), if_pos ⟨rfl, rfl⟩]
      have hz2 : (∑ j₁ ∈ Finset.univ.erase i₂,
          (if j₂ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMA m else 0)) = 0 :=
        Finset.sum_eq_zero fun j₁ hj₁ => if_neg fun h => (Finset.mem_erase.mp hj₁).1 h.2
      rw [hz2, add_zero]; simp [W, h11.symm]
    have sB1 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
        (if i₁ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMB m else 0) =
        (((m : ℝ) - 2) * p * u j₂ - q * (u i₂ + u j₂)) * stdMB m := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
      have hz1 : ∑ i₁ ∈ Finset.univ.erase j₂, ∑ j₁ : Fin m,
          (if i₁ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMB m else 0) = 0 :=
        Finset.sum_eq_zero fun i₁ hi₁ => Finset.sum_eq_zero fun _ _ =>
          if_neg fun h => (Finset.mem_erase.mp hi₁).1 h.1
      rw [hz1, add_zero]
      have hsub_eq : ∑ j₁ : Fin m, (if j₂ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMB m else 0) =
          ∑ j₁ ∈ (Finset.univ.erase i₂).erase j₂, (p * u j₂ + q * u j₁) * stdMB m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
        have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj₂_mem]
        simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        have h2 := Finset.mem_erase.mp hj₁
        have h1 := Finset.mem_erase.mp h2.2
        rw [if_pos ⟨h1.1, h2.1⟩]; simp [W, h2.1.symm]
      rw [hsub_eq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_both, ← Finset.mul_sum, her_both]
      ring
    have sB2 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
        (if j₁ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMB m else 0) =
        (((m : ℝ) - 2) * q * u i₂ - p * (u i₂ + u j₂)) * stdMB m := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
      have hz1 : ∑ j₁ ∈ Finset.univ.erase i₂, ∑ i₁ : Fin m,
          (if j₁ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMB m else 0) = 0 :=
        Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun _ _ =>
          if_neg fun h => (Finset.mem_erase.mp hj₁).1 h.1
      rw [hz1, add_zero]
      have hsub_eq : ∑ i₁ : Fin m, (if i₂ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMB m else 0) =
          ∑ i₁ ∈ (Finset.univ.erase i₂).erase j₂, (p * u i₁ + q * u i₂) * stdMB m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
        have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj₂_mem]
        simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
        have h2 := Finset.mem_erase.mp hi₁
        have h1 := Finset.mem_erase.mp h2.2
        rw [if_pos ⟨h2.1, h1.1⟩]; simp [W, h1.1]
      rw [hsub_eq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_both, ← Finset.mul_sum, her_both]
      ring
    have sC : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
        (if i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ≠ j₁ then W i₁ j₁ * stdMC m else 0) =
        -((m : ℝ) - 3) * (p + q) * (u i₂ + u j₂) * stdMC m := by
      have hsplit : ∀ i₁ j₁ : Fin m,
          (if i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ≠ j₁ then W i₁ j₁ * stdMC m else 0) =
          W i₁ j₁ * stdMC m -
            ((if i₁ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMC m else 0) +
             (if i₁ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMC m else 0) +
             (if j₁ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMC m else 0) +
             (if i₁ = i₂ ∧ j₁ ≠ i₂ then W i₂ j₁ * stdMC m else 0) +
             (if j₁ = j₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ j₂ * stdMC m else 0)) := fun i₁ j₁ => by
        by_cases hij₁ : i₁ = j₁
        · rw [hij₁, hW_diag j₁, zero_mul, zero_sub]
          by_cases h1 : j₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;>
            simp [h1, h2, h11, h11.symm]
        · by_cases hi₁₂ : i₁ = i₂
          · by_cases hj₁₂ : j₁ = j₂
            · subst hi₁₂; subst hj₁₂; simp [h11, h11.symm]
            · have hj₁i₂ : j₁ ≠ i₂ := by rw [← hi₁₂]; exact Ne.symm hij₁
              simp [hi₁₂, hj₁₂, hj₁i₂, h11]
          · by_cases hj₁₂ : j₁ = j₂
            · have hi₁j₂ : i₁ ≠ j₂ := by rw [← hj₁₂]; exact hij₁
              simp [hi₁₂, hj₁₂, hi₁j₂, h11.symm]
            · by_cases hi₁j₂ : i₁ = j₂ <;> by_cases hj₁i₂ : j₁ = i₂
              · simp [hi₁j₂, hj₁i₂]
              · simp [hi₁j₂, hj₁i₂, h11.symm, hj₁₂]
              · simp [hi₁j₂, hj₁i₂, h11, hi₁₂]
              · simp [hi₁₂, hj₁₂, hi₁j₂, hj₁i₂, hij₁]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s_all : ∑ i₁ : Fin m, ∑ j₁ : Fin m, W i₁ j₁ * stdMC m = 0 := by
        simp_rw [← Finset.sum_mul, hW_all, zero_mul]
      have sC1 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
          (if i₁ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMC m else 0) =
          (p * u j₂ + q * u i₂) * stdMC m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
        have hz1 : (∑ i₁ ∈ Finset.univ.erase j₂, ∑ j₁ : Fin m,
            (if i₁ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMC m else 0)) = 0 :=
          Finset.sum_eq_zero fun i₁ hi₁ =>
            Finset.sum_eq_zero fun _ _ => if_neg fun h => (Finset.mem_erase.mp hi₁).1 h.1
        rw [hz1, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂), if_pos ⟨rfl, rfl⟩]
        have hz2 : (∑ j₁ ∈ Finset.univ.erase i₂,
            (if j₂ = j₂ ∧ j₁ = i₂ then W j₂ i₂ * stdMC m else 0)) = 0 :=
          Finset.sum_eq_zero fun j₁ hj₁ => if_neg fun h => (Finset.mem_erase.mp hj₁).1 h.2
        rw [hz2, add_zero]; simp [W, h11.symm]
      have sC2 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
          (if i₁ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMC m else 0) =
          (((m : ℝ) - 2) * p * u j₂ - q * (u i₂ + u j₂)) * stdMC m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
        have hz1 : (∑ i₁ ∈ Finset.univ.erase j₂, ∑ j₁ : Fin m,
            (if i₁ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMC m else 0)) = 0 :=
          Finset.sum_eq_zero fun i₁ hi₁ =>
            Finset.sum_eq_zero fun _ _ => if_neg fun h => (Finset.mem_erase.mp hi₁).1 h.1
        rw [hz1, add_zero]
        have hsub_eq : ∑ j₁ : Fin m, (if j₂ = j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ then W j₂ j₁ * stdMC m else 0) =
            ∑ j₁ ∈ (Finset.univ.erase i₂).erase j₂, (p * u j₂ + q * u j₁) * stdMC m := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
          have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hj₂_mem]
          simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
          have h2 := Finset.mem_erase.mp hj₁
          have h1 := Finset.mem_erase.mp h2.2
          rw [if_pos ⟨h1.1, h2.1⟩]; simp [W, h2.1.symm]
        rw [hsub_eq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard_both, ← Finset.mul_sum, her_both]
        ring
      have sC3 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
          (if j₁ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMC m else 0) =
          (((m : ℝ) - 2) * q * u i₂ - p * (u i₂ + u j₂)) * stdMC m := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
        have hz1 : (∑ j₁ ∈ Finset.univ.erase i₂, ∑ i₁ : Fin m,
            (if j₁ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMC m else 0)) = 0 :=
          Finset.sum_eq_zero fun j₁ hj₁ =>
            Finset.sum_eq_zero fun _ _ => if_neg fun h => (Finset.mem_erase.mp hj₁).1 h.1
        rw [hz1, add_zero]
        have hsub_eq : ∑ i₁ : Fin m, (if i₂ = i₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ i₂ * stdMC m else 0) =
            ∑ i₁ ∈ (Finset.univ.erase i₂).erase j₂, (p * u i₁ + q * u i₂) * stdMC m := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
          have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hj₂_mem]
          simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
          have h2 := Finset.mem_erase.mp hi₁
          have h1 := Finset.mem_erase.mp h2.2
          rw [if_pos ⟨h2.1, h1.1⟩]; simp [W, h1.1]
        rw [hsub_eq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard_both, ← Finset.mul_sum, her_both]
        ring
      have sC4 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
          (if i₁ = i₂ ∧ j₁ ≠ i₂ then W i₂ j₁ * stdMC m else 0) =
          (((m : ℝ) - 1) * p - q) * u i₂ * stdMC m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
        have hz1 : (∑ i₁ ∈ Finset.univ.erase i₂, ∑ j₁ : Fin m,
            (if i₁ = i₂ ∧ j₁ ≠ i₂ then W i₂ j₁ * stdMC m else 0)) = 0 :=
          Finset.sum_eq_zero fun i₁ hi₁ =>
            Finset.sum_eq_zero fun _ _ => if_neg fun h => (Finset.mem_erase.mp hi₁).1 h.1
        rw [hz1, add_zero]
        have hsub_eq : ∑ j₁ : Fin m, (if i₂ = i₂ ∧ j₁ ≠ i₂ then W i₂ j₁ * stdMC m else 0) =
            ∑ j₁ ∈ Finset.univ.erase i₂, (p * u i₂ + q * u j₁) * stdMC m := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂),
            if_neg (fun h => h.2 rfl), zero_add]
          refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
          have hj := (Finset.mem_erase.mp hj₁).1
          rw [if_pos ⟨rfl, hj⟩]; simp [W, hj.symm]
        have her_i : ∑ j₁ ∈ Finset.univ.erase i₂, u j₁ = -u i₂ := by
          have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₂)
          linarith [hu]
        have hcard_i : ((Finset.univ.erase i₂ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_fin]
          simpa using Nat.cast_sub (by omega : 1 ≤ m)
        rw [hsub_eq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard_i, ← Finset.mul_sum, her_i]
        ring
      have sC5 : ∑ i₁ : Fin m, ∑ j₁ : Fin m,
          (if j₁ = j₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ j₂ * stdMC m else 0) =
          (((m : ℝ) - 2) * q * u j₂ - p * (u i₂ + u j₂)) * stdMC m := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
        have hz1 : (∑ j₁ ∈ Finset.univ.erase j₂, ∑ i₁ : Fin m,
            (if j₁ = j₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ j₂ * stdMC m else 0)) = 0 :=
          Finset.sum_eq_zero fun j₁ hj₁ =>
            Finset.sum_eq_zero fun _ _ => if_neg fun h => (Finset.mem_erase.mp hj₁).1 h.1
        rw [hz1, add_zero]
        have hsub_eq : ∑ i₁ : Fin m, (if j₂ = j₂ ∧ i₁ ≠ j₂ ∧ i₁ ≠ i₂ then W i₁ j₂ * stdMC m else 0) =
            ∑ i₁ ∈ (Finset.univ.erase i₂).erase j₂, (p * u i₁ + q * u j₂) * stdMC m := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂)]
          have hj₂_mem : j₂ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨h11.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hj₂_mem]
          simp only [true_and, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
          have h2 := Finset.mem_erase.mp hi₁
          have h1 := Finset.mem_erase.mp h2.2
          rw [if_pos ⟨h2.1, h1.1⟩]; simp [W, h2.1]
        rw [hsub_eq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard_both, ← Finset.mul_sum, her_both]
        ring
      rw [s_all, sC1, sC2, sC3, sC4, sC5]
      ring
    rw [sA, sB1, sB2, sC]
    ring
  rw [s_row0]
  simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
  rw [s_col0, s_W]
  simp only [stdCW1, stdCW2]
  ring

/-- Cross-term vanishing `(VStdParam, VWOnly W) = 0` when `IsZeroRowColDiag W`. -/
lemma hessianBilin_XStar_VStdParam_VWOnly {m : ℕ} (hm : 3 ≤ m) (α β p q : ℝ)
    {u : Fin m → ℝ} (hu : ∑ i : Fin m, u i = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsZeroRowColDiag W) :
    hessianBilin (XStar (m + 1)) (VStdParam α β p q u) (VWOnly W) = 0 := by
  rw [hessianBilin_eq_full_sum_cofactor2]
  -- Swap sums so (i₂, j₂) is outer
  have hreord : (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * VWOnly W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂) =
      ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), VWOnly W i₂ j₂ *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
    calc (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * VWOnly W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂)
        = ∑ i₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VWOnly W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VWOnly W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ :=
          Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VWOnly W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VWOnly W i₂ j₂ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), VWOnly W i₂ j₂ *
            ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
              VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hreord, Fin.sum_univ_succ]
  have hrow0_z : ∑ j₂ : Fin (m + 1), VWOnly W 0 j₂ *
      ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ 0 j₁ j₂ = 0 :=
    Finset.sum_eq_zero fun j₂ _ => by induction j₂ using Fin.cases <;> simp [VWOnly]
  have hsplit_col0 : (∑ i₂ : Fin m, ∑ j₂ : Fin (m + 1), VWOnly W i₂.succ j₂ *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂) =
      (∑ i₂ : Fin m, VWOnly W i₂.succ 0 *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0) +
      ∑ i₂ : Fin m, ∑ j₂ : Fin m, VWOnly W i₂.succ j₂.succ *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂.succ := by
    refine (Finset.sum_congr rfl fun i₂ _ => Fin.sum_univ_succ _).trans ?_
    exact Finset.sum_add_distrib
  have hcol0_z : (∑ i₂ : Fin m, VWOnly W i₂.succ 0 *
      ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0) = 0 :=
    Finset.sum_eq_zero fun i₂ _ => by simp [VWOnly]
  rw [hrow0_z, zero_add, hsplit_col0, hcol0_z, zero_add]
  have hterm : ∀ i₂ j₂ : Fin m,
      VWOnly W i₂.succ j₂.succ * ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂.succ =
      stdCW1 m α β p q * (u i₂ * W i₂ j₂) + stdCW2 m α β p q * (u j₂ * W i₂ j₂) := fun i₂ j₂ => by
    simp only [VWOnly, blockMat_succ_succ]
    by_cases h11 : i₂ = j₂
    · rw [h11, hW.1 j₂]; simp
    · rw [cofactor2_sum_VStdParam_W hm α β p q hu h11]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i₂ : Fin m, u i₂ * ∑ j₂ : Fin m, W i₂ j₂ = 0 :=
    Finset.sum_eq_zero fun i₂ _ => by rw [hW.2.1 i₂, mul_zero]
  have s2 : ∑ i₂ : Fin m, ∑ j₂ : Fin m, u j₂ * W i₂ j₂ = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j₂ _ => by rw [← Finset.mul_sum, hW.2.2 j₂, mul_zero]
  rw [s1, s2]; ring

/-- Closed-form quadratic form on `VStdParam α β p q u` (`∑ u = 0`). -/
lemma hessianQuad_XStar_VStdParam {m : ℕ} (hm : 3 ≤ m) (α β p q : ℝ) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) :
    hessianQuad (XStar (m + 1)) (VStdParam α β p q u) =
      (α * stdCRow m α β p q + β * stdCCol m α β p q +
        (((m : ℝ) - 1) * p - q) * stdCW1 m α β p q +
        (((m : ℝ) - 1) * q - p) * stdCW2 m α β p q) * ∑ i : Fin m, u i ^ 2 := by
  rw [← hessianBilin_self, hessianBilin_eq_full_sum_cofactor2]
  have hreord : (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * VStdParam α β p q u i₂ j₂ *
          cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂) =
      ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), VStdParam α β p q u i₂ j₂ *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
    calc (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * VStdParam α β p q u i₂ j₂ *
            cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂)
        = ∑ i₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VStdParam α β p q u i₂ j₂ *
              cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VStdParam α β p q u i₂ j₂ *
              cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VStdParam α β p q u i₂ j₂ *
              cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * VStdParam α β p q u i₂ j₂ *
              cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₂ : Fin (m + 1), ∑ j₂ : Fin (m + 1), VStdParam α β p q u i₂ j₂ *
            ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
              VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂ j₁ j₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hreord, Fin.sum_univ_succ]
  have hrow0 : ∑ j₂ : Fin (m + 1), VStdParam α β p q u 0 j₂ *
      ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ 0 j₁ j₂ =
      α * stdCRow m α β p q * ∑ i : Fin m, u i ^ 2 := by
    rw [Fin.sum_univ_succ]
    have h00 : VStdParam α β p q u 0 0 = 0 := by simp [VStdParam]
    rw [h00, zero_mul, zero_add]
    have hj : ∀ j₂ : Fin m, VStdParam α β p q u 0 j₂.succ *
        (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ 0 j₁ j₂.succ) =
        α * stdCRow m α β p q * u j₂ ^ 2 := fun j₂ => by
      rw [cofactor2_sum_VStdParam_row0 hm α β p q hu j₂]
      simp [VStdParam]; ring
    simp_rw [hj, ← Finset.mul_sum]
  have hcol0 : ∑ i₂ : Fin m, VStdParam α β p q u i₂.succ 0 *
      ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0 =
      β * stdCCol m α β p q * ∑ i : Fin m, u i ^ 2 := by
    have hi : ∀ i₂ : Fin m, VStdParam α β p q u i₂.succ 0 *
        (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0) =
        β * stdCCol m α β p q * u i₂ ^ 2 := fun i₂ => by
      rw [cofactor2_sum_VStdParam_col0 hm α β p q hu i₂]
      simp [VStdParam]; ring
    simp_rw [hi, ← Finset.mul_sum]
  have hW : ∑ i₂ : Fin m, ∑ j₂ : Fin m, VStdParam α β p q u i₂.succ j₂.succ *
      ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
        VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂.succ =
      ((((m : ℝ) - 1) * p - q) * stdCW1 m α β p q +
        (((m : ℝ) - 1) * q - p) * stdCW2 m α β p q) * ∑ i : Fin m, u i ^ 2 := by
    have heq : ∀ i₂ j₂ : Fin m,
        VStdParam α β p q u i₂.succ j₂.succ *
          (∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
            VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂.succ) =
        ((p * u i₂ + q * u j₂) * (stdCW1 m α β p q * u i₂ + stdCW2 m α β p q * u j₂)) -
          (if i₂ = j₂ then (p + q) * (stdCW1 m α β p q + stdCW2 m α β p q) * u i₂ ^ 2 else 0) :=
      fun i₂ j₂ => by
        by_cases hij : i₂ = j₂
        · subst hij; simp [VStdParam]; ring
        · rw [cofactor2_sum_VStdParam_W hm α β p q hu hij]
          simp [VStdParam, hij]
    simp_rw [heq, Finset.sum_sub_distrib]
    have hfull : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (p * u i₂ + q * u j₂) * (stdCW1 m α β p q * u i₂ + stdCW2 m α β p q * u j₂) =
        ((m : ℝ) * p * stdCW1 m α β p q + (m : ℝ) * q * stdCW2 m α β p q) *
          ∑ i : Fin m, u i ^ 2 := by
      have hexp : ∀ i₂ j₂ : Fin m,
          (p * u i₂ + q * u j₂) * (stdCW1 m α β p q * u i₂ + stdCW2 m α β p q * u j₂) =
          p * stdCW1 m α β p q * u i₂ ^ 2 +
            (p * stdCW2 m α β p q + q * stdCW1 m α β p q) * (u i₂ * u j₂) +
            q * stdCW2 m α β p q * u j₂ ^ 2 := fun i₂ j₂ => by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have s1 : ∑ i₂ : Fin m, ∑ _j₂ : Fin m, p * stdCW1 m α β p q * u i₂ ^ 2 =
          (m : ℝ) * p * stdCW1 m α β p q * ∑ i : Fin m, u i ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      have s2 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (p * stdCW2 m α β p q + q * stdCW1 m α β p q) * (u i₂ * u j₂) = 0 := by
        have hi : ∀ i₂ : Fin m, ∑ j₂ : Fin m,
            (p * stdCW2 m α β p q + q * stdCW1 m α β p q) * (u i₂ * u j₂) = 0 := fun i₂ => by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hu, mul_zero, mul_zero]
        simp [hi]
      have s3 : ∑ _i₂ : Fin m, ∑ j₂ : Fin m, q * stdCW2 m α β p q * u j₂ ^ 2 =
          (m : ℝ) * q * stdCW2 m α β p q * ∑ i : Fin m, u i ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      rw [s1, s2, s3]; ring
    have hdiag : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (if i₂ = j₂ then (p + q) * (stdCW1 m α β p q + stdCW2 m α β p q) * u i₂ ^ 2 else 0) =
        (p + q) * (stdCW1 m α β p q + stdCW2 m α β p q) * ∑ i : Fin m, u i ^ 2 := by
      have hi : ∀ i₂ : Fin m, ∑ j₂ : Fin m,
          (if i₂ = j₂ then (p + q) * (stdCW1 m α β p q + stdCW2 m α β p q) * u i₂ ^ 2 else 0) =
          (p + q) * (stdCW1 m α β p q + stdCW2 m α β p q) * u i₂ ^ 2 := fun i₂ => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂), if_pos rfl]
        have hz : (∑ j₂ ∈ Finset.univ.erase i₂,
            (if i₂ = j₂ then (p + q) * (stdCW1 m α β p q + stdCW2 m α β p q) * u i₂ ^ 2 else 0)) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ => if_neg (Finset.mem_erase.mp hj₂).1.symm
        rw [hz, add_zero]
      simp_rw [hi, ← Finset.mul_sum]
    rw [hfull, hdiag]; ring
  rw [hrow0]
  have hsplit_col0 : (∑ i₂ : Fin m, ∑ j₂ : Fin (m + 1), VStdParam α β p q u i₂.succ j₂ *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂) =
      (∑ i₂ : Fin m, VStdParam α β p q u i₂.succ 0 *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ 0) +
      ∑ i₂ : Fin m, ∑ j₂ : Fin m, VStdParam α β p q u i₂.succ j₂.succ *
        ∑ i₁ : Fin (m + 1), ∑ j₁ : Fin (m + 1),
          VStdParam α β p q u i₁ j₁ * cofactor2 (XStar (m + 1)) i₁ i₂.succ j₁ j₂.succ := by
    refine (Finset.sum_congr rfl fun i₂ _ => Fin.sum_univ_succ _).trans ?_
    exact Finset.sum_add_distrib
  rw [hsplit_col0, hcol0, hW]
  ring

lemma hessianQuad_XStar_VStdNeg {m : ℕ} (hm : 3 ≤ m) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) :
    hessianQuad (XStar (m + 1)) (VStdNeg u) =
      2 * (m : ℝ) * ((m : ℝ) * (stdR2 m - stdR1 m) + 2 * (m : ℝ) * stdN1 m -
        stdMA m - ((m : ℝ) - 2) * stdMB m) * ∑ i : Fin m, u i ^ 2 := by
  unfold VStdNeg
  rw [hessianQuad_XStar_VStdParam hm (m : ℝ) (-(m : ℝ)) 1 (-1) hu]
  simp only [stdCRow, stdCCol, stdCW1, stdCW2]
  ring

lemma hessianQuad_XStar_VStdPos {m : ℕ} (hm : 3 ≤ m) {u : Fin m → ℝ}
    (hu : ∑ i : Fin m, u i = 0) :
    hessianQuad (XStar (m + 1)) (VStdPos u) =
      2 * ((m : ℝ) - 2) * (-((m : ℝ) - 2) * (stdR2 m - stdR1 m) -
        2 * ((m : ℝ) - 2) * stdN1 m + 4 * ((m : ℝ) - 2) * stdN2 m +
        stdMA m + ((m : ℝ) - 4) * stdMB m - 2 * ((m : ℝ) - 3) * stdMC m) *
        ∑ i : Fin m, u i ^ 2 := by
  unfold VStdPos
  rw [hessianQuad_XStar_VStdParam hm (-((m : ℝ) - 2)) (-((m : ℝ) - 2)) 1 1 hu]
  simp only [stdCRow, stdCCol, stdCW1, stdCW2]
  ring

private lemma aStar_eq_div {m : ℕ} (hm : 3 ≤ m) :
    aStar (m + 1) = (derangement m : ℝ) / (D_denom m : ℝ) := by
  unfold aStar aStarQ D_denom
  have h1 : m + 1 - 1 = m := by omega
  rw [h1]
  push_cast
  rfl

private lemma bStar_eq_div {m : ℕ} (hm : 3 ≤ m) :
    bStar (m + 1) = ((derangement m : ℝ) + (derangement (m - 1) : ℝ)) / (D_denom m : ℝ) := by
  unfold bStar bStarQ D_denom
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 - 2 = m - 1 := by omega
  rw [h1, h2]
  push_cast
  rfl

private lemma tStar_eq_div {m : ℕ} (hm : 3 ≤ m) :
    tStar (m + 1) = (((m - 1 : ℕ) : ℝ) * (derangement (m - 1) : ℝ)) / (D_denom m : ℝ) := by
  unfold tStar tStarQ D_denom
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 - 2 = m - 1 := by omega
  rw [h1, h2]
  push_cast
  rfl

private lemma tStar_le_aStar {m : ℕ} (hm : 3 ≤ m) : tStar (m + 1) ≤ aStar (m + 1) := by
  rw [tStar_eq_div hm, aStar_eq_div hm]
  have hD_pos : (0 : ℝ) < (D_denom m : ℝ) := by exact_mod_cast D_denom_pos hm
  refine div_le_div_of_nonneg_right ?_ hD_pos.le
  have hrec := derangement_add_prev m (by omega : 1 ≤ m)
  have hrec_r : (m : ℝ) * (derangement (m - 1) : ℝ) ≤ (derangement (m + 1) : ℝ) := by
    exact_mod_cast (by nlinarith : m * derangement (m - 1) ≤ derangement (m + 1))
  have hrec2 : (((m - 1 : ℕ) : ℝ) * (derangement (m - 1) : ℝ)) ≤ (derangement m : ℝ) := by
    have hrec_m := derangement_add_prev (m - 1) (by omega : 1 ≤ m - 1)
    rw [show m - 1 - 1 = m - 2 by omega, show m - 1 + 1 = m by omega] at hrec_m
    exact_mod_cast (by nlinarith : (m - 1) * derangement (m - 1) ≤ derangement m)
  exact hrec2

private lemma aStar_lt_bStar {m : ℕ} (hm : 3 ≤ m) : aStar (m + 1) < bStar (m + 1) := by
  rw [aStar_eq_div hm, bStar_eq_div hm]
  have hD_pos : (0 : ℝ) < (D_denom m : ℝ) := by exact_mod_cast D_denom_pos hm
  have hd : (0 : ℝ) < (derangement (m - 1) : ℝ) := by
    exact_mod_cast derangement_pos (m - 1) (by omega)
  exact div_lt_div_of_pos_right (by linarith) hD_pos

/-- Exact positivity of the `std⁻` block eigenvalue for ALL `m ≥ 3` (`n ≥ 4`). -/
lemma stdNeg_coeff_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < 2 * (m : ℝ) * ((m : ℝ) * (stdR2 m - stdR1 m) + 2 * (m : ℝ) * stdN1 m -
      stdMA m - ((m : ℝ) - 2) * stdMB m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine mul_pos (by positivity) ?_
  by_cases hm3 : m = 3
  · subst hm3
    unfold stdR2 stdR1 stdN1 stdMA stdMB P_minor
    simp only [Nat.reduceAdd, Nat.reduceSub, ↓reduceIte,
      derangement_one, derangement_two, Nat.cast_zero, Nat.cast_one,
      pow_zero, pow_one, mul_zero, zero_add, add_zero, one_mul]
    rw [aStar_eq_div (by omega), bStar_eq_div (by omega), tStar_eq_div (by omega)]
    unfold D_denom
    norm_num
  · have hm4 : 4 ≤ m := by omega
    have hb_pos := bStar_pos (by omega : 4 ≤ m + 1)
    have ha_pos := aStar_pos (by omega : 4 ≤ m + 1)
    have ht_nn := (tStar_pos (by omega : 4 ≤ m + 1)).le
    have hpow : (bStar (m + 1)) ^ (m - 1) =
        (bStar (m + 1)) ^ (m - 3) * (bStar (m + 1)) ^ 2 := by
      rw [← pow_add, show m - 3 + 2 = m - 1 by omega]
    have hpow2 : (bStar (m + 1)) ^ (m - 2) =
        (bStar (m + 1)) ^ (m - 3) * bStar (m + 1) := by
      rw [← pow_succ, show m - 3 + 1 = m - 2 by omega]
    have hMA : stdMA m = (bStar (m + 1)) ^ (m - 3) *
        (tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
          (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ)) := by
      unfold stdMA P_minor
      rw [if_neg (by omega), show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega]
    have hMB : stdMB m = (bStar (m + 1)) ^ (m - 3) *
        (tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
          (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ) +
          (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
            (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ))) := by
      unfold stdMB
      have hP3 : bStar (m + 1) * P_minor (m + 1) (m - 3) =
          (bStar (m + 1)) ^ (m - 3) *
            (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
              (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)) := by
        unfold P_minor
        rw [if_neg (by omega), show m - 3 + 1 = m - 2 by omega]
        have hpw : bStar (m + 1) * (bStar (m + 1)) ^ (m - 3 - 1) =
            (bStar (m + 1)) ^ (m - 3) := by
          rw [← pow_succ', show m - 3 - 1 + 1 = m - 3 by omega]
        calc bStar (m + 1) * ((bStar (m + 1)) ^ (m - 3 - 1) *
              (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
                (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)))
            = (bStar (m + 1) * (bStar (m + 1)) ^ (m - 3 - 1)) *
                (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
                  (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)) := by ring
          _ = (bStar (m + 1)) ^ (m - 3) *
                (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
                  (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)) := by rw [hpw]
      have hP2 : P_minor (m + 1) (m - 2) = stdMA m := rfl
      rw [hP2, hMA, hP3]; ring
    have hR : stdR2 m - stdR1 m = (bStar (m + 1)) ^ (m - 3) *
        ((bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)) := by
      unfold stdR2 stdR1
      rw [hpow]; ring
    have hN1 : stdN1 m = (bStar (m + 1)) ^ (m - 3) *
        (aStar (m + 1) * bStar (m + 1) *
          ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))) := by
      unfold stdN1
      rw [hpow2]; ring
    rw [hR, hN1, hMA, hMB]
    have hfac : (m : ℝ) * ((bStar (m + 1)) ^ (m - 3) *
          ((bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ))) +
        2 * (m : ℝ) * ((bStar (m + 1)) ^ (m - 3) *
          (aStar (m + 1) * bStar (m + 1) *
            ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)))) -
        (bStar (m + 1)) ^ (m - 3) *
          (tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
            (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ)) -
        ((m : ℝ) - 2) * ((bStar (m + 1)) ^ (m - 3) *
          (tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
            (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ) +
            (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
              (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)))) =
        (bStar (m + 1)) ^ (m - 3) *
          ((m : ℝ) * (bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) +
            2 * (m : ℝ) * aStar (m + 1) * bStar (m + 1) *
              ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) -
            ((m : ℝ) - 1) * (tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
              (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ)) -
            ((m : ℝ) - 2) * (tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
              (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ))) := by ring
    rw [hfac]
    refine mul_pos (pow_pos hb_pos _) ?_
    have hab := aStar_lt_bStar hm
    have hd_m2 : (0 : ℝ) < (derangement (m - 2) : ℝ) := by
      exact_mod_cast derangement_pos (m - 2) (by omega)
    have hd_m1 : (0 : ℝ) < (derangement (m - 1) : ℝ) := by
      exact_mod_cast derangement_pos (m - 1) (by omega)
    have hrec1 : (derangement (m - 1) : ℝ) =
        (((m - 2 : ℕ) : ℝ)) * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ)) := by
      have hr := derangement_add_prev (m - 2) (by omega : 1 ≤ m - 2)
      rw [show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega] at hr
      exact_mod_cast (by rw [add_comm]; exact hr.symm)
    have hm2_rel : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      simpa using Nat.cast_sub (by omega : 2 ≤ m)
    have hcomb1 : ((m : ℝ) - 1) * (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ) +
        ((m : ℝ) - 2) * (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) <
        (m : ℝ) * aStar (m + 1) * bStar (m + 1) *
          ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) := by
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have h1 : ((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
          ((m : ℝ) - 2) * (derangement (m - 2) : ℝ) <
          (m : ℝ) * ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) := by linarith
      have h2 : (aStar (m + 1)) ^ 2 ≤ aStar (m + 1) * bStar (m + 1) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hab.le ha_pos.le
      have hmul1 : (aStar (m + 1)) ^ 2 * (((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
          ((m : ℝ) - 2) * (derangement (m - 2) : ℝ)) ≤
          (aStar (m + 1) * bStar (m + 1)) * (((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
            ((m : ℝ) - 2) * (derangement (m - 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right h2
          (add_nonneg (mul_nonneg (by linarith) hd_m1.le) (mul_nonneg (by linarith) hd_m2.le))
      have hmul2 : (aStar (m + 1) * bStar (m + 1)) * (((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
          ((m : ℝ) - 2) * (derangement (m - 2) : ℝ)) <
          (aStar (m + 1) * bStar (m + 1)) *
            ((m : ℝ) * ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))) :=
        mul_lt_mul_of_pos_left h1 (mul_pos ha_pos hb_pos)
      linarith [hmul1, hmul2]
    have hcomb2 : ((m : ℝ) - 1) * tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
        ((m : ℝ) - 2) * tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) ≤
        (m : ℝ) * aStar (m + 1) * bStar (m + 1) *
          ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) := by
      have ht_le := tStar_le_aStar hm
      have h_exact : ((m : ℝ) - 1) * (derangement (m - 2) : ℝ) +
          ((m : ℝ) - 2) * (derangement (m - 3) : ℝ) =
          (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ) := by
        rw [hrec1, hm2_rel]; ring
      have hfact : ((m : ℝ) - 1) * tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
          ((m : ℝ) - 2) * tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) =
          tStar (m + 1) * bStar (m + 1) *
            (((m : ℝ) - 1) * (derangement (m - 2) : ℝ) +
              ((m : ℝ) - 2) * (derangement (m - 3) : ℝ)) := by ring
      rw [hfact, h_exact]
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have htb : tStar (m + 1) * bStar (m + 1) ≤ aStar (m + 1) * bStar (m + 1) :=
        mul_le_mul_of_nonneg_right ht_le hb_pos.le
      have hsum_nn : 0 ≤ (derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ) := by positivity
      have h1 : tStar (m + 1) * bStar (m + 1) *
            ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) ≤
          aStar (m + 1) * bStar (m + 1) *
            ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right htb hsum_nn
      have h2 : aStar (m + 1) * bStar (m + 1) *
            ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) ≤
          (m : ℝ) * aStar (m + 1) * bStar (m + 1) *
            ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) := by
        have hm1 : 1 ≤ (m : ℝ) := by linarith
        calc aStar (m + 1) * bStar (m + 1) *
              ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))
            = 1 * (aStar (m + 1) * bStar (m + 1) *
                ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))) := by ring
          _ ≤ (m : ℝ) * (aStar (m + 1) * bStar (m + 1) *
                ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))) :=
              mul_le_mul_of_nonneg_right hm1 (by positivity)
          _ = (m : ℝ) * aStar (m + 1) * bStar (m + 1) *
                ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)) := by ring
      linarith
    have hb_sq : 0 < (m : ℝ) * (bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) :=
      mul_pos (mul_pos hm_pos (pow_pos hb_pos 2)) hd_m2
    linarith

/-- Exact positivity of the `std⁺` block eigenvalue for ALL `m ≥ 3` (`n ≥ 4`). -/
lemma stdPos_coeff_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < 2 * ((m : ℝ) - 2) * (-((m : ℝ) - 2) * (stdR2 m - stdR1 m) -
      2 * ((m : ℝ) - 2) * stdN1 m + 4 * ((m : ℝ) - 2) * stdN2 m +
      stdMA m + ((m : ℝ) - 4) * stdMB m - 2 * ((m : ℝ) - 3) * stdMC m) := by
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine mul_pos (by positivity) ?_
  by_cases hm3 : m = 3
  · subst hm3
    unfold stdR2 stdR1 stdN1 stdN2 stdMA stdMB stdMC P_minor
    simp only [Nat.reduceAdd, Nat.reduceSub, ↓reduceIte,
      show ¬(4 ≤ 3) by omega, derangement_zero, derangement_one, derangement_two,
      Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_zero, zero_add, add_zero, one_mul]
    rw [aStar_eq_div (by omega), bStar_eq_div (by omega), tStar_eq_div (by omega)]
    unfold D_denom
    norm_num
  · by_cases hm4 : m = 4
    · subst hm4
      unfold stdR2 stdR1 stdN1 stdN2 stdMA stdMB stdMC P_minor
      simp only [Nat.reduceAdd, Nat.reduceSub, OfNat.ofNat_ne_zero,
        ↓reduceIte, show (4 ≤ 4) by omega, derangement_one, derangement_two,
        derangement_three, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
        mul_zero, zero_add, add_zero, one_mul]
      rw [aStar_eq_div (by omega), bStar_eq_div (by omega), tStar_eq_div (by omega)]
      unfold D_denom
      norm_num
    · by_cases hm5 : m = 5
      · subst hm5
        unfold stdR2 stdR1 stdN1 stdN2 stdMA stdMB stdMC P_minor
        simp only [Nat.reduceAdd, Nat.reduceSub, OfNat.ofNat_ne_zero,
          ↓reduceIte, show (4 ≤ 5) by omega, derangement_two,
          derangement_three, derangement_four, Nat.cast_one, Nat.cast_ofNat, pow_one]
        rw [aStar_eq_div (by omega), bStar_eq_div (by omega), tStar_eq_div (by omega)]
        unfold D_denom
        norm_num
      · have hm6 : 6 ≤ m := by omega
        have hb_pos := bStar_pos (by omega : 4 ≤ m + 1)
        have ha_pos := aStar_pos (by omega : 4 ≤ m + 1)
        have ht_nn := (tStar_pos (by omega : 4 ≤ m + 1)).le
        have hpow_r : (bStar (m + 1)) ^ (m - 1) =
            (bStar (m + 1)) ^ (m - 3) * (bStar (m + 1)) ^ 2 := by
          rw [← pow_add, show m - 3 + 2 = m - 1 by omega]
        have hpow_n : (bStar (m + 1)) ^ (m - 2) =
            (bStar (m + 1)) ^ (m - 3) * bStar (m + 1) := by
          rw [← pow_succ, show m - 3 + 1 = m - 2 by omega]
        have hR : stdR2 m - stdR1 m = (bStar (m + 1)) ^ (m - 3) *
            ((bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)) := by
          unfold stdR2 stdR1; rw [hpow_r]; ring
        have hN1 : stdN1 m = (bStar (m + 1)) ^ (m - 3) *
            (aStar (m + 1) * bStar (m + 1) *
              ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ))) := by
          unfold stdN1; rw [hpow_n]; ring
        have hN2 : stdN2 m = (bStar (m + 1)) ^ (m - 3) *
            (aStar (m + 1) * bStar (m + 1) *
              ((derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) +
                (derangement (m - 3) : ℝ))) := by
          unfold stdN2; rw [hpow_n]; ring
        let Q2 := tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) +
          (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ)
        let Q3 := tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) +
          (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)
        let Q4 := tStar (m + 1) * bStar (m + 1) * (derangement (m - 4) : ℝ) +
          (aStar (m + 1)) ^ 2 * (derangement (m - 3) : ℝ)
        have hP2 : P_minor (m + 1) (m - 2) = (bStar (m + 1)) ^ (m - 3) * Q2 := by
          unfold P_minor
          rw [if_neg (by omega), show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega]
        have hP3 : bStar (m + 1) * P_minor (m + 1) (m - 3) = (bStar (m + 1)) ^ (m - 3) * Q3 := by
          unfold P_minor
          rw [if_neg (by omega), show m - 3 + 1 = m - 2 by omega]
          have hpw : bStar (m + 1) * (bStar (m + 1)) ^ (m - 3 - 1) =
              (bStar (m + 1)) ^ (m - 3) := by
            rw [← pow_succ', show m - 3 - 1 + 1 = m - 3 by omega]
          calc bStar (m + 1) * ((bStar (m + 1)) ^ (m - 3 - 1) * Q3)
              = (bStar (m + 1) * (bStar (m + 1)) ^ (m - 3 - 1)) * Q3 := by ring
            _ = (bStar (m + 1)) ^ (m - 3) * Q3 := by rw [hpw]
        have hP4 : (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4) =
            (bStar (m + 1)) ^ (m - 3) * Q4 := by
          unfold P_minor
          rw [if_neg (by omega), show m - 4 + 1 = m - 3 by omega]
          have hpw : (bStar (m + 1)) ^ 2 * (bStar (m + 1)) ^ (m - 4 - 1) =
              (bStar (m + 1)) ^ (m - 3) := by
            rw [← pow_add, show 2 + (m - 4 - 1) = m - 3 by omega]
          calc (bStar (m + 1)) ^ 2 * ((bStar (m + 1)) ^ (m - 4 - 1) * Q4)
              = ((bStar (m + 1)) ^ 2 * (bStar (m + 1)) ^ (m - 4 - 1)) * Q4 := by ring
            _ = (bStar (m + 1)) ^ (m - 3) * Q4 := by rw [hpw]
        have hMA : stdMA m = (bStar (m + 1)) ^ (m - 3) * Q2 := hP2
        have hMB : stdMB m = (bStar (m + 1)) ^ (m - 3) * (Q2 + Q3) := by
          unfold stdMB; rw [hP2, hP3]; ring
        have hMC : stdMC m = (bStar (m + 1)) ^ (m - 3) * (Q2 + 2 * Q3 + Q4) := by
          unfold stdMC; rw [if_pos (by omega), hP2, mul_assoc 2, hP3, hP4]; ring
        rw [hR, hN1, hN2, hMA, hMB, hMC]
        have hfac : -((m : ℝ) - 2) * ((bStar (m + 1)) ^ (m - 3) *
              ((bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ))) -
            2 * ((m : ℝ) - 2) * ((bStar (m + 1)) ^ (m - 3) *
              (aStar (m + 1) * bStar (m + 1) *
                ((derangement (m - 1) : ℝ) + (derangement (m - 2) : ℝ)))) +
            4 * ((m : ℝ) - 2) * ((bStar (m + 1)) ^ (m - 3) *
              (aStar (m + 1) * bStar (m + 1) *
                ((derangement (m - 1) : ℝ) + 2 * (derangement (m - 2) : ℝ) +
                  (derangement (m - 3) : ℝ)))) +
            (bStar (m + 1)) ^ (m - 3) * Q2 +
            ((m : ℝ) - 4) * ((bStar (m + 1)) ^ (m - 3) * (Q2 + Q3)) -
            2 * ((m : ℝ) - 3) * ((bStar (m + 1)) ^ (m - 3) * (Q2 + 2 * Q3 + Q4)) =
            (bStar (m + 1)) ^ (m - 3) *
              (((m : ℝ) - 2) * aStar (m + 1) * bStar (m + 1) *
                  (2 * (derangement (m - 1) : ℝ) + 6 * (derangement (m - 2) : ℝ) +
                    4 * (derangement (m - 3) : ℝ)) -
                ((m : ℝ) - 2) * (bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) -
                ((m : ℝ) - 3) * Q2 - (3 * (m : ℝ) - 8) * Q3 -
                2 * ((m : ℝ) - 3) * Q4) := by ring
        rw [hfac]
        refine mul_pos (pow_pos hb_pos _) ?_
        have ht_le := tStar_le_aStar hm
        have hab := aStar_lt_bStar hm
        have hb_ratio : 5 * bStar (m + 1) ≤ 6 * aStar (m + 1) := by
          rw [aStar_eq_div hm, bStar_eq_div hm, mul_div_assoc', mul_div_assoc']
          have hD_pos : (0 : ℝ) < (D_denom m : ℝ) := by exact_mod_cast D_denom_pos hm
          refine div_le_div_of_nonneg_right ?_ hD_pos.le
          have hr := derangement_add_prev (m - 1) (by omega : 1 ≤ m - 1)
          rw [show m - 1 - 1 = m - 2 by omega, show m - 1 + 1 = m by omega] at hr
          have hd1_m : 5 * (derangement (m - 1)) ≤ derangement m := by
            have hm1 : 5 ≤ m - 1 := by omega
            calc 5 * derangement (m - 1) ≤ (m - 1) * derangement (m - 1) := Nat.mul_le_mul_right _ hm1
              _ ≤ (m - 1) * (derangement (m - 1) + derangement (m - 2)) :=
                  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
              _ = derangement m := hr
          exact_mod_cast (by linarith : 5 * (derangement m + derangement (m - 1)) ≤ 6 * derangement m)
        have hd1_pos : (0 : ℝ) < (derangement (m - 1) : ℝ) := by
          exact_mod_cast derangement_pos (m - 1) (by omega)
        have hd2_pos : (0 : ℝ) < (derangement (m - 2) : ℝ) := by
          exact_mod_cast derangement_pos (m - 2) (by omega)
        have hd3_pos : (0 : ℝ) < (derangement (m - 3) : ℝ) := by
          exact_mod_cast derangement_pos (m - 3) (by omega)
        have hd4_pos : (0 : ℝ) < (derangement (m - 4) : ℝ) := by
          exact_mod_cast derangement_pos (m - 4) (by omega)
        let AB := aStar (m + 1) * bStar (m + 1)
        have hAB_pos : 0 < AB := mul_pos ha_pos hb_pos
        have ha_le_b : aStar (m + 1) ≤ bStar (m + 1) := hab.le
        have hQ2 : Q2 ≤ AB * ((derangement (m - 2) : ℝ) + (derangement (m - 1) : ℝ)) := by
          dsimp only [Q2, AB]
          have h1 : tStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) ≤
              aStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hb_pos.le) hd2_pos.le
          have h2 : (aStar (m + 1)) ^ 2 * (derangement (m - 1) : ℝ) ≤
              aStar (m + 1) * bStar (m + 1) * (derangement (m - 1) : ℝ) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_b ha_pos.le) hd1_pos.le
          linarith
        have hQ3 : Q3 ≤ AB * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ)) := by
          dsimp only [Q3, AB]
          have h1 : tStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) ≤
              aStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hb_pos.le) hd3_pos.le
          have h2 : (aStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) ≤
              aStar (m + 1) * bStar (m + 1) * (derangement (m - 2) : ℝ) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_b ha_pos.le) hd2_pos.le
          linarith
        have hQ4 : Q4 ≤ AB * ((derangement (m - 4) : ℝ) + (derangement (m - 3) : ℝ)) := by
          dsimp only [Q4, AB]
          have h1 : tStar (m + 1) * bStar (m + 1) * (derangement (m - 4) : ℝ) ≤
              aStar (m + 1) * bStar (m + 1) * (derangement (m - 4) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hb_pos.le) hd4_pos.le
          have h2 : (aStar (m + 1)) ^ 2 * (derangement (m - 3) : ℝ) ≤
              aStar (m + 1) * bStar (m + 1) * (derangement (m - 3) : ℝ) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_b ha_pos.le) hd3_pos.le
          linarith
        have hB2 : (bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) ≤
            6 / 5 * AB * (derangement (m - 2) : ℝ) := by
          have hb2 : (bStar (m + 1)) ^ 2 ≤ 6 / 5 * AB := by
            dsimp only [AB]
            have : 5 * (bStar (m + 1)) ^ 2 ≤ 6 * (aStar (m + 1) * bStar (m + 1)) := by
              rw [sq]
              calc 5 * (bStar (m + 1) * bStar (m + 1))
                  = (5 * bStar (m + 1)) * bStar (m + 1) := by ring
                _ ≤ (6 * aStar (m + 1)) * bStar (m + 1) :=
                    mul_le_mul_of_nonneg_right hb_ratio hb_pos.le
                _ = 6 * (aStar (m + 1) * bStar (m + 1)) := by ring
            linarith
          exact mul_le_mul_of_nonneg_right hb2 hd2_pos.le
        have hrec_d1 : (derangement (m - 1) : ℝ) =
            ((m : ℝ) - 2) * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ)) := by
          have hr := derangement_add_prev (m - 2) (by omega : 1 ≤ m - 2)
          rw [show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega] at hr
          have hm2_rel : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            simpa using Nat.cast_sub (by omega : 2 ≤ m)
          have hr' : (derangement (m - 1) : ℝ) =
              ((m - 2 : ℕ) : ℝ) * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ)) := by
            exact_mod_cast (by rw [add_comm]; exact hr.symm)
          rwa [hm2_rel] at hr'
        have hrec_d2 : (derangement (m - 2) : ℝ) =
            ((m : ℝ) - 3) * ((derangement (m - 4) : ℝ) + (derangement (m - 3) : ℝ)) := by
          have hr := derangement_add_prev (m - 3) (by omega : 1 ≤ m - 3)
          rw [show m - 3 - 1 = m - 4 by omega, show m - 3 + 1 = m - 2 by omega] at hr
          have hm3_rel : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by
            simpa using Nat.cast_sub (by omega : 3 ≤ m)
          have hr' : (derangement (m - 2) : ℝ) =
              ((m - 3 : ℕ) : ℝ) * ((derangement (m - 4) : ℝ) + (derangement (m - 3) : ℝ)) := by
            exact_mod_cast (by rw [add_comm]; exact hr.symm)
          rwa [hm3_rel] at hr'
        have hm_r : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
        have hneg_sum : ((m : ℝ) - 2) * (bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) +
            ((m : ℝ) - 3) * Q2 + (3 * (m : ℝ) - 8) * Q3 + 2 * ((m : ℝ) - 3) * Q4 ≤
            AB * (((m : ℝ) - 3) * (derangement (m - 1) : ℝ) +
              (6 / 5 * ((m : ℝ) - 2) + 4 * (m : ℝ) - 11) * (derangement (m - 2) : ℝ) +
              (5 * (m : ℝ) - 14) * (derangement (m - 3) : ℝ) +
              2 * ((m : ℝ) - 3) * (derangement (m - 4) : ℝ)) := by
          have h1 : ((m : ℝ) - 2) * ((bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ)) ≤
              ((m : ℝ) - 2) * (6 / 5 * AB * (derangement (m - 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hB2 (by linarith)
          have h2 : ((m : ℝ) - 3) * Q2 ≤
              ((m : ℝ) - 3) * (AB * ((derangement (m - 2) : ℝ) + (derangement (m - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left hQ2 (by linarith)
          have h3 : (3 * (m : ℝ) - 8) * Q3 ≤
              (3 * (m : ℝ) - 8) * (AB * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ))) :=
            mul_le_mul_of_nonneg_left hQ3 (by linarith)
          have h4 : 2 * ((m : ℝ) - 3) * Q4 ≤
              2 * ((m : ℝ) - 3) * (AB * ((derangement (m - 4) : ℝ) + (derangement (m - 3) : ℝ))) :=
            mul_le_mul_of_nonneg_left hQ4 (by linarith)
          linarith
        have hrem_pos : 0 < ((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
            (6 * ((m : ℝ) - 2) - (6 / 5 * ((m : ℝ) - 2) + 4 * (m : ℝ) - 11)) *
              (derangement (m - 2) : ℝ) -
            ((m : ℝ) - 6) * (derangement (m - 3) : ℝ) -
            2 * ((m : ℝ) - 3) * (derangement (m - 4) : ℝ) := by
          have h_d34 : ((m : ℝ) - 6) * (derangement (m - 3) : ℝ) +
              2 * ((m : ℝ) - 3) * (derangement (m - 4) : ℝ) ≤
              2 * (derangement (m - 2) : ℝ) := by
            rw [hrec_d2]
            have hle : ((m : ℝ) - 6) * (derangement (m - 3) : ℝ) ≤
                2 * ((m : ℝ) - 3) * (derangement (m - 3) : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hd3_pos.le
            linarith
          have h_d12 : 2 * (derangement (m - 2) : ℝ) < ((m : ℝ) - 1) * (derangement (m - 1) : ℝ) := by
            rw [hrec_d1]
            have hstep1 : 4 * (derangement (m - 2) : ℝ) ≤
                ((m : ℝ) - 2) * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ)) := by
              have ha : 4 * (derangement (m - 2) : ℝ) ≤ ((m : ℝ) - 2) * (derangement (m - 2) : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) hd2_pos.le
              have hb : 0 ≤ ((m : ℝ) - 2) * (derangement (m - 3) : ℝ) :=
                mul_nonneg (by linarith) hd3_pos.le
              linarith
            have hstep2 : 1 * (4 * (derangement (m - 2) : ℝ)) ≤
                ((m : ℝ) - 1) * (((m : ℝ) - 2) * ((derangement (m - 3) : ℝ) + (derangement (m - 2) : ℝ))) :=
              mul_le_mul (by linarith) hstep1 (by positivity) (by linarith)
            linarith
          have h_d2_coeff : 0 ≤ (6 * ((m : ℝ) - 2) - (6 / 5 * ((m : ℝ) - 2) + 4 * (m : ℝ) - 11)) *
              (derangement (m - 2) : ℝ) :=
            mul_nonneg (by linarith) hd2_pos.le
          linarith
        have h_diff : AB * ((((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
            (6 * ((m : ℝ) - 2) - (6 / 5 * ((m : ℝ) - 2) + 4 * (m : ℝ) - 11)) *
              (derangement (m - 2) : ℝ) -
            ((m : ℝ) - 6) * (derangement (m - 3) : ℝ) -
            2 * ((m : ℝ) - 3) * (derangement (m - 4) : ℝ))) ≤
            ((m : ℝ) - 2) * aStar (m + 1) * bStar (m + 1) *
              (2 * (derangement (m - 1) : ℝ) + 6 * (derangement (m - 2) : ℝ) +
                4 * (derangement (m - 3) : ℝ)) -
            (((m : ℝ) - 2) * (bStar (m + 1)) ^ 2 * (derangement (m - 2) : ℝ) +
              ((m : ℝ) - 3) * Q2 + (3 * (m : ℝ) - 8) * Q3 + 2 * ((m : ℝ) - 3) * Q4) := by
          have hAB_eq : ((m : ℝ) - 2) * aStar (m + 1) * bStar (m + 1) *
              (2 * (derangement (m - 1) : ℝ) + 6 * (derangement (m - 2) : ℝ) +
                4 * (derangement (m - 3) : ℝ)) =
              AB * (2 * ((m : ℝ) - 2) * (derangement (m - 1) : ℝ) +
                6 * ((m : ℝ) - 2) * (derangement (m - 2) : ℝ) +
                4 * ((m : ℝ) - 2) * (derangement (m - 3) : ℝ)) := by
            dsimp only [AB]; ring
          linarith
        have hpos_rhs : 0 < AB * ((((m : ℝ) - 1) * (derangement (m - 1) : ℝ) +
            (6 * ((m : ℝ) - 2) - (6 / 5 * ((m : ℝ) - 2) + 4 * (m : ℝ) - 11)) *
              (derangement (m - 2) : ℝ) -
            ((m : ℝ) - 6) * (derangement (m - 3) : ℝ) -
            2 * ((m : ℝ) - 3) * (derangement (m - 4) : ℝ))) := mul_pos hAB_pos hrem_pos
        linarith

private lemma hessianQuad_sum5 {n : ℕ} (A T1 T2 T3 T4 T5 : Matrix (Fin n) (Fin n) ℝ)
    (h12 : hessianBilin A T1 T2 = 0) (h13 : hessianBilin A T1 T3 = 0)
    (h14 : hessianBilin A T1 T4 = 0) (h15 : hessianBilin A T1 T5 = 0)
    (h23 : hessianBilin A T2 T3 = 0) (h24 : hessianBilin A T2 T4 = 0) (h25 : hessianBilin A T2 T5 = 0)
    (h34 : hessianBilin A T3 T4 = 0) (h35 : hessianBilin A T3 T5 = 0)
    (h45 : hessianBilin A T4 T5 = 0) :
    hessianQuad A (T1 + T2 + T3 + T4 + T5) =
      hessianQuad A T1 + hessianQuad A T2 + hessianQuad A T3 + hessianQuad A T4 + hessianQuad A T5 := by
  have step : ∀ U V : Matrix (Fin n) (Fin n) ℝ, hessianBilin A U V = 0 →
      hessianQuad A (U + V) = hessianQuad A U + hessianQuad A V := fun U V hUV => by
    rw [← hessianBilin_self, hessianBilin_add_left, hessianBilin_add_right, hessianBilin_add_right,
      hessianBilin_symm A V U, hUV, hessianBilin_self, hessianBilin_self]
    ring
  rw [step _ T5 (by simp only [hessianBilin_add_left, h15, h25, h35, h45, add_zero])]
  rw [step _ T4 (by simp only [hessianBilin_add_left, h14, h24, h34, add_zero])]
  rw [step _ T3 (by simp only [hessianBilin_add_left, h13, h23, add_zero])]
  rw [step T1 T2 h12]

private lemma frobNormSq_sum5 {n : ℕ} (T1 T2 T3 T4 T5 : Matrix (Fin n) (Fin n) ℝ)
    (h12 : frobInner T1 T2 = 0) (h13 : frobInner T1 T3 = 0)
    (h14 : frobInner T1 T4 = 0) (h15 : frobInner T1 T5 = 0)
    (h23 : frobInner T2 T3 = 0) (h24 : frobInner T2 T4 = 0) (h25 : frobInner T2 T5 = 0)
    (h34 : frobInner T3 T4 = 0) (h35 : frobInner T3 T5 = 0)
    (h45 : frobInner T4 T5 = 0) :
    frobNormSq (T1 + T2 + T3 + T4 + T5) =
      frobNormSq T1 + frobNormSq T2 + frobNormSq T3 + frobNormSq T4 + frobNormSq T5 := by
  have step : ∀ U V : Matrix (Fin n) (Fin n) ℝ, frobInner U V = 0 →
      frobNormSq (U + V) = frobNormSq U + frobNormSq V := fun U V hUV => by
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_symm V U, hUV]
    ring
  rw [step _ T5 (by simp only [frobInner_add_left, h15, h25, h35, h45, add_zero])]
  rw [step _ T4 (by simp only [frobInner_add_left, h14, h24, h34, add_zero])]
  rw [step _ T3 (by simp only [frobInner_add_left, h13, h23, add_zero])]
  rw [step T1 T2 h12]

/-- Uniform strict spectral gap on `TangentBrualdi n` for all `n ≥ 4`:
`∃ λ_min > 0, ∀ V, TangentBrualdi n V → λ_min * frobNormSq V ≤ hessianQuad (XStar n) V`. -/
theorem hessianQuad_XStar_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ V : Matrix (Fin n) (Fin n) ℝ,
      TangentBrualdi n V → lam * frobNormSq V ≤ hessianQuad (XStar n) V := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let c1 := hessianQuad (XStar (m + 1)) (V1 m)
  let s1 := frobNormSq (V1 m)
  have hc1 : 0 < c1 := hessianQuad_XStar_V1_pos hm
  have hs1 : 0 < s1 := by
    dsimp only [s1]
    rw [frobNormSq_V1 hm]
    have : (0 : ℝ) < (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith
    positivity
  let lam1 := c1 / s1
  have hlam1 : 0 < lam1 := div_pos hc1 hs1
  let cp := 2 * ((m : ℝ) - 2) * (-((m : ℝ) - 2) * (stdR2 m - stdR1 m) -
    2 * ((m : ℝ) - 2) * stdN1 m + 4 * ((m : ℝ) - 2) * stdN2 m +
    stdMA m + ((m : ℝ) - 4) * stdMB m - 2 * ((m : ℝ) - 3) * stdMC m)
  let sp := 2 * ((m : ℝ) - 2) * ((m : ℝ) - 1)
  have hcp : 0 < cp := stdPos_coeff_pos hm
  have hsp : 0 < sp := by positivity
  let lamp := cp / sp
  have hlamp : 0 < lamp := div_pos hcp hsp
  let cn := 2 * (m : ℝ) * ((m : ℝ) * (stdR2 m - stdR1 m) + 2 * (m : ℝ) * stdN1 m -
    stdMA m - ((m : ℝ) - 2) * stdMB m)
  let sn := 2 * (m : ℝ) * ((m : ℝ) + 1)
  have hcn : 0 < cn := stdNeg_coeff_pos hm
  have hsn : 0 < sn := by positivity
  let lamn := cn / sn
  have hlamn : 0 < lamn := div_pos hcn hsn
  let lamsk := P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3)
  have hlamsk : 0 < lamsk := skew0_coeff_pos hm
  let lamsy := if hm4 : 4 ≤ m then
    P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
      2 * (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4)
    else 1
  have hlamsy : 0 < lamsy := by
    dsimp only [lamsy]
    split_ifs with h
    · exact sym0_coeff_pos h
    · exact one_pos
  let lam := min lam1 (min lamp (min lamn (min lamsk lamsy)))
  have hlam : 0 < lam := lt_min hlam1 (lt_min hlamp (lt_min hlamn (lt_min hlamsk hlamsy)))
  refine ⟨lam, hlam, fun V hV => ?_⟩
  obtain ⟨v00, uPos, uNeg, Wsym, Wskew, huPos, huNeg, hWsym, hWsym_t, hWskew, hWskew_t, hdecomp⟩ :=
    tangent_decomp hm hV
  let T1 := v00 • V1 m
  let T2 := VStdPos uPos
  let T3 := VStdNeg uNeg
  let T4 := VWOnly Wsym
  let T5 := VWOnly Wskew
  -- Orthogonality of T1 against {T2, T3, T4, T5}
  have hV1_T2_H : hessianBilin (XStar (m + 1)) (V1 m) T2 = 0 := by
    apply hessianBilin_XStar_V1_orth hm
    · simp [T2, VStdPos, VStdParam]
    · simp only [T2, VStdPos, VStdParam, blockMat_zero_succ]
      rw [← Finset.mul_sum, huPos, mul_zero]
    · simp only [T2, VStdPos, VStdParam, blockMat_succ_zero]
      rw [← Finset.mul_sum, huPos, mul_zero]
    · intro i; simp [T2, VStdPos, VStdParam]
    · simp only [T2, VStdPos, VStdParam, blockMat_succ_succ, Matrix.of_apply]
      have heq : ∀ i j : Fin m, (if i = j then (0 : ℝ) else 1 * uPos i + 1 * uPos j) =
          (uPos i + uPos j) - (if i = j then 2 * uPos i else 0) := fun i j => by
        by_cases hij : i = j <;> simp [hij]; ring
      simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ i : Fin m, ∑ _j : Fin m, uPos i = 0 := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, huPos, mul_zero]
      have s2 : ∑ _i : Fin m, ∑ j : Fin m, uPos j = 0 := by
        simp only [huPos, Finset.sum_const_zero]
      have s3 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 2 * uPos i else 0) = 0 := by
        have hi : ∀ i : Fin m, ∑ j : Fin m, (if i = j then 2 * uPos i else 0) = 2 * uPos i := fun i => by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
          have hz : (∑ j ∈ Finset.univ.erase i, (if i = j then 2 * uPos i else 0)) = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
          rw [hz, add_zero]
        simp_rw [hi, ← Finset.mul_sum, huPos, mul_zero]
      rw [s1, s2, s3]; ring
  have hV1_T2_F : frobInner (V1 m) T2 = 0 := by
    apply frobInner_V1_orth
    · simp [T2, VStdPos, VStdParam]
    · simp only [T2, VStdPos, VStdParam, blockMat_zero_succ]
      rw [← Finset.mul_sum, huPos, mul_zero]
    · simp only [T2, VStdPos, VStdParam, blockMat_succ_zero]
      rw [← Finset.mul_sum, huPos, mul_zero]
    · intro i; simp [T2, VStdPos, VStdParam]
    · simp only [T2, VStdPos, VStdParam, blockMat_succ_succ, Matrix.of_apply]
      have heq : ∀ i j : Fin m, (if i = j then (0 : ℝ) else 1 * uPos i + 1 * uPos j) =
          (uPos i + uPos j) - (if i = j then 2 * uPos i else 0) := fun i j => by
        by_cases hij : i = j <;> simp [hij]; ring
      simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ i : Fin m, ∑ _j : Fin m, uPos i = 0 := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, huPos, mul_zero]
      have s2 : ∑ _i : Fin m, ∑ j : Fin m, uPos j = 0 := by
        simp only [huPos, Finset.sum_const_zero]
      have s3 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 2 * uPos i else 0) = 0 := by
        have hi : ∀ i : Fin m, ∑ j : Fin m, (if i = j then 2 * uPos i else 0) = 2 * uPos i := fun i => by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
          have hz : (∑ j ∈ Finset.univ.erase i, (if i = j then 2 * uPos i else 0)) = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
          rw [hz, add_zero]
        simp_rw [hi, ← Finset.mul_sum, huPos, mul_zero]
      rw [s1, s2, s3]; ring
  have hV1_T3_H : hessianBilin (XStar (m + 1)) (V1 m) T3 = 0 :=
    hessianBilin_XStar_sym_skew (V1_transpose m) (VStdNeg_transpose uNeg)
  have hV1_T3_F : frobInner (V1 m) T3 = 0 :=
    frobInner_sym_skew (V1_transpose m) (VStdNeg_transpose uNeg)
  have hV1_T4_H : hessianBilin (XStar (m + 1)) (V1 m) T4 = 0 := by
    apply hessianBilin_XStar_V1_orth hm
    · simp [T4, VWOnly]
    · simp [T4, VWOnly]
    · simp [T4, VWOnly]
    · intro i; simp [T4, VWOnly, hWsym.1 i]
    · simp [T4, VWOnly]; exact Finset.sum_eq_zero fun i _ => hWsym.2.1 i
  have hV1_T4_F : frobInner (V1 m) T4 = 0 := by
    apply frobInner_V1_orth
    · simp [T4, VWOnly]
    · simp [T4, VWOnly]
    · simp [T4, VWOnly]
    · intro i; simp [T4, VWOnly, hWsym.1 i]
    · simp [T4, VWOnly]; exact Finset.sum_eq_zero fun i _ => hWsym.2.1 i
  have hV1_T5_H : hessianBilin (XStar (m + 1)) (V1 m) T5 = 0 :=
    hessianBilin_XStar_sym_skew (V1_transpose m)
      (by rw [VWOnly_transpose, hWskew_t, VWOnly_neg])
  have hV1_T5_F : frobInner (V1 m) T5 = 0 :=
    frobInner_sym_skew (V1_transpose m) (by rw [VWOnly_transpose, hWskew_t, VWOnly_neg])
  -- Remaining cross terms
  have hT2_T3_H : hessianBilin (XStar (m + 1)) T2 T3 = 0 :=
    hessianBilin_XStar_sym_skew (VStdPos_transpose uPos) (VStdNeg_transpose uNeg)
  have hT2_T3_F : frobInner T2 T3 = 0 :=
    frobInner_sym_skew (VStdPos_transpose uPos) (VStdNeg_transpose uNeg)
  have hT2_T4_H : hessianBilin (XStar (m + 1)) T2 T4 = 0 :=
    hessianBilin_XStar_VStdParam_VWOnly hm _ _ _ _ huPos hWsym
  have hT2_T4_F : frobInner T2 T4 = 0 := frobInner_VStdParam_VWOnly _ _ _ _ hWsym
  have hT2_T5_H : hessianBilin (XStar (m + 1)) T2 T5 = 0 :=
    hessianBilin_XStar_sym_skew (VStdPos_transpose uPos)
      (by rw [VWOnly_transpose, hWskew_t, VWOnly_neg])
  have hT2_T5_F : frobInner T2 T5 = 0 :=
    frobInner_sym_skew (VStdPos_transpose uPos) (by rw [VWOnly_transpose, hWskew_t, VWOnly_neg])
  have hT3_T4_H : hessianBilin (XStar (m + 1)) T3 T4 = 0 := by
    rw [hessianBilin_symm]
    exact hessianBilin_XStar_sym_skew (by rw [VWOnly_transpose, hWsym_t]) (VStdNeg_transpose uNeg)
  have hT3_T4_F : frobInner T3 T4 = 0 := by
    rw [frobInner_symm]
    exact frobInner_sym_skew (by rw [VWOnly_transpose, hWsym_t]) (VStdNeg_transpose uNeg)
  have hT3_T5_H : hessianBilin (XStar (m + 1)) T3 T5 = 0 :=
    hessianBilin_XStar_VStdParam_VWOnly hm _ _ _ _ huNeg hWskew
  have hT3_T5_F : frobInner T3 T5 = 0 := frobInner_VStdParam_VWOnly _ _ _ _ hWskew
  have hT4_T5_H : hessianBilin (XStar (m + 1)) T4 T5 = 0 :=
    hessianBilin_XStar_sym_skew
      (by rw [VWOnly_transpose, hWsym_t]) (by rw [VWOnly_transpose, hWskew_t, VWOnly_neg])
  have hT4_T5_F : frobInner T4 T5 = 0 :=
    frobInner_sym_skew (by rw [VWOnly_transpose, hWsym_t]) (by rw [VWOnly_transpose, hWskew_t, VWOnly_neg])
  -- Expand hessianQuad V and frobNormSq V
  have hH_split : hessianQuad (XStar (m + 1)) V =
      hessianQuad (XStar (m + 1)) T1 + hessianQuad (XStar (m + 1)) T2 +
      hessianQuad (XStar (m + 1)) T3 + hessianQuad (XStar (m + 1)) T4 +
      hessianQuad (XStar (m + 1)) T5 := by
    rw [hdecomp]
    exact hessianQuad_sum5 (XStar (m + 1)) T1 T2 T3 T4 T5
      (by dsimp only [T1]; rw [hessianBilin_smul_left, hV1_T2_H, mul_zero])
      (by dsimp only [T1]; rw [hessianBilin_smul_left, hV1_T3_H, mul_zero])
      (by dsimp only [T1]; rw [hessianBilin_smul_left, hV1_T4_H, mul_zero])
      (by dsimp only [T1]; rw [hessianBilin_smul_left, hV1_T5_H, mul_zero])
      hT2_T3_H hT2_T4_H hT2_T5_H hT3_T4_H hT3_T5_H hT4_T5_H
  have hF_split : frobNormSq V =
      frobNormSq T1 + frobNormSq T2 + frobNormSq T3 + frobNormSq T4 + frobNormSq T5 := by
    rw [hdecomp]
    exact frobNormSq_sum5 T1 T2 T3 T4 T5
      (by dsimp only [T1]; rw [frobInner_smul_left, hV1_T2_F, mul_zero])
      (by dsimp only [T1]; rw [frobInner_smul_left, hV1_T3_F, mul_zero])
      (by dsimp only [T1]; rw [frobInner_smul_left, hV1_T4_F, mul_zero])
      (by dsimp only [T1]; rw [frobInner_smul_left, hV1_T5_F, mul_zero])
      hT2_T3_F hT2_T4_F hT2_T5_F hT3_T4_F hT3_T5_F hT4_T5_F
  -- Component lower bounds
  have b1 : lam * frobNormSq T1 ≤ hessianQuad (XStar (m + 1)) T1 := by
    have hq : hessianQuad (XStar (m + 1)) T1 = v00 ^ 2 * c1 := by
      dsimp only [T1, c1]
      rw [← hessianBilin_self, hessianBilin_smul_left, hessianBilin_smul_right, hessianBilin_self]
      ring
    have hf : frobNormSq T1 = v00 ^ 2 * s1 := by
      dsimp only [T1, s1, frobNormSq]
      rw [frobInner_smul_left, frobInner_smul_right]; ring
    have hle : lam ≤ lam1 := min_le_left _ _
    have hmul : lam * s1 ≤ c1 := by
      calc lam * s1 ≤ lam1 * s1 := mul_le_mul_of_nonneg_right hle hs1.le
        _ = c1 := div_mul_cancel₀ c1 hs1.ne'
    rw [hq, hf]
    calc lam * (v00 ^ 2 * s1) = (lam * s1) * v00 ^ 2 := by ring
      _ ≤ c1 * v00 ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg v00)
      _ = v00 ^ 2 * c1 := by ring
  have b2 : lam * frobNormSq T2 ≤ hessianQuad (XStar (m + 1)) T2 := by
    have hq : hessianQuad (XStar (m + 1)) T2 = cp * ∑ i : Fin m, uPos i ^ 2 :=
      hessianQuad_XStar_VStdPos hm huPos
    have hf : frobNormSq T2 = sp * ∑ i : Fin m, uPos i ^ 2 := by
      rw [frobNormSq_VStdPos hm huPos]
    have hle : lam ≤ lamp := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul : lam * sp ≤ cp := by
      calc lam * sp ≤ lamp * sp := mul_le_mul_of_nonneg_right hle hsp.le
        _ = cp := div_mul_cancel₀ cp hsp.ne'
    have hsq_nn : 0 ≤ ∑ i : Fin m, uPos i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hq, hf]
    calc lam * (sp * ∑ i : Fin m, uPos i ^ 2) = (lam * sp) * ∑ i : Fin m, uPos i ^ 2 := by ring
      _ ≤ cp * ∑ i : Fin m, uPos i ^ 2 := mul_le_mul_of_nonneg_right hmul hsq_nn
  have b3 : lam * frobNormSq T3 ≤ hessianQuad (XStar (m + 1)) T3 := by
    have hq : hessianQuad (XStar (m + 1)) T3 = cn * ∑ i : Fin m, uNeg i ^ 2 :=
      hessianQuad_XStar_VStdNeg hm huNeg
    have hf : frobNormSq T3 = sn * ∑ i : Fin m, uNeg i ^ 2 := by
      rw [frobNormSq_VStdNeg hm huNeg]
    have hle : lam ≤ lamn := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hmul : lam * sn ≤ cn := by
      calc lam * sn ≤ lamn * sn := mul_le_mul_of_nonneg_right hle hsn.le
        _ = cn := div_mul_cancel₀ cn hsn.ne'
    have hsq_nn : 0 ≤ ∑ i : Fin m, uNeg i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hq, hf]
    calc lam * (sn * ∑ i : Fin m, uNeg i ^ 2) = (lam * sn) * ∑ i : Fin m, uNeg i ^ 2 := by ring
      _ ≤ cn * ∑ i : Fin m, uNeg i ^ 2 := mul_le_mul_of_nonneg_right hmul hsq_nn
  have b4 : lam * frobNormSq T4 ≤ hessianQuad (XStar (m + 1)) T4 := by
    by_cases hm4 : 4 ≤ m
    · have hq := hessianQuad_XStar_sym0 hm4 hWsym hWsym_t
      have hf_nn : 0 ≤ frobNormSq T4 := by
        unfold frobNormSq frobInner
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hle : lam ≤ lamsy :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hlamsy_eq : lamsy =
          P_minor (m + 1) (m - 2) + 2 * bStar (m + 1) * P_minor (m + 1) (m - 3) +
            2 * (bStar (m + 1)) ^ 2 * P_minor (m + 1) (m - 4) := dif_pos hm4
      rw [hq, ← hlamsy_eq]
      exact mul_le_mul_of_nonneg_right hle hf_nn
    · have hm3 : m = 3 := by omega
      subst hm3
      have hzero : Wsym = 0 := sym0_eq_zero_of_three hWsym_t hWsym
      have hT4_0 : T4 = 0 := by
        dsimp only [T4]
        ext i j
        induction i using Fin.cases with
        | zero => induction j using Fin.cases <;> simp [VWOnly]
        | succ i => induction j using Fin.cases <;> simp [VWOnly, hzero]
      simp [hT4_0, frobNormSq, frobInner, hessianQuad]
  have b5 : lam * frobNormSq T5 ≤ hessianQuad (XStar (m + 1)) T5 := by
    have hq := hessianQuad_XStar_skew0 hm hWskew hWskew_t
    have hf_nn : 0 ≤ frobNormSq T5 := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hle : lam ≤ lamsk :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    rw [hq]
    exact mul_le_mul_of_nonneg_right hle hf_nn
  rw [hH_split, hF_split]
  linarith

/-- Strict positive definiteness of the Hessian of `permanent` at `XStar n` on `TangentBrualdi n`. -/
theorem hessianQuad_XStar_pos {n : ℕ} (hn : 4 ≤ n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : TangentBrualdi n V) (hne : V ≠ 0) :
    0 < hessianQuad (XStar n) V := by
  obtain ⟨lam, hlam, hlb⟩ := hessianQuad_XStar_lower_bound hn
  have hf : 0 < frobNormSq V := by
    unfold frobNormSq frobInner
    have hnn : ∀ i j : Fin n, 0 ≤ V i j * V i j := fun i j => mul_self_nonneg _
    have hex : ∃ i j : Fin n, V i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Matrix.ext fun i j => h i j)
    obtain ⟨i₀, j₀, hij⟩ := hex
    have hpos : 0 < V i₀ j₀ * V i₀ j₀ := mul_self_pos.mpr hij
    have hle : V i₀ j₀ * V i₀ j₀ ≤ ∑ j : Fin n, V i₀ j * V i₀ j :=
      Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ j₀)
    have hle2 : ∑ j : Fin n, V i₀ j * V i₀ j ≤ ∑ i : Fin n, ∑ j : Fin n, V i j * V i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i₀)
    linarith
  exact lt_of_lt_of_le (mul_pos hlam hf) (hlb V hV)

/-! ## Section 4: Strict Local Minimality of `XStar n` on `Ω(C_n)` -/

/-- Every first-order directional derivative of `permanent` at `XStar n` along any vector in
`TangentBrualdi n` vanishes. -/
lemma first_deriv_tangent_eq_zero {n : ℕ} (hn : 4 ≤ n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : TangentBrualdi n V) :
    ∑ i : Fin n, ∑ j : Fin n, cofactor (XStar n) i j * V i j = 0 := by
  have heq : ∀ i j : Fin n, cofactor (XStar n) i j * V i j = (XStar n).permanent * V i j := by
    intro i j
    by_cases h : i.val = 0 ∨ j.val = 0 ∨ i ≠ j
    · rw [cofactor_XStar_active_eq hn i j h]
    · have hi0 : i.val ≠ 0 := fun e => h (Or.inl e)
      have hij : i = j := by_contra fun hne => h (Or.inr (Or.inr hne))
      rw [← hij, hV.2.2 i hi0, mul_zero, mul_zero]
  calc ∑ i : Fin n, ∑ j : Fin n, cofactor (XStar n) i j * V i j
      = ∑ i : Fin n, ∑ j : Fin n, (XStar n).permanent * V i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => heq i j
    _ = ∑ i : Fin n, (XStar n).permanent * ∑ j : Fin n, V i j :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hV.1 i, mul_zero]

private lemma finset_abs_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    |∏ x ∈ s, f x| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have ha1 : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : |∏ x ∈ s, f x| ≤ 1 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    calc |f a| * |∏ x ∈ s, f x| ≤ 1 * 1 := mul_le_mul ha1 hs1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma finset_prod_sub_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : ∀ x ∈ s, |g x| ≤ 1)
    (hdiff : ∀ x ∈ s, |f x - g x| ≤ η) :
    |∏ x ∈ s, f x - ∏ x ∈ s, g x| ≤ (s.card : ℝ) * η := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hfa : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hga : |g a| ≤ 1 := hg a (Finset.mem_insert_self a s)
    have hda : |f a - g a| ≤ η := hdiff a (Finset.mem_insert_self a s)
    have hfs : |∏ x ∈ s, f x| ≤ 1 :=
      finset_abs_prod_le_one s f fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hih : |∏ x ∈ s, f x - ∏ x ∈ s, g x| ≤ (s.card : ℝ) * η :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
         (fun x hx => hg x (Finset.mem_insert_of_mem hx))
         (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))
    have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
    rw [hsplit]
    calc |(f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)|
        ≤ |(f a - g a) * ∏ x ∈ s, f x| + |g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)| := abs_add_le _ _
      _ = |f a - g a| * |∏ x ∈ s, f x| + |g a| * |∏ x ∈ s, f x - ∏ x ∈ s, g x| := by
          rw [abs_mul, abs_mul]
      _ ≤ η * 1 + 1 * ((s.card : ℝ) * η) := add_le_add
          (mul_le_mul hda hfs (abs_nonneg _) hη)
          (mul_le_mul hga hih (abs_nonneg _) zero_le_one)
      _ = ((s.card : ℝ) + 1) * η := by ring

private lemma entry_le_one_of_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : GyiresConjecture20.IsDoublyStochastic A) (i j : Fin n) :
    0 ≤ A i j ∧ A i j ≤ 1 := by
  refine ⟨hA.1 i j, ?_⟩
  have hle : A i j ≤ ∑ c : Fin n, A i c :=
    Finset.single_le_sum (fun c _ => hA.1 i c) (Finset.mem_univ j)
  linarith [hA.2.1 i]

private lemma entry_sq_le_frobNormSq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    V i j ^ 2 ≤ frobNormSq V := by
  unfold frobNormSq frobInner
  have hnn : ∀ r c : Fin n, 0 ≤ V r c * V r c := fun r c => mul_self_nonneg _
  have h1 : V i j * V i j ≤ ∑ c : Fin n, V i c * V i c :=
    Finset.single_le_sum (fun c _ => hnn i c) (Finset.mem_univ j)
  have h2 : ∑ c : Fin n, V i c * V i c ≤ ∑ r : Fin n, ∑ c : Fin n, V r c * V r c :=
    Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => hnn r c) (Finset.mem_univ i)
  linarith [sq (V i j)]

private lemma hessianQuad_XStar_lipschitz {n : ℕ} (hn : 4 ≤ n) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : IsInBrualdiFace Y) {δ t : ℝ} (hδ : 0 ≤ δ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : frobNormSq (Y - XStar n) ≤ δ ^ 2) :
    |hessianQuad (XStar n + t • (Y - XStar n)) (Y - XStar n) -
        hessianQuad (XStar n) (Y - XStar n)| ≤
      (n.factorial : ℝ) * (n : ℝ) ^ 3 * δ * frobNormSq (Y - XStar n) := by
  let V := Y - XStar n
  have hX : IsInBrualdiFace (XStar n) :=
    brualdiLine_isInBrualdiFace (by omega) (tStar_pos hn).le (tStar_lt_one hn).le
  have hX_bnd : ∀ i j : Fin n, |XStar n i j| ≤ 1 := fun i j => by
    obtain ⟨h0, h1⟩ := entry_le_one_of_doublyStochastic hX.1 i j
    rw [abs_of_nonneg h0]; exact h1
  have hXt_bnd : ∀ i j : Fin n, |(XStar n + t • V) i j| ≤ 1 := fun i j => by
    obtain ⟨hx0, hx1⟩ := entry_le_one_of_doublyStochastic hX.1 i j
    obtain ⟨hy0, hy1⟩ := entry_le_one_of_doublyStochastic hY.1 i j
    have heq : (XStar n + t • V) i j = (1 - t) * XStar n i j + t * Y i j := by
      dsimp only [V]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    have h0 : 0 ≤ (1 - t) * XStar n i j + t * Y i j :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hx0) (mul_nonneg ht0 hy0)
    have h1 : (1 - t) * XStar n i j + t * Y i j ≤ 1 := by
      have ha : (1 - t) * XStar n i j ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr ht1)
      have hb : t * Y i j ≤ t * 1 := mul_le_mul_of_nonneg_left hy1 ht0
      linarith
    rw [abs_of_nonneg h0]; exact h1
  have hV_bnd : ∀ i j : Fin n, |V i j| ≤ δ := fun i j => by
    have hsq : V i j ^ 2 ≤ δ ^ 2 := le_trans (entry_sq_le_frobNormSq V i j) hf
    have h2 : |V i j| ≤ |δ| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hδ] at h2
  have hdiff_bnd : ∀ i j : Fin n, |(XStar n + t • V) i j - XStar n i j| ≤ δ := fun i j => by
    have heq : (XStar n + t • V) i j - XStar n i j = t * V i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq, abs_mul, abs_of_nonneg ht0]
    calc t * |V i j| ≤ 1 * δ := mul_le_mul ht1 (hV_bnd i j) (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hf_nn : 0 ≤ frobNormSq V := by
    unfold frobNormSq frobInner
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hprod_uv : ∀ p q : Fin n, ∀ σ : Equiv.Perm (Fin n),
      |V (σ p) p * V (σ q) q| ≤ frobNormSq V := fun p q σ => by
    have h2 : 2 * |V (σ p) p * V (σ q) q| ≤ V (σ p) p ^ 2 + V (σ q) q ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs (V (σ p) p), sq_abs (V (σ q) q), sq_nonneg (|V (σ p) p| - |V (σ q) q|)]
    have hp := entry_sq_le_frobNormSq V (σ p) p
    have hq := entry_sq_le_frobNormSq V (σ q) q
    linarith
  have hsub : hessianQuad (XStar n + t • V) V - hessianQuad (XStar n) V =
      ∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        V (σ p) p * V (σ q) q *
          (∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
           ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r) := by
    unfold hessianQuad
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by ring
  rw [show (Y - XStar n) = V from rfl, hsub]
  have hterm : ∀ σ : Equiv.Perm (Fin n), ∀ p : Fin n, ∀ q ∈ Finset.univ.erase p,
      |V (σ p) p * V (σ q) q *
        (∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
         ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r)| ≤
      (n : ℝ) * δ * frobNormSq V := fun σ p q _ => by
    rw [abs_mul]
    have hpd := finset_prod_sub_abs_le ((Finset.univ.erase p).erase q)
      (fun r => (XStar n + t • V) (σ r) r) (fun r => XStar n (σ r) r) hδ
      (fun r _ => hXt_bnd (σ r) r) (fun r _ => hX_bnd (σ r) r) (fun r _ => hdiff_bnd (σ r) r)
    have hcard : (((Finset.univ.erase p).erase q : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
    have hpd2 : |∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
          ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r| ≤ (n : ℝ) * δ :=
      le_trans hpd (mul_le_mul_of_nonneg_right hcard hδ)
    calc |V (σ p) p * V (σ q) q| *
          |∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
           ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r|
        ≤ frobNormSq V * ((n : ℝ) * δ) :=
          mul_le_mul (hprod_uv p q σ) hpd2 (abs_nonneg _) hf_nn
      _ = (n : ℝ) * δ * frobNormSq V := by ring
  calc |∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        V (σ p) p * V (σ q) q *
          (∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
           ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r)|
      ≤ ∑ σ : Equiv.Perm (Fin n), |∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          V (σ p) p * V (σ q) q *
            (∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
             ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n, |∑ q ∈ Finset.univ.erase p,
          V (σ p) p * V (σ q) q *
            (∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
             ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r)| :=
        Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          |V (σ p) p * V (σ q) q *
            (∏ r ∈ (Finset.univ.erase p).erase q, (XStar n + t • V) (σ r) r -
             ∏ r ∈ (Finset.univ.erase p).erase q, XStar n (σ r) r)| :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∑ _p : Fin n, ∑ _q ∈ Finset.univ.erase _p,
          (n : ℝ) * δ * frobNormSq V :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun p _ =>
          Finset.sum_le_sum fun q hq => hterm σ p q hq
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∑ _p : Fin n, (n : ℝ) * ((n : ℝ) * δ * frobNormSq V) := by
        refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.erase p : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n.factorial : ℝ) * (n : ℝ) ^ 3 * δ * frobNormSq V := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_perm,
          nsmul_eq_mul]
        ring

/-- `XStar n` is a strict local minimizer of `permanent` on Brualdi's face `Ω(C_n)`
(in Frobenius distance) for all `n ≥ 4`. -/
theorem XStar_strict_local_min {n : ℕ} (hn : 4 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      IsInBrualdiFace Y → Y ≠ XStar n → frobNormSq (Y - XStar n) < δ ^ 2 →
      (XStar n).permanent < Y.permanent := by
  obtain ⟨lam, hlam, hlb⟩ := hessianQuad_XStar_lower_bound hn
  let C : ℝ := (n.factorial : ℝ) * (n : ℝ) ^ 3
  have hC : 0 < C := by
    dsimp only [C]
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine ⟨lam / (2 * C), by positivity, fun Y hY hne hf => ?_⟩
  let V := Y - XStar n
  have hX : IsInBrualdiFace (XStar n) :=
    brualdiLine_isInBrualdiFace (by omega) (tStar_pos hn).le (tStar_lt_one hn).le
  have hV_tan : TangentBrualdi n V :=
    ⟨fun i => by simp only [V, Matrix.sub_apply, Finset.sum_sub_distrib, hY.1.2.1 i, hX.1.2.1 i, sub_self],
     fun j => by simp only [V, Matrix.sub_apply, Finset.sum_sub_distrib, hY.1.2.2 j, hX.1.2.2 j, sub_self],
     fun i hi => by simp only [V, Matrix.sub_apply, hY.2 i hi, hX.2 i hi, sub_self]⟩
  have hV_ne : V ≠ 0 := sub_ne_zero.mpr hne
  have hF_pos : 0 < frobNormSq V := by
    unfold frobNormSq frobInner
    have hnn : ∀ i j : Fin n, 0 ≤ V i j * V i j := fun i j => mul_self_nonneg _
    have hex : ∃ i j : Fin n, V i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hV_ne (Matrix.ext fun i j => h i j)
    obtain ⟨i₀, j₀, hij⟩ := hex
    have hpos : 0 < V i₀ j₀ * V i₀ j₀ := mul_self_pos.mpr hij
    have hle : V i₀ j₀ * V i₀ j₀ ≤ ∑ j : Fin n, V i₀ j * V i₀ j :=
      Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ j₀)
    have hle2 : ∑ j : Fin n, V i₀ j * V i₀ j ≤ ∑ i : Fin n, ∑ j : Fin n, V i j * V i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i₀)
    linarith
  have hH0 : lam * frobNormSq V ≤ hessianQuad (XStar n) V := hlb V hV_tan
  have hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < hessianQuad (XStar n + t • V) V := fun t ht => by
    have hlip := hessianQuad_XStar_lipschitz hn hY (δ := lam / (2 * C))
      (by positivity) ht.1 ht.2 hf.le
    have hCeq : C * (lam / (2 * C)) * frobNormSq V = (lam / 2) * frobNormSq V := by
      field_simp [hC.ne']
    have hdiff : hessianQuad (XStar n) V - hessianQuad (XStar n + t • V) V ≤
        (lam / 2) * frobNormSq V := by
      have ha : -(hessianQuad (XStar n + t • V) V - hessianQuad (XStar n) V) ≤
          |hessianQuad (XStar n + t • V) V - hessianQuad (XStar n) V| := neg_le_abs _
      dsimp only [C] at hCeq
      linarith
    have hpos_half : 0 < (lam / 2) * frobNormSq V := mul_pos (half_pos hlam) hF_pos
    linarith
  let f : ℝ → ℝ := fun t => (XStar n + t • V).permanent
  let f' : ℝ → ℝ := fun t => ∑ i : Fin n, ∑ j : Fin n, cofactor (XStar n + t • V) i j * V i j
  have hf'_mono : StrictMonoOn f' (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · exact fun t _ => (hasDerivAt_permanent_second (XStar n) V t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_permanent_second (XStar n) V t).deriv]
      exact hH_pos t (Set.Ioo_subset_Icc_self ht)
  have hf'_0 : f' 0 = 0 := by
    dsimp only [f']
    simp only [zero_smul, add_zero]
    exact first_deriv_tangent_eq_zero hn hV_tan
  have hf'_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f' t := fun t ht => by
    rw [← hf'_0]
    exact hf'_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self ht) ht.1
  have hf_mono : StrictMonoOn f (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · exact fun t _ => (hasDerivAt_permanent_line_at (XStar n) V t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_permanent_line_at (XStar n) V t).deriv]
      exact hf'_pos t ht
  have hlt := hf_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hf0 : f 0 = (XStar n).permanent := by simp [f]
  have hf1 : f 1 = Y.permanent := by simp [f, V]
  linarith

end MincProblem14
