import Conjectures.LiebOrder7.CharTableEngine7
import Conjectures.LiebOrder7.CharTableSmall7
import Conjectures.LiebOrder7.Intransitive7
import Mathlib.Analysis.MeanInequalities

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Elementary Transitive Irreps

Proves:
- `dominance_canonC7_1D` & `dominance_canonC7_all` (all 7/7 irreps of `C_7`)
- `dominance_canonD7_lin1` & `dominance_canonD7_elem` (4/5 irreps of `D_7`: `lin_1` + all 3 `2D` irreps)
- `dominance_canonAGL17_ind1` (`6D` irrep of `AGL(1,7)`)
- `dominance_canonF21_lin0`, `dominance_canonF21_lin1`, `dominance_canonF21_lin2` (`3/5` linear irreps of `F_21`)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ## 1. Auxiliary Linear Algebra & Permanent Identities -/

private lemma permanent_submatrix_perm7 (B : Matrix (Fin 7) (Fin 7) ℂ) (π : Equiv.Perm (Fin 7)) :
    (B.submatrix π π).permanent = B.permanent :=
  LiebOrder5.permanent_submatrix_perm B π

private lemma unit_diag_off_normSq_le_one {B : Matrix (Fin 7) (Fin 7) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 7, B i i = 1) (i j : Fin 7) :
    Complex.normSq (B i j) ≤ 1 := by
  have h2 : 0 ≤ (B.submatrix ![i, j] ![i, j]).det.re :=
    (Complex.le_def.mp (hB.submatrix ![i, j]).det_nonneg).1
  rw [Matrix.det_fin_two] at h2
  have hji : B j i = star (B i j) := (hB.isHermitian.apply j i).symm
  have hii : B i i = 1 := hdiag i
  have hjj : B j j = 1 := hdiag j
  have hmul : B i j * B j i = (Complex.normSq (B i j) : ℂ) := by
    rw [hji]; change B i j * starRingEnd ℂ (B i j) = _
    rw [Complex.mul_conj]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hii, hjj,
    hmul, one_mul, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h2
  linarith

private lemma posSemidef_diag_scale7 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef)
    (d : Fin 7 → ℝ) :
    (Matrix.of fun i j : Fin 7 => (d i : ℂ) * A i j * (d j : ℂ)).PosSemidef := by
  let B : Matrix (Fin 7) (Fin 7) ℂ := Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
  have hH : B.IsHermitian := by
    ext i j
    simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [show starRingEnd ℂ (A j i) = star (A j i) from rfl, hA.isHermitian.apply i j]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  let w : Fin 7 → ℂ := fun j => (d j : ℂ) * v j
  have hw := hA.dotProduct_mulVec_nonneg w
  have heq : star v ⬝ᵥ B *ᵥ v = star w ⬝ᵥ A *ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, B, w, Matrix.of_apply, Pi.star_apply, star_mul,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rwa [heq]

/-! ## 2. `(2,2,2,1)` Matching Inequality via `order7_intransitive_dominance` -/

private def s01_7e : Equiv.Perm (Fin 7) := Equiv.swap 0 1
private def s23_7e : Equiv.Perm (Fin 7) := Equiv.swap 2 3
private def s45_7e : Equiv.Perm (Fin 7) := Equiv.swap 4 5

private def K0_2221 : Subgroup (Equiv.Perm (Fin 7)) :=
  Subgroup.closure {s01_7e, s23_7e, s45_7e}

private lemma K0_fixes_six (g : K0_2221) : g.1 6 = 6 := by
  have hg := g.2
  dsimp only [K0_2221] at hg
  refine Subgroup.closure_induction
    (p := fun x _ => x 6 = 6)
    (mem := fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> decide)
    (one := rfl)
    (mul := fun x y _ _ hx hy => by simp [Equiv.Perm.mul_apply, hy, hx])
    (inv := fun x _ hx => by
      change x.symm 6 = 6
      exact x.symm_apply_eq.mpr hx.symm)
    hg

private lemma K0_not_pretransitive : ¬ MulAction.IsPretransitive K0_2221 (Fin 7) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_smul_eq (6 : Fin 7) (0 : Fin 7)
  have h6 : g • (6 : Fin 7) = g.1 6 := rfl
  rw [K0_fixes_six g] at h6
  rw [h6] at hg
  exact absurd hg (by decide)

private def k0Map (a b c : Fin 2) : Equiv.Perm (Fin 7) :=
  (if a = 1 then s01_7e else 1) * (if b = 1 then s23_7e else 1) * (if c = 1 then s45_7e else 1)

private lemma k0Map_mem (a b c : Fin 2) : k0Map a b c ∈ K0_2221 := by
  have hs0 : s01_7e ∈ K0_2221 := Subgroup.subset_closure (by simp)
  have hs2 : s23_7e ∈ K0_2221 := Subgroup.subset_closure (by simp)
  have hs4 : s45_7e ∈ K0_2221 := Subgroup.subset_closure (by simp)
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [k0Map, K0_2221.one_mem, K0_2221.mul_mem, hs0, hs2, hs4]

private lemma k0Map_inj : Function.Injective (fun p : Fin 2 × Fin 2 × Fin 2 => k0Map p.1 p.2.1 p.2.2) := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
  fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
  first | rfl | exact absurd h (by decide)

private lemma k0Map_surj (g : K0_2221) : ∃ p : Fin 2 × Fin 2 × Fin 2, k0Map p.1 p.2.1 p.2.2 = g.1 := by
  have hg := g.2
  dsimp only [K0_2221] at hg
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ p : Fin 2 × Fin 2 × Fin 2, k0Map p.1 p.2.1 p.2.2 = x)
    (mem := fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(1, 0, 0), by decide⟩
      · exact ⟨(0, 1, 0), by decide⟩
      · exact ⟨(0, 0, 1), by decide⟩)
    (one := ⟨(0, 0, 0), by decide⟩)
    (mul := fun x y _ _ ⟨⟨a1, b1, c1⟩, h1⟩ ⟨⟨a2, b2, c2⟩, h2⟩ => by
      refine ⟨(a1 + a2, b1 + b2, c1 + c2), ?_⟩
      rw [← h1, ← h2]
      fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
      fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;> decide)
    (inv := fun x _ ⟨⟨a, b, c⟩, hx⟩ => by
      refine ⟨(a, b, c), ?_⟩
      rw [← hx]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide)
    hg

private lemma prod_fin7 (f : Fin 7 → ℂ) :
    (∏ i : Fin 7, f i) = f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * f 6))))) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  rfl

open scoped Classical in
private lemma permProd_k0_sum {B : Matrix (Fin 7) (Fin 7) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 7, B i i = 1) :
    (∑ g : K0_2221, permProd B g.1) =
      ((1 + Complex.normSq (B 0 1) : ℝ) : ℂ) *
      ((1 + Complex.normSq (B 2 3) : ℝ) : ℂ) *
      ((1 + Complex.normSq (B 4 5) : ℝ) : ℂ) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ K0_2221 :=
    Equiv.ofBijective (fun p => ⟨k0Map p.1 p.2.1 p.2.2, k0Map_mem p.1 p.2.1 p.2.2⟩)
      ⟨fun p q h => k0Map_inj (congrArg Subtype.val h),
       fun g => let ⟨p, hp⟩ := k0Map_surj g; ⟨p, Subtype.ext hp⟩⟩
  rw [← Fintype.sum_equiv e _ (fun g => permProd B g.1) (fun _ => rfl)]
  simp_rw [Fintype.sum_prod_type]
  have h10 : B 1 0 * B 0 1 = (Complex.normSq (B 0 1) : ℂ) := by
    rw [← hB.isHermitian.apply 1 0]; change starRingEnd ℂ (B 0 1) * B 0 1 = _
    rw [mul_comm, Complex.mul_conj]
  have h32 : B 3 2 * B 2 3 = (Complex.normSq (B 2 3) : ℂ) := by
    rw [← hB.isHermitian.apply 3 2]; change starRingEnd ℂ (B 2 3) * B 2 3 = _
    rw [mul_comm, Complex.mul_conj]
  have h54 : B 5 4 * B 4 5 = (Complex.normSq (B 4 5) : ℂ) := by
    rw [← hB.isHermitian.apply 5 4]; change starRingEnd ℂ (B 4 5) * B 4 5 = _
    rw [mul_comm, Complex.mul_conj]
  have h01 : B 0 1 * B 1 0 = (Complex.normSq (B 0 1) : ℂ) := by rw [mul_comm, h10]
  have h23 : B 2 3 * B 3 2 = (Complex.normSq (B 2 3) : ℂ) := by rw [mul_comm, h32]
  have h45 : B 4 5 * B 5 4 = (Complex.normSq (B 4 5) : ℂ) := by rw [mul_comm, h54]
  have heach : ∀ a b c : Fin 2,
      permProd B (k0Map a b c) =
        (if a = 0 then (1 : ℂ) else (Complex.normSq (B 0 1) : ℂ)) *
        (if b = 0 then (1 : ℂ) else (Complex.normSq (B 2 3) : ℂ)) *
        (if c = 0 then (1 : ℂ) else (Complex.normSq (B 4 5) : ℂ)) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp only
    · have ev0 : k0Map 0 0 0 0 = 0 := by decide
      have ev1 : k0Map 0 0 0 1 = 1 := by decide
      have ev2 : k0Map 0 0 0 2 = 2 := by decide
      have ev3 : k0Map 0 0 0 3 = 3 := by decide
      have ev4 : k0Map 0 0 0 4 = 4 := by decide
      have ev5 : k0Map 0 0 0 5 = 5 := by decide
      have ev6 : k0Map 0 0 0 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
    · have ev0 : k0Map 0 0 1 0 = 0 := by decide
      have ev1 : k0Map 0 0 1 1 = 1 := by decide
      have ev2 : k0Map 0 0 1 2 = 2 := by decide
      have ev3 : k0Map 0 0 1 3 = 3 := by decide
      have ev4 : k0Map 0 0 1 4 = 5 := by decide
      have ev5 : k0Map 0 0 1 5 = 4 := by decide
      have ev6 : k0Map 0 0 1 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h45]
    · have ev0 : k0Map 0 1 0 0 = 0 := by decide
      have ev1 : k0Map 0 1 0 1 = 1 := by decide
      have ev2 : k0Map 0 1 0 2 = 3 := by decide
      have ev3 : k0Map 0 1 0 3 = 2 := by decide
      have ev4 : k0Map 0 1 0 4 = 4 := by decide
      have ev5 : k0Map 0 1 0 5 = 5 := by decide
      have ev6 : k0Map 0 1 0 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h23]
    · have ev0 : k0Map 0 1 1 0 = 0 := by decide
      have ev1 : k0Map 0 1 1 1 = 1 := by decide
      have ev2 : k0Map 0 1 1 2 = 3 := by decide
      have ev3 : k0Map 0 1 1 3 = 2 := by decide
      have ev4 : k0Map 0 1 1 4 = 5 := by decide
      have ev5 : k0Map 0 1 1 5 = 4 := by decide
      have ev6 : k0Map 0 1 1 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h23, ← h45]; ring
    · have ev0 : k0Map 1 0 0 0 = 1 := by decide
      have ev1 : k0Map 1 0 0 1 = 0 := by decide
      have ev2 : k0Map 1 0 0 2 = 2 := by decide
      have ev3 : k0Map 1 0 0 3 = 3 := by decide
      have ev4 : k0Map 1 0 0 4 = 4 := by decide
      have ev5 : k0Map 1 0 0 5 = 5 := by decide
      have ev6 : k0Map 1 0 0 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h01]
    · have ev0 : k0Map 1 0 1 0 = 1 := by decide
      have ev1 : k0Map 1 0 1 1 = 0 := by decide
      have ev2 : k0Map 1 0 1 2 = 2 := by decide
      have ev3 : k0Map 1 0 1 3 = 3 := by decide
      have ev4 : k0Map 1 0 1 4 = 5 := by decide
      have ev5 : k0Map 1 0 1 5 = 4 := by decide
      have ev6 : k0Map 1 0 1 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h01, ← h45]; ring
    · have ev0 : k0Map 1 1 0 0 = 1 := by decide
      have ev1 : k0Map 1 1 0 1 = 0 := by decide
      have ev2 : k0Map 1 1 0 2 = 3 := by decide
      have ev3 : k0Map 1 1 0 3 = 2 := by decide
      have ev4 : k0Map 1 1 0 4 = 4 := by decide
      have ev5 : k0Map 1 1 0 5 = 5 := by decide
      have ev6 : k0Map 1 1 0 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h01, ← h23]; ring
    · have ev0 : k0Map 1 1 1 0 = 1 := by decide
      have ev1 : k0Map 1 1 1 1 = 0 := by decide
      have ev2 : k0Map 1 1 1 2 = 3 := by decide
      have ev3 : k0Map 1 1 1 3 = 2 := by decide
      have ev4 : k0Map 1 1 1 4 = 5 := by decide
      have ev5 : k0Map 1 1 1 5 = 4 := by decide
      have ev6 : k0Map 1 1 1 6 = 6 := by decide
      simp [permProd, prod_fin7, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hdiag]
      rw [← h01, ← h23, ← h45]; ring
  simp only [Fin.sum_univ_two]
  change permProd B (k0Map 0 0 0) + permProd B (k0Map 0 0 1) +
      (permProd B (k0Map 0 1 0) + permProd B (k0Map 0 1 1)) +
    (permProd B (k0Map 1 0 0) + permProd B (k0Map 1 0 1) +
      (permProd B (k0Map 1 1 0) + permProd B (k0Map 1 1 1))) = _
  rw [heach 0 0 0, heach 0 0 1, heach 0 1 0, heach 0 1 1,
      heach 1 0 0, heach 1 0 1, heach 1 1 0, heach 1 1 1]
  simp only [↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 from by decide]
  push_cast
  ring

open scoped Classical in
private lemma per7_ge_matching {B : Matrix (Fin 7) (Fin 7) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 7, B i i = 1) (π : Equiv.Perm (Fin 7)) :
    (1 + Complex.normSq (B (π 0) (π 1))) *
      (1 + Complex.normSq (B (π 2) (π 3))) *
      (1 + Complex.normSq (B (π 4) (π 5))) ≤ B.permanent.re := by
  let B' := B.submatrix π π
  have hB' : B'.PosSemidef := hB.submatrix π
  have hB'_diag : ∀ i : Fin 7, B' i i = 1 := fun i => hdiag (π i)
  let ρ : Representation ℂ K0_2221 (Fin 1 → ℂ) := rep1D (1 : K0_2221 →* ℂ)
  have : Representation.IsIrreducible ρ := by
    have h1 : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hm := congr_arg (fun s : Subrepresentation ρ =>
          (fun _ : Fin 1 => (1 : ℂ)) ∈ s.toSubmodule) h
        have h0 : (fun _ : Fin 1 => (1 : ℂ)) = 0 := hm.mpr trivial
        exact one_ne_zero (congr_fun h0 0)⟩⟩
    refine ⟨fun s => ?_⟩
    have hle : Module.finrank ℂ s.toSubmodule ≤ 1 := by
      simpa [h1] using Submodule.finrank_le s.toSubmodule
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1s
    · left; exact Subrepresentation.ext (Submodule.finrank_eq_zero.mp h0)
    · right; exact Subrepresentation.ext (Submodule.eq_top_of_finrank_eq (h1s.trans h1.symm))
  have hdom := order7_intransitive_dominance K0_2221 K0_not_pretransitive ρ hB'
  have hchar : ∀ g : K0_2221, ρ.character g = 1 := fun g => by
    rw [rep1D_character]; rfl
  have hd_eq : d_chi_H K0_2221 ρ.character B' =
      ∑ g : K0_2221, permProd B' g.1 := by
    unfold d_chi_H
    simp [hchar]
  rw [hd_eq, permProd_k0_sum hB' hB'_diag, permanent_submatrix_perm7] at hdom
  simpa [B', Complex.ofReal_re] using hdom

/-! ## 3. `C_7` All `1D` Unitary Characters (`7/7` Irreps) -/

private def cyPerm7 (d : Fin 3) : Equiv.Perm (Fin 7) where
  toFun r := ⟨(r.1 * (d.1 + 1)) % 7, Nat.mod_lt _ (by decide)⟩
  invFun j := ⟨(j.1 * (if d = 0 then 1 else if d = 1 then 4 else 5)) % 7, Nat.mod_lt _ (by decide)⟩
  left_inv r := by fin_cases d <;> fin_cases r <;> decide
  right_inv j := by fin_cases d <;> fin_cases j <;> decide

private lemma cyPerm7_step (d : Fin 3) (r : Fin 7) :
    (t7 ^ (d.1 + 1)) (cyPerm7 d r) = cyPerm7 d (r + 1) := by
  fin_cases d <;> fin_cases r <;> decide

private lemma perm7_unit_cycle_bound {B : Matrix (Fin 7) (Fin 7) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i : Fin 7, B i i = 1) (d : Fin 3) :
    1 + 7 * ‖permProd B (t7 ^ (d.1 + 1))‖ ≤ B.permanent.re := by
  let cy := cyPerm7 d
  let x : Fin 7 → ℝ := fun r => Complex.normSq (B (cy r) (cy (r + 1)))
  have hx_nn : ∀ r : Fin 7, 0 ≤ x r := fun r => Complex.normSq_nonneg _
  have hx_le : ∀ r : Fin 7, x r ≤ 1 := fun r => unit_diag_off_normSq_le_one hB hdiag _ _
  let u : ℝ := ∏ r : Fin 7, x r
  have hu_nn : 0 ≤ u := Finset.prod_nonneg fun r _ => hx_nn r
  have hu_le : u ≤ 1 := Finset.prod_le_one (fun r _ => hx_nn r) (fun r _ => hx_le r)
  have hu_eq : u = Complex.normSq (permProd B (t7 ^ (d.1 + 1))) := by
    have hperm : permProd B (t7 ^ (d.1 + 1)) = ∏ r : Fin 7, B (cy r) (cy (r + 1)) := by
      unfold permProd
      rw [← Fintype.prod_equiv cy _ (fun i => B i ((t7 ^ (d.1 + 1)) i)) (fun _ => rfl)]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [cyPerm7_step d r]
    rw [hperm]
    clear hperm
    dsimp [u, x]
    change (∏ r : Fin 7, Complex.normSq (B (cy r) (cy (r + 1)))) =
      Complex.normSq (∏ r : Fin 7, B (cy r) (cy (r + 1)))
    have hmp : ∀ (s : Finset (Fin 7)) (f : Fin 7 → ℂ),
        Complex.normSq (∏ i ∈ s, f i) = ∏ i ∈ s, Complex.normSq (f i) := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha, Complex.normSq_mul, ih, Finset.prod_insert ha]
    exact (hmp Finset.univ _).symm
  -- 7 matchings: π_r sends (0..5) -> (r+1, r+2, r+3, r+4, r+5, r+6) via cyPerm7
  have hmatch : ∀ r : Fin 7,
      (1 + x (r + 1)) * (1 + x (r + 3)) * (1 + x (r + 5)) ≤ B.permanent.re := by
    intro r
    let sh : Equiv.Perm (Fin 7) := t7 ^ (r.1 + 1)
    let π := cy * sh
    have h0 : π 0 = cy (r + 1) := by fin_cases d <;> fin_cases r <;> decide
    have h1 : π 1 = cy (r + 2) := by fin_cases d <;> fin_cases r <;> decide
    have h2 : π 2 = cy (r + 3) := by fin_cases d <;> fin_cases r <;> decide
    have h3 : π 3 = cy (r + 4) := by fin_cases d <;> fin_cases r <;> decide
    have h4 : π 4 = cy (r + 5) := by fin_cases d <;> fin_cases r <;> decide
    have h5 : π 5 = cy (r + 6) := by fin_cases d <;> fin_cases r <;> decide
    have h12 : (r + 1) + 1 = r + 2 := by fin_cases r <;> decide
    have h34 : (r + 3) + 1 = r + 4 := by fin_cases r <;> decide
    have h56 : (r + 5) + 1 = r + 6 := by fin_cases r <;> decide
    have hgb := per7_ge_matching hB hdiag π
    rw [h0, h1, h2, h3, h4, h5, ← h12, ← h34, ← h56] at hgb
    exact hgb
  -- Sum over r : Fin 7
  have hsum7 : ∑ r : Fin 7, (1 + x (r + 1)) * (1 + x (r + 3)) * (1 + x (r + 5)) ≤
      7 * B.permanent.re := by
    calc ∑ r : Fin 7, (1 + x (r + 1)) * (1 + x (r + 3)) * (1 + x (r + 5))
        ≤ ∑ _r : Fin 7, B.permanent.re := Finset.sum_le_sum fun r _ => hmatch r
      _ = 7 * B.permanent.re := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Expand sum into 7 + linear + quadratic + cubic
  have hlin_eq : ∑ r : Fin 7, (x (r + 1) + x (r + 3) + x (r + 5)) = 3 * ∑ r : Fin 7, x r := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 : ∑ r : Fin 7, x (r + 1) = ∑ r : Fin 7, x r :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have s3 : ∑ r : Fin 7, x (r + 3) = ∑ r : Fin 7, x r :=
      Fintype.sum_equiv (Equiv.addRight 3) _ _ fun _ => rfl
    have s5 : ∑ r : Fin 7, x (r + 5) = ∑ r : Fin 7, x r :=
      Fintype.sum_equiv (Equiv.addRight 5) _ _ fun _ => rfl
    rw [s1, s3, s5]; ring
  have hlin_amgm : 7 * u ^ (1 / 7 : ℝ) ≤ ∑ r : Fin 7, x r := by
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 7))
      (fun _ => (1 / 7 : ℝ)) x (fun _ _ => by norm_num) (by simp) (fun r _ => hx_nn r)
    have hprod_rpow : ∏ r : Fin 7, x r ^ (1 / 7 : ℝ) = u ^ (1 / 7 : ℝ) := by
      rw [← Real.finsetProd_rpow Finset.univ _ (fun r _ => hx_nn r)]
    rw [hprod_rpow, ← Finset.mul_sum] at hgm
    linarith
  let q : Fin 7 × Fin 3 → ℝ := fun p =>
    match p.2 with
    | ⟨0, _⟩ => x (p.1 + 1) * x (p.1 + 3)
    | ⟨1, _⟩ => x (p.1 + 3) * x (p.1 + 5)
    | ⟨2, _⟩ => x (p.1 + 5) * x (p.1 + 1)
  have hq_nn : ∀ p : Fin 7 × Fin 3, 0 ≤ q p := fun p => by
    rcases p with ⟨r, j⟩; fin_cases j <;> exact mul_nonneg (hx_nn _) (hx_nn _)
  have hq_prod : ∏ p : Fin 7 × Fin 3, q p = u ^ 6 := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_three, q]
    have hsq : ∀ r : Fin 7,
        (x (r + 1) * x (r + 3)) * (x (r + 3) * x (r + 5)) * (x (r + 5) * x (r + 1)) =
          x (r + 1) ^ 2 * x (r + 3) ^ 2 * x (r + 5) ^ 2 := fun r => by ring
    simp_rw [hsq, Finset.prod_mul_distrib, Finset.prod_pow]
    have s1 : ∏ r : Fin 7, x (r + 1) = u :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have s3 : ∏ r : Fin 7, x (r + 3) = u := Fintype.prod_equiv (Equiv.addRight 3) _ _ fun _ => rfl
    have s5 : ∏ r : Fin 7, x (r + 5) = u := Fintype.prod_equiv (Equiv.addRight 5) _ _ fun _ => rfl
    rw [s1, s3, s5]; ring
  have hq_amgm : 21 * u ^ (2 / 7 : ℝ) ≤ ∑ p : Fin 7 × Fin 3, q p := by
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 7 × Fin 3))
      (fun _ => (1 / 21 : ℝ)) q (fun _ _ => by norm_num) (by simp) (fun p _ => hq_nn p)
    have hprod_rpow : ∏ p : Fin 7 × Fin 3, q p ^ (1 / 21 : ℝ) = (u ^ 6) ^ (1 / 21 : ℝ) := by
      rw [← hq_prod]
      exact Real.finsetProd_rpow Finset.univ q (fun p _ => hq_nn p) (1 / 21 : ℝ)
    have hrp : (u ^ 6) ^ (1 / 21 : ℝ) = u ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_natCast u 6, ← Real.rpow_mul hu_nn]; norm_num
    rw [hprod_rpow, hrp, ← Finset.mul_sum] at hgm
    linarith
  have hq_sum_eq : ∑ p : Fin 7 × Fin 3, q p =
      ∑ r : Fin 7, (x (r + 1) * x (r + 3) + x (r + 3) * x (r + 5) + x (r + 5) * x (r + 1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Fin.sum_univ_three, q]
  let cb : Fin 7 → ℝ := fun r => x (r + 1) * x (r + 3) * x (r + 5)
  have hcb_nn : ∀ r : Fin 7, 0 ≤ cb r := fun r =>
    mul_nonneg (mul_nonneg (hx_nn _) (hx_nn _)) (hx_nn _)
  have hcb_prod : ∏ r : Fin 7, cb r = u ^ 3 := by
    simp only [cb, Finset.prod_mul_distrib]
    have s1 : ∏ r : Fin 7, x (r + 1) = u := Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have s3 : ∏ r : Fin 7, x (r + 3) = u := Fintype.prod_equiv (Equiv.addRight 3) _ _ fun _ => rfl
    have s5 : ∏ r : Fin 7, x (r + 5) = u := Fintype.prod_equiv (Equiv.addRight 5) _ _ fun _ => rfl
    rw [s1, s3, s5]; ring
  have hcb_amgm : 7 * u ^ (3 / 7 : ℝ) ≤ ∑ r : Fin 7, cb r := by
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 7))
      (fun _ => (1 / 7 : ℝ)) cb (fun _ _ => by norm_num) (by simp) (fun r _ => hcb_nn r)
    have hprod_rpow : ∏ r : Fin 7, cb r ^ (1 / 7 : ℝ) = (u ^ 3) ^ (1 / 7 : ℝ) := by
      rw [← hcb_prod]
      exact Real.finsetProd_rpow Finset.univ cb (fun r _ => hcb_nn r) (1 / 7 : ℝ)
    have hrp : (u ^ 3) ^ (1 / 7 : ℝ) = u ^ (3 / 7 : ℝ) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu_nn]; norm_num
    rw [hprod_rpow, hrp, ← Finset.mul_sum] at hgm
    linarith
  have hexp : ∑ r : Fin 7, (1 + x (r + 1)) * (1 + x (r + 3)) * (1 + x (r + 5)) =
      7 + (∑ r : Fin 7, (x (r + 1) + x (r + 3) + x (r + 5))) +
        (∑ r : Fin 7, (x (r + 1) * x (r + 3) + x (r + 3) * x (r + 5) + x (r + 5) * x (r + 1))) +
        (∑ r : Fin 7, cb r) := by
    have hpt : ∀ r : Fin 7, (1 + x (r + 1)) * (1 + x (r + 3)) * (1 + x (r + 5)) =
        1 + (x (r + 1) + x (r + 3) + x (r + 5)) +
          (x (r + 1) * x (r + 3) + x (r + 3) * x (r + 5) + x (r + 5) * x (r + 1)) + cb r := by
      intro r; dsimp [cb]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  have hu1 : u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hu_nn hu_le (by norm_num) (by norm_num)
  have hu2 : u ^ (1 / 2 : ℝ) ≤ u ^ (2 / 7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hu_nn hu_le (by norm_num) (by norm_num)
  have hu3 : u ^ (1 / 2 : ℝ) ≤ u ^ (3 / 7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hu_nn hu_le (by norm_num) (by norm_num)
  have hu_sqrt : u ^ (1 / 2 : ℝ) = ‖permProd B (t7 ^ (d.1 + 1))‖ := by
    rw [hu_eq, Complex.normSq_eq_norm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  linarith [hsum7, hexp, hlin_eq, hlin_amgm, hq_sum_eq, hq_amgm, hcb_amgm, hu1, hu2, hu3, hu_sqrt]

open scoped Classical in
theorem dominance_canonC7_1D (χ : canonC7 →* ℂ)
    (hstar : ∀ g : canonC7, star (χ g) = χ g⁻¹)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC7 χ A).re ≤ A.permanent.re := by
  by_cases hzero : ∃ i : Fin 7, (A i i).re ≤ 0
  · obtain ⟨i, hi⟩ := hzero
    have hperm0 : ∀ σ : Equiv.Perm (Fin 7), permProd A σ = 0 :=
      permProd_eq_zero_of_diag_re_zero hA hi
    have hd0 : d_chi_H canonC7 χ A = 0 := by
      unfold d_chi_H; simp [hperm0]
    have hp0 : A.permanent = 0 := by
      rw [permanent_eq_sum_permProd]
      exact Finset.sum_eq_zero fun σ _ => hperm0 σ
    rw [hd0, hp0]
  · push Not at hzero
    let d : Fin 7 → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    let B : Matrix (Fin 7) (Fin 7) ℂ := Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    have hB : B.PosSemidef := posSemidef_diag_scale7 hA d
    have hdiag_im : ∀ i : Fin 7, (A i i).im = 0 := fun i => by
      have hi := hA.isHermitian.apply i i
      have hre := congrArg Complex.im hi
      simp [Complex.conj_im] at hre
      linarith
    have hA_diag : ∀ i : Fin 7, A i i = ((A i i).re : ℂ) := fun i =>
      Complex.ext rfl (hdiag_im i)
    have hB_diag : ∀ i : Fin 7, B i i = 1 := fun i => by
      dsimp [B, d]
      rw [hA_diag i]
      have hpos := hzero i
      have hsq : Real.sqrt (A i i).re ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hmul_sq : (Real.sqrt (A i i).re)⁻¹ * (A i i).re * (Real.sqrt (A i i).re)⁻¹ = 1 := by
        calc (Real.sqrt (A i i).re)⁻¹ * (A i i).re * (Real.sqrt (A i i).re)⁻¹
            = (Real.sqrt (A i i).re)⁻¹ * (Real.sqrt (A i i).re * Real.sqrt (A i i).re) *
                (Real.sqrt (A i i).re)⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
          _ = ((Real.sqrt (A i i).re)⁻¹ * Real.sqrt (A i i).re) *
                (Real.sqrt (A i i).re * (Real.sqrt (A i i).re)⁻¹) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hsq, mul_inv_cancel₀ hsq, one_mul]
      exact_mod_cast hmul_sq
    let P_diag : ℝ := ∏ i : Fin 7, (A i i).re
    have hP_pos : 0 < P_diag := Finset.prod_pos fun i _ => hzero i
    have hperm_scale : ∀ σ : Equiv.Perm (Fin 7),
        permProd A σ = (P_diag : ℂ) * permProd B σ := fun σ => by
      have hprod_d : ∏ i : Fin 7, ((d i : ℂ) * (d (σ i) : ℂ)) = (P_diag : ℂ)⁻¹ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _ (fun i => (d i : ℂ)) (fun _ => rfl),
          ← Finset.prod_mul_distrib]
        have hsq : ∀ i : Fin 7, (d i : ℂ) * (d i : ℂ) = ((A i i).re : ℂ)⁻¹ := fun i => by
          dsimp [d]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_inv]
          congr 1
          rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (hzero i).le]
        simp_rw [hsq]
        change (∏ i ∈ Finset.univ, ((A i i).re : ℂ)⁻¹) = (P_diag : ℂ)⁻¹
        rw [Finset.prod_inv_distrib]
        congr 1
        simp [P_diag]
      have hB_eq : permProd B σ = (∏ i : Fin 7, ((d i : ℂ) * (d (σ i) : ℂ))) * permProd A σ := by
        unfold permProd
        simp only [B, Matrix.of_apply]
        calc ∏ i : Fin 7, ((d i : ℂ) * A i (σ i) * (d (σ i) : ℂ))
            = ∏ i : Fin 7, (((d i : ℂ) * (d (σ i) : ℂ)) * A i (σ i)) :=
              Finset.prod_congr rfl fun i _ => by ring
          _ = (∏ i : Fin 7, ((d i : ℂ) * (d (σ i) : ℂ))) * ∏ i : Fin 7, A i (σ i) :=
              Finset.prod_mul_distrib
      rw [hB_eq, hprod_d, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hP_pos.ne'), one_mul]
    have hB_dom : (d_chi_H canonC7 χ B).re ≤ B.permanent.re := by
      have hb0 := perm7_unit_cycle_bound hB hB_diag 0
      have hb1 := perm7_unit_cycle_bound hB hB_diag 1
      have hb2 := perm7_unit_cycle_bound hB hB_diag 2
      have hb_ge1 : 1 ≤ B.permanent.re := by
        have h0n : 0 ≤ ‖permProd B (t7 ^ ((0 : Fin 3).1 + 1))‖ := norm_nonneg _
        linarith
      have hc_card : Fintype.card canonC7 = 7 := by
        let e : Fin 7 ≃ canonC7 :=
          { toFun := fun k => ⟨t7 ^ k.1, (mem_canonC7_iff_pow _).mpr ⟨k, rfl⟩⟩
            invFun := fun g => ⟨(g.1 0).1, (g.1 0).2⟩
            left_inv := fun k => Fin.ext (by
              change ((t7 ^ k.1) 0).1 = k.1
              rw [t7_pow_zero_apply]; exact Nat.mod_eq_of_lt k.2)
            right_inv := fun g => Subtype.ext (by
              rcases (mem_canonC7_iff_pow g.1).mp g.2 with ⟨k, hk⟩
              change t7 ^ (g.1 0).1 = g.1
              rw [hk, t7_pow_zero_apply]
              dsimp; rw [Nat.mod_eq_of_lt k.2]) }
        rw [← Fintype.card_congr e, Fintype.card_fin]
      let e7 : Fin 7 ≃ canonC7 :=
        { toFun := fun k => ⟨t7 ^ k.1, (mem_canonC7_iff_pow _).mpr ⟨k, rfl⟩⟩
          invFun := fun g => ⟨(g.1 0).1, (g.1 0).2⟩
          left_inv := fun k => Fin.ext (by
            change ((t7 ^ k.1) 0).1 = k.1
            rw [t7_pow_zero_apply]; exact Nat.mod_eq_of_lt k.2)
          right_inv := fun g => Subtype.ext (by
            rcases (mem_canonC7_iff_pow g.1).mp g.2 with ⟨k, hk⟩
            change t7 ^ (g.1 0).1 = g.1
            rw [hk, t7_pow_zero_apply]
            dsimp; rw [Nat.mod_eq_of_lt k.2]) }
      have h1 : χ 1 = 1 := map_one χ
      have hsum_c7 : d_chi_H canonC7 χ B =
          1 + ∑ k ∈ (Finset.univ : Finset (Fin 7)).erase 0, χ (e7 k) * permProd B (e7 k).1 := by
        unfold d_chi_H
        rw [h1, inv_one, one_mul, ← Fintype.sum_equiv e7 _ (fun g => χ g * permProd B g.1) (fun _ => rfl)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 7))]
        congr 1
        have he0 : e7 0 = 1 := Subtype.ext (by simp [e7])
        rw [he0, h1, one_mul]
        simp [permProd, hB_diag]
      have hpair : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3),
          (χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1 +
           χ (e7 ⟨7 - k, by omega⟩) * permProd B (e7 ⟨7 - k, by omega⟩).1).re ≤
            2 * ‖permProd B (t7 ^ k)‖ := by
        intro k hk1 hk3
        have hinv : e7 ⟨7 - k, by omega⟩ = (e7 ⟨k, by omega⟩)⁻¹ := by
          apply Subtype.ext
          change t7 ^ (7 - k) = (t7 ^ k)⁻¹
          rw [eq_comm, inv_eq_iff_mul_eq_one, ← pow_add, show k + (7 - k) = 7 by omega]
          decide
        have hperm_inv : permProd B ((e7 ⟨k, by omega⟩)⁻¹).1 =
            star (permProd B (e7 ⟨k, by omega⟩).1) :=
          (star_permProd_of_hermitian hB.isHermitian _).symm
        rw [hinv, ← hstar, hperm_inv, ← star_mul']
        have hre_eq : (χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1 +
            star (χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1)).re =
            2 * (χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1).re := by
          simp [Complex.add_re, Complex.conj_re]; ring
        rw [hre_eq]
        have hnorm1 : ‖χ (e7 ⟨k, by omega⟩)‖ = 1 := by
          have hsq : Complex.normSq (χ (e7 ⟨k, by omega⟩)) = 1 := by
            have hinv_m : χ (e7 ⟨k, by omega⟩) * χ (e7 ⟨k, by omega⟩)⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel, map_one]
            have hmul : χ (e7 ⟨k, by omega⟩) * star (χ (e7 ⟨k, by omega⟩)) = 1 := by
              rwa [hstar]
            change χ (e7 ⟨k, by omega⟩) * starRingEnd ℂ (χ (e7 ⟨k, by omega⟩)) = 1 at hmul
            rw [Complex.mul_conj] at hmul
            exact_mod_cast congrArg Complex.re hmul
          rw [Complex.normSq_eq_norm_sq] at hsq
          nlinarith [norm_nonneg (χ (e7 ⟨k, by omega⟩))]
        have hre_le : (χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1).re ≤
            ‖permProd B (t7 ^ k)‖ := by
          calc (χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1).re
              ≤ ‖χ (e7 ⟨k, by omega⟩) * permProd B (e7 ⟨k, by omega⟩).1‖ := Complex.re_le_norm _
            _ = ‖χ (e7 ⟨k, by omega⟩)‖ * ‖permProd B (e7 ⟨k, by omega⟩).1‖ := norm_mul _ _
            _ = ‖permProd B (t7 ^ k)‖ := by rw [hnorm1, one_mul]; rfl
        linarith
      have h6_split : (∑ k ∈ (Finset.univ : Finset (Fin 7)).erase 0,
          χ (e7 k) * permProd B (e7 k).1).re =
          (χ (e7 ⟨1, by decide⟩) * permProd B (e7 ⟨1, by decide⟩).1 +
           χ (e7 ⟨6, by decide⟩) * permProd B (e7 ⟨6, by decide⟩).1).re +
          (χ (e7 ⟨2, by decide⟩) * permProd B (e7 ⟨2, by decide⟩).1 +
           χ (e7 ⟨5, by decide⟩) * permProd B (e7 ⟨5, by decide⟩).1).re +
          (χ (e7 ⟨3, by decide⟩) * permProd B (e7 ⟨3, by decide⟩).1 +
           χ (e7 ⟨4, by decide⟩) * permProd B (e7 ⟨4, by decide⟩).1).re := by
        have hs : (Finset.univ : Finset (Fin 7)).erase 0 =
            {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩} := by
          decide
        rw [hs]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Complex.add_re]; ring
      rw [hsum_c7, Complex.add_re, Complex.one_re, h6_split]
      have hp1 := hpair 1 (by decide) (by decide)
      have hp2 := hpair 2 (by decide) (by decide)
      have hp3 := hpair 3 (by decide) (by decide)
      have hb0' : 1 + 7 * ‖permProd B (t7 ^ 1)‖ ≤ B.permanent.re := by simpa using hb0
      have hb1' : 1 + 7 * ‖permProd B (t7 ^ 2)‖ ≤ B.permanent.re := by simpa using hb1
      have hb2' : 1 + 7 * ‖permProd B (t7 ^ 3)‖ ≤ B.permanent.re := by simpa using hb2
      linarith
    have hA_d : d_chi_H canonC7 χ A = (P_diag : ℂ) * d_chi_H canonC7 χ B := by
      unfold d_chi_H
      have hsum : (∑ g : canonC7, χ g * permProd A g.1) =
          (P_diag : ℂ) * ∑ g : canonC7, χ g * permProd B g.1 := by
        rw [Finset.mul_sum]
        congr 1; ext g; rw [hperm_scale]; ring
      rw [hsum]; ring
    have hA_p : A.permanent = (P_diag : ℂ) * B.permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.mul_sum]
      congr 1
      ext σ
      rw [hperm_scale]
    rw [hA_d, hA_p, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left hB_dom hP_pos.le

theorem dominance_canonC7_all
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC7 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC7 ρ.character A).re ≤ A.permanent.re := by
  obtain ⟨χ, hstar, heq⟩ := char_complete_canonC7 ρ
  rw [heq A]
  exact dominance_canonC7_1D χ hstar hA

/-! ## 4. `D_7` Elementary Irreps (`lin_1` + all 3 `2D` irreps) -/

private lemma permProd_involution_re_nonneg {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef)
    {σ : Equiv.Perm (Fin 7)} (hσ : σ * σ = 1) :
    0 ≤ (permProd A σ).re := by
  have hsq : ∀ i : Fin 7, σ (σ i) = i := fun i => by
    have h := congrArg (fun f : Equiv.Perm (Fin 7) => f i) hσ
    simpa [Equiv.Perm.mul_apply] using h
  let Sfix : Finset (Fin 7) := Finset.univ.filter fun i => σ i = i
  let Slo : Finset (Fin 7) := Finset.univ.filter fun i => i < σ i
  let Shi : Finset (Fin 7) := Finset.univ.filter fun i => σ i < i
  have hpart : (Finset.univ : Finset (Fin 7)) = Sfix ∪ (Slo ∪ Shi) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Sfix, Slo, Shi]
    rcases lt_trichotomy i (σ i) with h | h | h
    · right; left; exact h
    · left; exact h.symm
    · right; right; exact h
  have hd1 : Disjoint Sfix (Slo ∪ Shi) := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [Sfix, Slo, Shi, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with h2 | h2 <;> [exact ne_of_lt h2 h1.symm; exact ne_of_lt h2 h1]
  have hd2 : Disjoint Slo Shi := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [Slo, Shi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hprod_split : permProd A σ =
      (∏ i ∈ Sfix, A i i) * ((∏ i ∈ Slo, A i (σ i)) * (∏ i ∈ Shi, A i (σ i))) := by
    unfold permProd
    rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hhi_eq : ∏ i ∈ Shi, A i (σ i) = ∏ i ∈ Slo, A (σ i) i := by
    refine (Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [Slo, Shi, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [hsq i]
    · intro a _ b _ hab
      have := congrArg σ hab
      rwa [hsq a, hsq b] at this
    · intro i hi
      simp only [Slo, Shi, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨σ i, by rwa [hsq i], hsq i⟩
    · intro i _; rw [hsq i]
  have hpair_prod : (∏ i ∈ Slo, A i (σ i)) * (∏ i ∈ Shi, A i (σ i)) =
      ∏ i ∈ Slo, (Complex.normSq (A i (σ i)) : ℂ) := by
    rw [hhi_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hA.isHermitian.apply (σ i) i]
    change A i (σ i) * starRingEnd ℂ (A i (σ i)) = _
    rw [Complex.mul_conj]
  have hfix_re : ∏ i ∈ Sfix, A i i = ((∏ i ∈ Sfix, (A i i).re : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => Complex.ext rfl ?_
    have hi := hA.isHermitian.apply i i
    have him := congrArg Complex.im hi
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith
  rw [hprod_split, hpair_prod, hfix_re]
  have hfix_nn : 0 ≤ ∏ i ∈ Sfix, (A i i).re :=
    Finset.prod_nonneg fun i _ => psd_diag_re_nonneg hA i
  have hpair_nn : 0 ≤ ∏ i ∈ Slo, Complex.normSq (A i (σ i)) :=
    Finset.prod_nonneg fun i _ => Complex.normSq_nonneg _
  rw [show (∏ i ∈ Slo, (Complex.normSq (A i (σ i)) : ℂ)) =
      ((∏ i ∈ Slo, Complex.normSq (A i (σ i)) : ℝ) : ℂ) by push_cast; rfl]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hfix_nn hpair_nn

open scoped Classical in
theorem dominance_canonD7_lin1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD7 (fun g => (Equiv.Perm.sign g.1 : ℂ)) A).re ≤ A.permanent.re := by
  have htriv : (d_chi_H canonC7 (1 : canonC7 →* ℂ) A).re ≤ A.permanent.re :=
    dominance_canonC7_1D 1 (fun _ => by simp) hA
  have hinv_D7 : ∀ g : canonD7, g.1 ∉ canonC7 → g.1 * g.1 = 1 := by
    intro g hnc
    rcases mem_canonD7_cases g.1 g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ((mem_canonC7_iff_pow g.1).mpr ⟨k, hk⟩) hnc
    · rw [hk]; fin_cases k <;> decide
  have hsgn_split : ∀ g : canonD7,
      (Equiv.Perm.sign g.1 : ℂ) * permProd A g.1 =
        (if g.1 ∈ canonC7 then permProd A g.1 else 0) -
        (if g.1 ∉ canonC7 then permProd A g.1 else 0) := by
    intro g
    rcases mem_canonD7_cases g.1 g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hc : g.1 ∈ canonC7 := (mem_canonC7_iff_pow g.1).mpr ⟨k, hk⟩
      have ht7s : Equiv.Perm.sign t7 = 1 := by decide
      have hs : Equiv.Perm.sign g.1 = 1 := by rw [hk, map_pow, ht7s, one_pow]
      simp [hc, hs]
    · have hnc : g.1 ∉ canonC7 := fun hc => by
        have ht7s : Equiv.Perm.sign t7 = 1 := by decide
        have hms : Equiv.Perm.sign m_neg7 = -1 := by decide
        rcases (mem_canonC7_iff_pow g.1).mp hc with ⟨k', hk'⟩
        have hs1 : Equiv.Perm.sign g.1 = 1 := by rw [hk', map_pow, ht7s, one_pow]
        have hs2 : Equiv.Perm.sign g.1 = -1 := by rw [hk, map_mul, map_pow, ht7s, one_pow, one_mul, hms]
        exact absurd (hs1.symm.trans hs2) (by decide)
      have hs : Equiv.Perm.sign g.1 = -1 := by
        have ht7s : Equiv.Perm.sign t7 = 1 := by decide
        have hms : Equiv.Perm.sign m_neg7 = -1 := by decide
        rw [hk, map_mul, map_pow, ht7s, one_pow, one_mul, hms]
      simp [hnc, hs]
  have hdiff : d_chi_H canonD7 (fun g => (Equiv.Perm.sign g.1 : ℂ)) A =
      d_chi_H canonC7 (1 : canonC7 →* ℂ) A -
        ∑ g ∈ Finset.univ.filter (fun g : canonD7 => g.1 ∉ canonC7), permProd A g.1 := by
    unfold d_chi_H
    simp only [OneMemClass.coe_one, map_one, Units.val_one, Int.cast_one, inv_one, one_mul, MonoidHom.one_apply]
    simp_rw [hsgn_split, Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 1
    let i : canonC7 → canonD7 := fun g => ⟨g.1, canonC7_le_canonD7 g.2⟩
    refine (Finset.sum_bij (fun g _ => i g) ?_ ?_ ?_ ?_).symm
    · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩
    · intro a _ b _ hab; exact Subtype.ext (congrArg (fun x : canonD7 => x.1) hab)
    · intro g hg; exact ⟨⟨g.1, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro g _; rfl
  have htail_nn : 0 ≤ (∑ g ∈ Finset.univ.filter (fun g : canonD7 => g.1 ∉ canonC7), permProd A g.1).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun g hg =>
      permProd_involution_re_nonneg hA (hinv_D7 g (Finset.mem_filter.mp hg).2)
  rw [hdiff, Complex.sub_re]
  linarith

theorem dominance_canonD7_elem
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonD7 V) [Representation.IsIrreducible ρ]
    (htriv_dom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef →
      (d_chi_H canonD7 (fun _ => (1 : ℂ)) B).re ≤ B.permanent.re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD7 ρ.character A).re ≤ A.permanent.re := by
  rcases char_complete_canonD7 ρ with htriv | hsign | ⟨ψ, hψ_star, h2d⟩
  · rw [htriv A]; exact htriv_dom A hA
  · rw [hsign A]; exact dominance_canonD7_lin1 hA
  · rw [h2d A]
    have h1 := dominance_canonC7_1D ψ hψ_star hA
    have h2 : (d_chi_H canonC7 (fun g => star (ψ g)) A).re ≤ A.permanent.re :=
      dominance_of_star_char7 (fun g => ψ g) (fun B hB => dominance_canonC7_1D ψ hψ_star hB) hA
    have hre : ((1 / 2 : ℂ) * (d_chi_H canonC7 ψ A + d_chi_H canonC7 (fun g => star (ψ g)) A)).re =
        (1 / 2 : ℝ) * ((d_chi_H canonC7 ψ A).re + (d_chi_H canonC7 (fun g => star (ψ g)) A).re) := by
      simp [Complex.add_re]
    rw [hre]
    linarith

/-! ## 5. `AGL(1,7)` 6D Irrep & `F_21` Three Linear Irreps -/

private noncomputable def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma zeta7_pow_seven : zeta7 ^ 7 = 1 := by
  dsimp [zeta7]
  rw [← Complex.exp_nat_mul]
  push_cast
  have heq : (7 : ℂ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by ring
  rw [heq, Complex.exp_two_pi_mul_I]

private lemma zeta7_sum_eq (r : Fin 7) :
    (∑ m : Fin 7, zeta7 ^ (m.1 * r.1)) = if r = 0 then 7 else 0 := by
  split_ifs with hr
  · subst hr; simp
  · have hmul : (zeta7 ^ r.1 - 1) * ∑ m : Fin 7, zeta7 ^ (m.1 * r.1) = 0 := by
      have hgeom : (zeta7 ^ r.1 - 1) * ∑ m : Fin 7, (zeta7 ^ r.1) ^ m.1 = (zeta7 ^ r.1) ^ 7 - 1 := by
        simp only [Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, pow_zero]
        ring
      have hpow : ∀ m : Fin 7, (zeta7 ^ r.1) ^ m.1 = zeta7 ^ (m.1 * r.1) := fun m => by
        rw [← pow_mul, mul_comm r.1 m.1]
      simp_rw [hpow] at hgeom
      rw [hgeom, ← pow_mul, mul_comm r.1 7, pow_mul, zeta7_pow_seven, one_pow, sub_self]
    have hne : zeta7 ^ r.1 - 1 ≠ 0 := by
      intro h0
      have heq : zeta7 ^ r.1 = 1 := sub_eq_zero.mp h0
      have harg : 2 * Real.pi * (r.1 : ℝ) / 7 ∈ Set.range (fun k : ℤ => k * (2 * Real.pi)) := by
        have hexp : Complex.exp (((2 * Real.pi * (r.1 : ℝ) / 7 : ℝ) : ℂ) * Complex.I) = 1 := by
          dsimp [zeta7] at heq
          rw [← Complex.exp_nat_mul] at heq
          convert heq using 2
          push_cast; ring
        rw [Complex.exp_eq_one_iff] at hexp
        obtain ⟨k, hk⟩ := hexp
        refine ⟨k, ?_⟩
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_add, sub_zero,
          Complex.intCast_re, Complex.intCast_im] at him
        linarith
      obtain ⟨k, hk⟩ := harg
      have hk_eq : (r.1 : ℝ) = 7 * (k : ℝ) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc (r.1 : ℝ) = (2 * Real.pi * (r.1 : ℝ) / 7) * 7 / (2 * Real.pi) := by field_simp [hpi]
          _ = ((k : ℝ) * (2 * Real.pi)) * 7 / (2 * Real.pi) := by dsimp only at hk; rw [← hk]
          _ = 7 * (k : ℝ) := by field_simp [hpi]
      have hr0 : r.1 = 0 := by
        have hlt : (r.1 : ℝ) < 7 := by exact_mod_cast r.2
        have hnn : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg _
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          rcases abs_cases (k : ℝ) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
        rw [hk0] at hk_eq
        simp at hk_eq
        exact congrArg Fin.val hk_eq
      exact hr (Fin.ext hr0)
    exact (mul_eq_zero.mp hmul).resolve_left hne

private noncomputable def c7Char (m : Fin 7) : canonC7 →* ℂ where
  toFun g := zeta7 ^ (m.1 * (g.1 0).1)
  map_one' := by simp
  map_mul' a b := by
    rcases (mem_canonC7_iff_pow a.1).mp a.2 with ⟨ka, hka⟩
    rcases (mem_canonC7_iff_pow b.1).mp b.2 with ⟨kb, hkb⟩
    have hab : (a * b).1 = t7 ^ (ka.1 + kb.1) := by
      change a.1 * b.1 = _; rw [hka, hkb, ← pow_add]
    rw [hab, t7_pow_zero_apply,
      show (a.1 0).1 = ka.1 from by rw [hka, t7_pow_zero_apply]; dsimp; exact Nat.mod_eq_of_lt ka.2,
      show (b.1 0).1 = kb.1 from by rw [hkb, t7_pow_zero_apply]; dsimp; exact Nat.mod_eq_of_lt kb.2]
    dsimp only
    have hm : (m.1 * ((ka.1 + kb.1) % 7)) % 7 = (m.1 * ka.1 + m.1 * kb.1) % 7 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]
    conv_lhs => rw [← Nat.div_add_mod (m.1 * ((ka.1 + kb.1) % 7)) 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul, hm]
    conv_rhs => rw [← pow_add, ← Nat.div_add_mod (m.1 * ka.1 + m.1 * kb.1) 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]

private lemma c7Char_star (m : Fin 7) (g : canonC7) : star (c7Char m g) = c7Char m g⁻¹ := by
  have hg7 : g ^ 7 = 1 := by
    apply Subtype.ext; rcases (mem_canonC7_iff_pow g.1).mp g.2 with ⟨k, hk⟩
    change g.1 ^ 7 = 1
    have ht7 : t7 ^ 7 = 1 := by decide
    rw [hk, ← pow_mul, mul_comm k.1 7, pow_mul, ht7, one_pow]
  have h7 : c7Char m g ^ 7 = 1 := by rw [← map_pow, hg7, map_one]
  have hnorm : ‖c7Char m g‖ = 1 := by
    have hnp : ‖c7Char m g‖ ^ 7 = 1 := by rw [← norm_pow, h7, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hnp
  have hns : Complex.normSq (c7Char m g) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hmul : c7Char m g * star (c7Char m g) = 1 := by
    change c7Char m g * starRingEnd ℂ (c7Char m g) = 1
    rw [Complex.mul_conj, hns, Complex.ofReal_one]
  have hinv : c7Char m g * c7Char m g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact mul_left_cancel₀ (fun h => by rw [h, zero_mul] at hinv; exact one_ne_zero hinv.symm)
    (hmul.trans hinv.symm)

open scoped Classical in
theorem dominance_canonAGL17_ind1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonAGL17 (cte_char_AGL17 ⟨6, by decide⟩) A).re ≤ A.permanent.re := by
  have hmatch : ∀ k : Fin 5040,
      (6 : ℂ) * normChar5040 canonAGL17 (cte_char_AGL17 ⟨6, by decide⟩) k =
        ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, normChar5040 canonC7 (c7Char m) k := by
    intro k
    have hc7_in_agl : ∀ g : Fin 5040, (perm7OfFin g ∈ canonC7) → (perm7OfFin g ∈ canonAGL17) := by
      intro g hg
      have hc : canonC7 ≤ canonAGL17 := by
        rw [canonC7, Subgroup.closure_le]
        intro x hx; simp only [Set.mem_singleton_iff] at hx; rw [hx]
        exact Subgroup.subset_closure (by simp)
      exact hc hg
    by_cases hC7 : perm7OfFin k ∈ canonC7
    · have hAGL := hc7_in_agl k hC7
      rcases (mem_canonC7_iff_pow _).mp hC7 with ⟨r, hr⟩
      have h0 : (perm7OfFin k 0).1 = r.1 := by
        rw [hr, t7_pow_zero_apply]; dsimp; exact Nat.mod_eq_of_lt r.2
      have hc7_rhs : ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, normChar5040 canonC7 (c7Char m) k =
          if r = 0 then (6 : ℂ) else -1 := by
        have hterm : ∀ m : Fin 7, normChar5040 canonC7 (c7Char m) k = zeta7 ^ (m.1 * r.1) := fun m => by
          unfold normChar5040
          rw [dif_pos hC7, map_one, inv_one, one_mul]
          dsimp [c7Char]
          rw [h0]
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 7))
          (fun m => normChar5040 canonC7 (c7Char m) k) (Finset.mem_univ (0 : Fin 7))
        have hz0 : normChar5040 canonC7 (c7Char 0) k = 1 := by rw [hterm 0]; simp
        have htot : ∑ m : Fin 7, normChar5040 canonC7 (c7Char m) k = if r = 0 then 7 else 0 := by
          simp_rw [hterm]; exact zeta7_sum_eq r
        rw [hz0, htot] at hadd
        by_cases hr0 : r = 0
        · rw [if_pos hr0] at hadd ⊢; linear_combination hadd
        · rw [if_neg hr0] at hadd ⊢; linear_combination hadd
      have hcl_val : cte_tbl_AGL17 ⟨6, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 k)) =
          if r = 0 then ⟨6, 0⟩ else ⟨-1, 0⟩ := by
        have hdeg0 : cte_tbl_AGL17 ⟨6, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨6, 0⟩ := by decide
        by_cases hr0 : r = 0
        · rw [if_pos hr0]
          have hk0 : k = 0 := by
            have hp : perm7OfFin k = 1 := by rw [hr, hr0]; simp
            have hkp := congrArg finOfPerm7 hp
            rwa [finOfPerm7_perm7OfFin, finOfPerm7_one] at hkp
          subst hk0; exact hdeg0
        · rw [if_neg hr0]
          have hfin : ∀ j : Fin 7, j ≠ 0 →
              cte_tbl_AGL17 ⟨6, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 (finOfPerm7 (t7 ^ j.1)))) = ⟨-1, 0⟩ := by
            intro j hj; fin_cases j <;> first | exact absurd rfl hj | decide +kernel
          have hkj := hfin r hr0
          rwa [← hr, finOfPerm7_perm7OfFin] at hkj
      have hlhs : (6 : ℂ) * normChar5040 canonAGL17 (cte_char_AGL17 ⟨6, by decide⟩) k =
          if r = 0 then (6 : ℂ) else -1 := by
        unfold normChar5040
        rw [dif_pos hAGL]
        have h1 : cte_char_AGL17 ⟨6, by decide⟩ 1 = (6 : ℂ) := by
          dsimp [cte_char_AGL17]
          rw [finOfPerm7_one]
          rw [show cte_tbl_AGL17 6 (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨6, 0⟩ from by decide]
          simp [ZOmega.toC]
        have hk_inv : finOfPerm7 (perm7OfFin k) = k := finOfPerm7_perm7OfFin k
        rw [h1]
        dsimp [cte_char_AGL17]
        rw [hk_inv]
        change (6 : ℂ) * ((6 : ℂ)⁻¹ * ZOmega.toC (cte_tbl_AGL17 ⟨6, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 k)))) = _
        rw [hcl_val]
        split_ifs <;> simp [ZOmega.toC]
      rw [hlhs, hc7_rhs]
    · have hc7_rhs : ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, normChar5040 canonC7 (c7Char m) k = 0 :=
        Finset.sum_eq_zero fun m _ => by unfold normChar5040; rw [dif_neg hC7]
      rw [hc7_rhs]
      by_cases hAGL : perm7OfFin k ∈ canonAGL17
      · have hnotc7 : ∀ p : Fin 5040, cte_inH_AGL17 p = true →
            p ∉ ([finOfPerm7 (t7 ^ 0), finOfPerm7 (t7 ^ 1), finOfPerm7 (t7 ^ 2),
                  finOfPerm7 (t7 ^ 3), finOfPerm7 (t7 ^ 4), finOfPerm7 (t7 ^ 5),
                  finOfPerm7 (t7 ^ 6)] : List (Fin 5040)) →
            cte_tbl_AGL17 ⟨6, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 p)) = ZOmega.zero := by
          apply forall_fin5040; decide +kernel
        have hinH : cte_inH_AGL17 k = true := (cte_mem_AGL17_iff k).mp hAGL
        have hnot_in : k ∉ ([finOfPerm7 (t7 ^ 0), finOfPerm7 (t7 ^ 1), finOfPerm7 (t7 ^ 2),
            finOfPerm7 (t7 ^ 3), finOfPerm7 (t7 ^ 4), finOfPerm7 (t7 ^ 5),
            finOfPerm7 (t7 ^ 6)] : List (Fin 5040)) := by
          intro hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hC7 (by rw [perm7OfFin_finOfPerm7]; exact (mem_canonC7_iff_pow _).mpr ⟨⟨_, by decide⟩, rfl⟩)
        have hzero := hnotc7 k hinH hnot_in
        unfold normChar5040
        rw [dif_pos hAGL]
        dsimp [cte_char_AGL17]
        rw [finOfPerm7_perm7OfFin]
        change (6 : ℂ) * (_ * ZOmega.toC (cte_tbl_AGL17 ⟨6, by decide⟩ (cte_cl_AGL17 (cte_pos_AGL17 k)))) = _
        rw [hzero]
        simp [ZOmega.toC, ZOmega.zero]
      · unfold normChar5040
        rw [dif_neg hAGL, mul_zero]
  have hsum_d : (6 : ℂ) * d_chi_H canonAGL17 (cte_char_AGL17 ⟨6, by decide⟩) A =
      ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, d_chi_H canonC7 (c7Char m) A := by
    rw [d_chi_H_eq_sum_normChar5040, Finset.mul_sum]
    simp_rw [← mul_assoc, hmatch, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (d_chi_H_eq_sum_normChar5040 canonC7 (c7Char m) A).symm
  have hsum_re : 6 * (d_chi_H canonAGL17 (cte_char_AGL17 ⟨6, by decide⟩) A).re =
      ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, (d_chi_H canonC7 (c7Char m) A).re := by
    have hre := congrArg Complex.re hsum_d
    simpa [Complex.re_sum] using hre
  have hle : ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, (d_chi_H canonC7 (c7Char m) A).re ≤
      6 * A.permanent.re := by
    calc ∑ m ∈ (Finset.univ : Finset (Fin 7)).erase 0, (d_chi_H canonC7 (c7Char m) A).re
        ≤ ∑ _m ∈ (Finset.univ : Finset (Fin 7)).erase 0, A.permanent.re :=
          Finset.sum_le_sum fun m _ => dominance_canonC7_1D (c7Char m) (c7Char_star m) hA
      _ = 6 * A.permanent.re := by
          simp [Finset.card_erase_of_mem, Finset.mem_univ]
  linarith

open scoped Classical in
private lemma f21_downward_bridge (j : Fin 3) (i1 i2 : Fin 7)
    (hcheck : ∀ p : Fin 5040,
      (2 : ℂ) * (if cte_inH_F21 p = true then ZOHeegner7.toC (cte_tbl_F21 ⟨j.1, by omega⟩ (cte_cl_F21 (cte_pos_F21 p))) else 0) =
      (if cte_inH_AGL17 p = true then ZOmega.toC (cte_tbl_AGL17 i1 (cte_cl_AGL17 (cte_pos_AGL17 p))) else 0) +
      (if cte_inH_AGL17 p = true then ZOmega.toC (cte_tbl_AGL17 i2 (cte_cl_AGL17 (cte_pos_AGL17 p))) else 0)) :
    (cte_tbl_F21 ⟨j.1, by omega⟩ (cte_cl_F21 (cte_pos_F21 0)) = ⟨1, 0, 0, 0⟩) →
    (cte_tbl_AGL17 i1 (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨1, 0⟩) →
    (cte_tbl_AGL17 i2 (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨1, 0⟩) →
    ∀ k : Fin 5040,
      (2 : ℂ) * normChar5040 canonF21 (cte_char_F21 ⟨j.1, by omega⟩) k =
        normChar5040 canonAGL17 (cte_char_AGL17 i1) k +
        normChar5040 canonAGL17 (cte_char_AGL17 i2) k := by
  intro hf0 ha10 ha20 k
  unfold normChar5040 cte_char_F21 cte_char_AGL17
  simp only [OneMemClass.coe_one, finOfPerm7_one, finOfPerm7_perm7OfFin, hf0, ha10, ha20,
    show ZOHeegner7.toC ⟨1, 0, 0, 0⟩ = 1 from by simp [ZOHeegner7.toC],
    show ZOmega.toC ⟨1, 0⟩ = 1 from by simp [ZOmega.toC],
    inv_one, one_mul, dite_eq_ite]
  have h1 : (if perm7OfFin k ∈ canonF21 then ZOHeegner7.toC (cte_tbl_F21 ⟨j.1, by omega⟩ (cte_cl_F21 (cte_pos_F21 k))) else 0) =
      (if cte_inH_F21 k = true then ZOHeegner7.toC (cte_tbl_F21 ⟨j.1, by omega⟩ (cte_cl_F21 (cte_pos_F21 k))) else 0) := by
    by_cases h : perm7OfFin k ∈ canonF21
    · rw [if_pos h, if_pos ((cte_mem_F21_iff k).mp h)]
    · rw [if_neg h, if_neg (fun ht => h ((cte_mem_F21_iff k).mpr ht))]
  have h2 : (if perm7OfFin k ∈ canonAGL17 then ZOmega.toC (cte_tbl_AGL17 i1 (cte_cl_AGL17 (cte_pos_AGL17 k))) else 0) =
      (if cte_inH_AGL17 k = true then ZOmega.toC (cte_tbl_AGL17 i1 (cte_cl_AGL17 (cte_pos_AGL17 k))) else 0) := by
    by_cases h : perm7OfFin k ∈ canonAGL17
    · rw [if_pos h, if_pos ((cte_mem_AGL17_iff k).mp h)]
    · rw [if_neg h, if_neg (fun ht => h ((cte_mem_AGL17_iff k).mpr ht))]
  have h3 : (if perm7OfFin k ∈ canonAGL17 then ZOmega.toC (cte_tbl_AGL17 i2 (cte_cl_AGL17 (cte_pos_AGL17 k))) else 0) =
      (if cte_inH_AGL17 k = true then ZOmega.toC (cte_tbl_AGL17 i2 (cte_cl_AGL17 (cte_pos_AGL17 k))) else 0) := by
    by_cases h : perm7OfFin k ∈ canonAGL17
    · rw [if_pos h, if_pos ((cte_mem_AGL17_iff k).mp h)]
    · rw [if_neg h, if_neg (fun ht => h ((cte_mem_AGL17_iff k).mpr ht))]
  rw [h1, h2, h3]
  exact hcheck k

private def zomToZOH (x : ZOmega) : ZOHeegner7 := ⟨x.a, x.b, 0, 0⟩

private lemma zomToZOH_toC (x : ZOmega) : ZOHeegner7.toC (zomToZOH x) = ZOmega.toC x := by
  simp [zomToZOH, ZOHeegner7.toC, ZOmega.toC]

private lemma f21_ring_check (j : Fin 3) (i1 i2 : Fin 7)
    (hk : ∀ p : Fin 5040,
      ZOHeegner7.smulNat 2 (if cte_inH_F21 p then cte_tbl_F21 ⟨j.1, by omega⟩ (cte_cl_F21 (cte_pos_F21 p)) else ZOHeegner7.zero) =
      ZOHeegner7.add
        (if cte_inH_AGL17 p then zomToZOH (cte_tbl_AGL17 i1 (cte_cl_AGL17 (cte_pos_AGL17 p))) else ZOHeegner7.zero)
        (if cte_inH_AGL17 p then zomToZOH (cte_tbl_AGL17 i2 (cte_cl_AGL17 (cte_pos_AGL17 p))) else ZOHeegner7.zero)) :
    ∀ p : Fin 5040,
      (2 : ℂ) * (if cte_inH_F21 p = true then ZOHeegner7.toC (cte_tbl_F21 ⟨j.1, by omega⟩ (cte_cl_F21 (cte_pos_F21 p))) else 0) =
      (if cte_inH_AGL17 p = true then ZOmega.toC (cte_tbl_AGL17 i1 (cte_cl_AGL17 (cte_pos_AGL17 p))) else 0) +
      (if cte_inH_AGL17 p = true then ZOmega.toC (cte_tbl_AGL17 i2 (cte_cl_AGL17 (cte_pos_AGL17 p))) else 0) := by
  intro p
  have hp := congrArg ZOHeegner7.toC (hk p)
  rw [ZOHeegner7.toC_smulNat, ZOHeegner7.toC_add] at hp
  simp only [Nat.cast_ofNat, apply_ite ZOHeegner7.toC, ZOHeegner7.toC_zero, zomToZOH_toC] at hp
  exact hp

theorem dominance_canonF21_lin0
    (hAGL0 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H canonAGL17 (cte_char_AGL17 ⟨0, by decide⟩) B).re ≤ B.permanent.re)
    (hAGL3 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H canonAGL17 (cte_char_AGL17 ⟨3, by decide⟩) B).re ≤ B.permanent.re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 (cte_char_F21 ⟨0, by decide⟩) A).re ≤ A.permanent.re := by
  refine dominance_of_downward_2_7 _ (cte_char_AGL17 ⟨0, by decide⟩) (cte_char_AGL17 ⟨3, by decide⟩)
    (fun B hB => hAGL0 B hB) (fun B hB => hAGL3 B hB) ?_ hA
  exact f21_downward_bridge 0 ⟨0, by decide⟩ ⟨3, by decide⟩
    (f21_ring_check 0 ⟨0, by decide⟩ ⟨3, by decide⟩ (by apply forall_fin5040; decide +kernel))
    (by decide) (by decide) (by decide)

theorem dominance_canonF21_lin1
    (hAGL1 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H canonAGL17 (cte_char_AGL17 ⟨1, by decide⟩) B).re ≤ B.permanent.re)
    (hAGL4 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H canonAGL17 (cte_char_AGL17 ⟨4, by decide⟩) B).re ≤ B.permanent.re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 (cte_char_F21 ⟨1, by decide⟩) A).re ≤ A.permanent.re := by
  refine dominance_of_downward_2_7 _ (cte_char_AGL17 ⟨1, by decide⟩) (cte_char_AGL17 ⟨4, by decide⟩)
    (fun B hB => hAGL1 B hB) (fun B hB => hAGL4 B hB) ?_ hA
  exact f21_downward_bridge 1 ⟨1, by decide⟩ ⟨4, by decide⟩
    (f21_ring_check 1 ⟨1, by decide⟩ ⟨4, by decide⟩ (by apply forall_fin5040; decide +kernel))
    (by decide) (by decide) (by decide)

theorem dominance_canonF21_lin2
    (hAGL2 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H canonAGL17 (cte_char_AGL17 ⟨2, by decide⟩) B).re ≤ B.permanent.re)
    (hAGL5 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H canonAGL17 (cte_char_AGL17 ⟨5, by decide⟩) B).re ≤ B.permanent.re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 (cte_char_F21 ⟨2, by decide⟩) A).re ≤ A.permanent.re := by
  refine dominance_of_downward_2_7 _ (cte_char_AGL17 ⟨2, by decide⟩) (cte_char_AGL17 ⟨5, by decide⟩)
    (fun B hB => hAGL2 B hB) (fun B hB => hAGL5 B hB) ?_ hA
  exact f21_downward_bridge 2 ⟨2, by decide⟩ ⟨5, by decide⟩
    (f21_ring_check 2 ⟨2, by decide⟩ ⟨5, by decide⟩ (by apply forall_fin5040; decide +kernel))
    (by decide) (by decide) (by decide)

private lemma zeta7_qr_sum : zeta7 + zeta7 ^ 2 + zeta7 ^ 4 = beta7 := by
  let s : ℂ := zeta7 + zeta7 ^ 2 + zeta7 ^ 4
  let t : ℂ := zeta7 ^ 3 + zeta7 ^ 5 + zeta7 ^ 6
  have hsum0 : s + t + 1 = 0 := by
    have h0 := zeta7_sum_eq ⟨1, by decide⟩
    simp only [Fin.ext_iff, one_ne_zero, ↓reduceIte, Fin.sum_univ_succ,
      Fin.isValue, Fin.val_zero, Fin.val_succ] at h0
    dsimp [s, t]
    linear_combination h0
  have hz7 : zeta7 ^ 7 = 1 := zeta7_pow_seven
  have h8 : zeta7 ^ 8 = zeta7 := by rw [pow_succ, hz7, one_mul]
  have h9 : zeta7 ^ 9 = zeta7 ^ 2 := by rw [show (9 : ℕ) = 7 + 2 by decide, pow_add, hz7, one_mul]
  have h10 : zeta7 ^ 10 = zeta7 ^ 3 := by rw [show (10 : ℕ) = 7 + 3 by decide, pow_add, hz7, one_mul]
  have hst_mul : s * t = 2 := by
    have hcalc : (zeta7 + zeta7 ^ 2 + zeta7 ^ 4) * (zeta7 ^ 3 + zeta7 ^ 5 + zeta7 ^ 6) =
        3 * zeta7 ^ 7 + zeta7 ^ 8 + zeta7 ^ 9 + zeta7 ^ 10 + (zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6) := by
      ring
    dsimp [s, t]
    rw [hcalc, hz7, h8, h9, h10]
    linear_combination hsum0
  have ht_eq : t = -1 - s := by linear_combination hsum0
  have hquad : s ^ 2 + s + 2 = 0 := by
    have hst2 : s * (-1 - s) = 2 := by rw [← ht_eq, hst_mul]
    linear_combination -hst2
  have hprod : (s - beta7) * (s - (-1 - beta7)) = 0 := by
    linear_combination hquad - beta7_sq
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have him_s : 0 < s.im := by
      have hpow : ∀ n : ℕ, (zeta7 ^ n).im = Real.sin ((n : ℝ) * (2 * Real.pi / 7)) := fun n => by
        dsimp [zeta7]
        rw [← Complex.exp_nat_mul]
        have heq : (n : ℂ) * (2 * Real.pi * Complex.I / 7) =
            ↑((n : ℝ) * (2 * Real.pi / 7)) * Complex.I := by push_cast; ring
        rw [heq, Complex.exp_ofReal_mul_I_im]
      have hs_im : s.im = Real.sin (2 * Real.pi / 7) + Real.sin (4 * Real.pi / 7) +
          Real.sin (8 * Real.pi / 7) := by
        have h1 := hpow 1; rw [pow_one, Nat.cast_one, one_mul] at h1
        have h2 := hpow 2; rw [Nat.cast_ofNat] at h2
        have h4 := hpow 4; rw [Nat.cast_ofNat] at h4
        dsimp [s]
        rw [h1, h2, h4,
          show (2 : ℝ) * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring,
          show (4 : ℝ) * (2 * Real.pi / 7) = 8 * Real.pi / 7 by ring]
      have h8sin : Real.sin (8 * Real.pi / 7) = -Real.sin (Real.pi / 7) := by
        rw [show (8 * Real.pi / 7 : ℝ) = Real.pi / 7 + Real.pi by ring, Real.sin_add_pi]
      have hlt : Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) := by
        apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
        · linarith [Real.pi_pos]
        · linarith [Real.pi_pos]
        · linarith [Real.pi_pos]
      have h4pos : 0 < Real.sin (4 * Real.pi / 7) := by
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
      linarith
    have him_neg : (-1 - beta7).im < 0 := by
      simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, beta7]
      have hsq7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hcontra := congrArg Complex.im (sub_eq_zero.mp h2)
    linarith

open scoped Classical in
theorem dominance_canonF21_ind1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 (cte_char_F21 ⟨3, by decide⟩) A).re ≤ A.permanent.re := by
  let S : Finset (Fin 7) := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩}
  have hS_card : S.card = 3 := by decide
  have hmatch : ∀ k : Fin 5040,
      (3 : ℂ) * normChar5040 canonF21 (cte_char_F21 ⟨3, by decide⟩) k =
        ∑ m ∈ S, normChar5040 canonC7 (c7Char m) k := by
    intro k
    have hc7_in_f21 : ∀ g : Fin 5040, (perm7OfFin g ∈ canonC7) → (perm7OfFin g ∈ canonF21) := by
      intro g hg
      have hc : canonC7 ≤ canonF21 := by
        rw [canonC7, Subgroup.closure_le]
        intro x hx; simp only [Set.mem_singleton_iff] at hx; rw [hx]
        exact Subgroup.subset_closure (by simp)
      exact hc hg
    by_cases hC7 : perm7OfFin k ∈ canonC7
    · have hF21 := hc7_in_f21 k hC7
      rcases (mem_canonC7_iff_pow _).mp hC7 with ⟨r, hr⟩
      have h0 : (perm7OfFin k 0).1 = r.1 := by
        rw [hr, t7_pow_zero_apply]; dsimp; exact Nat.mod_eq_of_lt r.2
      have hterm : ∀ m : Fin 7, normChar5040 canonC7 (c7Char m) k = zeta7 ^ (m.1 * r.1) := fun m => by
        unfold normChar5040
        rw [dif_pos hC7, map_one, inv_one, one_mul]
        dsimp [c7Char]
        rw [h0]
      have hz01 : zeta7 + zeta7 ^ 2 + zeta7 ^ 4 = beta7 := zeta7_qr_sum
      have hz02 : zeta7 ^ 3 + zeta7 ^ 5 + zeta7 ^ 6 = -1 - beta7 := by
        have h0 := zeta7_sum_eq ⟨1, by decide⟩
        simp only [Fin.ext_iff, one_ne_zero, ↓reduceIte, Fin.sum_univ_succ,
          Fin.isValue, Fin.val_zero, Fin.val_succ] at h0
        linear_combination h0 - hz01
      have hc7_rhs : ∑ m ∈ S, normChar5040 canonC7 (c7Char m) k =
          if r.1 = 0 then (3 : ℂ) else if r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 4 then beta7 else -1 - beta7 := by
        have hS_sum : (∑ m ∈ S, normChar5040 canonC7 (c7Char m) k) =
            zeta7 ^ (1 * r.1) + zeta7 ^ (2 * r.1) + zeta7 ^ (4 * r.1) := by
          dsimp [S]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          have hw1 : (1 : Fin 7).1 = 1 := rfl
          have hw2 : (2 : Fin 7).1 = 2 := rfl
          have hw4 : (4 : Fin 7).1 = 4 := rfl
          rw [hterm 1, hterm 2, hterm 4, hw1, hw2, hw4]
          ring
        rw [hS_sum]
        fin_cases r <;> dsimp only
        · simp; norm_num
        · rw [if_neg (by decide), if_pos (by decide)]; norm_num; exact hz01
        · rw [if_neg (by decide), if_pos (by decide)]; norm_num
          have h8 : zeta7 ^ 8 = zeta7 := by
            rw [show (8 : ℕ) = 7 + 1 by decide, pow_add, zeta7_pow_seven, one_mul, pow_one]
          rw [h8]; linear_combination hz01
        · rw [if_neg (by decide), if_neg (by decide)]; norm_num
          have h12 : zeta7 ^ 12 = zeta7 ^ 5 := by
            rw [show (12 : ℕ) = 7 + 5 by decide, pow_add, zeta7_pow_seven, one_mul]
          rw [h12]; linear_combination hz02
        · rw [if_neg (by decide), if_pos (by decide)]; norm_num
          have h8 : zeta7 ^ 8 = zeta7 := by
            rw [show (8 : ℕ) = 7 + 1 by decide, pow_add, zeta7_pow_seven, one_mul, pow_one]
          have h16 : zeta7 ^ 16 = zeta7 ^ 2 := by
            rw [show (16 : ℕ) = 7 + 7 + 2 by decide, pow_add, pow_add, zeta7_pow_seven, one_mul, one_mul]
          rw [h8, h16]; linear_combination hz01
        · rw [if_neg (by decide), if_neg (by decide)]; norm_num
          have h10 : zeta7 ^ 10 = zeta7 ^ 3 := by
            rw [show (10 : ℕ) = 7 + 3 by decide, pow_add, zeta7_pow_seven, one_mul]
          have h20 : zeta7 ^ 20 = zeta7 ^ 6 := by
            rw [show (20 : ℕ) = 7 + 7 + 6 by decide, pow_add, pow_add, zeta7_pow_seven, one_mul, one_mul]
          rw [h10, h20]; linear_combination hz02
        · rw [if_neg (by decide), if_neg (by decide)]; norm_num
          have h12 : zeta7 ^ 12 = zeta7 ^ 5 := by
            rw [show (12 : ℕ) = 7 + 5 by decide, pow_add, zeta7_pow_seven, one_mul]
          have h24 : zeta7 ^ 24 = zeta7 ^ 3 := by
            rw [show (24 : ℕ) = 7 + 7 + 7 + 3 by decide, pow_add, pow_add, pow_add,
              zeta7_pow_seven, one_mul, one_mul, one_mul]
          rw [h12, h24]; linear_combination hz02
      have hcl_val : cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 k)) =
          if r.1 = 0 then ⟨3, 0, 0, 0⟩ else if r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 4 then ⟨0, 0, 1, 0⟩ else ⟨-1, 0, -1, 0⟩ := by
        by_cases hr0 : r = 0
        · have hk0 : k = 0 := by
            have hp : perm7OfFin k = 1 := by rw [hr, hr0]; simp
            have hkp := congrArg finOfPerm7 hp
            rwa [finOfPerm7_perm7OfFin, finOfPerm7_one] at hkp
          subst hk0; rw [hr0]; decide
        · have hfin : ∀ j : Fin 7, j ≠ 0 →
              cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 (finOfPerm7 (t7 ^ j.1)))) =
                (if j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 then ⟨0, 0, 1, 0⟩ else ⟨-1, 0, -1, 0⟩) := by
            intro j hj; fin_cases j <;> first | exact absurd rfl hj | decide +kernel
          have hkj := hfin r hr0
          rw [← hr, finOfPerm7_perm7OfFin] at hkj
          have hr10 : r.1 ≠ 0 := Fin.val_ne_of_ne hr0
          rw [if_neg hr10]
          exact hkj
      have hlhs : (3 : ℂ) * normChar5040 canonF21 (cte_char_F21 ⟨3, by decide⟩) k =
          if r.1 = 0 then (3 : ℂ) else if r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 4 then beta7 else -1 - beta7 := by
        unfold normChar5040
        rw [dif_pos hF21]
        have h1 : cte_char_F21 ⟨3, by decide⟩ 1 = (3 : ℂ) := by
          dsimp [cte_char_F21]
          rw [finOfPerm7_one]
          rw [show cte_tbl_F21 3 (cte_cl_F21 (cte_pos_F21 0)) = ⟨3, 0, 0, 0⟩ from by decide]
          simp [ZOHeegner7.toC]
        rw [h1]
        dsimp [cte_char_F21]
        rw [finOfPerm7_perm7OfFin k]
        change (3 : ℂ) * ((3 : ℂ)⁻¹ * ZOHeegner7.toC (cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 k)))) = _
        rw [hcl_val]
        split_ifs <;> (simp [ZOHeegner7.toC]; try ring)
      rw [hlhs, hc7_rhs]
    · have hc7_rhs : ∑ m ∈ S, normChar5040 canonC7 (c7Char m) k = 0 :=
        Finset.sum_eq_zero fun m _ => by unfold normChar5040; rw [dif_neg hC7]
      rw [hc7_rhs]
      by_cases hF21 : perm7OfFin k ∈ canonF21
      · have hnotc7 : ∀ p : Fin 5040, cte_inH_F21 p = true →
            p ∉ ([finOfPerm7 (t7 ^ 0), finOfPerm7 (t7 ^ 1), finOfPerm7 (t7 ^ 2),
                  finOfPerm7 (t7 ^ 3), finOfPerm7 (t7 ^ 4), finOfPerm7 (t7 ^ 5),
                  finOfPerm7 (t7 ^ 6)] : List (Fin 5040)) →
            cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 p)) = ZOHeegner7.zero := by
          apply forall_fin5040; decide +kernel
        have hinH : cte_inH_F21 k = true := (cte_mem_F21_iff k).mp hF21
        have hnot_in : k ∉ ([finOfPerm7 (t7 ^ 0), finOfPerm7 (t7 ^ 1), finOfPerm7 (t7 ^ 2),
            finOfPerm7 (t7 ^ 3), finOfPerm7 (t7 ^ 4), finOfPerm7 (t7 ^ 5),
            finOfPerm7 (t7 ^ 6)] : List (Fin 5040)) := by
          intro hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hC7 (by rw [perm7OfFin_finOfPerm7]; exact (mem_canonC7_iff_pow _).mpr ⟨⟨_, by decide⟩, rfl⟩)
        have hzero := hnotc7 k hinH hnot_in
        unfold normChar5040
        rw [dif_pos hF21]
        dsimp [cte_char_F21]
        rw [finOfPerm7_perm7OfFin]
        change (3 : ℂ) * (_ * ZOHeegner7.toC (cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 k)))) = _
        rw [hzero]
        simp [ZOHeegner7.toC, ZOHeegner7.zero]
      · unfold normChar5040
        rw [dif_neg hF21, mul_zero]
  have hsum_d : (3 : ℂ) * d_chi_H canonF21 (cte_char_F21 ⟨3, by decide⟩) A =
      ∑ m ∈ S, d_chi_H canonC7 (c7Char m) A := by
    rw [d_chi_H_eq_sum_normChar5040, Finset.mul_sum]
    simp_rw [← mul_assoc, hmatch, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (d_chi_H_eq_sum_normChar5040 canonC7 (c7Char m) A).symm
  have hsum_re : 3 * (d_chi_H canonF21 (cte_char_F21 ⟨3, by decide⟩) A).re =
      ∑ m ∈ S, (d_chi_H canonC7 (c7Char m) A).re := by
    have hre := congrArg Complex.re hsum_d
    simpa [Complex.re_sum] using hre
  have hle : ∑ m ∈ S, (d_chi_H canonC7 (c7Char m) A).re ≤ 3 * A.permanent.re := by
    calc ∑ m ∈ S, (d_chi_H canonC7 (c7Char m) A).re
        ≤ ∑ _m ∈ S, A.permanent.re :=
          Finset.sum_le_sum fun m _ => dominance_canonC7_1D (c7Char m) (c7Char_star m) hA
      _ = 3 * A.permanent.re := by
          simp [hS_card]
  linarith

end LiebOrder7
