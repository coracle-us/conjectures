import Conjectures.LiebOrder5.Defs

/-!
# Canonical Walled-Brauer Tables, Block Permanent Inequalities, Order ≤ 3 Dominance, and Intransitive Reductions

This file provides:
1. The six canonical Walled-Brauer contraction tables (`wb5_B32_2_tbl`, `wb5_B32_1_tbl`,
   `wb5_B41_1_tbl`, `wb4_B22_2_tbl`, `wb4_B22_1_tbl`, `wb4_B31_1_tbl`) matching `certificates.json`
   index-for-index, together with their positivity lemmas.
2. Self-contained algebraic SOS proofs of Lieb's block permanent inequalities for partitions
   `(1, m)` (covering `(1,1)`, `(1,2)`, `(1,3)`, `(1,4)`), `(2,2)`, and `(2,3)`.
3. Self-contained proofs of permanental dominance for all subgroups of `S_2` and `S_3`
   (including the pure polynomial proof of `C_3(ω)` and `S_3(std_2)`).
4. Intransitive subgroup reductions for `S_4 × S_1`, direct products `H_3 × S_2`, and the
   subdirect diagonal subgroup `S_3^diag ≤ S_3 × S_2`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset

namespace LiebOrder5

/-! ## 1. Computable Permutation Builders & Six Canonical Walled-Brauer Tables -/

/-- Build a permutation of `Fin 5` from explicit forward and inverse lookup tables. -/
def mkPerm5 (f g : Fin 5 → Fin 5) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 5) :=
  ⟨f, g, hfg, hgf⟩

/-- Build a permutation of `Fin 4` from explicit forward and inverse lookup tables. -/
def mkPerm4 (f g : Fin 4 → Fin 4) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 4) :=
  ⟨f, g, hfg, hgf⟩

/-- Canonical 6-element basis for `B32_2(0, 1)` on `Fin 5`. -/
def wb5_B32_2_tau : Fin 6 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩ => mkPerm5 ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm5 ![0, 1, 2, 4, 3] ![0, 1, 2, 4, 3] (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm5 ![0, 1, 3, 2, 4] ![0, 1, 3, 2, 4] (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3] (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm5 ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2] (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm5 ![0, 1, 4, 3, 2] ![0, 1, 4, 3, 2] (by decide) (by decide)

/-- Canonical `6 × 6` Walled-Brauer permutation table for `B32_2(0, 1)`. -/
def wb5_B32_2_tbl (a b : Fin 6) : Equiv.Perm (Fin 5) :=
  wb5_B32_2_tau b * (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3) * (wb5_B32_2_tau a)⁻¹

lemma wb5_B32_2_sos {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (c : Fin 6 → ℂ) :
    0 ≤ (∑ a : Fin 6, ∑ b : Fin 6, star (c a) * c b * permProd B (wb5_B32_2_tbl a b)).re :=
  wb5_B32_2_realizable wb5_B32_2_tau (by decide) (by decide) hB c

/-- Indicator `ai : Fin 12 → Fin 2` for `B32_1(0, 1)` on `Fin 5`. -/
def wb5_B32_1_ai (a : Fin 12) : Fin 2 :=
  if a.1 < 6 then 0 else 1

/-- Canonical 12-element basis for `B32_1(0, 1)` on `Fin 5`. -/
def wb5_B32_1_tau (a : Fin 12) : Equiv.Perm (Fin 5) :=
  if h : a.1 < 6 then wb5_B32_2_tau ⟨a.1, h⟩
  else Equiv.swap (0 : Fin 5) 1 * wb5_B32_2_tau ⟨a.1 - 6, by omega⟩

/-- Canonical `12 × 12` Walled-Brauer permutation table for `B32_1(0, 1)`. -/
def wb5_B32_1_tbl (a b : Fin 12) : Equiv.Perm (Fin 5) :=
  if wb5_B32_1_ai a = wb5_B32_1_ai b
  then wb5_B32_1_tau b * Equiv.swap (0 : Fin 5) 2 * (wb5_B32_1_tau a)⁻¹
  else wb5_B32_1_tau b * Equiv.swap (1 : Fin 5) 2 * (wb5_B32_1_tau a)⁻¹

lemma wb5_B32_1_sos {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (c : Fin 12 → ℂ) :
    0 ≤ (∑ a : Fin 12, ∑ b : Fin 12, star (c a) * c b * permProd B (wb5_B32_1_tbl a b)).re :=
  wb5_B32_1_realizable wb5_B32_1_ai wb5_B32_1_tau (by decide) hB c

/-- Canonical 24-element basis for `B41_1(0)` on `Fin 5`. -/
def wb5_B41_1_tau : Fin 24 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩  => mkPerm5 ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] (by decide) (by decide)
  | ⟨1, _⟩  => mkPerm5 ![0, 1, 2, 4, 3] ![0, 1, 2, 4, 3] (by decide) (by decide)
  | ⟨2, _⟩  => mkPerm5 ![0, 1, 3, 2, 4] ![0, 1, 3, 2, 4] (by decide) (by decide)
  | ⟨3, _⟩  => mkPerm5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3] (by decide) (by decide)
  | ⟨4, _⟩  => mkPerm5 ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2] (by decide) (by decide)
  | ⟨5, _⟩  => mkPerm5 ![0, 1, 4, 3, 2] ![0, 1, 4, 3, 2] (by decide) (by decide)
  | ⟨6, _⟩  => mkPerm5 ![0, 2, 1, 3, 4] ![0, 2, 1, 3, 4] (by decide) (by decide)
  | ⟨7, _⟩  => mkPerm5 ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3] (by decide) (by decide)
  | ⟨8, _⟩  => mkPerm5 ![0, 2, 3, 1, 4] ![0, 3, 1, 2, 4] (by decide) (by decide)
  | ⟨9, _⟩  => mkPerm5 ![0, 2, 3, 4, 1] ![0, 4, 1, 2, 3] (by decide) (by decide)
  | ⟨10, _⟩ => mkPerm5 ![0, 2, 4, 1, 3] ![0, 3, 1, 4, 2] (by decide) (by decide)
  | ⟨11, _⟩ => mkPerm5 ![0, 2, 4, 3, 1] ![0, 4, 1, 3, 2] (by decide) (by decide)
  | ⟨12, _⟩ => mkPerm5 ![0, 3, 1, 2, 4] ![0, 2, 3, 1, 4] (by decide) (by decide)
  | ⟨13, _⟩ => mkPerm5 ![0, 3, 1, 4, 2] ![0, 2, 4, 1, 3] (by decide) (by decide)
  | ⟨14, _⟩ => mkPerm5 ![0, 3, 2, 1, 4] ![0, 3, 2, 1, 4] (by decide) (by decide)
  | ⟨15, _⟩ => mkPerm5 ![0, 3, 2, 4, 1] ![0, 4, 2, 1, 3] (by decide) (by decide)
  | ⟨16, _⟩ => mkPerm5 ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2] (by decide) (by decide)
  | ⟨17, _⟩ => mkPerm5 ![0, 3, 4, 2, 1] ![0, 4, 3, 1, 2] (by decide) (by decide)
  | ⟨18, _⟩ => mkPerm5 ![0, 4, 1, 2, 3] ![0, 2, 3, 4, 1] (by decide) (by decide)
  | ⟨19, _⟩ => mkPerm5 ![0, 4, 1, 3, 2] ![0, 2, 4, 3, 1] (by decide) (by decide)
  | ⟨20, _⟩ => mkPerm5 ![0, 4, 2, 1, 3] ![0, 3, 2, 4, 1] (by decide) (by decide)
  | ⟨21, _⟩ => mkPerm5 ![0, 4, 2, 3, 1] ![0, 4, 2, 3, 1] (by decide) (by decide)
  | ⟨22, _⟩ => mkPerm5 ![0, 4, 3, 1, 2] ![0, 3, 4, 2, 1] (by decide) (by decide)
  | ⟨23, _⟩ => mkPerm5 ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1] (by decide) (by decide)
  | ⟨_ + 24, h⟩ => absurd h (by omega)

/-- Canonical `24 × 24` Walled-Brauer permutation table for `B41_1(0)`. -/
def wb5_B41_1_tbl (a b : Fin 24) : Equiv.Perm (Fin 5) :=
  wb5_B41_1_tau b * Equiv.swap (0 : Fin 5) 1 * (wb5_B41_1_tau a)⁻¹

lemma wb5_B41_1_sos {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (c : Fin 24 → ℂ) :
    0 ≤ (∑ a : Fin 24, ∑ b : Fin 24, star (c a) * c b * permProd B (wb5_B41_1_tbl a b)).re :=
  wb5_B41_1_realizable wb5_B41_1_tau (by decide) hB c

/-- Canonical 2-element basis for `B22_2(0, 1)` on `Fin 4`. -/
def wb4_B22_2_tau : Fin 2 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => mkPerm4 ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm4 ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)

/-- Canonical `2 × 2` Walled-Brauer permutation table for `B22_2(0, 1)`. -/
def wb4_B22_2_tbl (a b : Fin 2) : Equiv.Perm (Fin 4) :=
  wb4_B22_2_tau b * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) * (wb4_B22_2_tau a)⁻¹

lemma wb4_B22_2_sos {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (c : Fin 2 → ℂ) :
    0 ≤ (∑ a : Fin 2, ∑ b : Fin 2, star (c a) * c b * permProd B (wb4_B22_2_tbl a b)).re :=
  wb4_B22_2_realizable wb4_B22_2_tau (by decide) (by decide) hB c

/-- Indicator `ai : Fin 4 → Fin 2` for `B22_1(0, 1)` on `Fin 4`. -/
def wb4_B22_1_ai (a : Fin 4) : Fin 2 :=
  if a.1 < 2 then 0 else 1

/-- Canonical 4-element basis for `B22_1(0, 1)` on `Fin 4`. -/
def wb4_B22_1_tau (a : Fin 4) : Equiv.Perm (Fin 4) :=
  if h : a.1 < 2 then wb4_B22_2_tau ⟨a.1, h⟩
  else Equiv.swap (0 : Fin 4) 1 * wb4_B22_2_tau ⟨a.1 - 2, by omega⟩

/-- Canonical `4 × 4` Walled-Brauer permutation table for `B22_1(0, 1)`. -/
def wb4_B22_1_tbl (a b : Fin 4) : Equiv.Perm (Fin 4) :=
  if wb4_B22_1_ai a = wb4_B22_1_ai b
  then wb4_B22_1_tau b * Equiv.swap (0 : Fin 4) 2 * (wb4_B22_1_tau a)⁻¹
  else wb4_B22_1_tau b * Equiv.swap (1 : Fin 4) 2 * (wb4_B22_1_tau a)⁻¹

lemma wb4_B22_1_sos {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (c : Fin 4 → ℂ) :
    0 ≤ (∑ a : Fin 4, ∑ b : Fin 4, star (c a) * c b * permProd B (wb4_B22_1_tbl a b)).re :=
  wb4_B22_1_realizable wb4_B22_1_ai wb4_B22_1_tau (by decide) hB c

/-- Canonical 6-element basis for `B31_1(0)` on `Fin 4`. -/
def wb4_B31_1_tau : Fin 6 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => mkPerm4 ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm4 ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm4 ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm4 ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm4 ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm4 ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)

/-- Canonical `6 × 6` Walled-Brauer permutation table for `B31_1(0)`. -/
def wb4_B31_1_tbl (a b : Fin 6) : Equiv.Perm (Fin 4) :=
  wb4_B31_1_tau b * Equiv.swap (0 : Fin 4) 1 * (wb4_B31_1_tau a)⁻¹

lemma wb4_B31_1_sos {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (c : Fin 6 → ℂ) :
    0 ≤ (∑ a : Fin 6, ∑ b : Fin 6, star (c a) * c b * permProd B (wb4_B31_1_tbl a b)).re :=
  wb4_B31_1_realizable wb4_B31_1_tau (by decide) hB c

/-! ## 2. Block Permanent Inequalities: `(1, m)`, `(2, 2)`, and `(2, 3)` -/

/-- Lift a permutation of `Fin m` to a permutation of `Fin (m + 1)` fixing `0`. -/
def liftPerm0 {m : ℕ} (α : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (α i).succ)
  invFun := Fin.cases 0 (fun i => (α⁻¹ i).succ)
  left_inv x := by refine Fin.cases ?_ ?_ x <;> simp
  right_inv x := by refine Fin.cases ?_ ?_ x <;> simp

@[simp] lemma liftPerm0_zero {m : ℕ} (α : Equiv.Perm (Fin m)) : liftPerm0 α 0 = 0 := rfl
@[simp] lemma liftPerm0_succ {m : ℕ} (α : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPerm0 α i.succ = (α i).succ := rfl
@[simp] lemma liftPerm0_inv {m : ℕ} (α : Equiv.Perm (Fin m)) :
    (liftPerm0 α)⁻¹ = liftPerm0 α⁻¹ := by
  ext x
  refine Fin.cases rfl (fun _ => rfl) x

lemma liftPerm0_mul {m : ℕ} (α β : Equiv.Perm (Fin m)) :
    liftPerm0 (α * β) = liftPerm0 α * liftPerm0 β := by
  ext x
  refine Fin.cases ?_ ?_ x <;> simp

lemma liftPerm0_injective {m : ℕ} : Function.Injective (liftPerm0 (m := m)) := by
  intro α β h
  apply Equiv.ext
  intro i
  have h1 := congr_arg (fun σ : Equiv.Perm (Fin (m + 1)) => σ i.succ) h
  exact Fin.succ_injective m (by simpa using h1)

/-- **General `(1, k+1)` Block Permanent Inequality (Lieb 1966):**
For every `k : ℕ` and every PSD matrix `A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ`,
`A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent ≤ A.permanent` (on real parts).
Proved directly via the `B_{k+1, 1}^{(1)}` Gram vector-norm identity with multiplicity `k!`. -/
theorem lieb_block_1_succ {k : ℕ} {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ}
    (hA : A.PosSemidef) :
    (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re ≤ A.permanent.re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hA
  let s : Equiv.Perm (Fin (k + 2)) := Equiv.swap (0 : Fin (k + 2)) (1 : Fin (k + 2))
  let v : Equiv.Perm (Fin (k + 1)) → (Fin k → Fin (k + 2)) → ℂ := fun α t =>
    A 0 (α 0).succ * ∏ r : Fin k, U (t r) (α r.succ).succ
  have hgram : ∀ α β : Equiv.Perm (Fin (k + 1)),
      ∑ t : Fin k → Fin (k + 2), star (v α t) * v β t =
        permProd A (liftPerm0 β * s * (liftPerm0 α)⁻¹) := by
    intro α β
    have hsum :
        ∑ t : Fin k → Fin (k + 2), star (v α t) * v β t =
          A (α 0).succ 0 * A 0 (β 0).succ * ∏ r : Fin k, A (α r.succ).succ (β r.succ).succ := by
      calc
        ∑ t : Fin k → Fin (k + 2), star (v α t) * v β t
            = star (A 0 (α 0).succ) * A 0 (β 0).succ *
                ∑ t : Fin k → Fin (k + 2),
                  ∏ r : Fin k, (star (U (t r) (α r.succ).succ) * U (t r) (β r.succ).succ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [v, star_mul', star_prod, Finset.prod_mul_distrib]
              ring
        _ = A (α 0).succ 0 * A 0 (β 0).succ *
              ∏ r : Fin k, ∑ u : Fin (k + 2),
                star (U u (α r.succ).succ) * U u (β r.succ).succ := by
              rw [star_gram_entry_eq hU, Fintype.prod_sum]
        _ = A (α 0).succ 0 * A 0 (β 0).succ *
              ∏ r : Fin k, A (α r.succ).succ (β r.succ).succ := by
              congr 1
              refine Finset.prod_congr rfl fun r _ => (gram_entry_eq hU _ _).symm
    rw [hsum]
    unfold permProd
    have hprod :
        ∏ i : Fin (k + 2), A i ((liftPerm0 β * s * (liftPerm0 α)⁻¹) i) =
          ∏ x : Fin (k + 2), A (liftPerm0 α x) (liftPerm0 β (s x)) := by
      refine (Fintype.prod_equiv (liftPerm0 α) _ _ fun x => ?_).symm
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hprod, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hs0 : s 0 = (0 : Fin (k + 1)).succ := rfl
    have hs1 : s (0 : Fin (k + 1)).succ = 0 := by
      change Equiv.swap (0 : Fin (k + 2)) (1 : Fin (k + 2)) (1 : Fin (k + 2)) = 0
      exact Equiv.swap_apply_right _ _
    have hsr : ∀ r : Fin k, s r.succ.succ = r.succ.succ := by
      intro r
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.succ_ne_zero _
      · intro h
        have h' : r.succ.succ.1 = 1 := congr_arg Fin.val h
        simp [Fin.val_succ] at h'
    simp only [hs0, hs1, hsr, liftPerm0_zero, liftPerm0_succ]
    ring
  have hnonneg :
      0 ≤ (∑ α : Equiv.Perm (Fin (k + 1)), ∑ β : Equiv.Perm (Fin (k + 1)),
            permProd A (liftPerm0 β * s * (liftPerm0 α)⁻¹)).re := by
    have h := gram_sos_term_nonneg (m := Fintype.card (Equiv.Perm (Fin (k + 1))))
      (fun a t => v ((Fintype.equivFin (Equiv.Perm (Fin (k + 1)))).symm a) t)
      (fun _ => 1)
      (fun a b => permProd A (liftPerm0 ((Fintype.equivFin _).symm b) * s *
        (liftPerm0 ((Fintype.equivFin _).symm a))⁻¹))
      (fun a b => hgram _ _)
    have heq :
        ∑ a : Fin (Fintype.card (Equiv.Perm (Fin (k + 1)))),
          ∑ b : Fin (Fintype.card (Equiv.Perm (Fin (k + 1)))),
            star (1 : ℂ) * (1 : ℂ) *
              permProd A (liftPerm0 ((Fintype.equivFin _).symm b) * s *
                (liftPerm0 ((Fintype.equivFin _).symm a))⁻¹) =
        ∑ α : Equiv.Perm (Fin (k + 1)), ∑ β : Equiv.Perm (Fin (k + 1)),
          permProd A (liftPerm0 β * s * (liftPerm0 α)⁻¹) := by
      simp only [star_one, one_mul]
      refine Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun a => ?_
      exact Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun b => rfl
    rwa [heq] at h
  -- Express the double sum as `k! * ∑_{σ : σ 0 ≠ 0} permProd A σ`
  have hcount :
      ∑ α : Equiv.Perm (Fin (k + 1)), ∑ β : Equiv.Perm (Fin (k + 1)),
          permProd A (liftPerm0 β * s * (liftPerm0 α)⁻¹) =
      ((Nat.factorial k : ℂ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 ≠ 0), permProd A σ := by
    let F : Equiv.Perm (Fin (k + 1)) × Equiv.Perm (Fin (k + 1)) → Equiv.Perm (Fin (k + 2)) :=
      fun p => liftPerm0 p.2 * s * (liftPerm0 p.1)⁻¹
    have hfib :
        ∑ p : Equiv.Perm (Fin (k + 1)) × Equiv.Perm (Fin (k + 1)), permProd A (F p) =
          ∑ σ : Equiv.Perm (Fin (k + 2)),
            ((Finset.univ.filter (fun p => F p = σ)).card : ℂ) * permProd A σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      calc
        ∑ p ∈ Finset.univ.filter (fun p => F p = σ), permProd A (F p)
            = ∑ _p ∈ Finset.univ.filter (fun p => F p = σ), permProd A σ :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ((Finset.univ.filter (fun p => F p = σ)).card : ℂ) * permProd A σ := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Fintype.sum_prod_type', hfib, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ0
    · congr 1
      norm_cast
      -- Count pairs `(α, β)` with `liftPerm0 β * s * (liftPerm0 α)⁻¹ = σ`
      have hcard_eq : (Finset.univ.filter (fun p => F p = σ)).card =
          (Finset.univ.filter (fun α : Equiv.Perm (Fin (k + 1)) => (α 0).succ = σ⁻¹ 0)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          have hFp : liftPerm0 p.2 * s * (liftPerm0 p.1)⁻¹ = σ := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h0 : σ ((p.1 0).succ) = 0 := by
            rw [← hFp]
            have h1 : (liftPerm0 p.1)⁻¹ (p.1 0).succ = (0 : Fin (k + 1)).succ := by
              rw [liftPerm0_inv, liftPerm0_succ, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            have hs1' : s (0 : Fin (k + 1)).succ = 0 := by
              change Equiv.swap (0 : Fin (k + 2)) (1 : Fin (k + 2)) (1 : Fin (k + 2)) = 0
              exact Equiv.swap_apply_right _ _
            simp only [Equiv.Perm.mul_apply, h1, hs1', liftPerm0_zero]
          exact ((Equiv.symm_apply_eq σ).mpr h0.symm).symm
        · intro p₁ hp₁ p₂ hp₂ h1
          have hFp₁ : liftPerm0 p₁.2 * s * (liftPerm0 p₁.1)⁻¹ = σ := (Finset.mem_filter.mp hp₁).2
          have hFp₂ : liftPerm0 p₂.2 * s * (liftPerm0 p₂.1)⁻¹ = σ := (Finset.mem_filter.mp hp₂).2
          have hβ : liftPerm0 p₁.2 = liftPerm0 p₂.2 := by
            have := hFp₁.trans hFp₂.symm
            rw [h1] at this
            exact mul_right_cancel (mul_right_cancel this)
          exact Prod.ext h1 (liftPerm0_injective hβ)
        · intro α hα
          have hα0 : (α 0).succ = σ⁻¹ 0 := (Finset.mem_filter.mp hα).2
          let τ : Equiv.Perm (Fin (k + 2)) := σ * liftPerm0 α * s
          have hτ0 : τ 0 = 0 := by
            have hs0' : s 0 = (0 : Fin (k + 1)).succ := rfl
            simp only [τ, Equiv.Perm.mul_apply, hs0', liftPerm0_succ, hα0]
            exact Equiv.apply_symm_apply σ 0
          -- Restrict `τ` (which fixes `0`) to `β : Equiv.Perm (Fin (k + 1))`
          have hτ_ne : ∀ i : Fin (k + 1), τ i.succ ≠ 0 := fun i hi => by
            have := τ.injective (hi.trans hτ0.symm)
            exact Fin.succ_ne_zero i this
          have hτinv0 : τ⁻¹ 0 = 0 := (Equiv.symm_apply_eq τ).mpr hτ0.symm
          have hτinv_ne : ∀ i : Fin (k + 1), τ⁻¹ i.succ ≠ 0 := fun i hi => by
            have := τ⁻¹.injective (hi.trans hτinv0.symm)
            exact Fin.succ_ne_zero i this
          let β : Equiv.Perm (Fin (k + 1)) :=
            { toFun := fun i => (τ i.succ).pred (hτ_ne i)
              invFun := fun i => (τ⁻¹ i.succ).pred (hτinv_ne i)
              left_inv := fun i => by
                apply Fin.succ_injective
                simp
              right_inv := fun i => by
                apply Fin.succ_injective
                simp }
          have hliftβ : liftPerm0 β = τ := by
            ext x
            refine Fin.cases ?_ ?_ x
            · simp [hτ0]
            · intro i
              simp [β]
          refine ⟨(α, β), ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hs2 : s * s = 1 := Equiv.swap_mul_self _ _
          show liftPerm0 β * s * (liftPerm0 α)⁻¹ = σ
          rw [hliftβ]
          simp only [τ, mul_assoc, hs2, mul_one]
          exact mul_inv_cancel_right σ (liftPerm0 α)
      rw [hcard_eq]
      -- Count `α : Perm (Fin (k + 1))` with `(α 0).succ = σ⁻¹ 0`
      have hσinv_ne : σ⁻¹ 0 ≠ 0 := fun h => hσ0 ((Equiv.symm_apply_eq σ).mp h).symm
      let y : Fin (k + 1) := (σ⁻¹ 0).pred hσinv_ne
      have hy : y.succ = σ⁻¹ 0 := Fin.succ_pred _ _
      have hcard_y :
          (Finset.univ.filter (fun α : Equiv.Perm (Fin (k + 1)) => (α 0).succ = σ⁻¹ 0)).card =
          (Finset.univ.filter (fun α : Equiv.Perm (Fin (k + 1)) => α 0 = y)).card := by
        congr 1; ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hy, Fin.succ_inj]
      rw [hcard_y]
      -- Biject `{α | α 0 = y}` with `Equiv.Perm (Fin k)` via `γ ↦ Equiv.swap 0 y * liftPerm0 γ`
      have hcard_fac :
          (Finset.univ.filter (fun α : Equiv.Perm (Fin (k + 1)) => α 0 = y)).card =
            Fintype.card (Equiv.Perm (Fin k)) := by
        refine (Finset.card_bij (fun γ _ => Equiv.swap 0 y * liftPerm0 γ) ?_ ?_ ?_).symm
        · intro γ _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp⟩
        · intro γ₁ _ γ₂ _ h
          exact liftPerm0_injective (mul_left_cancel h)
        · intro α hα
          have hα0 : α 0 = y := (Finset.mem_filter.mp hα).2
          let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 y * α
          have hτ0 : τ 0 = 0 := by simp [τ, hα0]
          have hτ_ne : ∀ i : Fin k, τ i.succ ≠ 0 := fun i hi =>
            Fin.succ_ne_zero i (τ.injective (hi.trans hτ0.symm))
          have hτinv0 : τ⁻¹ 0 = 0 := (Equiv.symm_apply_eq τ).mpr hτ0.symm
          have hτinv_ne : ∀ i : Fin k, τ⁻¹ i.succ ≠ 0 := fun i hi =>
            Fin.succ_ne_zero i (τ⁻¹.injective (hi.trans hτinv0.symm))
          let γ : Equiv.Perm (Fin k) :=
            { toFun := fun i => (τ i.succ).pred (hτ_ne i)
              invFun := fun i => (τ⁻¹ i.succ).pred (hτinv_ne i)
              left_inv := fun i => by apply Fin.succ_injective; simp
              right_inv := fun i => by apply Fin.succ_injective; simp }
          have hliftγ : liftPerm0 γ = τ := by
            ext x
            refine Fin.cases ?_ ?_ x
            · simp [hτ0]
            · intro i; simp [γ]
          refine ⟨γ, Finset.mem_univ _, ?_⟩
          rw [hliftγ]
          simp [τ, ← mul_assoc]
      rw [hcard_fac, Fintype.card_perm, Fintype.card_fin]
    · -- `σ 0 = 0`: no pair `(α, β)` produces `σ`
      have hemp : Finset.univ.filter (fun p => F p = σ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hFp
        have h0 : F p 0 = (p.2 0).succ := by
          simp [F, s, Equiv.Perm.mul_apply]
          rfl
        have hσeq : σ 0 = 0 := not_not.mp hσ0
        rw [hFp, hσeq] at h0
        exact Fin.succ_ne_zero _ h0.symm
      rw [hemp]
      simp
  -- Split `A.permanent` into `σ 0 = 0` and `σ 0 ≠ 0`
  have hsplit :
      A.permanent = A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent +
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 ≠ 0), permProd A σ := by
    rw [permanent_eq_sum_permProd, ← Finset.sum_filter_add_sum_filter_not _
      (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 = 0)]
    congr 1
    rw [permanent_eq_sum_permProd, Finset.mul_sum]
    refine (Finset.sum_bij (fun α _ => liftPerm0 α) ?_ ?_ ?_ ?_).symm
    · intro α _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · intro α₁ _ α₂ _ h
      exact liftPerm0_injective h
    · intro σ hσ
      have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
      have hσ_ne : ∀ i : Fin (k + 1), σ i.succ ≠ 0 := fun i hi =>
        Fin.succ_ne_zero i (σ.injective (hi.trans hσ0.symm))
      have hσinv0 : σ⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ).mpr hσ0.symm
      have hσinv_ne : ∀ i : Fin (k + 1), σ⁻¹ i.succ ≠ 0 := fun i hi =>
        Fin.succ_ne_zero i (σ⁻¹.injective (hi.trans hσinv0.symm))
      let α : Equiv.Perm (Fin (k + 1)) :=
        { toFun := fun i => (σ i.succ).pred (hσ_ne i)
          invFun := fun i => (σ⁻¹ i.succ).pred (hσinv_ne i)
          left_inv := fun i => by apply Fin.succ_injective; simp
          right_inv := fun i => by apply Fin.succ_injective; simp }
      refine ⟨α, Finset.mem_univ _, ?_⟩
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [hσ0]
      · intro i; simp [α]
    · intro α _
      symm
      unfold permProd
      rw [Fin.prod_univ_succ]
      simp [Matrix.submatrix_apply]
  rw [hcount] at hnonneg
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hdiff_nonneg :
      0 ≤ (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 ≠ 0),
            permProd A σ).re := by
    have hre :
        ((Nat.factorial k : ℂ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 ≠ 0),
            permProd A σ).re =
        (Nat.factorial k : ℝ) *
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 ≠ 0),
            permProd A σ).re := by
      simp
    rw [hre] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg hfac_pos
  rw [hsplit, Complex.add_re]
  linarith

/-- `(1, 1)` block inequality on `Fin 2`. -/
lemma lieb_block_1_1 {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * A 1 1).re ≤ A.permanent.re := by
  have h := lieb_block_1_succ (k := 0) hA
  have hsub : (A.submatrix Fin.succ Fin.succ).permanent = A 1 1 := by
    rw [Matrix.permanent_unique]
    rfl
  rwa [hsub] at h

/-- `(1, 2)` block inequality on `Fin 3`. -/
lemma lieb_block_1_2 {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re ≤ A.permanent.re :=
  lieb_block_1_succ (k := 1) hA

/-- `(1, 3)` block inequality on `Fin 4`. -/
lemma lieb_block_1_3 {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re ≤ A.permanent.re :=
  lieb_block_1_succ (k := 2) hA

/-- `(1, 4)` block inequality on `Fin 5`. -/
lemma lieb_block_1_4 {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re ≤ A.permanent.re :=
  lieb_block_1_succ (k := 3) hA

/-! ### `(2, 2)` Block Permanent Inequality on `Fin 4` -/

private def s4Block22Fwd : Fin 4 ⊕ (Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2) → Equiv.Perm (Fin 4)
  | Sum.inl a => wb4_B22_1_tau a
  | Sum.inr (Sum.inl (a, b)) => wb4_B22_1_tbl a b
  | Sum.inr (Sum.inr (a, b)) => wb4_B22_2_tbl a b

private def s4Block22Inv (σ : Equiv.Perm (Fin 4)) : Fin 4 ⊕ (Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2) :=
  if σ 0 < 2 ∧ σ 1 < 2 then
    let a2 : ℕ := if σ 0 = 0 then 0 else 1
    let a1 : ℕ := if σ 2 = 2 then 0 else 1
    Sum.inl ⟨2 * a2 + a1, by dsimp [a2, a1]; split_ifs <;> omega⟩
  else if 2 ≤ (σ 0).1 ∧ 2 ≤ (σ 1).1 then
    let a : Fin 2 := if σ⁻¹ 0 = 2 then 0 else 1
    let b : Fin 2 := if σ 0 = 2 then 0 else 1
    Sum.inr (Sum.inr (a, b))
  else
    let a2 : ℕ := if 2 ≤ (σ 0).1 then 0 else 1
    let ai : ℕ := if 2 ≤ (σ⁻¹ 0).1 then 0 else 1
    let x : Fin 4 := if ai = 0 then σ⁻¹ 0 else σ⁻¹ 1
    let x2 : Fin 4 := if a2 = 0 then σ 0 else σ 1
    let xi : ℕ := if x = 2 then 0 else 1
    let x2i : ℕ := if x2 = 2 then 0 else 1
    Sum.inr (Sum.inl (⟨2 * ai + xi, by dsimp [ai, xi]; split_ifs <;> omega⟩,
      ⟨2 * a2 + x2i, by dsimp [a2, x2i]; split_ifs <;> omega⟩))

private lemma s4Block22_left_inv : ∀ x, s4Block22Inv (s4Block22Fwd x) = x := by decide
private lemma s4Block22_right_inv : ∀ σ, s4Block22Fwd (s4Block22Inv σ) = σ := by decide

private def s4Block22Equiv :
    (Fin 4 ⊕ (Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2)) ≃ Equiv.Perm (Fin 4) :=
  ⟨s4Block22Fwd, s4Block22Inv, s4Block22_left_inv, s4Block22_right_inv⟩

/-- **Lieb `(2, 2)` Block Permanent Inequality on `Fin 4`:**
`per(A_{0,1}) * per(A_{2,3}) ≤ per(A)` for every `4 × 4` PSD matrix `A`. -/
theorem lieb_block_2_2 {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3] ![2, 3]).permanent).re ≤ A.permanent.re := by
  have h1 := wb4_B22_1_sos hA (fun _ => 1)
  have h2 := wb4_B22_2_sos hA (fun _ => 1)
  simp only [star_one, one_mul] at h1 h2
  have hdecomp :
      A.permanent =
        (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3] ![2, 3]).permanent +
        (∑ a : Fin 4, ∑ b : Fin 4, permProd A (wb4_B22_1_tbl a b)) +
        (∑ a : Fin 2, ∑ b : Fin 2, permProd A (wb4_B22_2_tbl a b)) := by
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv s4Block22Equiv _ _ (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, s4Block22Equiv, Equiv.coe_fn_mk, s4Block22Fwd,
      Fintype.sum_prod_type]
    have hblk :
        ∑ a : Fin 4, permProd A (wb4_B22_1_tau a) =
          (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3] ![2, 3]).permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd]
      simp only [Fin.sum_univ_four, permProd, Fin.prod_univ_four, Matrix.submatrix_apply]
      have hp01 :
          ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, A (![0, 1] i) (![0, 1] (σ i)) =
            A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        simp [Fin.prod_univ_two]
      have hp23 :
          ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, A (![2, 3] i) (![2, 3] (σ i)) =
            A 2 2 * A 3 3 + A 2 3 * A 3 2 := by
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        simp [Fin.prod_univ_two]
      rw [hp01, hp23]
      change A 0 0 * A 1 1 * A 2 2 * A 3 3 + A 0 0 * A 1 1 * A 2 3 * A 3 2 +
          A 0 1 * A 1 0 * A 2 2 * A 3 3 + A 0 1 * A 1 0 * A 2 3 * A 3 2 = _
      ring
    rw [hblk, add_assoc]
  rw [hdecomp, Complex.add_re, Complex.add_re]
  linarith

/-! ### `(2, 3)` Block Permanent Inequality on `Fin 5` -/

/-- Index lookup in `Fin 6` for a permutation of `{2, 3, 4}` specified by its first two values. -/
private def idxPerm234 (x y : Fin 5) : Fin 6 :=
  if x = 2 then (if y = 3 then 0 else 1)
  else if x = 3 then (if y = 2 then 2 else 3)
  else (if y = 2 then 4 else 5)

/-- The two remaining elements `(c, d)` of `{2, 3, 4} \ {x}` with `c < d`. -/
private def rem234 (x : Fin 5) : Fin 5 × Fin 5 :=
  if x = 2 then (3, 4) else if x = 3 then (2, 4) else (2, 3)

private def s5Block23Fwd : Fin 12 ⊕ (Fin 6 × Fin 12) ⊕ (Fin 6 × Fin 6) → Equiv.Perm (Fin 5)
  | Sum.inl a => wb5_B32_1_tau a
  | Sum.inr (Sum.inl (k, b)) => wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b
  | Sum.inr (Sum.inr (a, b)) => wb5_B32_2_tbl a b

private def s5Block23Inv (σ : Equiv.Perm (Fin 5)) :
    Fin 12 ⊕ (Fin 6 × Fin 12) ⊕ (Fin 6 × Fin 6) :=
  if σ 0 < 2 ∧ σ 1 < 2 then
    let a2 : ℕ := if σ 0 = 0 then 0 else 1
    let a3 : Fin 6 := idxPerm234 (σ 2) (σ 3)
    Sum.inl ⟨6 * a2 + a3.1, by dsimp [a2]; split_ifs <;> omega⟩
  else if 2 ≤ (σ 0).1 ∧ 2 ≤ (σ 1).1 then
    let a : Fin 6 := idxPerm234 (σ⁻¹ 0) (σ⁻¹ 1)
    let b : Fin 6 := idxPerm234 (σ 0) (σ 1)
    Sum.inr (Sum.inr (a, b))
  else
    let a2 : ℕ := if 2 ≤ (σ 0).1 then 0 else 1
    let ai : ℕ := if 2 ≤ (σ⁻¹ 0).1 then 0 else 1
    let x : Fin 5 := if ai = 0 then σ⁻¹ 0 else σ⁻¹ 1
    let x2 : Fin 5 := if a2 = 0 then σ 0 else σ 1
    let cd := rem234 x
    let c2 : Fin 5 := σ cd.1
    let d2 : Fin 5 := σ cd.2
    let xOff : ℕ := if x = 2 then 0 else if x = 3 then 1 else 2
    let x2Off : ℕ := if x2 = 2 then 0 else if x2 = 3 then 1 else 2
    let sw : ℕ := if c2 < d2 then 0 else 1
    Sum.inr (Sum.inl (⟨3 * ai + xOff, by dsimp [ai, xOff]; split_ifs <;> omega⟩,
      ⟨6 * a2 + 2 * x2Off + sw, by dsimp [a2, x2Off, sw]; split_ifs <;> omega⟩))

private lemma s5Block23_left_inv_0 : ∀ a : Fin 12,
    s5Block23Inv (s5Block23Fwd (Sum.inl a)) = Sum.inl a := by decide

private lemma s5Block23_left_inv_1 : ∀ k : Fin 6, ∀ b : Fin 12,
    s5Block23Inv (s5Block23Fwd (Sum.inr (Sum.inl (k, b)))) = Sum.inr (Sum.inl (k, b)) := by decide

private lemma s5Block23_left_inv_2 : ∀ a : Fin 6, ∀ b : Fin 6,
    s5Block23Inv (s5Block23Fwd (Sum.inr (Sum.inr (a, b)))) = Sum.inr (Sum.inr (a, b)) := by decide

private lemma s5Block23_left_inv : ∀ x, s5Block23Inv (s5Block23Fwd x) = x
  | Sum.inl a => s5Block23_left_inv_0 a
  | Sum.inr (Sum.inl (k, b)) => s5Block23_left_inv_1 k b
  | Sum.inr (Sum.inr (a, b)) => s5Block23_left_inv_2 a b

private noncomputable def s5Block23Equiv :
    (Fin 12 ⊕ (Fin 6 × Fin 12) ⊕ (Fin 6 × Fin 6)) ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective s5Block23Fwd
    ((Fintype.bijective_iff_injective_and_card s5Block23Fwd).mpr
      ⟨Function.LeftInverse.injective s5Block23_left_inv, by
        simp [Fintype.card_perm]; decide⟩)

/-- Involution on `Fin 12` swapping adjacent pairs `(2k, 2k+1)` (swapping `c` and `d`). -/
private def swapLast12 (a : Fin 12) : Fin 12 :=
  if h : a.1 % 2 = 0 then ⟨a.1 + 1, by omega⟩ else ⟨a.1 - 1, by omega⟩

private def swapLast12Equiv : Fin 12 ≃ Fin 12 :=
  ⟨swapLast12, swapLast12, by decide, by decide⟩

private lemma wb5_B32_1_tbl_swapLast :
    ∀ a b : Fin 12, wb5_B32_1_tbl (swapLast12 a) (swapLast12 b) = wb5_B32_1_tbl a b := by
  decide

private lemma sum_B32_1_eq_two_mul_even (A : Matrix (Fin 5) (Fin 5) ℂ) :
    ∑ a : Fin 12, ∑ b : Fin 12, permProd A (wb5_B32_1_tbl a b) =
      2 * ∑ k : Fin 6, ∑ b : Fin 12, permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b) := by
  let e : Fin 6 × Fin 2 ≃ Fin 12 :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun a => (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, by omega⟩)
      left_inv := by decide
      right_inv := by decide }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hsplit :
      ∑ k : Fin 6, ∑ r : Fin 2, ∑ b : Fin 12,
          permProd A (wb5_B32_1_tbl (e (k, r)) b) =
        ∑ k : Fin 6, (∑ b : Fin 12, permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b) +
          ∑ b : Fin 12, permProd A (wb5_B32_1_tbl ⟨2 * k.1 + 1, by omega⟩ b)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_two]
    rfl
  rw [hsplit]
  have hodd : ∀ k : Fin 6,
      ∑ b : Fin 12, permProd A (wb5_B32_1_tbl ⟨2 * k.1 + 1, by omega⟩ b) =
        ∑ b : Fin 12, permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b) := by
    intro k
    refine Fintype.sum_equiv swapLast12Equiv _ _ fun b => ?_
    have hk : swapLast12 ⟨2 * k.1, by omega⟩ = ⟨2 * k.1 + 1, by omega⟩ := by
      simp [swapLast12]
    have hbb : swapLast12 (swapLast12 b) = b := swapLast12Equiv.left_inv b
    have htbl := wb5_B32_1_tbl_swapLast ⟨2 * k.1, by omega⟩ (swapLast12 b)
    rw [hk, hbb] at htbl
    exact congr_arg (permProd A) htbl
  simp_rw [hodd, ← two_mul, Finset.mul_sum]

/-- **Lieb `(2, 3)` Block Permanent Inequality on `Fin 5`:**
`per(A_{0,1}) * per(A_{2,3,4}) ≤ per(A)` for every `5 × 5` PSD matrix `A`. -/
theorem lieb_block_2_3 {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3, 4] ![2, 3, 4]).permanent).re ≤ A.permanent.re := by
  have h1 := wb5_B32_1_sos hA (fun _ => 1)
  have h2 := wb5_B32_2_sos hA (fun _ => 1)
  simp only [star_one, one_mul] at h1 h2
  rw [sum_B32_1_eq_two_mul_even] at h1
  have h1' : 0 ≤ (∑ k : Fin 6, ∑ b : Fin 12,
      permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b)).re := by
    have hre : (2 * ∑ k : Fin 6, ∑ b : Fin 12,
        permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b)).re =
      2 * (∑ k : Fin 6, ∑ b : Fin 12,
        permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b)).re := by
      simp
    linarith
  have hdecomp :
      A.permanent =
        (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3, 4] ![2, 3, 4]).permanent +
        (∑ k : Fin 6, ∑ b : Fin 12, permProd A (wb5_B32_1_tbl ⟨2 * k.1, by omega⟩ b)) +
        (∑ a : Fin 6, ∑ b : Fin 6, permProd A (wb5_B32_2_tbl a b)) := by
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv s5Block23Equiv _ _ (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, s5Block23Equiv, Equiv.ofBijective_apply, s5Block23Fwd,
      Fintype.sum_prod_type]
    have hblk :
        ∑ a : Fin 12, permProd A (wb5_B32_1_tau a) =
          (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3, 4] ![2, 3, 4]).permanent := by
      let f2 : Fin 2 → Equiv.Perm (Fin 2)
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => Equiv.swap 0 1
      let e2 : Fin 2 ≃ Equiv.Perm (Fin 2) :=
        ⟨f2, fun σ => if σ 0 = 0 then 0 else 1, by decide, by decide⟩
      let f3 : Fin 6 → Equiv.Perm (Fin 3)
        | ⟨0, _⟩ => ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
        | ⟨1, _⟩ => ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
        | ⟨2, _⟩ => ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
        | ⟨3, _⟩ => ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
        | ⟨4, _⟩ => ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
        | ⟨5, _⟩ => ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
      let e3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
        ⟨f3, fun σ =>
          if σ 0 = 0 then (if σ 1 = 1 then 0 else 1)
          else if σ 0 = 1 then (if σ 1 = 0 then 2 else 3)
          else (if σ 1 = 0 then 4 else 5), by decide, by decide⟩
      let e12 : Fin 2 × Fin 6 ≃ Fin 12 :=
        ⟨fun p => ⟨6 * p.1.1 + p.2.1, by omega⟩,
         fun a => (⟨a.1 / 6, by omega⟩, ⟨a.1 % 6, by omega⟩), by decide, by decide⟩
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd,
        ← Fintype.sum_equiv e2 _ _ (fun _ => rfl),
        ← Fintype.sum_equiv e3 _ _ (fun _ => rfl),
        Finset.sum_mul_sum, ← Fintype.sum_prod_type',
        ← Fintype.sum_equiv e12 _ _ (fun _ => rfl)]
      have hsw01 : ∀ i : Fin 5, (Equiv.swap (0 : Fin 5) 1) i = ![1, 0, 2, 3, 4] i := by decide
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨a2, a3⟩
      fin_cases a2 <;> fin_cases a3 <;>
        simp [e12, e2, e3, f2, f3, wb5_B32_1_tau, wb5_B32_2_tau, mkPerm5, hsw01,
          permProd, Fin.prod_univ_five, Fin.prod_univ_two, Fin.prod_univ_three] <;> ring
    rw [hblk, add_assoc]
  rw [hdecomp, Complex.add_re, Complex.add_re]
  linarith

/-! ## 3. Complete Self-Contained Order 2 & Order 3 Permanental Dominance -/

lemma psd_diag_im_eq_zero {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (i : n) : (A i i).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  exact hA.isHermitian.apply i i

lemma psd_diag_re_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (i : n) : 0 ≤ (A i i).re := by
  have h := hA.diag_nonneg (i := i)
  exact Complex.le_def.mp h |>.1

lemma psd_2x2_det_re_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (i j : n) :
    Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![i, j] ![i, j]
  have hB : B.PosSemidef := hA.submatrix ![i, j]
  have hdet : 0 ≤ B.det.re := (Complex.le_def.mp hB.det_nonneg).1
  have hBdet : B.det = A i i * A j j - A i j * A j i := by
    rw [Matrix.det_fin_two]
    simp [B]
  have hstar : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  have hnorm : (A i j * A j i).re = Complex.normSq (A i j) := by
    rw [hstar]
    simp [Complex.mul_re, Complex.normSq_apply]
  have hprod : (A i i * A j j).re = (A i i).re * (A j j).re := by
    simp [Complex.mul_re, psd_diag_im_eq_zero hA i, psd_diag_im_eq_zero hA j]
  rw [hBdet, Complex.sub_re, hprod, hnorm] at hdet
  linarith

lemma order2_det_nonneg_and_le_perm {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.det.re ∧ A.det.re ≤ A.permanent.re ∧ A.det.im = 0 := by
  have hdet_nn : 0 ≤ A.det.re := (Complex.le_def.mp hA.det_nonneg).1
  have hdet_im : A.det.im = 0 := (Complex.le_def.mp hA.det_nonneg).2.symm
  have hperm : A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
    rw [permanent_eq_sum_permProd]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [permProd, Fin.prod_univ_two]
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hstar : A 1 0 = star (A 0 1) := (hA.isHermitian.apply 1 0).symm
  have hnorm_nn : 0 ≤ (A 0 1 * A 1 0).re := by
    rw [hstar, mul_comm]
    exact re_star_mul_self_nonneg (A 0 1)
  refine ⟨hdet_nn, ?_, hdet_im⟩
  rw [hdet, hperm, Complex.sub_re, Complex.add_re]
  linarith

lemma order2_permanent_re_nonneg {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.permanent.re :=
  le_trans (order2_det_nonneg_and_le_perm hA).1 (order2_det_nonneg_and_le_perm hA).2.1

lemma order3_permanent_re_nonneg {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.permanent.re := by
  have h1 := lieb_block_1_2 hA
  have h2 := order2_permanent_re_nonneg (hA.submatrix Fin.succ)
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have hp_im := permanent_im_eq_zero (hA.submatrix Fin.succ).isHermitian
  have hmul : (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re =
      (A 0 0).re * (A.submatrix Fin.succ Fin.succ).permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  rw [hmul] at h1
  exact le_trans (mul_nonneg h0_nn h2) h1

/-- Explicit expansion of `Matrix.permanent` for a `3 × 3` matrix. -/
lemma permanent_fin_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 +
      A 0 0 * A 1 2 * A 2 1 +
      A 0 1 * A 1 0 * A 2 2 +
      A 0 2 * A 2 0 * A 1 1 +
      A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 2 1 * A 1 0 := by
  let f3 : Fin 6 → Equiv.Perm (Fin 3)
    | ⟨0, _⟩ => ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
    | ⟨1, _⟩ => ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
    | ⟨2, _⟩ => ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
    | ⟨3, _⟩ => ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
    | ⟨4, _⟩ => ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
    | ⟨5, _⟩ => ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
  let e3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
    ⟨f3, fun σ =>
      if σ 0 = 0 then (if σ 1 = 1 then 0 else 1)
      else if σ 0 = 1 then (if σ 1 = 0 then 2 else 3)
      else (if σ 1 = 0 then 4 else 5), by decide, by decide⟩
  rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fin.sum_univ_six]
  simp [e3, f3, permProd, Fin.prod_univ_three]
  ring

/-- Pure polynomial AM-GM for three nonnegative reals: `(u + v + w)^3 ≥ 27 u v w`. -/
private lemma am_gm_three_cube {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * u * v * w ≤ (u + v + w) ^ 3 := by
  have hid :
      (u + v + w) ^ 3 - 27 * u * v * w =
        (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 +
          3 * u * (v - w) ^ 2 + 3 * v * (w - u) ^ 2 + 3 * w * (u - v) ^ 2 := by
    ring
  have hnn : 0 ≤ (u + v + w) ^ 3 - 27 * u * v * w := by
    rw [hid]
    positivity
  linarith

/-- **Pure Polynomial Proof of `C_3(ω)` and `C_3(ω̄)` Permanental Dominance (Order 3):**
For any `3 × 3` PSD matrix `A` and `s ∈ {1, -1}` (representing `ω = -1/2 + s * i * √3 / 2`),
`(A 0 0 * A 1 1 * A 2 2 + ω * A 0 1 * A 1 2 * A 2 0 + ω̄ * A 0 2 * A 2 1 * A 1 0).re ≤ A.permanent.re`. -/
theorem order3_c3_cubic_dominance {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    (s : ℝ) (hs : s ^ 2 = 1) :
    let ω : ℂ := ⟨-1 / 2, s * Real.sqrt 3 / 2⟩
    (A 0 0 * A 1 1 * A 2 2 + ω * (A 0 1 * A 1 2 * A 2 0) +
      star ω * (A 0 2 * A 2 1 * A 1 0)).re ≤ A.permanent.re := by
  intro ω
  have h10 : A 1 0 = star (A 0 1) := (hA.isHermitian.apply 1 0).symm
  have h21 : A 2 1 = star (A 1 2) := (hA.isHermitian.apply 2 1).symm
  have h02 : A 0 2 = star (A 2 0) := (hA.isHermitian.apply 0 2).symm
  let a0 := (A 0 0).re
  let a1 := (A 1 1).re
  let a2 := (A 2 2).re
  have ha0 : 0 ≤ a0 := psd_diag_re_nonneg hA 0
  have ha1 : 0 ≤ a1 := psd_diag_re_nonneg hA 1
  have ha2 : 0 ≤ a2 := psd_diag_re_nonneg hA 2
  have hi0 : (A 0 0).im = 0 := psd_diag_im_eq_zero hA 0
  have hi1 : (A 1 1).im = 0 := psd_diag_im_eq_zero hA 1
  have hi2 : (A 2 2).im = 0 := psd_diag_im_eq_zero hA 2
  let P0 := a0 * a1 * a2
  let u := Complex.normSq (A 0 1) * a2
  let v := Complex.normSq (A 1 2) * a0
  let w := Complex.normSq (A 2 0) * a1
  let S := u + v + w
  let c : ℂ := A 0 1 * A 1 2 * A 2 0
  let x := c.re
  let y := c.im
  let r2 := x ^ 2 + y ^ 2
  have hu : 0 ≤ u := mul_nonneg (Complex.normSq_nonneg _) ha2
  have hv : 0 ≤ v := mul_nonneg (Complex.normSq_nonneg _) ha0
  have hw : 0 ≤ w := mul_nonneg (Complex.normSq_nonneg _) ha1
  have hS : 0 ≤ S := by positivity
  have hP0 : 0 ≤ P0 := by positivity
  have hc_bar : A 0 2 * A 2 1 * A 1 0 = star c := by
    simp only [c, star_mul', h10, h21, h02]
    ring
  have hdiff :
      A.permanent.re -
        (A 0 0 * A 1 1 * A 2 2 + ω * c + star ω * (A 0 2 * A 2 1 * A 1 0)).re =
      S + 3 * x + s * Real.sqrt 3 * y := by
    rw [permanent_fin_three, hc_bar]
    have hA01 : (A 0 1 * A 1 0 * A 2 2).re = u := by
      rw [h10]
      simp [u, Complex.mul_re, Complex.normSq_apply, hi2, a2]
    have hA12 : (A 0 0 * A 1 2 * A 2 1).re = v := by
      rw [h21]
      simp [v, Complex.mul_re, Complex.normSq_apply, hi0, a0]
      ring
    have hA20 : (A 0 2 * A 2 0 * A 1 1).re = w := by
      rw [h02]
      simp [w, Complex.mul_re, Complex.normSq_apply, hi1, a1]
    have hcsum : (c + star c).re = 2 * x := by simp [x]; ring
    have hwsum : (ω * c + star ω * star c).re = -x - s * Real.sqrt 3 * y := by
      simp [ω, x, y, Complex.mul_re]
      ring
    simp only [Complex.add_re]
    have hperm_re :
        (A 0 0 * A 1 1 * A 2 2).re + (A 0 0 * A 1 2 * A 2 1).re +
        (A 0 1 * A 1 0 * A 2 2).re + (A 0 2 * A 2 0 * A 1 1).re +
        c.re + (star c).re -
        ((A 0 0 * A 1 1 * A 2 2).re + (ω * c).re + (star ω * star c).re) =
        S + 3 * x + s * Real.sqrt 3 * y := by
      have h1' : (ω * c).re + (star ω * star c).re = -x - s * Real.sqrt 3 * y := by
        rw [← Complex.add_re]; exact hwsum
      have h2' : c.re + (star c).re = 2 * x := by
        rw [← Complex.add_re]; exact hcsum
      rw [hA01, hA12, hA20]
      linarith
    have hA01' : A 0 1 * A 1 2 * A 2 0 = c := rfl
    linarith
  suffices hgoal : 0 ≤ S + 3 * x + s * Real.sqrt 3 * y by
    linarith
  -- Step 1: `det(A) = P0 - S + 2 x ≥ 0`
  have hdet_nn : 0 ≤ P0 - S + 2 * x := by
    have hdet : 0 ≤ A.det.re := (Complex.le_def.mp hA.det_nonneg).1
    have hdet_eq : A.det.re = P0 - S + 2 * x := by
      rw [Matrix.det_fin_three]
      have hP0_re : (A 0 0 * A 1 1 * A 2 2).re = P0 := by
        simp [P0, a0, a1, a2, hi0, hi1, hi2, Complex.mul_re]
      have hA01 : (A 0 1 * A 1 0 * A 2 2).re = u := by
        rw [h10]; simp [u, Complex.mul_re, Complex.normSq_apply, hi2, a2]
      have hA12 : (A 0 0 * A 1 2 * A 2 1).re = v := by
        rw [h21]; simp [v, Complex.mul_re, Complex.normSq_apply, hi0, a0]; ring
      have hA20 : (A 0 2 * A 2 0 * A 1 1).re = w := by
        rw [h02]; simp [w, Complex.mul_re, Complex.normSq_apply, hi1, a1]
      have hc1 : (A 0 1 * A 1 2 * A 2 0).re = x := rfl
      have hc2 : (A 0 2 * A 1 0 * A 2 1).re = x := by
        have : A 0 2 * A 1 0 * A 2 1 = star c := by
          rw [← hc_bar]; ring
        rw [this]; simp [x]
      have hsub1 : A 0 0 * A 1 2 * A 2 1 = A 0 0 * A 1 2 * A 2 1 := rfl
      have hsub2 : A 0 1 * A 1 0 * A 2 2 = A 0 1 * A 1 0 * A 2 2 := rfl
      have hsub3 : A 0 2 * A 1 1 * A 2 0 = A 0 2 * A 2 0 * A 1 1 := by ring
      simp only [Complex.add_re, Complex.sub_re]
      rw [hsub3, hP0_re, hA01, hA12, hA20, hc1, hc2]
      ring
    linarith
  -- Step 2: `r2 = |c|^2 ≤ P0^2` and `S^3 ≥ 27 r2 P0`
  have hr2_eq : r2 = Complex.normSq (A 0 1) * Complex.normSq (A 1 2) * Complex.normSq (A 2 0) := by
    have hnorm : Complex.normSq c = r2 := by
      simp [r2, x, y, Complex.normSq_apply, sq]
    rw [← hnorm]
    simp [c, map_mul]
  have h2x2_01 : Complex.normSq (A 0 1) ≤ a0 * a1 := psd_2x2_det_re_nonneg hA 0 1
  have h2x2_12 : Complex.normSq (A 1 2) ≤ a1 * a2 := psd_2x2_det_re_nonneg hA 1 2
  have h2x2_20 : Complex.normSq (A 2 0) ≤ a2 * a0 := psd_2x2_det_re_nonneg hA 2 0
  have hr2_le_P0sq : r2 ≤ P0 ^ 2 := by
    rw [hr2_eq]
    have h12 : Complex.normSq (A 0 1) * Complex.normSq (A 1 2) ≤ (a0 * a1) * (a1 * a2) :=
      mul_le_mul h2x2_01 h2x2_12 (Complex.normSq_nonneg _) (mul_nonneg ha0 ha1)
    have h123 :
        Complex.normSq (A 0 1) * Complex.normSq (A 1 2) * Complex.normSq (A 2 0) ≤
          ((a0 * a1) * (a1 * a2)) * (a2 * a0) :=
      mul_le_mul h12 h2x2_20 (Complex.normSq_nonneg _) (by positivity)
    have hP0sq : ((a0 * a1) * (a1 * a2)) * (a2 * a0) = P0 ^ 2 := by
      simp only [P0]; ring
    linarith
  have hS3 : 27 * r2 * P0 ≤ S ^ 3 := by
    have ham := am_gm_three_cube hu hv hw
    have huvw : u * v * w = r2 * P0 := by
      rw [hr2_eq]
      simp only [u, v, w, P0]
      ring
    linarith
  have hS2_ge : 9 * r2 ≤ S ^ 2 := by
    have hS6 : (9 * r2) ^ 3 ≤ (S ^ 2) ^ 3 := by
      have h1 : (27 * r2 * P0) ^ 2 ≤ (S ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hS3 2
      have h2 : (9 * r2) ^ 3 ≤ (27 * r2 * P0) ^ 2 := by
        have hid : (27 * r2 * P0) ^ 2 - (9 * r2) ^ 3 = 729 * r2 ^ 2 * (P0 ^ 2 - r2) := by ring
        have hnn : 0 ≤ 729 * r2 ^ 2 * (P0 ^ 2 - r2) := by
          have : 0 ≤ P0 ^ 2 - r2 := by linarith
          positivity
        linarith
      calc (9 * r2) ^ 3 ≤ (27 * r2 * P0) ^ 2 := h2
        _ ≤ (S ^ 3) ^ 2 := h1
        _ = (S ^ 2) ^ 3 := by ring
    by_contra hlt
    push Not at hlt
    have hlt3 : (S ^ 2) ^ 3 < (9 * r2) ^ 3 :=
      pow_lt_pow_left₀ hlt (sq_nonneg S) (by norm_num)
    linarith
  -- Step 3: Pure polynomial contradiction if `S + 3 x + s * √3 * y < 0`
  by_contra hneg
  push Not at hneg
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2_pos : 0 < r2 := by
    by_contra hr0
    push Not at hr0
    have hxy0 : x ^ 2 + y ^ 2 ≤ 0 := hr0
    have hx2 : x ^ 2 ≤ 0 := by have hy2 := sq_nonneg y; linarith only [hxy0, hy2]
    have hy2 : y ^ 2 ≤ 0 := by have hx2' := sq_nonneg x; linarith only [hxy0, hx2']
    have hx0 : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx2 (sq_nonneg x))
    have hy0 : y = 0 := sq_eq_zero_iff.mp (le_antisymm hy2 (sq_nonneg y))
    rw [hx0, hy0] at hneg
    linarith only [hS, hneg]
  let t : ℝ := -(3 * x + s * Real.sqrt 3 * y)
  have ht_gt : S < t := by dsimp only [t]; linarith only [hneg]
  have hs3 : (s * Real.sqrt 3) ^ 2 = 3 := by
    calc (s * Real.sqrt 3) ^ 2 = s ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 1 * 3 := by rw [hs, hsq3]
      _ = 3 := by ring
  have ht_sq : t ^ 2 ≤ 12 * r2 := by
    have hid : 12 * r2 - t ^ 2 = (s * Real.sqrt 3 * x - 3 * y) ^ 2 := by
      have hr2d : r2 = x ^ 2 + y ^ 2 := rfl
      have htd : t = -(3 * x + s * Real.sqrt 3 * y) := rfl
      rw [hr2d, htd]
      linear_combination -(x ^ 2 + y ^ 2) * hs3
    have hnn : 0 ≤ (s * Real.sqrt 3 * x - 3 * y) ^ 2 := sq_nonneg _
    linarith only [hid, hnn]
  have hS2_lt : S ^ 2 < 12 * r2 := by
    have hst : S ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht_gt hS (by norm_num)
    linarith only [hst, ht_sq]
  have hx_le_zero : x ≤ 0 := by
    by_contra hx_pos
    push Not at hx_pos
    have hy_bound : S < -(s * Real.sqrt 3 * y) := by linarith only [hneg, hx_pos]
    have hsq : S ^ 2 < (-(s * Real.sqrt 3 * y)) ^ 2 := pow_lt_pow_left₀ hy_bound hS (by norm_num)
    have hsq_eq : (-(s * Real.sqrt 3 * y)) ^ 2 = 3 * y ^ 2 := by
      linear_combination y ^ 2 * hs3
    have hr2_def : r2 = x ^ 2 + y ^ 2 := rfl
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith only [hS2_ge, hsq, hsq_eq, hr2_def, hx2, hy2]
  have hS_pos : 0 < S := by
    have hpos2 : 0 < S ^ 2 := by linarith only [hS2_ge, hr2_pos]
    exact lt_of_le_of_ne hS (fun h0 => by rw [← h0] at hpos2; norm_num at hpos2)
  have hfinal_lt : S ^ 3 - 27 * r2 * S + 54 * r2 * x < 0 := by
    have h1 : S * (S ^ 2 - 27 * r2) < 0 :=
      mul_neg_of_pos_of_neg hS_pos (by linarith only [hS2_lt, hr2_pos])
    have h2 : 54 * r2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hr2_pos]) hx_le_zero
    have h3 : S ^ 3 - 27 * r2 * S = S * (S ^ 2 - 27 * r2) := by ring
    linarith only [h1, h2, h3]
  have hfinal_ge : 0 ≤ S ^ 3 - 27 * r2 * S + 54 * r2 * x := by
    have hmul : 27 * r2 * (S - 2 * x) ≤ 27 * r2 * P0 :=
      mul_le_mul_of_nonneg_left (by linarith only [hdet_nn]) (by linarith only [hr2_pos])
    linarith only [hS3, hmul]
  linarith only [hfinal_lt, hfinal_ge]

/-- Self-contained proof of `S_3` 2D standard immanant dominance:
`(A 0 0 * A 1 1 * A 2 2 - (1/2) * (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0)).re ≤ A.permanent.re`. -/
theorem order3_s3_std2_dominance {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * A 1 1 * A 2 2 -
      (1 / 2 : ℂ) * (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0)).re ≤ A.permanent.re := by
  have h1 := order3_c3_cubic_dominance hA 1 (by norm_num)
  have h2 := order3_c3_cubic_dominance hA (-1) (by norm_num)
  dsimp only at h1 h2
  have havg :
      (A 0 0 * A 1 1 * A 2 2 -
        (1 / 2 : ℂ) * (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0)).re =
      ((A 0 0 * A 1 1 * A 2 2 + ({ re := -1 / 2, im := 1 * Real.sqrt 3 / 2 } : ℂ) * (A 0 1 * A 1 2 * A 2 0) +
          star ({ re := -1 / 2, im := 1 * Real.sqrt 3 / 2 } : ℂ) * (A 0 2 * A 2 1 * A 1 0)).re +
       (A 0 0 * A 1 1 * A 2 2 + ({ re := -1 / 2, im := -1 * Real.sqrt 3 / 2 } : ℂ) * (A 0 1 * A 1 2 * A 2 0) +
          star ({ re := -1 / 2, im := -1 * Real.sqrt 3 / 2 } : ℂ) * (A 0 2 * A 2 1 * A 1 0)).re) / 2 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_im]
    ring
  rw [havg]
  linarith only [h1, h2]

/-- Self-contained proof of `S_3` determinant dominance `A.det.re ≤ A.permanent.re`. -/
theorem order3_det_le_permanent {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    A.det.re ≤ A.permanent.re := by
  have h10 : A 1 0 = star (A 0 1) := (hA.isHermitian.apply 1 0).symm
  have h21 : A 2 1 = star (A 1 2) := (hA.isHermitian.apply 2 1).symm
  have h02 : A 0 2 = star (A 2 0) := (hA.isHermitian.apply 0 2).symm
  have hdiff :
      A.permanent.re - A.det.re =
        2 * (Complex.normSq (A 0 1) * (A 2 2).re +
             Complex.normSq (A 1 2) * (A 0 0).re +
             Complex.normSq (A 2 0) * (A 1 1).re) := by
    rw [permanent_fin_three, Matrix.det_fin_three]
    have hi0 : (A 0 0).im = 0 := psd_diag_im_eq_zero hA 0
    have hi1 : (A 1 1).im = 0 := psd_diag_im_eq_zero hA 1
    have hi2 : (A 2 2).im = 0 := psd_diag_im_eq_zero hA 2
    have hA01 : (A 0 1 * A 1 0 * A 2 2).re = Complex.normSq (A 0 1) * (A 2 2).re := by
      rw [h10]; simp [Complex.mul_re, Complex.normSq_apply, hi2]
    have hA12 : (A 0 0 * A 1 2 * A 2 1).re = Complex.normSq (A 1 2) * (A 0 0).re := by
      rw [h21]; simp [Complex.mul_re, Complex.normSq_apply, hi0]; ring
    have hA20 : (A 0 2 * A 2 0 * A 1 1).re = Complex.normSq (A 2 0) * (A 1 1).re := by
      rw [h02]; simp [Complex.mul_re, Complex.normSq_apply, hi1]
    have hA20' : A 0 2 * A 1 1 * A 2 0 = A 0 2 * A 2 0 * A 1 1 := by ring
    have hc : A 0 2 * A 2 1 * A 1 0 = A 0 2 * A 1 0 * A 2 1 := by ring
    simp only [Complex.add_re, Complex.sub_re]
    rw [hA20', hc, hA01, hA12, hA20]
    ring
  have hnn : 0 ≤ 2 * (Complex.normSq (A 0 1) * (A 2 2).re +
      Complex.normSq (A 1 2) * (A 0 0).re +
      Complex.normSq (A 2 0) * (A 1 1).re) := by
    have := psd_diag_re_nonneg hA 0
    have := psd_diag_re_nonneg hA 1
    have := psd_diag_re_nonneg hA 2
    have := Complex.normSq_nonneg (A 0 1)
    have := Complex.normSq_nonneg (A 1 2)
    have := Complex.normSq_nonneg (A 2 0)
    positivity
  linarith

/-- Self-contained proof of `C_3` trivial character dominance (`A 0 0 A 1 1 A 2 2 + 2 Re(c) ≤ per(A)`). -/
theorem order3_c3_triv_dominance {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0).re ≤
      A.permanent.re := by
  have h1 := order3_det_le_permanent hA
  have havg :
      (A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0).re =
        (A.permanent.re + A.det.re) / 2 := by
    rw [permanent_fin_three, Matrix.det_fin_three]
    have h1' : A 0 2 * A 1 1 * A 2 0 = A 0 2 * A 2 0 * A 1 1 := by ring
    have h2' : A 0 2 * A 2 1 * A 1 0 = A 0 2 * A 1 0 * A 2 1 := by ring
    simp only [Complex.add_re, Complex.sub_re]
    rw [h1', h2']
    ring
  linarith

/-- Self-contained proof of `3 × 3` diagonal dominance `(A 0 0 * A 1 1 * A 2 2).re ≤ A.permanent.re`. -/
theorem order3_diag_le_permanent {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * A 1 1 * A 2 2).re ≤ A.permanent.re := by
  have h1 := lieb_block_1_2 hA
  have h2 := lieb_block_1_1 (hA.submatrix Fin.succ)
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have h1_im := psd_diag_im_eq_zero hA 1
  have h2_im := psd_diag_im_eq_zero hA 2
  have hp_im := permanent_im_eq_zero (hA.submatrix Fin.succ).isHermitian
  have hl : (A 0 0 * A 1 1 * A 2 2).re = (A 0 0).re * (A 1 1 * A 2 2).re := by
    simp [Complex.mul_re, h0_im, h1_im, h2_im]; ring
  have hr : (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re =
      (A 0 0).re * (A.submatrix Fin.succ Fin.succ).permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  have hsub : (A.submatrix Fin.succ Fin.succ 0 0 * A.submatrix Fin.succ Fin.succ 1 1) =
      A 1 1 * A 2 2 := rfl
  rw [hsub] at h2
  rw [hl]
  rw [hr] at h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 h0_nn) h1

/-! ## 4. Intransitive Reductions: `S_4 × S_1`, Direct Products `H_3 × S_2`, and `S_3^diag` -/

open scoped Classical in
/-- Reduction for any subgroup `H ≤ S_5` fixing `0 : Fin 5` (`H ≤ S_1 × S_4`):
dominance for `H` follows immediately from order-4 dominance on `Fin 4` and `lieb_block_1_4`. -/
theorem dominance_of_fixes_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup (Equiv.Perm (Fin 5))) (hfix : ∀ σ ∈ H, σ 0 = 0)
    (h4 : ∀ (K : Subgroup (Equiv.Perm (Fin 4)))
      (ρ4 : Representation ℂ K V) [Representation.IsIrreducible ρ4]
      {B : Matrix (Fin 4) (Fin 4) ℂ}, B.PosSemidef →
      (d_chi_H K ρ4.character B).re ≤ B.permanent.re)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let restrictHom : H →* Equiv.Perm (Fin 4) :=
    { toFun := fun σ =>
        have h0 : σ.1 0 = 0 := hfix σ.1 σ.2
        have hne : ∀ i : Fin 4, σ.1 i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1.injective (hi.trans h0.symm))
        have hinv0 : σ.1⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ.1).mpr h0.symm
        have hinv_ne : ∀ i : Fin 4, σ.1⁻¹ i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1⁻¹.injective (hi.trans hinv0.symm))
        { toFun := fun i => (σ.1 i.succ).pred (hne i)
          invFun := fun i => (σ.1⁻¹ i.succ).pred (hinv_ne i)
          left_inv := fun i => by apply Fin.succ_injective; simp
          right_inv := fun i => by apply Fin.succ_injective; simp }
      map_one' := by
        apply Equiv.ext; intro i; apply Fin.succ_injective; simp
      map_mul' := fun σ τ => by
        apply Equiv.ext; intro i; apply Fin.succ_injective
        simp [Subgroup.coe_mul, Equiv.Perm.mul_apply] }
  have hlift : ∀ σ : H, liftPerm0 (restrictHom σ) = σ.1 := by
    intro σ
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ ?_ x
    · exact (hfix σ.1 σ.2).symm
    · intro i; simp [restrictHom]
  have hinj : Function.Injective restrictHom := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h1 := congr_arg (fun α => liftPerm0 α x) h
    rwa [hlift σ, hlift τ] at h1
  let K : Subgroup (Equiv.Perm (Fin 4)) := restrictHom.range
  let e : H ≃* K := MulEquiv.ofBijective (restrictHom.rangeRestrict)
    ⟨fun σ τ h => hinj (congr_arg Subtype.val h), restrictHom.rangeRestrict_surjective⟩
  let ρ4 : Representation ℂ K V := transportRep e.symm ρ
  have : Representation.IsIrreducible ρ4 := transportRep_isIrreducible e.symm ρ
  let B : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix Fin.succ Fin.succ
  have hB : B.PosSemidef := hA.submatrix Fin.succ
  have hdom4 := h4 K ρ4 hB
  have hfact : d_chi_H H ρ.character A = A 0 0 * d_chi_H K ρ4.character B := by
    unfold d_chi_H
    have h1 : ρ4.character 1 = ρ.character 1 := by
      change ρ.character (e.symm 1) = ρ.character 1
      rw [map_one]
    rw [h1]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          A 0 0 * ∑ τ : K, ρ4.character τ * permProd B τ.1 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e.toEquiv _ _ fun σ => ?_
      have hch : ρ4.character (e σ) = ρ.character σ := by
        change ρ.character (e.symm (e σ)) = ρ.character σ
        rw [MulEquiv.symm_apply_apply]
      have heval : (e σ).1 = restrictHom σ := rfl
      have hpp : permProd A σ.1 = A 0 0 * permProd B (e σ).1 := by
        rw [← hlift σ, heval]
        unfold permProd
        rw [Fin.prod_univ_succ]
        simp [B, Matrix.submatrix_apply]
      change ρ.character σ * permProd A σ.1 = A 0 0 * (ρ4.character (e σ) * permProd B (e σ).1)
      rw [hch, hpp]
      ring
    rw [hsum, mul_left_comm]
    convert rfl
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have hd_im := d_chi_H_im_eq_zero ρ4 hB.isHermitian
  have hp_im := permanent_im_eq_zero hB.isHermitian
  have hre1 : (d_chi_H H ρ.character A).re = (A 0 0).re * (d_chi_H K ρ4.character B).re := by
    rw [hfact]
    simp [Complex.mul_re, h0_im, hd_im]
  have hre2 : (A 0 0 * B.permanent).re = (A 0 0).re * B.permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  rw [hre1]
  exact le_trans (mul_le_mul_of_nonneg_left hdom4 h0_nn) (by rw [← hre2]; exact lieb_block_1_4 hA)

/-- Embed a pair `(α, β) ∈ S_2 × S_3` into `S_5` acting on `{0, 1}` and `{2, 3, 4}`. -/
def embed23 (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) where
  toFun i :=
    if h : i.1 < 2 then ⟨(α ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  invFun i :=
    if h : i.1 < 2 then ⟨(α⁻¹ ⟨i.1, h⟩).1, by omega⟩
    else ⟨(β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 2
    · have h' : (α ⟨i.1, h⟩).1 < 2 := (α ⟨i.1, h⟩).2
      apply Fin.ext
      simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.symm_apply_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      apply Fin.ext
      simp only [dif_neg h, dif_neg h']
      have : (⟨(β ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 3) = β ⟨i.1 - 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      dsimp; omega
  right_inv i := by
    by_cases h : i.1 < 2
    · have h' : (α⁻¹ ⟨i.1, h⟩).1 < 2 := (α⁻¹ ⟨i.1, h⟩).2
      apply Fin.ext
      simp only [dif_pos h, dif_pos h']
      exact congr_arg Fin.val (Equiv.apply_symm_apply α ⟨i.1, h⟩)
    · have h' : ¬ ((β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      apply Fin.ext
      simp only [dif_neg h, dif_neg h']
      have : (⟨(β⁻¹ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 3) = β⁻¹ ⟨i.1 - 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [this, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      dsimp; omega

lemma embed23_mul (α₁ α₂ : Equiv.Perm (Fin 2)) (β₁ β₂ : Equiv.Perm (Fin 3)) :
    embed23 (α₁ * α₂) (β₁ * β₂) = embed23 α₁ β₁ * embed23 α₂ β₂ := by
  apply Equiv.ext; intro i
  by_cases h : i.1 < 2
  · have h2 : (α₂ ⟨i.1, h⟩).1 < 2 := (α₂ ⟨i.1, h⟩).2
    apply Fin.ext
    simp only [embed23, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_pos h, dif_pos h2]
  · have h2 : ¬ ((β₂ ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
    apply Fin.ext
    simp only [embed23, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_neg h, dif_neg h2]
    have : (⟨(β₂ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 3) = β₂ ⟨i.1 - 2, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [this]

lemma embed23_one : embed23 1 1 = 1 := by
  ext i; fin_cases i <;> decide

lemma embed23_injective {α₁ α₂ : Equiv.Perm (Fin 2)} {β₁ β₂ : Equiv.Perm (Fin 3)}
    (h : embed23 α₁ β₁ = embed23 α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 5) => (σ ⟨i.1, by omega⟩).1) h
    have hlt : i.1 < 2 := i.2
    simp only [embed23, Equiv.coe_fn_mk, dif_pos hlt] at hi
    exact Fin.ext hi
  · apply Equiv.ext; intro i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin 5) => (σ ⟨i.1 + 2, by omega⟩).1) h
    have hnot : ¬ (i.1 + 2 < 2) := by omega
    simp only [embed23, Equiv.coe_fn_mk, dif_neg hnot] at hi
    have heq : (⟨i.1 + 2 - 2, by omega⟩ : Fin 3) = i := by apply Fin.ext; dsimp; omega
    rw [heq] at hi
    apply Fin.ext; omega

lemma permProd_embed23 (A : Matrix (Fin 5) (Fin 5) ℂ)
    (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 3)) :
    permProd A (embed23 α β) =
      permProd (A.submatrix ![0, 1] ![0, 1]) α *
      permProd (A.submatrix ![2, 3, 4] ![2, 3, 4]) β := by
  unfold permProd
  rw [Fin.prod_univ_five, Fin.prod_univ_two, Fin.prod_univ_three]
  simp only [Matrix.submatrix_apply, embed23, Equiv.coe_fn_mk]
  have h0 : (⟨(α 0).1, by omega⟩ : Fin 5) = ![0, 1] (α 0) := by
    rcases fin2_cases (α 0) with h | h <;> simp [h]
  have h1 : (⟨(α 1).1, by omega⟩ : Fin 5) = ![0, 1] (α 1) := by
    rcases fin2_cases (α 1) with h | h <;> simp [h]
  have h234 : ∀ y : Fin 3, (⟨y.1 + 2, by omega⟩ : Fin 5) = ![2, 3, 4] y := by
    intro y; fin_cases y <;> rfl
  simp only [show (0 : Fin 5).1 < 2 by decide, show (1 : Fin 5).1 < 2 by decide,
    show ¬ ((2 : Fin 5).1 < 2) by decide, show ¬ ((3 : Fin 5).1 < 2) by decide,
    show ¬ ((4 : Fin 5).1 < 2) by decide, dite_true, dite_false]
  change A 0 ⟨(α 0).1, _⟩ * A 1 ⟨(α 1).1, _⟩ * A 2 ⟨(β 0).1 + 2, _⟩ * A 3 ⟨(β 1).1 + 2, _⟩ *
      A 4 ⟨(β 2).1 + 2, _⟩ =
    A 0 (![0, 1] (α 0)) * A 1 (![0, 1] (α 1)) *
      (A 2 (![2, 3, 4] (β 0)) * A 3 (![2, 3, 4] (β 1)) * A 4 (![2, 3, 4] (β 2)))
  rw [h0, h1, h234 (β 0), h234 (β 1), h234 (β 2)]
  ring

/-- `embed23` as a `MonoidHom`. -/
def embed23Hom : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 5) where
  toFun p := embed23 p.1 p.2
  map_one' := embed23_one
  map_mul' p q := embed23_mul p.1 q.1 p.2 q.2

open scoped Classical in
/-- Direct product subgroup `S_2 × H_3 ≤ S_5` on `{0, 1} × {2, 3, 4}`:
for any `H_3 ≤ S_3`, if `H_3` satisfies order-3 dominance for all its irreps, then
`S_2 × H_3` satisfies order-5 dominance for all its irreps (via Schur's lemma on the central
involution `swap 0 1` + `lieb_block_2_3`). -/
theorem dominance_of_direct_S2_H3
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H3 : Subgroup (Equiv.Perm (Fin 3)))
    (h3 : ∀ (ρ3 : Representation ℂ H3 V) [Representation.IsIrreducible ρ3]
      {B : Matrix (Fin 3) (Fin 3) ℂ}, B.PosSemidef →
      (d_chi_H H3 ρ3.character B).re ≤ B.permanent.re)
    (ρ : Representation ℂ ((⊤ : Subgroup (Equiv.Perm (Fin 2))).prod H3 |>.map embed23Hom) V)
    [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H ((⊤ : Subgroup (Equiv.Perm (Fin 2))).prod H3 |>.map embed23Hom)
      ρ.character A).re ≤ A.permanent.re := by
  let H := ((⊤ : Subgroup (Equiv.Perm (Fin 2))).prod H3).map embed23Hom
  let P := (⊤ : Subgroup (Equiv.Perm (Fin 2))).prod H3
  let eP : Equiv.Perm (Fin 2) × H3 ≃* H :=
    { toFun := fun p => ⟨embed23 p.1 p.2.1, ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩⟩
      invFun := fun g =>
        let hmem := g.2
        let p := Classical.choose hmem
        (p.1, ⟨p.2, (Classical.choose_spec hmem).1.2⟩)
      left_inv := fun p => by
        have hspec := Classical.choose_spec (⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩ :
          embed23 p.1 p.2.1 ∈ H)
        have heq := embed23_injective hspec.2
        apply Prod.ext
        · exact heq.1
        · exact Subtype.ext heq.2
      right_inv := fun g => Subtype.ext (Classical.choose_spec g.2).2
      map_mul' := fun p q => Subtype.ext (embed23_mul p.1 q.1 p.2.1 q.2.1) }
  let ρP : Representation ℂ (Equiv.Perm (Fin 2) × H3) V := transportRep eP ρ
  have : Representation.IsIrreducible ρP := transportRep_isIrreducible eP ρ
  -- Central involution `z = (swap 0 1, 1)`
  let z : Equiv.Perm (Fin 2) × H3 := (Equiv.swap 0 1, 1)
  have hz_center : z ∈ Submonoid.center (Equiv.Perm (Fin 2) × H3) := by
    rw [Submonoid.mem_center_iff]
    rintro ⟨α, β⟩
    apply Prod.ext
    · change α * Equiv.swap (0 : Fin 2) 1 = Equiv.swap (0 : Fin 2) 1 * α
      have hcard : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
      rcases hcard α with rfl | rfl <;> simp
    · change β * 1 = 1 * β; simp
  have hz2 : z * z = 1 := by
    apply Prod.ext
    · exact Equiv.swap_mul_self _ _
    · change (1 : H3) * 1 = 1; simp
  obtain ⟨c, hc_pm, hc_char, hc_act⟩ := central_involution_character ρP hz_center hz2
  -- Restrict `ρP` to `H3` via `β ↦ (1, β)`
  let incl3 : H3 →* Equiv.Perm (Fin 2) × H3 := MonoidHom.inr (Equiv.Perm (Fin 2)) H3
  let ρ3 : Representation ℂ H3 V := ρP.comp incl3
  have hρ3_irr : Representation.IsIrreducible ρ3 := by
    let iso : Subrepresentation ρ3 ≃o Subrepresentation ρP :=
      { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
          rcases g with ⟨α, β⟩
          have hα : α = 1 ∨ α = Equiv.swap 0 1 := by
            have : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
            exact this α
          rcases hα with rfl | rfl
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
  -- Factor `d_chi_H H ρ.character A`
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![0, 1] ![0, 1]
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![2, 3, 4] ![2, 3, 4]
  have hA2 : A2.PosSemidef := hA.submatrix ![0, 1]
  have hA3 : A3.PosSemidef := hA.submatrix ![2, 3, 4]
  have hdom3 := h3 ρ3 hA3
  have hfact :
      d_chi_H H ρ.character A =
        (if c = 1 then A2.permanent else A2.det) * d_chi_H H3 ρ3.character A3 := by
    unfold d_chi_H
    have h1 : ρ.character 1 = ρ3.character 1 := by
      have he1 : eP (1, 1) = 1 := map_one eP
      change ρ.character 1 = ρ.character (eP (1, 1))
      rw [he1]
    rw [h1]
    have hsum :
        ∑ σ : H, ρ.character σ * permProd A σ.1 =
          (if c = 1 then A2.permanent else A2.det) *
            ∑ β : H3, ρ3.character β * permProd A3 β.1 := by
      rw [← Fintype.sum_equiv eP.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      have hterm1 :
          ∑ β : H3, ρ.character (eP (1, β)) * permProd A (eP (1, β)).1 =
            permProd A2 1 * ∑ β : H3, ρ3.character β * permProd A3 β.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hpp : permProd A (eP (1, β)).1 = permProd A2 1 * permProd A3 β.1 :=
          permProd_embed23 A 1 β.1
        rw [hpp]
        change ρ3.character β * (permProd A2 1 * permProd A3 β.1) = _
        ring
      have hterm2 :
          ∑ β : H3, ρ.character (eP (Equiv.swap 0 1, β)) *
              permProd A (eP (Equiv.swap 0 1, β)).1 =
            (c * permProd A2 (Equiv.swap 0 1)) * ∑ β : H3, ρ3.character β * permProd A3 β.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hch : ρ.character (eP (Equiv.swap 0 1, β)) = c * ρ3.character β := by
          change ρP.character (Equiv.swap 0 1, β) = c * ρP.character (1, β)
          have hsp : (Equiv.swap (0 : Fin 2) 1, β) = z * (1, β) := by ext1 <;> simp [z]
          rw [hsp, hc_char]
        have hpp : permProd A (eP (Equiv.swap 0 1, β)).1 =
            permProd A2 (Equiv.swap 0 1) * permProd A3 β.1 :=
          permProd_embed23 A (Equiv.swap 0 1) β.1
        rw [hch, hpp]
        ring
      change (∑ β : H3, ρ.character (eP (1, β)) * permProd A (eP (1, β)).1) +
          (∑ β : H3, ρ.character (eP (Equiv.swap 0 1, β)) * permProd A (eP (Equiv.swap 0 1, β)).1) = _
      rw [hterm1, hterm2, ← add_mul]
      congr 1
      have hp1 : permProd A2 1 = A2 0 0 * A2 1 1 := by simp [permProd, Fin.prod_univ_two]
      have hp2 : permProd A2 (Equiv.swap 0 1) = A2 0 1 * A2 1 0 := by
        simp [permProd, Fin.prod_univ_two]
      have hA2p : A2.permanent = A2 0 0 * A2 1 1 + A2 0 1 * A2 1 0 := by
        rw [permanent_eq_sum_permProd, huniv, Finset.sum_pair (by decide)]
        simp [permProd, Fin.prod_univ_two]
      have hA2d : A2.det = A2 0 0 * A2 1 1 - A2 0 1 * A2 1 0 := Matrix.det_fin_two A2
      rw [hp1, hp2]
      rcases hc_pm with rfl | rfl
      · simp [hA2p]
      · simp [show (-1 : ℂ) ≠ 1 by norm_num, hA2d, sub_eq_add_neg]
    rw [hsum]
    ring
  have hA2_det := order2_det_nonneg_and_le_perm hA2
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hA3_pim := permanent_im_eq_zero hA3.isHermitian
  have hA3_pnn := order3_permanent_re_nonneg hA3
  have hd3_im := d_chi_H_im_eq_zero ρ3 hA3.isHermitian
  have hblk := lieb_block_2_3 hA
  have hblk_re : (A2.permanent * A3.permanent).re = A2.permanent.re * A3.permanent.re := by
    simp [Complex.mul_re, hA2_pim, hA3_pim]
  rw [hfact]
  split_ifs with hc1
  · have hre : (A2.permanent * d_chi_H H3 ρ3.character A3).re =
        A2.permanent.re * (d_chi_H H3 ρ3.character A3).re := by
      simp [Complex.mul_re, hA2_pim, hd3_im]
    rw [hre]
    have hle : A2.permanent.re * (d_chi_H H3 ρ3.character A3).re ≤
        A2.permanent.re * A3.permanent.re :=
      mul_le_mul_of_nonneg_left hdom3 (order2_permanent_re_nonneg hA2)
    linarith [hblk, hblk_re]
  · have hre : (A2.det * d_chi_H H3 ρ3.character A3).re =
        A2.det.re * (d_chi_H H3 ρ3.character A3).re := by
      simp [Complex.mul_re, hA2_det.2.2, hd3_im]
    rw [hre]
    have hle1 : A2.det.re * (d_chi_H H3 ρ3.character A3).re ≤ A2.det.re * A3.permanent.re :=
      mul_le_mul_of_nonneg_left hdom3 hA2_det.1
    have hle2 : A2.det.re * A3.permanent.re ≤ A2.permanent.re * A3.permanent.re :=
      mul_le_mul_of_nonneg_right hA2_det.2.1 hA3_pnn
    linarith [hblk, hblk_re]

/-- Embedding `S_3 →* S_5` for the diagonal subdirect subgroup `S_3^diag ≤ S_2 × S_3`:
`β ↦ embed23 (if Equiv.Perm.sign β = 1 then 1 else Equiv.swap 0 1) β`. -/
def embedS3DiagHom : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 5) where
  toFun β := embed23 (if Equiv.Perm.sign β = 1 then 1 else Equiv.swap 0 1) β
  map_one' := by simp [embed23_one]
  map_mul' β₁ β₂ := by
    rw [← embed23_mul, map_mul]
    congr 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign β₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign β₂) with h2 | h2 <;>
      simp [h1, h2]

lemma embedS3DiagHom_injective : Function.Injective embedS3DiagHom := by
  intro β₁ β₂ h
  exact (embed23_injective h).2

/-- Canonical `S_3^diag` subgroup of `S_5` (order 6, orbits `{0, 1}` and `{2, 3, 4}`). -/
def subgroupS3Diag : Subgroup (Equiv.Perm (Fin 5)) := embedS3DiagHom.range

/-- Twist a representation of `S_3` by the 1D sign character `Equiv.Perm.sign`. -/
def twistSignS3 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin 3)) V) :
    Representation ℂ (Equiv.Perm (Fin 3)) V where
  toFun β := ((Equiv.Perm.sign β : ℤ) : ℂ) • ρ β
  map_one' := by simp
  map_mul' β₁ β₂ := by
    ext v
    simp only [map_mul, Units.val_mul, Int.cast_mul, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, mul_smul]
    rw [smul_comm]

lemma twistSignS3_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin 3)) V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (twistSignS3 ρ) := by
  let iso : Subrepresentation (twistSignS3 ρ) ≃o Subrepresentation ρ :=
    { toFun := fun s => ⟨s.toSubmodule, fun β v hv => by
        have h := s.apply_mem_toSubmodule β hv
        rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hs | hs
        · simpa [twistSignS3, hs] using h
        · have hneg : -ρ β v ∈ s.toSubmodule := by simpa [twistSignS3, hs] using h
          simpa using s.toSubmodule.neg_mem hneg⟩
      invFun := fun s => ⟨s.toSubmodule, fun β v hv => by
        exact s.toSubmodule.smul_mem _ (s.apply_mem_toSubmodule β hv)⟩
      left_inv := fun s => by ext x; rfl
      right_inv := fun s => by ext x; rfl
      map_rel_iff' := Iff.rfl }
  exact iso.isSimpleOrder_iff.mpr inferInstance

lemma twistSignS3_character {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin 3)) V) (β : Equiv.Perm (Fin 3)) :
    (twistSignS3 ρ).character β = ((Equiv.Perm.sign β : ℤ) : ℂ) * ρ.character β := by
  simp [Representation.character, twistSignS3, map_smul, smul_eq_mul]

open scoped Classical in
/-- **Exact Indicator Reduction for `S_3^diag`:**
`d_χ^{S_3^diag}(A) = (1/2) * per(A_{0,1}) * d_{χ̃}^{S_3}(A_{2,3,4}) + (1/2) * det(A_{0,1}) * d_{χ̃ ⊗ sgn}^{S_3}(A_{2,3,4}) ≤ per(A)`. -/
theorem dominance_of_S3Diag
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hs3 : ∀ (ρ3 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) V)
      [Representation.IsIrreducible ρ3]
      {B : Matrix (Fin 3) (Fin 3) ℂ}, B.PosSemidef →
      (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρ3.character B).re ≤ B.permanent.re)
    (ρ : Representation ℂ subgroupS3Diag V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H subgroupS3Diag ρ.character A).re ≤ A.permanent.re := by
  let e : Equiv.Perm (Fin 3) ≃* subgroupS3Diag :=
    MulEquiv.ofBijective embedS3DiagHom.rangeRestrict
      ⟨fun a b h => embedS3DiagHom_injective (congr_arg Subtype.val h),
       embedS3DiagHom.rangeRestrict_surjective⟩
  let ρ3 : Representation ℂ (Equiv.Perm (Fin 3)) V := transportRep e ρ
  have : Representation.IsIrreducible ρ3 := transportRep_isIrreducible e ρ
  let ρ3s : Representation ℂ (Equiv.Perm (Fin 3)) V := twistSignS3 ρ3
  have : Representation.IsIrreducible ρ3s := twistSignS3_isIrreducible ρ3
  let eTop : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃* Equiv.Perm (Fin 3) := Subgroup.topEquiv
  let ρT : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) V := transportRep eTop ρ3
  let ρTs : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) V := transportRep eTop ρ3s
  have : Representation.IsIrreducible ρT := transportRep_isIrreducible eTop ρ3
  have : Representation.IsIrreducible ρTs := transportRep_isIrreducible eTop ρ3s
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![0, 1] ![0, 1]
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix ![2, 3, 4] ![2, 3, 4]
  have hA2 : A2.PosSemidef := hA.submatrix ![0, 1]
  have hA3 : A3.PosSemidef := hA.submatrix ![2, 3, 4]
  have hdom1 := hs3 ρT hA3
  have hdom2 := hs3 ρTs hA3
  have hA2p : A2.permanent = A2 0 0 * A2 1 1 + A2 0 1 * A2 1 0 := by
    rw [permanent_eq_sum_permProd]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [permProd, Fin.prod_univ_two]
  have hA2d : A2.det = A2 0 0 * A2 1 1 - A2 0 1 * A2 1 0 := Matrix.det_fin_two A2
  have hfact :
      d_chi_H subgroupS3Diag ρ.character A =
        (1 / 2 : ℂ) * A2.permanent * d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρT.character A3 +
        (1 / 2 : ℂ) * A2.det * d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρTs.character A3 := by
    unfold d_chi_H
    have h1a : ρT.character 1 = ρ.character 1 := by
      change ρ.character (e 1) = ρ.character 1; rw [map_one]
    have h1b : ρTs.character 1 = ρ.character 1 := by
      have ht : ρTs.character 1 = ρ3s.character (eTop 1) := rfl
      rw [ht, map_one, twistSignS3_character]
      have h31 : ρ3.character 1 = ρ.character (e 1) := rfl
      rw [h31, map_one]; simp
    rw [h1a, h1b]
    have hsum :
        ∑ σ : subgroupS3Diag, ρ.character σ * permProd A σ.1 =
          (1 / 2 : ℂ) * A2.permanent *
            ∑ τ : (⊤ : Subgroup (Equiv.Perm (Fin 3))), ρT.character τ * permProd A3 τ.1 +
          (1 / 2 : ℂ) * A2.det *
            ∑ τ : (⊤ : Subgroup (Equiv.Perm (Fin 3))), ρTs.character τ * permProd A3 τ.1 := by
      rw [← Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv eTop.symm.toEquiv _ _ (fun _ => rfl),
        ← Fintype.sum_equiv eTop.symm.toEquiv _ _ (fun _ => rfl),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hpp : permProd A (e β).1 =
          permProd A2 (if Equiv.Perm.sign β = 1 then 1 else Equiv.swap 0 1) * permProd A3 β :=
        permProd_embed23 A _ β
      have hch1 : ρT.character (eTop.symm β) = ρ.character (e β) := by
        change ρ3.character (eTop (eTop.symm β)) = _
        simp [ρ3, transportRep_character]
      have hch2 : ρTs.character (eTop.symm β) =
          ((Equiv.Perm.sign β : ℤ) : ℂ) * ρ.character (e β) := by
        change (twistSignS3 ρ3).character (eTop (eTop.symm β)) = _
        rw [MulEquiv.apply_symm_apply, twistSignS3_character]
        rfl
      have hsub3 : (eTop.symm β : Equiv.Perm (Fin 3)) = β := rfl
      change ρ.character (e β) * permProd A (e β).1 =
        (1 / 2 : ℂ) * A2.permanent * (ρT.character (eTop.symm β) * permProd A3 (eTop.symm β).1) +
        (1 / 2 : ℂ) * A2.det * (ρTs.character (eTop.symm β) * permProd A3 (eTop.symm β).1)
      rw [hpp, hch1, hch2, hsub3, hA2p, hA2d]
      rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hs | hs
      · simp only [hs, ↓reduceIte, Units.val_one, Int.cast_one, one_mul]
        have hp1 : permProd A2 1 = A2 0 0 * A2 1 1 := by simp [permProd, Fin.prod_univ_two]
        rw [hp1]; ring
      · simp only [hs, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one]
        have hp2 : permProd A2 (Equiv.swap 0 1) = A2 0 1 * A2 1 0 := by
          simp [permProd, Fin.prod_univ_two]
        rw [hp2]; ring
    rw [hsum]
    ring
  have hA2_det := order2_det_nonneg_and_le_perm hA2
  have hA2_pim := permanent_im_eq_zero hA2.isHermitian
  have hA3_pim := permanent_im_eq_zero hA3.isHermitian
  have hA3_pnn := order3_permanent_re_nonneg hA3
  have hd1_im := d_chi_H_im_eq_zero ρT hA3.isHermitian
  have hd2_im := d_chi_H_im_eq_zero ρTs hA3.isHermitian
  have hblk := lieb_block_2_3 hA
  have hblk_re : (A2.permanent * A3.permanent).re = A2.permanent.re * A3.permanent.re := by
    simp [Complex.mul_re, hA2_pim, hA3_pim]
  have hre :
      (d_chi_H subgroupS3Diag ρ.character A).re =
        (1 / 2 : ℝ) * A2.permanent.re *
          (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρT.character A3).re +
        (1 / 2 : ℝ) * A2.det.re *
          (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρTs.character A3).re := by
    rw [hfact]
    simp [Complex.add_re, Complex.mul_re, hA2_pim, hA2_det.2.2, hd1_im, hd2_im]
  rw [hre]
  have hle1 : A2.permanent.re * (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρT.character A3).re ≤
      A2.permanent.re * A3.permanent.re :=
    mul_le_mul_of_nonneg_left hdom1 (order2_permanent_re_nonneg hA2)
  have hle2 : A2.det.re * (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρTs.character A3).re ≤
      A2.permanent.re * A3.permanent.re :=
    le_trans (mul_le_mul_of_nonneg_left hdom2 hA2_det.1)
      (mul_le_mul_of_nonneg_right hA2_det.2.1 hA3_pnn)
  linarith [hblk, hblk_re]

end LiebOrder5
