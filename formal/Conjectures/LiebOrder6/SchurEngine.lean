import Conjectures.LiebOrder5.Defs
import Conjectures.LiebOrder5.BlockLieb

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): Multilinear Mixed-Degree WB-Schur Engine

This file formalizes Lemmas 8.1 and 8.2 of the Order-6 proof:
1. **Base-6 Matching Representation on `K_{5,5}`:** Every partial bijection `m : Fin 5 → Fin 6`
   (`0` = unmatched, `j + 1` = matched to column `j : Fin 5`) is encoded as a base-6 natural
   number `c < 7776`, with monomial `monoOfCode S c = ∏_{a : m a ≠ 0} S a (m a - 1)`.
2. **Symmetry Group Action (`G₀ × {id, T}`):** Simultaneous permutation + transpose action
   `actMatrix g tr S` preserves `PosSemidef`, satisfies `monoOfCode (actMatrix g tr S) c =
   monoOfCode S (actCode g tr c)` for every valid matching `c`, and gives exact orbit invariance
   of the group-averaged monomial `avgMono G₀ S c`.
3. **Lemma 8.1 (`schur_complement_reduction`):** Dense Schur-complement reduction for strictly
   positive-diagonal Hermitian PSD `A` with nonzero column 0 (`A = D_v (J_6 + (0 ⊕ S̃)) D_vᴴ`),
   continuous perturbation closure (`A + t I_6 + t J_6` as `t → 0⁺`) to ALL `A.PosSemidef`, and
   exact `Finset.prod_add` expansion of `permProd (j6PlusSchur S) σ` into `K_{5,5}` matchings.
4. **Lemma 8.2 (`rank1_term_nonneg` & `rank1_term_avg_nonneg`):** Multilinear mixed-degree
   Walled-Brauer Schur-complement rank-1 vector-norm SOS positivity
   `0 ≤ ‖∑_e c_e (∏ S_{j,x}) (⊗ w_P) ⊗ (⊗ w̄_Q)‖²` for every admissible `Entry5` list, plus exact
   upper-triangle transpose collapse under `G₀ × {id, T}`.
5. **Fast Depth-`d` Binary Tree Accumulator (`IntTree`) & Master Bridge (`master_rank1_schur`):**
   Kernel-friendly `O(d)` accumulator bridging per-term `decide` checks directly to
   `0 ≤ (∑ σ : Perm (Fin 6), (c_perm σ : ℂ) * permProd A σ).re` for all `A.PosSemidef`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ## 1. Base-6 Matching Representation on `K_{5,5}` -/

/-- A row-indexed partial map on `Fin 5`: `0` means unmatched, `j + 1` means edge `(a, j)`. -/
abbrev Matching5 := Fin 5 → Fin 6

/-- Base-6 encoding of `m : Matching5` into `0 .. 7775`. -/
def codeOfMatching (m : Matching5) : Nat :=
  (m 0).1 + 6 * (m 1).1 + 36 * (m 2).1 + 216 * (m 3).1 + 1296 * (m 4).1

/-- Lookup table for `6 ^ a.1` on `Fin 5` (avoids `Nat.pow` reduction inside kernel `decide`). -/
def pow6 : Fin 5 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 36
  | ⟨3, _⟩ => 216
  | ⟨4, _⟩ => 1296

lemma pow6_eq (a : Fin 5) : pow6 a = 6 ^ a.1 := by fin_cases a <;> rfl

/-- Decode a base-6 natural number into `Matching5`. -/
def matchingOfCode (c : Nat) : Matching5 :=
  fun a => ⟨(c / pow6 a) % 6, Nat.mod_lt _ (by decide)⟩

lemma matchingOfCode_codeOfMatching (m : Matching5) :
    matchingOfCode (codeOfMatching m) = m := by
  funext a
  apply Fin.ext
  have h0 := (m 0).2; have h1 := (m 1).2; have h2 := (m 2).2
  have h3 := (m 3).2; have h4 := (m 4).2
  fin_cases a <;>
    simp only [matchingOfCode, codeOfMatching, pow6, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    omega

lemma codeOfMatching_lt (m : Matching5) : codeOfMatching m < 7776 := by
  have h0 := (m 0).2; have h1 := (m 1).2; have h2 := (m 2).2
  have h3 := (m 3).2; have h4 := (m 4).2
  dsimp only [codeOfMatching]; omega

/-- Column-injectivity: no two distinct rows share the same nonzero column. -/
def IsValidMatching (m : Matching5) : Prop :=
  ∀ a₁ a₂ : Fin 5, m a₁ ≠ 0 → m a₁ = m a₂ → a₁ = a₂

/-- Decidable check of column-injectivity. -/
def isValidMatchingBool (m : Matching5) : Bool :=
  (List.finRange 5).all fun a₁ =>
    (List.finRange 5).all fun a₂ =>
      (m a₁ == 0) || !(m a₁ == m a₂) || (a₁ == a₂)

lemma isValidMatching_of_bool {m : Matching5} (h : isValidMatchingBool m = true) :
    IsValidMatching m := by
  intro a₁ a₂ hne heq
  unfold isValidMatchingBool at h
  have h1 := List.all_eq_true.mp h a₁ (List.mem_finRange a₁)
  have h2 := List.all_eq_true.mp h1 a₂ (List.mem_finRange a₂)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  rcases h2 with (h0 | hneq) | hEq
  · exact absurd h0 hne
  · exact absurd heq hneq
  · exact hEq

/-- Fast decidable column-injectivity check for 5 base-6 digits `(d0, d1, d2, d3, d4)`. -/
def isValidDigits (d0 d1 d2 d3 d4 : Fin 6) : Bool :=
  (d0 == 0 || (d0 != d1 && d0 != d2 && d0 != d3 && d0 != d4)) &&
  (d1 == 0 || (d1 != d2 && d1 != d3 && d1 != d4)) &&
  (d2 == 0 || (d2 != d3 && d2 != d4)) &&
  (d3 == 0 || (d3 != d4))

lemma isValidDigits_of_isValidMatching {m : Matching5} (hv : IsValidMatching m) :
    isValidDigits (m 0) (m 1) (m 2) (m 3) (m 4) = true := by
  unfold isValidDigits
  have hne : ∀ a b : Fin 5, a ≠ b → m a ≠ 0 → m a ≠ m b := fun a b hab ha heq => hab (hv a b ha heq)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases h : m 0 = 0
    · exact Or.inl h
    · exact Or.inr ⟨⟨⟨hne 0 1 (by decide) h, hne 0 2 (by decide) h⟩, hne 0 3 (by decide) h⟩, hne 0 4 (by decide) h⟩
  · by_cases h : m 1 = 0
    · exact Or.inl h
    · exact Or.inr ⟨⟨hne 1 2 (by decide) h, hne 1 3 (by decide) h⟩, hne 1 4 (by decide) h⟩
  · by_cases h : m 2 = 0
    · exact Or.inl h
    · exact Or.inr ⟨hne 2 3 (by decide) h, hne 2 4 (by decide) h⟩
  · by_cases h : m 3 = 0
    · exact Or.inl h
    · exact Or.inr (hne 3 4 (by decide) h)

/-- Matching monomial `∏_{a : m a ≠ 0} S a (m a - 1)`. -/
def matchingMono (S : Matrix (Fin 5) (Fin 5) ℂ) (m : Matching5) : ℂ :=
  ∏ a : Fin 5, if h : (m a).1 = 0 then 1 else S a ⟨(m a).1 - 1, by have := (m a).2; omega⟩

/-- Monomial indexed by base-6 code `c : Nat`. -/
def monoOfCode (S : Matrix (Fin 5) (Fin 5) ℂ) (c : Nat) : ℂ :=
  matchingMono S (matchingOfCode c)

/-! ## 2. Symmetry Action `(g, tr) ∈ Perm (Fin 5) × Bool` -/

/-- Matrix action of `(g, tr)`: `S.submatrix g g` (`tr = false`) or `(S.submatrix g g)ᵀ` (`tr = true`). -/
def actMatrix (g : Equiv.Perm (Fin 5)) (tr : Bool) (S : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  if tr then (S.submatrix g g)ᵀ else S.submatrix g g

lemma posSemidef_transpose {n : Type*} [DecidableEq n] [Fintype n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) : Bᵀ.PosSemidef := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let V : Matrix n n ℂ := U.map star
  have hV : Bᵀ = Vᴴ * V := by
    ext i j
    rw [Matrix.transpose_apply, gram_entry_eq hU j i]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.map_apply, star_star]
    refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [hV]
  exact Matrix.posSemidef_conjTranspose_mul_self V

lemma actMatrix_posSemidef {S : Matrix (Fin 5) (Fin 5) ℂ} (hS : S.PosSemidef)
    (g : Equiv.Perm (Fin 5)) (tr : Bool) : (actMatrix g tr S).PosSemidef := by
  cases tr
  · exact hS.submatrix g
  · exact posSemidef_transpose (hS.submatrix g)

lemma actMatrix_comp (g₁ g₂ : Equiv.Perm (Fin 5)) (tr₁ tr₂ : Bool)
    (S : Matrix (Fin 5) (Fin 5) ℂ) :
    actMatrix g₁ tr₁ (actMatrix g₂ tr₂ S) = actMatrix (g₂ * g₁) (xor tr₁ tr₂) S := by
  cases tr₁ <;> cases tr₂ <;> ext i j <;> simp [actMatrix]

/-- Transpose a `Matching5` (column `j` maps to the unique row `a` with `m a = j + 1`, else `0`). -/
def transposeMatching (m : Matching5) : Matching5 := fun j =>
  let target : Fin 6 := ⟨j.1 + 1, by omega⟩
  if m 0 = target then 1
  else if m 1 = target then 2
  else if m 2 = target then 3
  else if m 3 = target then 4
  else if m 4 = target then 5
  else 0

/-- Simultaneous row/column permutation action on `Matching5`: edge `(a, b)` maps to `(g a, g b)`. -/
def permMatching (g : Equiv.Perm (Fin 5)) (m : Matching5) : Matching5 := fun a =>
  let v := m (g⁻¹ a)
  if h : v.1 = 0 then 0 else ⟨(g ⟨v.1 - 1, by have := v.2; omega⟩).1 + 1, by omega⟩

/-- Action of `(g, tr)` on `Matching5`: edge `(a, b)` maps to `(g a, g b)` (`tr = false`) or
`(g b, g a)` (`tr = true`). -/
def actMatching (g : Equiv.Perm (Fin 5)) (tr : Bool) (m : Matching5) : Matching5 :=
  if tr then permMatching g (transposeMatching m) else permMatching g m

/-- Action of `(g, tr)` on base-6 matching codes. -/
def actCode (g : Equiv.Perm (Fin 5)) (tr : Bool) (c : Nat) : Nat :=
  codeOfMatching (actMatching g tr (matchingOfCode c))

private lemma transposeMatching_spec {m : Matching5} (hm : IsValidMatching m) (j : Fin 5) :
    (∀ a : Fin 5, m a = ⟨j.1 + 1, by omega⟩ → transposeMatching m j = ⟨a.1 + 1, by omega⟩) ∧
    ((∀ a : Fin 5, m a ≠ ⟨j.1 + 1, by omega⟩) → transposeMatching m j = 0) := by
  constructor
  · intro a ha
    have huniq : ∀ b : Fin 5, m b = ⟨j.1 + 1, by omega⟩ → b = a := fun b hb =>
      hm b a (by rw [hb]; exact Fin.ne_of_val_ne (by simp)) (hb.trans ha.symm)
    unfold transposeMatching
    dsimp only
    rcases a with ⟨a, ha_lt⟩
    interval_cases a
    · change m 0 = _ at ha; simp [ha]
    · change m 1 = _ at ha
      have h0 : m 0 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 0 h; simp at this
      simp [h0, ha]
    · change m 2 = _ at ha
      have h0 : m 0 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 0 h; simp at this
      have h1 : m 1 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 1 h; simp at this
      simp [h0, h1, ha]
    · change m 3 = _ at ha
      have h0 : m 0 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 0 h; simp at this
      have h1 : m 1 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 1 h; simp at this
      have h2 : m 2 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 2 h; simp at this
      simp [h0, h1, h2, ha]
    · change m 4 = _ at ha
      have h0 : m 0 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 0 h; simp at this
      have h1 : m 1 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 1 h; simp at this
      have h2 : m 2 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 2 h; simp at this
      have h3 : m 3 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := huniq 3 h; simp at this
      simp [h0, h1, h2, h3, ha]
  · intro hnone
    unfold transposeMatching
    simp [hnone 0, hnone 1, hnone 2, hnone 3, hnone 4]

private lemma matchingMono_perm (S : Matrix (Fin 5) (Fin 5) ℂ) (g : Equiv.Perm (Fin 5))
    (m : Matching5) :
    matchingMono (S.submatrix g g) m = matchingMono S (permMatching g m) := by
  unfold matchingMono
  refine Fintype.prod_equiv g _ _ fun a => ?_
  dsimp only [permMatching, Matrix.submatrix_apply]
  have hga : g⁻¹ (g a) = a := by rw [Equiv.Perm.inv_def]; exact Equiv.symm_apply_apply g a
  simp only [hga]
  by_cases h0 : (m a).1 = 0
  · simp [h0]
  · have hne : (g ⟨(m a).1 - 1, by have := (m a).2; omega⟩).1 + 1 ≠ 0 := by omega
    simp only [dif_neg h0, dif_neg hne]
    congr 1

private lemma matchingMono_transpose (S : Matrix (Fin 5) (Fin 5) ℂ) {m : Matching5}
    (hm : IsValidMatching m) :
    matchingMono Sᵀ m = matchingMono S (transposeMatching m) := by
  unfold matchingMono
  let rowSet : Finset (Fin 5) := Finset.univ.filter (fun a : Fin 5 => (m a).1 ≠ 0)
  let colSet : Finset (Fin 5) := Finset.univ.filter (fun j : Fin 5 => (transposeMatching m j).1 ≠ 0)
  have hlhs :
      (∏ a : Fin 5, if h : (m a).1 = 0 then (1 : ℂ) else Sᵀ a ⟨(m a).1 - 1, by have := (m a).2; omega⟩) =
      ∏ a ∈ rowSet, S ⟨(m a).1 - 1, by have := (m a).2; omega⟩ a := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin 5 => (m a).1 ≠ 0)]
    have h1 :
        ∏ a ∈ Finset.univ.filter (fun a : Fin 5 => ¬ ((m a).1 ≠ 0)),
          (if h : (m a).1 = 0 then (1 : ℂ) else Sᵀ a ⟨(m a).1 - 1, by have := (m a).2; omega⟩) = 1 :=
      Finset.prod_eq_one fun a ha => by
        have h0 : (m a).1 = 0 := not_not.mp (Finset.mem_filter.mp ha).2
        simp [h0]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : (m a).1 ≠ 0 := (Finset.mem_filter.mp ha).2
    simp [hne]
  have hrhs :
      (∏ j : Fin 5, if h : (transposeMatching m j).1 = 0 then (1 : ℂ) else
        S j ⟨(transposeMatching m j).1 - 1, by have := (transposeMatching m j).2; omega⟩) =
      ∏ j ∈ colSet, S j ⟨(transposeMatching m j).1 - 1, by have := (transposeMatching m j).2; omega⟩ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 5 => (transposeMatching m j).1 ≠ 0)]
    have h1 :
        ∏ j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ ((transposeMatching m j).1 ≠ 0)),
          (if h : (transposeMatching m j).1 = 0 then (1 : ℂ) else
            S j ⟨(transposeMatching m j).1 - 1, by have := (transposeMatching m j).2; omega⟩) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have h0 : (transposeMatching m j).1 = 0 := not_not.mp (Finset.mem_filter.mp hj).2
        simp [h0]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : (transposeMatching m j).1 ≠ 0 := (Finset.mem_filter.mp hj).2
    simp [hne]
  rw [hlhs, hrhs]
  refine Finset.prod_bij (fun a _ => ⟨(m a).1 - 1, by have := (m a).2; omega⟩) ?_ ?_ ?_ ?_
  · intro a ha
    have hne : (m a).1 ≠ 0 := (Finset.mem_filter.mp ha).2
    have hma : m a = ⟨((m a).1 - 1) + 1, by have := (m a).2; omega⟩ := by ext; dsimp; omega
    have htr := (transposeMatching_spec hm ⟨(m a).1 - 1, by have := (m a).2; omega⟩).1 a hma
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [htr]; simp⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hne₁ : (m a₁).1 ≠ 0 := (Finset.mem_filter.mp ha₁).2
    have hne₂ : (m a₂).1 ≠ 0 := (Finset.mem_filter.mp ha₂).2
    have hval : (m a₁).1 - 1 = (m a₂).1 - 1 := congr_arg Fin.val heq
    have hma : m a₁ = m a₂ := by ext; omega
    exact hm a₁ a₂ (Fin.ne_of_val_ne hne₁) hma
  · intro j hj
    have hne : (transposeMatching m j).1 ≠ 0 := (Finset.mem_filter.mp hj).2
    have hex : ∃ a : Fin 5, m a = ⟨j.1 + 1, by omega⟩ := by
      by_contra hnone
      push Not at hnone
      have h0 := (transposeMatching_spec hm j).2 hnone
      rw [h0] at hne; simp at hne
    rcases hex with ⟨a, ha⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha]; simp⟩, ?_⟩
    ext; dsimp only; rw [ha]; rfl
  · intro a ha
    have hne : (m a).1 ≠ 0 := (Finset.mem_filter.mp ha).2
    have hma : m a = ⟨((m a).1 - 1) + 1, by have := (m a).2; omega⟩ := by ext; dsimp; omega
    have htr := (transposeMatching_spec hm ⟨(m a).1 - 1, by have := (m a).2; omega⟩).1 a hma
    congr 1
    ext; dsimp only; rw [htr]; rfl

/-- **Key Equivariance Lemma:** For any valid matching code `c`,
`monoOfCode (actMatrix g tr S) c = monoOfCode S (actCode g tr c)`. -/
theorem monoOfCode_actMatrix (S : Matrix (Fin 5) (Fin 5) ℂ)
    (g : Equiv.Perm (Fin 5)) (tr : Bool) {c : Nat}
    (hc : IsValidMatching (matchingOfCode c)) :
    monoOfCode (actMatrix g tr S) c = monoOfCode S (actCode g tr c) := by
  unfold monoOfCode actCode
  rw [matchingOfCode_codeOfMatching]
  cases tr
  · exact matchingMono_perm S g (matchingOfCode c)
  · simp only [actMatrix, ↓reduceIte, actMatching]
    rw [matchingMono_transpose (S.submatrix g g) hc, matchingMono_perm]

/-- `(G₀ × {id, T})`-summed matching monomial. -/
noncomputable def avgMono (G₀ : Subgroup (Equiv.Perm (Fin 5))) (S : Matrix (Fin 5) (Fin 5) ℂ) (c : Nat) : ℂ :=
  ∑ g : G₀, ∑ tr : Bool, monoOfCode (actMatrix g.1 tr S) c

/-- **Orbit Invariance of `avgMono`:** If `actCode g₀.1 tr₀ c = c'` for some `g₀ ∈ G₀`, `tr₀ : Bool`
and valid matching `c`, then `avgMono G₀ S c = avgMono G₀ S c'`. -/
theorem avgMono_eq_of_actCode (G₀ : Subgroup (Equiv.Perm (Fin 5)))
    (S : Matrix (Fin 5) (Fin 5) ℂ) {c c' : Nat}
    (hc : IsValidMatching (matchingOfCode c))
    (g₀ : G₀) (tr₀ : Bool) (hact : actCode g₀.1 tr₀ c = c') :
    avgMono G₀ S c = avgMono G₀ S c' := by
  rw [← hact]
  unfold avgMono
  have hstep : ∀ (g : G₀) (tr : Bool),
      monoOfCode (actMatrix g.1 tr S) (actCode g₀.1 tr₀ c) =
      monoOfCode (actMatrix (g * g₀).1 (xor tr₀ tr) S) c := fun g tr => by
    rw [← monoOfCode_actMatrix (actMatrix g.1 tr S) g₀.1 tr₀ hc, actMatrix_comp]
    rfl
  simp_rw [hstep]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g₀) _ _ fun g => ?_
  let eBool : Bool ≃ Bool :=
    { toFun := fun tr => xor tr₀ tr
      invFun := fun tr => xor tr₀ tr
      left_inv := by cases tr₀ <;> intro tr <;> cases tr <;> rfl
      right_inv := by cases tr₀ <;> intro tr <;> cases tr <;> rfl }
  exact Fintype.sum_equiv eBool _ _ fun _ => rfl

lemma avgMono_transpose (G₀ : Subgroup (Equiv.Perm (Fin 5)))
    (S : Matrix (Fin 5) (Fin 5) ℂ) {c : Nat}
    (hc : IsValidMatching (matchingOfCode c)) :
    avgMono G₀ S (actCode 1 true c) = avgMono G₀ S c :=
  (avgMono_eq_of_actCode G₀ S hc 1 true rfl).symm

/-! ## 3. Lemma 8.1: Dense Schur-Complement Reduction & `K_{5,5}` Matching Expansion -/

/-- The `6 × 6` matrix `J_6 + (0 ⊕ S)` built from a `5 × 5` matrix `S`. -/
def j6PlusSchur (S : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    Fin.cases 1 (fun a => Fin.cases 1 (fun b => 1 + S a b) j) i

@[simp] lemma j6PlusSchur_zero_left (S : Matrix (Fin 5) (Fin 5) ℂ) (j : Fin 6) :
    j6PlusSchur S 0 j = 1 := rfl
@[simp] lemma j6PlusSchur_zero_right (S : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 6) :
    j6PlusSchur S i 0 = 1 := by refine Fin.cases rfl (fun _ => rfl) i
@[simp] lemma j6PlusSchur_succ_succ (S : Matrix (Fin 5) (Fin 5) ℂ) (a b : Fin 5) :
    j6PlusSchur S a.succ b.succ = 1 + S a b := rfl

lemma j6PlusSchur_actMatrix (S : Matrix (Fin 5) (Fin 5) ℂ)
    (g : Equiv.Perm (Fin 5)) (tr : Bool) :
    j6PlusSchur (actMatrix g tr S) =
      if tr then ((j6PlusSchur S).submatrix (liftPerm0 g) (liftPerm0 g))ᵀ
      else (j6PlusSchur S).submatrix (liftPerm0 g) (liftPerm0 g) := by
  cases tr
  · ext i j
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) j) i <;>
      simp [actMatrix, liftPerm0]
  · ext i j
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) j) i <;>
      simp [actMatrix, liftPerm0]

/-- Mask validity: every set bit `a` in `mask : Fin 32` must have `σ a.succ ≠ 0`. -/
def permMaskValid (σ : Equiv.Perm (Fin 6)) (mask : Fin 32) : Bool :=
  (List.finRange 5).all fun a =>
    !((mask.1 / 2 ^ a.1) % 2 == 1) || (σ a.succ != 0)

/-- Base-6 matching code of the subset of edges `{(a, (σ a.succ) - 1) | a ∈ mask}`. -/
def permMaskCode (σ : Equiv.Perm (Fin 6)) (mask : Fin 32) : Nat :=
  (if (mask.1 / 1) % 2 = 1 then (σ 1).1 else 0) +
  6 * (if (mask.1 / 2) % 2 = 1 then (σ 2).1 else 0) +
  36 * (if (mask.1 / 4) % 2 = 1 then (σ 3).1 else 0) +
  216 * (if (mask.1 / 8) % 2 = 1 then (σ 4).1 else 0) +
  1296 * (if (mask.1 / 16) % 2 = 1 then (σ 5).1 else 0)

private lemma permMaskCode_eq_codeOfMatching (σ : Equiv.Perm (Fin 6)) (mask : Fin 32) :
    permMaskCode σ mask =
      codeOfMatching (fun i : Fin 5 => if (mask.1 / 2 ^ i.1) % 2 = 1 then σ i.succ else 0) := by
  unfold permMaskCode codeOfMatching
  have h0 : ((if (mask.1 / 2 ^ (0 : Fin 5).1) % 2 = 1 then σ (0 : Fin 5).succ else 0) : Fin 6).1 =
      if (mask.1 / 1) % 2 = 1 then (σ 1).1 else 0 := by
    change ((if (mask.1 / 1) % 2 = 1 then σ 1 else 0) : Fin 6).1 = _; split_ifs <;> rfl
  have h1 : ((if (mask.1 / 2 ^ (1 : Fin 5).1) % 2 = 1 then σ (1 : Fin 5).succ else 0) : Fin 6).1 =
      if (mask.1 / 2) % 2 = 1 then (σ 2).1 else 0 := by
    change ((if (mask.1 / 2) % 2 = 1 then σ 2 else 0) : Fin 6).1 = _; split_ifs <;> rfl
  have h2 : ((if (mask.1 / 2 ^ (2 : Fin 5).1) % 2 = 1 then σ (2 : Fin 5).succ else 0) : Fin 6).1 =
      if (mask.1 / 4) % 2 = 1 then (σ 3).1 else 0 := by
    change ((if (mask.1 / 4) % 2 = 1 then σ 3 else 0) : Fin 6).1 = _; split_ifs <;> rfl
  have h3 : ((if (mask.1 / 2 ^ (3 : Fin 5).1) % 2 = 1 then σ (3 : Fin 5).succ else 0) : Fin 6).1 =
      if (mask.1 / 8) % 2 = 1 then (σ 4).1 else 0 := by
    change ((if (mask.1 / 8) % 2 = 1 then σ 4 else 0) : Fin 6).1 = _; split_ifs <;> rfl
  have h4 : ((if (mask.1 / 2 ^ (4 : Fin 5).1) % 2 = 1 then σ (4 : Fin 5).succ else 0) : Fin 6).1 =
      if (mask.1 / 16) % 2 = 1 then (σ 5).1 else 0 := by
    change ((if (mask.1 / 16) % 2 = 1 then σ 5 else 0) : Fin 6).1 = _; split_ifs <;> rfl
  dsimp only
  rw [h0, h1, h2, h3, h4]

lemma matchingOfCode_permMaskCode (σ : Equiv.Perm (Fin 6)) (mask : Fin 32) (a : Fin 5) :
    matchingOfCode (permMaskCode σ mask) a =
      if (mask.1 / 2 ^ a.1) % 2 = 1 then σ a.succ else 0 := by
  rw [permMaskCode_eq_codeOfMatching, matchingOfCode_codeOfMatching]

lemma permMaskCode_isValid (σ : Equiv.Perm (Fin 6)) (mask : Fin 32) :
    IsValidMatching (matchingOfCode (permMaskCode σ mask)) := by
  intro a₁ a₂ hne heq
  rw [matchingOfCode_permMaskCode] at hne
  rw [matchingOfCode_permMaskCode, matchingOfCode_permMaskCode] at heq
  split_ifs at hne heq with h1 h2
  · exact Fin.succ_injective 5 (σ.injective heq)
  · exact absurd heq hne
  · exact absurd rfl hne
  · exact absurd rfl hne

lemma permMaskCode_lt (σ : Equiv.Perm (Fin 6)) (mask : Fin 32) :
    permMaskCode σ mask < 7776 := by
  rw [permMaskCode_eq_codeOfMatching]
  exact codeOfMatching_lt _

/-- Exact expansion of `permProd (j6PlusSchur S) σ` into valid `K_{5,5}` matchings. -/
theorem permProd_j6PlusSchur_eq (S : Matrix (Fin 5) (Fin 5) ℂ) (σ : Equiv.Perm (Fin 6)) :
    permProd (j6PlusSchur S) σ =
      ∑ mask : Fin 32, if permMaskValid σ mask then monoOfCode S (permMaskCode σ mask) else 0 := by
  unfold permProd
  rw [Fin.prod_univ_succ, j6PlusSchur_zero_left, one_mul]
  let f : Fin 5 → ℂ := fun a =>
    if h : (σ a.succ).1 = 0 then 0 else S a ⟨(σ a.succ).1 - 1, by have := (σ a.succ).2; omega⟩
  have hfac : ∀ a : Fin 5, j6PlusSchur S a.succ (σ a.succ) = 1 + f a := fun a => by
    have haux : ∀ x : Fin 6, j6PlusSchur S a.succ x =
        1 + if h : x.1 = 0 then 0 else S a ⟨x.1 - 1, by have := x.2; omega⟩ := fun x =>
      Fin.cases (by simp) (fun b => by simp) x
    exact haux (σ a.succ)
  simp_rw [hfac, Finset.prod_one_add, Finset.powerset_univ]
  -- Biject `T : Finset (Fin 5)` with `mask : Fin 32` via bitmask encoding
  let eMask : Finset (Fin 5) ≃ Fin 32 :=
    { toFun := fun T =>
        ⟨∑ a ∈ T, 2 ^ a.1, by
          have hle : ∑ a ∈ T, 2 ^ a.1 ≤ ∑ a : Fin 5, 2 ^ a.1 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
          have htot : ∑ a : Fin 5, 2 ^ a.1 = 31 := by decide
          omega⟩
      invFun := fun mask => Finset.univ.filter (fun a : Fin 5 => (mask.1 / 2 ^ a.1) % 2 = 1)
      left_inv := fun T => by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum : ∑ i ∈ T, 2 ^ i.1 =
            (if (0 : Fin 5) ∈ T then 1 else 0) +
            2 * (if (1 : Fin 5) ∈ T then 1 else 0) +
            4 * (if (2 : Fin 5) ∈ T then 1 else 0) +
            8 * (if (3 : Fin 5) ∈ T then 1 else 0) +
            16 * (if (4 : Fin 5) ∈ T then 1 else 0) := by
          have hite : ∑ i ∈ T, 2 ^ i.1 = ∑ i ∈ Finset.univ, if i ∈ T then 2 ^ i.1 else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [hite, Fin.sum_univ_five]
          simp
        rw [hsum]
        fin_cases a <;>
          by_cases h0 : (0 : Fin 5) ∈ T <;>
          by_cases h1 : (1 : Fin 5) ∈ T <;>
          by_cases h2 : (2 : Fin 5) ∈ T <;>
          by_cases h3 : (3 : Fin 5) ∈ T <;>
          by_cases h4 : (4 : Fin 5) ∈ T <;>
          simp [h0, h1, h2, h3, h4]
      right_inv := fun mask => by
        apply Fin.ext
        dsimp only
        rw [Finset.sum_filter, Fin.sum_univ_five]
        have hm := mask.2
        revert hm; generalize mask.1 = n; intro hn
        interval_cases n <;> decide }
  refine Fintype.sum_equiv eMask _ _ fun T => ?_
  have hmem_iff : ∀ a : Fin 5, ((eMask T).1 / 2 ^ a.1) % 2 = 1 ↔ a ∈ T := fun a => by
    have hinv : eMask.symm (eMask T) = T := eMask.left_inv T
    have := Finset.ext_iff.mp hinv a
    simpa [eMask] using this
  by_cases hval : permMaskValid σ (eMask T) = true
  · rw [if_pos hval]
    have hne : ∀ a ∈ T, (σ a.succ).1 ≠ 0 := fun a ha => by
      have hall := List.all_eq_true.mp hval a (List.mem_finRange a)
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne] at hall
      rcases hall with hbit | hσ
      · exact absurd ((hmem_iff a).mpr ha) hbit
      · exact fun h0 => hσ (Fin.ext h0)
    unfold monoOfCode matchingMono
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin 5 => a ∈ T)]
    have hfilt1 : Finset.univ.filter (fun a : Fin 5 => a ∈ T) = T := by ext x; simp
    have h1 : ∏ a ∈ Finset.univ.filter (fun a : Fin 5 => a ∉ T),
        (if h : (matchingOfCode (permMaskCode σ (eMask T)) a).1 = 0 then (1 : ℂ)
         else S a ⟨(matchingOfCode (permMaskCode σ (eMask T)) a).1 - 1,
           by have := (matchingOfCode (permMaskCode σ (eMask T)) a).2; omega⟩) = 1 :=
      Finset.prod_eq_one fun a ha => by
        have hnot : a ∉ T := (Finset.mem_filter.mp ha).2
        have hbit : ¬ (((eMask T).1 / 2 ^ a.1) % 2 = 1) := fun h => hnot ((hmem_iff a).mp h)
        have hval0 : (matchingOfCode (permMaskCode σ (eMask T)) a).1 = 0 := by
          rw [matchingOfCode_permMaskCode, if_neg hbit]; rfl
        simp only [dif_pos hval0]
    rw [hfilt1, h1, mul_one]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hbit : ((eMask T).1 / 2 ^ a.1) % 2 = 1 := (hmem_iff a).mpr ha
    have hσne := hne a ha
    simp only [matchingOfCode_permMaskCode, if_pos hbit, dif_neg hσne, f]
  · rw [if_neg hval]
    have hnot : ∃ a ∈ T, (σ a.succ).1 = 0 := by
      by_contra hall
      push Not at hall
      apply hval
      rw [permMaskValid, List.all_eq_true]
      intro a _
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne]
      by_cases hbit : ((eMask T).1 / 2 ^ a.1) % 2 = 1
      · right
        have ha : a ∈ T := (hmem_iff a).mp hbit
        exact fun h0 => hall a ha (congr_arg Fin.val h0)
      · left; exact hbit
    rcases hnot with ⟨a, ha, h0⟩
    exact Finset.prod_eq_zero ha (by simp only [f, dif_pos h0])

/-- **Lemma 8.1 (Schur-Complement Reduction + Continuity Closure):**
If `0 ≤ (∑ σ, c_perm σ * permProd (j6PlusSchur S) σ).re` holds for every `5 × 5` Hermitian PSD
matrix `S`, then `0 ≤ (∑ σ, c_perm σ * permProd A σ).re` holds for EVERY `6 × 6` Hermitian PSD
matrix `A`. -/
theorem schur_complement_reduction (c_perm : Equiv.Perm (Fin 6) → ℂ)
    (hS : ∀ {S : Matrix (Fin 5) (Fin 5) ℂ}, S.PosSemidef →
      0 ≤ (∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur S) σ).re)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd A σ).re := by
  -- Step 1: Prove for any PSD `B` with `(B 0 0).re > 0` and `∀ i, B i 0 ≠ 0`
  have hdense : ∀ {B : Matrix (Fin 6) (Fin 6) ℂ}, B.PosSemidef →
      0 < (B 0 0).re → (∀ i : Fin 6, B i 0 ≠ 0) →
      0 ≤ (∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd B σ).re := by
    intro B hB hB00 hcol0
    let sq0 : ℝ := Real.sqrt (B 0 0).re
    have hsq0_pos : 0 < sq0 := Real.sqrt_pos.mpr hB00
    have hsq0_ne : (sq0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsq0_pos)
    let v : Fin 6 → ℂ := fun i => B i 0 / (sq0 : ℂ)
    have hv_ne : ∀ i : Fin 6, v i ≠ 0 := fun i => div_ne_zero (hcol0 i) hsq0_ne
    have hv0 : v 0 = (sq0 : ℂ) := by
      have him0 : (B 0 0).im = 0 := psd_diag_im_eq_zero hB 0
      have hB00_eq : B 0 0 = ((B 0 0).re : ℂ) := Complex.ext rfl (by simp [him0])
      dsimp only [v]
      rw [hB00_eq]
      have hsq : sq0 * sq0 = (B 0 0).re := Real.mul_self_sqrt (le_of_lt hB00)
      rw [← hsq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hsq0_ne]
    have hvi0 : ∀ i : Fin 6, v i * star (v 0) = B i 0 := fun i => by
      rw [hv0]
      simp only [Complex.star_def, Complex.conj_ofReal, v]
      exact div_mul_cancel₀ _ hsq0_ne
    have hv0j : ∀ j : Fin 6, v 0 * star (v j) = B 0 j := fun j => by
      have h1 := congr_arg star (hvi0 j)
      rw [star_mul', star_star] at h1
      rw [← hB.isHermitian.apply 0 j]
      simpa [mul_comm] using h1
    -- Raw 5×5 Schur complement `S_raw a b = B a.succ b.succ - v a.succ * star (v b.succ)`
    let S_raw : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of fun a b => B a.succ b.succ - v a.succ * star (v b.succ)
    have hS_raw_herm : S_raw.IsHermitian := by
      ext a b
      simp only [S_raw, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul', star_star]
      rw [hB.isHermitian.apply a.succ b.succ, mul_comm (v a.succ) (star (v b.succ))]
    have hS_raw_psd : S_raw.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_raw_herm fun w => ?_
      let β : ℂ := ∑ b : Fin 5, star (v b.succ) * w b
      let α : ℂ := -β / (sq0 : ℂ)
      let x : Fin 6 → ℂ := Fin.cons α w
      have hquad : star x ⬝ᵥ B *ᵥ x = star w ⬝ᵥ S_raw *ᵥ w := by
        have hlhs_exp : star x ⬝ᵥ B *ᵥ x =
            star α * (B 0 0 * α + ∑ b : Fin 5, B 0 b.succ * w b) +
            ∑ a : Fin 5, star (w a) * (B a.succ 0 * α + ∑ b : Fin 5, B a.succ b.succ * w b) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [Fin.sum_univ_succ]
          simp only [x, Fin.cons_zero, Fin.cons_succ]
          congr 1
        have hrhs_exp : star w ⬝ᵥ S_raw *ᵥ w =
            ∑ a : Fin 5, star (w a) * ∑ b : Fin 5, (B a.succ b.succ - v a.succ * star (v b.succ)) * w b := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, S_raw, Matrix.of_apply]
        have h1 :
            star α * (B 0 0 * α + ∑ b : Fin 5, B 0 b.succ * w b) +
            ∑ a : Fin 5, star (w a) * (B a.succ 0 * α + ∑ b : Fin 5, B a.succ b.succ * w b) =
            star α * (B 0 0 * α + (sq0 : ℂ) * β) +
            star β * ((sq0 : ℂ) * α) +
            ∑ a : Fin 5, star (w a) * ∑ b : Fin 5, B a.succ b.succ * w b := by
          have hB0b : ∑ b : Fin 5, B 0 b.succ * w b = (sq0 : ℂ) * β := by
            simp only [β, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← hv0j b.succ, hv0, mul_assoc]
          have hBa0 : ∑ a : Fin 5, star (w a) * (B a.succ 0 * α) = star β * ((sq0 : ℂ) * α) := by
            simp only [β, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← hvi0 a.succ, hv0, star_mul', star_star]
            simp only [Complex.star_def, Complex.conj_ofReal]
            ring
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hB0b, hBa0]
          ring
        have hB00_sq : B 0 0 = (sq0 : ℂ) * (sq0 : ℂ) := by
          have := hvi0 0; rw [hv0] at this; simpa using this.symm
        have hcancel : (sq0 : ℂ) * α + β = 0 := by
          dsimp only [α]; field_simp [hsq0_ne]; ring
        have hquad0 : star α * (B 0 0 * α + (sq0 : ℂ) * β) + star β * ((sq0 : ℂ) * α) =
            -(star β * β) := by
          rw [hB00_sq]
          have hfac : (sq0 : ℂ) * (sq0 : ℂ) * α + (sq0 : ℂ) * β = (sq0 : ℂ) * ((sq0 : ℂ) * α + β) := by ring
          rw [hfac, hcancel, mul_zero, mul_zero, zero_add]
          have h2 : (sq0 : ℂ) * α = -β := by linear_combination hcancel
          rw [h2]; ring
        have hrhs :
            ∑ a : Fin 5, star (w a) * ∑ b : Fin 5, (B a.succ b.succ - v a.succ * star (v b.succ)) * w b =
            (∑ a : Fin 5, star (w a) * ∑ b : Fin 5, B a.succ b.succ * w b) - star β * β := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
          congr 1
          simp only [β, star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [star_mul', star_star]; ring
        rw [hlhs_exp, hrhs_exp, h1, hquad0, hrhs]; ring
      rw [← hquad]
      exact hB.dotProduct_mulVec_nonneg x
    -- Rescaled 5×5 Schur complement `S_tilde = D_invᴴ * S_raw * D_inv`
    let D_inv : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun a => (star (v a.succ))⁻¹
    let S_tilde : Matrix (Fin 5) (Fin 5) ℂ := D_invᴴ * S_raw * D_inv
    have hS_tilde_psd : S_tilde.PosSemidef := hS_raw_psd.conjTranspose_mul_mul_same D_inv
    have hS_tilde_entry : ∀ a b : Fin 5,
        v a.succ * (1 + S_tilde a b) * star (v b.succ) = B a.succ b.succ := fun a b => by
      have hD_conj : D_invᴴ = Matrix.diagonal fun k => (v k.succ)⁻¹ := by
        ext i j
        by_cases h : i = j
        · subst h; simp [D_inv]
        · simp [D_inv, Matrix.conjTranspose_apply, h, Ne.symm h]
      have hSt : S_tilde a b = (v a.succ)⁻¹ * S_raw a b * (star (v b.succ))⁻¹ := by
        simp [S_tilde, D_inv, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hSt]
      have hva : v a.succ ≠ 0 := hv_ne a.succ
      have hvb : star (v b.succ) ≠ 0 := star_ne_zero.mpr (hv_ne b.succ)
      dsimp only [S_raw, Matrix.of_apply]
      field_simp [hva, hvb]
      ring
    have hB_factor : ∀ i j : Fin 6, B i j = v i * j6PlusSchur S_tilde i j * star (v j) := fun i j => by
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) j) i
      · refine Fin.cases ?_ (fun b => ?_) j
        · rw [j6PlusSchur_zero_left, mul_one, hvi0 0]
        · rw [j6PlusSchur_zero_left, mul_one, hv0j b.succ]
      · rw [j6PlusSchur_zero_right, mul_one, hvi0 a.succ]
      · rw [j6PlusSchur_succ_succ, hS_tilde_entry a b]
    let sc : ℝ := ∏ i : Fin 6, Complex.normSq (v i)
    have hsc_pos : 0 < sc := Finset.prod_pos fun i _ => Complex.normSq_pos.mpr (hv_ne i)
    have hpp : ∀ σ : Equiv.Perm (Fin 6),
        permProd B σ = (sc : ℂ) * permProd (j6PlusSchur S_tilde) σ := fun σ => by
      unfold permProd
      have hσp : ∏ i : Fin 6, star (v (σ i)) = ∏ i : Fin 6, star (v i) :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      calc
        ∏ i : Fin 6, B i (σ i)
            = (∏ i : Fin 6, v i) * (∏ i : Fin 6, star (v (σ i))) *
                ∏ i : Fin 6, j6PlusSchur S_tilde i (σ i) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => by rw [hB_factor]; ring
        _ = (∏ i : Fin 6, v i) * (∏ i : Fin 6, star (v i)) *
                ∏ i : Fin 6, j6PlusSchur S_tilde i (σ i) := by
              rw [hσp]
        _ = (sc : ℂ) * ∏ i : Fin 6, j6PlusSchur S_tilde i (σ i) := by
              congr 1
              rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
              refine Finset.prod_congr rfl fun i _ => ?_
              apply Complex.ext
              · simp [Complex.mul_re, Complex.normSq_apply]
              · simp [Complex.mul_im]; ring
    have hsum_eq :
        ∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd B σ =
        (sc : ℂ) * ∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur S_tilde) σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by rw [hpp σ]; ring
    rw [hsum_eq, Complex.re_ofReal_mul]
    exact mul_nonneg (le_of_lt hsc_pos) (hS hS_tilde_psd)
  -- Step 2: Perturbation `A_t t = A + t I_6 + t J_6` for `t → 0⁺`
  let J6 : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun _ _ => (1 : ℂ)
  have hJ6_psd : J6.PosSemidef := by
    let U : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i _ => if i = 0 then 1 else 0
    have hU : J6 = Uᴴ * U := by
      ext i j
      simp [J6, U, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hU]
    exact Matrix.posSemidef_conjTranspose_mul_self U
  let A_t : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun t =>
    A + (t : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) + (t : ℂ) • J6
  have hAt_psd : ∀ t : ℝ, 0 < t → (A_t t).PosSemidef := fun t ht => by
    have ht_nn : (0 : ℝ) ≤ t := le_of_lt ht
    have hI_psd : ((t : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).PosSemidef := by
      let U : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal fun _ => (Real.sqrt t : ℂ)
      have hU : (t : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) = Uᴴ * U := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            norm_cast; exact (Real.mul_self_sqrt ht_nn).symm
          · intro b _ hbi; simp [hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        · simp only [if_neg hij]
          refine (Finset.sum_eq_zero fun b _ => ?_).symm
          by_cases hbi : b = i
          · subst hbi; simp [hij]
          · simp [hbi]
      rw [hU]
      exact Matrix.posSemidef_conjTranspose_mul_self U
    have hJ_psd : ((t : ℂ) • J6).PosSemidef := by
      let U : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i _ => if i = 0 then (Real.sqrt t : ℂ) else 0
      have hU : (t : ℂ) • J6 = Uᴴ * U := by
        ext i j
        simp only [Matrix.smul_apply, J6, Matrix.of_apply, smul_eq_mul, mul_one,
          Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fin.sum_univ_six,
          ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, Complex.star_def,
          Complex.conj_ofReal]
        norm_cast; exact (Real.mul_self_sqrt ht_nn).symm
      rw [hU]
      exact Matrix.posSemidef_conjTranspose_mul_self U
    exact (hA.add hI_psd).add hJ_psd
  -- Choose `ε₀ > 0` avoiding the at most 5 real roots `t = -(A i 0).re`
  have hroot_avoid : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t : ℝ, 0 < t → t < ε₀ →
      ∀ i : Fin 6, A_t t i 0 ≠ 0 := by
    let bound : Fin 6 → ℝ := fun i => if 0 < -(A i 0).re then -(A i 0).re else 1
    have hbound_pos : ∀ i : Fin 6, 0 < bound i := fun i => by
      dsimp only [bound]; split_ifs with h <;> linarith
    let ε₀ : ℝ := min (min (bound 0) (bound 1))
      (min (min (bound 2) (bound 3)) (min (bound 4) (bound 5)))
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]
      exact lt_min (lt_min (hbound_pos 0) (hbound_pos 1))
        (lt_min (lt_min (hbound_pos 2) (hbound_pos 3)) (lt_min (hbound_pos 4) (hbound_pos 5)))
    refine ⟨ε₀, hε₀_pos, fun t ht hlt i heq => ?_⟩
    have hle_i : ε₀ ≤ bound i := by
      dsimp only [ε₀]
      fin_cases i
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hre_eq := congr_arg Complex.re heq
    have hAt_re : (A_t t i 0).re = (A i 0).re + (if i = 0 then t else 0) + t := by
      simp only [A_t, J6, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
      split_ifs <;> simp
    rw [hAt_re] at hre_eq
    by_cases hi0 : i = 0
    · subst hi0
      have hA00_nn := psd_diag_re_nonneg hA 0
      simp only [↓reduceIte, Complex.zero_re] at hre_eq
      linarith
    · simp only [if_neg hi0, add_zero, Complex.zero_re] at hre_eq
      have ht_eq : t = -(A i 0).re := by linarith
      have hpos_neg : 0 < -(A i 0).re := by linarith
      have hbi : bound i = -(A i 0).re := if_pos hpos_neg
      linarith
  rcases hroot_avoid with ⟨ε₀, hε₀_pos, havoid⟩
  let f : ℝ → ℝ := fun t => (∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (A_t t) σ).re
  have hf_cont : Continuous f := by
    have hentry : ∀ i j : Fin 6, Continuous (fun t : ℝ => A_t t i j) := fun i j => by
      dsimp only [A_t, J6]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      fun_prop
    have hpp : ∀ σ : Equiv.Perm (Fin 6), Continuous (fun t : ℝ => permProd (A_t t) σ) := fun σ =>
      continuous_finsetProd _ fun i _ => hentry i (σ i)
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (hpp σ))
  have hf_pos : ∀ t : ℝ, 0 < t → t < ε₀ → 0 ≤ f t := fun t ht hlt => by
    refine hdense (hAt_psd t ht) ?_ (havoid t ht hlt)
    have hA00_nn := psd_diag_re_nonneg hA 0
    have hre : (A_t t 0 0).re = (A 0 0).re + t + t := by
      simp [A_t, J6]
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => ε₀ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul ε₀
  have hf0 : 0 ≤ f 0 :=
    ge_of_tendsto (hf_cont.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun n => hf_pos _ (by positivity) (by
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_lt_self hε₀_pos hn))
  have hA0 : A_t 0 = A := by ext i j; simp [A_t, J6]
  simpa [f, hA0] using hf0

/-- Averaging the target polynomial over `G₀ × {id, T}` multiplies it by `2 * |G₀|` whenever
`c_perm` is invariant under `liftPerm0 G₀`-conjugation and permutation inversion. -/
theorem target_avg_eq_card_mul (G₀ : Subgroup (Equiv.Perm (Fin 5)))
    (c_perm : Equiv.Perm (Fin 6) → ℂ)
    (hconj : ∀ (g : G₀) (σ : Equiv.Perm (Fin 6)),
      c_perm (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) = c_perm σ)
    (hinv : ∀ σ : Equiv.Perm (Fin 6), c_perm σ⁻¹ = c_perm σ)
    (S : Matrix (Fin 5) (Fin 5) ℂ) :
    ((2 * Fintype.card G₀ : ℕ) : ℂ) *
      (∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur S) σ) =
    ∑ σ : Equiv.Perm (Fin 6), ∑ mask : Fin 32,
      if permMaskValid σ mask then c_perm σ * avgMono G₀ S (permMaskCode σ mask) else 0 := by
  have hgt_eq : ∀ (g : G₀) (tr : Bool),
      ∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur (actMatrix g.1 tr S)) σ =
      ∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur S) σ := fun g tr => by
    rw [j6PlusSchur_actMatrix]
    cases tr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp_rw [permProd_submatrix]
      let e : Equiv.Perm (Fin 6) ≃ Equiv.Perm (Fin 6) := (MulAut.conj (liftPerm0 g.1)).toEquiv
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      change c_perm σ * permProd (j6PlusSchur S) (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) =
        c_perm (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) *
          permProd (j6PlusSchur S) (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹)
      rw [hconj g σ]
    · simp only [↓reduceIte]
      simp_rw [permProd_transpose, permProd_submatrix]
      have h1 :
          ∑ σ : Equiv.Perm (Fin 6),
            c_perm σ * permProd (j6PlusSchur S) (liftPerm0 g.1 * σ⁻¹ * (liftPerm0 g.1)⁻¹) =
          ∑ σ : Equiv.Perm (Fin 6),
            c_perm σ * permProd (j6PlusSchur S) (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) := by
        refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 6))) _ _ fun σ => ?_
        simp only [Equiv.inv_apply, hinv σ]
      rw [h1]
      let e : Equiv.Perm (Fin 6) ≃ Equiv.Perm (Fin 6) := (MulAut.conj (liftPerm0 g.1)).toEquiv
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      change c_perm σ * permProd (j6PlusSchur S) (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) =
        c_perm (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) *
          permProd (j6PlusSchur S) (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹)
      rw [hconj g σ]
  calc
    ((2 * Fintype.card G₀ : ℕ) : ℂ) *
        (∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur S) σ)
        = ∑ _g : G₀, ∑ _tr : Bool,
            ∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur S) σ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
    _ = ∑ g : G₀, ∑ tr : Bool,
          ∑ σ : Equiv.Perm (Fin 6), c_perm σ * permProd (j6PlusSchur (actMatrix g.1 tr S)) σ := by
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun tr _ => (hgt_eq g tr).symm
    _ = ∑ g : G₀, ∑ tr : Bool, ∑ σ : Equiv.Perm (Fin 6), ∑ mask : Fin 32,
          if permMaskValid σ mask then c_perm σ * monoOfCode (actMatrix g.1 tr S) (permMaskCode σ mask)
          else 0 := by
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun tr _ =>
            Finset.sum_congr rfl fun σ _ => ?_
          rw [permProd_j6PlusSchur_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun mask _ => by split_ifs <;> simp
    _ = ∑ σ : Equiv.Perm (Fin 6), ∑ mask : Fin 32,
          if permMaskValid σ mask then c_perm σ * avgMono G₀ S (permMaskCode σ mask) else 0 := by
          have h1 : ∀ σ : Equiv.Perm (Fin 6),
              ∑ g : G₀, ∑ tr : Bool, ∑ mask : Fin 32,
                (if permMaskValid σ mask then
                  c_perm σ * monoOfCode (actMatrix g.1 tr S) (permMaskCode σ mask) else 0) =
              ∑ mask : Fin 32,
                if permMaskValid σ mask then c_perm σ * avgMono G₀ S (permMaskCode σ mask) else 0 := by
            intro σ
            trans ∑ g : G₀, ∑ mask : Fin 32, ∑ tr : Bool,
              (if permMaskValid σ mask then
                c_perm σ * monoOfCode (actMatrix g.1 tr S) (permMaskCode σ mask) else 0)
            · refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun mask _ => ?_
              by_cases hv : permMaskValid σ mask = true
              · simp only [if_pos hv, avgMono, Finset.mul_sum]
              · simp only [if_neg hv, Finset.sum_const_zero]
          trans ∑ g : G₀, ∑ σ : Equiv.Perm (Fin 6), ∑ tr : Bool, ∑ mask : Fin 32,
            (if permMaskValid σ mask then
              c_perm σ * monoOfCode (actMatrix g.1 tr S) (permMaskCode σ mask) else 0)
          · refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ => h1 σ

/-! ## 4. Lemma 8.2: Multilinear Mixed-Degree WB-Schur Rank-1 Vector-Norm SOS Positivity -/

/-- A sparse rank-1 WB-Schur basis entry `(c, pairs, P, Q)`. -/
structure Entry5 where
  c : ℤ
  pairs : List (Fin 5 × Fin 5)
  P : List (Fin 5)
  Q : List (Fin 5)
  deriving DecidableEq

/-- Decidable `List.Nodup` check on `List (Fin 5)`. -/
def nodupFin5 : List (Fin 5) → Bool
  | [] => true
  | x :: xs => !(x ∈ xs) && nodupFin5 xs

lemma nodup_of_nodupFin5 : ∀ {l : List (Fin 5)}, nodupFin5 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupFin5, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_nodupFin5 h.2⟩

/-- Lemma 8.2 admissibility check for an entry `e` in sector `(J, p, q)`. -/
def Entry5.admissible (J : Fin 5 → Bool) (p q : ℕ) (e : Entry5) : Bool :=
  (e.P.length == p) &&
  (e.Q.length == q) &&
  nodupFin5 e.P &&
  nodupFin5 e.Q &&
  e.P.all (fun x => !J x) &&
  e.Q.all (fun x => J x) &&
  nodupFin5 (e.pairs.map Prod.fst) &&
  nodupFin5 (e.pairs.map Prod.snd) &&
  e.pairs.all (fun pr => J pr.1 && !(pr.1 ∈ e.Q) && !J pr.2 && !(pr.2 ∈ e.P))

/-- Edge list `M(a, b)` of two entries `a, b` in the same sector `(J, p, q)`. -/
def pairEdges (a b : Entry5) : List (Fin 5 × Fin 5) :=
  a.pairs.map (fun pr => (pr.2, pr.1)) ++ b.pairs ++ a.P.zip b.P ++ b.Q.zip a.Q

/-- Base-6 code of a list of edges with distinct first coordinates. -/
def edgesCode (es : List (Fin 5 × Fin 5)) : Nat :=
  es.foldl (fun acc pr => acc + (pr.2.1 + 1) * pow6 pr.1) 0

/-- Zero-allocation base-6 code of `pairEdges a b`. -/
def entryRevPairsCode (a : Entry5) : Nat :=
  a.pairs.foldl (fun acc pr => acc + (pr.1.1 + 1) * pow6 pr.2) 0

def entryFwdPairsCode (b : Entry5) : Nat :=
  b.pairs.foldl (fun acc pr => acc + (pr.2.1 + 1) * pow6 pr.1) 0

def zipCode : List (Fin 5) → List (Fin 5) → Nat
  | x :: xs, y :: ys => (y.1 + 1) * pow6 x + zipCode xs ys
  | _, _ => 0

def fastPairCode (a b : Entry5) : Nat :=
  entryRevPairsCode a + entryFwdPairsCode b + zipCode a.P b.P + zipCode b.Q a.Q

private lemma foldl_add_shift {α : Type*} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private lemma edgesCode_append (l₁ l₂ : List (Fin 5 × Fin 5)) :
    edgesCode (l₁ ++ l₂) = edgesCode l₁ + edgesCode l₂ := by
  unfold edgesCode
  rw [List.foldl_append, foldl_add_shift]

private lemma edgesCode_zip (xs ys : List (Fin 5)) :
    edgesCode (xs.zip ys) = zipCode xs ys := by
  induction xs generalizing ys with
  | nil => simp [edgesCode, zipCode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [edgesCode, zipCode]
    | cons y ys =>
      simp only [List.zip_cons_cons, edgesCode, List.foldl_cons, zero_add, zipCode]
      rw [foldl_add_shift, ← edgesCode, ih]

lemma fastPairCode_eq_edgesCode (a b : Entry5) :
    fastPairCode a b = edgesCode (pairEdges a b) := by
  unfold pairEdges fastPairCode
  rw [edgesCode_append, edgesCode_append, edgesCode_append, edgesCode_zip, edgesCode_zip]
  congr 3
  unfold edgesCode entryRevPairsCode
  rw [List.foldl_map]

/-- Base-6 code of a row-nodup edge list represents the exact matching of those edges. -/
private def matchingOfEdges : List (Fin 5 × Fin 5) → Matching5
  | [] => fun _ => 0
  | (r, c) :: rest => fun a => if a = r then ⟨c.1 + 1, by omega⟩ else matchingOfEdges rest a

private lemma matchingOfEdges_eq_zero_of_not_mem {es : List (Fin 5 × Fin 5)} {a : Fin 5}
    (ha : a ∉ es.map Prod.fst) : matchingOfEdges es a = 0 := by
  induction es with
  | nil => rfl
  | cons pr rest ih =>
    rcases pr with ⟨r, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    simp only [matchingOfEdges, if_neg ha.1]
    exact ih ha.2

private lemma codeOfMatching_matchingOfEdges : ∀ {es : List (Fin 5 × Fin 5)},
    (es.map Prod.fst).Nodup → codeOfMatching (matchingOfEdges es) = edgesCode es
  | [], _ => rfl
  | (r, c) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hzero : matchingOfEdges rest r = 0 := matchingOfEdges_eq_zero_of_not_mem hnd.1
    have hstep : codeOfMatching (matchingOfEdges ((r, c) :: rest)) =
        (c.1 + 1) * pow6 r + codeOfMatching (matchingOfEdges rest) := by
      have hz : (matchingOfEdges rest r).1 = 0 := congr_arg Fin.val hzero
      unfold codeOfMatching
      rcases r with ⟨r, hr⟩
      interval_cases r
      · change (matchingOfEdges rest 0).1 = 0 at hz
        simp [matchingOfEdges, pow6, hz]; omega
      · change (matchingOfEdges rest 1).1 = 0 at hz
        simp [matchingOfEdges, pow6, hz]; omega
      · change (matchingOfEdges rest 2).1 = 0 at hz
        simp [matchingOfEdges, pow6, hz]; omega
      · change (matchingOfEdges rest 3).1 = 0 at hz
        simp [matchingOfEdges, pow6, hz]; omega
      · change (matchingOfEdges rest 4).1 = 0 at hz
        simp [matchingOfEdges, pow6, hz]; omega
    rw [hstep, codeOfMatching_matchingOfEdges hnd.2]
    unfold edgesCode
    simp only [List.foldl_cons, zero_add]
    exact (foldl_add_shift (fun pr : Fin 5 × Fin 5 => (pr.2.1 + 1) * pow6 pr.1) rest ((c.1 + 1) * pow6 r)).symm

private lemma prod_edges_eq_monoOfCode (S : Matrix (Fin 5) (Fin 5) ℂ) :
    ∀ {es : List (Fin 5 × Fin 5)}, (es.map Prod.fst).Nodup →
      (es.map fun pr => S pr.1 pr.2).prod = monoOfCode S (edgesCode es)
  | [], _ => by
    simp [monoOfCode, matchingMono, edgesCode, matchingOfCode]
  | (r, c) :: rest, hnd => by
    rw [← codeOfMatching_matchingOfEdges hnd]
    unfold monoOfCode
    rw [matchingOfCode_codeOfMatching]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hih := prod_edges_eq_monoOfCode S hnd.2
    rw [← codeOfMatching_matchingOfEdges hnd.2] at hih
    unfold monoOfCode at hih
    rw [matchingOfCode_codeOfMatching] at hih
    simp only [List.map_cons, List.prod_cons, hih]
    unfold matchingMono
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hzero : matchingOfEdges rest r = 0 := matchingOfEdges_eq_zero_of_not_mem hnd.1
    have hr1 : (if h : (matchingOfEdges ((r, c) :: rest) r).1 = 0 then (1 : ℂ) else
        S r ⟨(matchingOfEdges ((r, c) :: rest) r).1 - 1,
          by have := (matchingOfEdges ((r, c) :: rest) r).2; omega⟩) = S r c := by
      simp [matchingOfEdges]
    have hr2 : (if h : (matchingOfEdges rest r).1 = 0 then (1 : ℂ) else
        S r ⟨(matchingOfEdges rest r).1 - 1,
          by have := (matchingOfEdges rest r).2; omega⟩) = 1 := by
      simp [hzero]
    rw [hr1, hr2, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ r := (Finset.mem_erase.mp ha).1
    simp [matchingOfEdges, hne]

private lemma isValidMatching_of_edges_nodup {es : List (Fin 5 × Fin 5)}
    (h1 : (es.map Prod.fst).Nodup) (h2 : (es.map Prod.snd).Nodup) :
    IsValidMatching (matchingOfCode (edgesCode es)) := by
  rw [← codeOfMatching_matchingOfEdges h1, matchingOfCode_codeOfMatching]
  have hmem : ∀ {l : List (Fin 5 × Fin 5)} {a : Fin 5},
      matchingOfEdges l a ≠ 0 →
      (a, ⟨(matchingOfEdges l a).1 - 1, by have := (matchingOfEdges l a).2; omega⟩) ∈ l := by
    intro l
    induction l with
    | nil => intro a h; exact absurd rfl h
    | cons pr rest ih =>
      rcases pr with ⟨r, c⟩
      intro a h
      by_cases har : a = r
      · subst har; simp [matchingOfEdges]
      · simp only [matchingOfEdges, if_neg har] at h ⊢
        exact List.mem_cons_of_mem _ (ih h)
  intro a₁ a₂ hne heq
  have hm1 := hmem hne
  have hm2 := hmem (heq ▸ hne)
  have hm2' : (a₂, ⟨(matchingOfEdges es a₁).1 - 1, by have := (matchingOfEdges es a₁).2; omega⟩) ∈ es := by
    convert hm2 using 2; ext; dsimp; rw [heq]
  -- Both `(a₁, c)` and `(a₂, c)` lie in `es`, and `es.map Prod.snd` is Nodup ⇒ `a₁ = a₂`!
  have huniq : ∀ {l : List (Fin 5 × Fin 5)} {r₁ r₂ c : Fin 5},
      (l.map Prod.snd).Nodup → (r₁, c) ∈ l → (r₂, c) ∈ l → r₁ = r₂ := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; cases h
    | cons pr rest ih =>
      rcases pr with ⟨r, c'⟩
      intro r₁ r₂ c hnd h1' h2'
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1' with h1eq | h1rest <;>
        rcases List.mem_cons.mp h2' with h2eq | h2rest
      · exact congr_arg Prod.fst (h1eq.trans h2eq.symm)
      · have hcc : c' = c := (congr_arg Prod.snd h1eq).symm
        subst hcc
        exact absurd (List.mem_map.mpr ⟨(r₂, c'), h2rest, rfl⟩) hnd.1
      · have hcc : c' = c := (congr_arg Prod.snd h2eq).symm
        subst hcc
        exact absurd (List.mem_map.mpr ⟨(r₁, c'), h1rest, rfl⟩) hnd.1
      · exact ih hnd.2 h1rest h2rest
  exact huniq h2 hm1 hm2'

private lemma list_map_fst_zip_eq {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (l₁.zip l₂).map Prod.fst = l₁
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1; exact list_map_fst_zip_eq (Nat.succ.inj h)

private lemma list_map_snd_zip_eq {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (l₁.zip l₂).map Prod.snd = l₂
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1; exact list_map_snd_zip_eq (Nat.succ.inj h)

/-- Helper unpacking `Entry5.admissible`. -/
private lemma admissible_elim {J : Fin 5 → Bool} {p q : ℕ} {e : Entry5}
    (h : e.admissible J p q = true) :
    e.P.length = p ∧ e.Q.length = q ∧ e.P.Nodup ∧ e.Q.Nodup ∧
    (∀ x ∈ e.P, J x = false) ∧ (∀ x ∈ e.Q, J x = true) ∧
    (e.pairs.map Prod.fst).Nodup ∧ (e.pairs.map Prod.snd).Nodup ∧
    (∀ pr ∈ e.pairs, J pr.1 = true ∧ pr.1 ∉ e.Q ∧ J pr.2 = false ∧ pr.2 ∉ e.P) := by
  unfold Entry5.admissible at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hP, hQ⟩, hPnd⟩, hQnd⟩, hPJ⟩, hQJ⟩, h1nd⟩, h2nd⟩, hprs⟩
  refine ⟨hP, hQ, nodup_of_nodupFin5 hPnd, nodup_of_nodupFin5 hQnd, hPJ, hQJ,
    nodup_of_nodupFin5 h1nd, nodup_of_nodupFin5 h2nd, fun pr hpr => ?_⟩
  rcases hprs pr hpr with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

lemma pairEdges_nodup {J : Fin 5 → Bool} {p q : ℕ} {a b : Entry5}
    (ha : a.admissible J p q = true) (hb : b.admissible J p q = true) :
    ((pairEdges a b).map Prod.fst).Nodup ∧ ((pairEdges a b).map Prod.snd).Nodup := by
  rcases admissible_elim ha with ⟨haP, haQ, haPnd, haQnd, haPJ, haQJ, ha1nd, ha2nd, haprs⟩
  rcases admissible_elim hb with ⟨hbP, hbQ, hbPnd, hbQnd, hbPJ, hbQJ, hb1nd, hb2nd, hbprs⟩
  have h1 : (pairEdges a b).map Prod.fst =
      a.pairs.map Prod.snd ++ b.pairs.map Prod.fst ++ a.P ++ b.Q := by
    unfold pairEdges
    simp only [List.map_append, List.map_map, Function.comp_def,
      list_map_fst_zip_eq (haP.trans hbP.symm), list_map_fst_zip_eq (hbQ.trans haQ.symm)]
  have h2 : (pairEdges a b).map Prod.snd =
      a.pairs.map Prod.fst ++ b.pairs.map Prod.snd ++ b.P ++ a.Q := by
    unfold pairEdges
    simp only [List.map_append, List.map_map, Function.comp_def,
      list_map_snd_zip_eq (haP.trans hbP.symm), list_map_snd_zip_eq (hbQ.trans haQ.symm)]
  constructor
  · rw [h1, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨ha2nd, hb1nd, fun x hx1 y hx2 hxy => ?_⟩, haPnd, fun x hx1 y hx2 hxy => ?_⟩,
      hbQnd, fun x hx1 y hx2 hxy => ?_⟩
    · subst hxy
      rcases List.mem_map.mp hx1 with ⟨pr1, hpr1, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨pr2, hpr2, heq⟩
      have := (haprs pr1 hpr1).2.2.1; have := (hbprs pr2 hpr2).1
      rw [heq] at this; simp_all
    · subst hxy
      rcases List.mem_append.mp hx1 with hx1a | hx1b
      · rcases List.mem_map.mp hx1a with ⟨pr1, hpr1, rfl⟩
        exact (haprs pr1 hpr1).2.2.2 hx2
      · rcases List.mem_map.mp hx1b with ⟨pr2, hpr2, rfl⟩
        have := (hbprs pr2 hpr2).1; have := haPJ pr2.1 hx2; simp_all
    · subst hxy
      rcases List.mem_append.mp hx1 with hx1ab | hx1c
      · rcases List.mem_append.mp hx1ab with hx1a | hx1b
        · rcases List.mem_map.mp hx1a with ⟨pr1, hpr1, rfl⟩
          have := (haprs pr1 hpr1).2.2.1; have := hbQJ pr1.2 hx2; simp_all
        · rcases List.mem_map.mp hx1b with ⟨pr2, hpr2, rfl⟩
          exact (hbprs pr2 hpr2).2.1 hx2
      · have := haPJ x hx1c; have := hbQJ x hx2; simp_all
  · rw [h2, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨ha1nd, hb2nd, fun x hx1 y hx2 hxy => ?_⟩, hbPnd, fun x hx1 y hx2 hxy => ?_⟩,
      haQnd, fun x hx1 y hx2 hxy => ?_⟩
    · subst hxy
      rcases List.mem_map.mp hx1 with ⟨pr1, hpr1, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨pr2, hpr2, heq⟩
      have := (haprs pr1 hpr1).1; have := (hbprs pr2 hpr2).2.2.1
      rw [heq] at this; simp_all
    · subst hxy
      rcases List.mem_append.mp hx1 with hx1a | hx1b
      · rcases List.mem_map.mp hx1a with ⟨pr1, hpr1, rfl⟩
        have := (haprs pr1 hpr1).1; have := hbPJ pr1.1 hx2; simp_all
      · rcases List.mem_map.mp hx1b with ⟨pr2, hpr2, rfl⟩
        exact (hbprs pr2 hpr2).2.2.2 hx2
    · subst hxy
      rcases List.mem_append.mp hx1 with hx1ab | hx1c
      · rcases List.mem_append.mp hx1ab with hx1a | hx1b
        · rcases List.mem_map.mp hx1a with ⟨pr1, hpr1, rfl⟩
          exact (haprs pr1 hpr1).2.1 hx2
        · rcases List.mem_map.mp hx1b with ⟨pr2, hpr2, rfl⟩
          have := (hbprs pr2 hpr2).2.2.1; have := haQJ pr2.2 hx2; simp_all
      · have := hbPJ x hx1c; have := haQJ x hx2; simp_all

lemma fastPairCode_isValid {J : Fin 5 → Bool} {p q : ℕ} {a b : Entry5}
    (ha : a.admissible J p q = true) (hb : b.admissible J p q = true) :
    IsValidMatching (matchingOfCode (fastPairCode a b)) := by
  rw [fastPairCode_eq_edgesCode]
  have hnd := pairEdges_nodup ha hb
  exact isValidMatching_of_edges_nodup hnd.1 hnd.2

lemma fastPairCode_swap_eq_transpose {J : Fin 5 → Bool} {p q : ℕ} {a b : Entry5}
    (ha : a.admissible J p q = true) (hb : b.admissible J p q = true) :
    actCode 1 true (fastPairCode a b) = fastPairCode b a := by
  rw [fastPairCode_eq_edgesCode, fastPairCode_eq_edgesCode]
  have hnd_ab := pairEdges_nodup ha hb
  have hnd_ba := pairEdges_nodup hb ha
  have hval_ab := isValidMatching_of_edges_nodup hnd_ab.1 hnd_ab.2
  rw [← codeOfMatching_matchingOfEdges hnd_ba.1]
  unfold actCode
  congr 1
  rw [← codeOfMatching_matchingOfEdges hnd_ab.1, matchingOfCode_codeOfMatching]
  funext j
  have hperm1 : ∀ m : Matching5, actMatching 1 true m = transposeMatching m := fun m => by
    funext x
    simp only [actMatching, ↓reduceIte, permMatching, inv_one, Equiv.Perm.one_apply]
    split_ifs with h
    · exact Fin.ext h.symm
    · ext; dsimp; omega
  rw [hperm1]
  have hswap_mem : ∀ r c : Fin 5, (r, c) ∈ pairEdges a b ↔ (c, r) ∈ pairEdges b a := by
    rcases admissible_elim ha with ⟨haP, haQ, _⟩
    rcases admissible_elim hb with ⟨hbP, hbQ, _⟩
    have hzip_swap : ∀ {l₁ l₂ : List (Fin 5)}, l₁.length = l₂.length →
        ∀ r c : Fin 5, (r, c) ∈ l₁.zip l₂ ↔ (c, r) ∈ l₂.zip l₁ := by
      intro l₁ l₂ hlen
      induction l₁ generalizing l₂ with
      | nil => cases l₂ <;> simp
      | cons x xs ih =>
        cases l₂ with
        | nil => simp at hlen
        | cons y ys =>
          intro r c
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | h)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ((ih (Nat.succ.inj hlen) r c).mp h)
          · rintro (⟨rfl, rfl⟩ | h)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ((ih (Nat.succ.inj hlen) r c).mpr h)
    intro r c
    unfold pairEdges
    simp only [List.mem_append, List.mem_map, Prod.mk.injEq,
      hzip_swap (haP.trans hbP.symm), hzip_swap (hbQ.trans haQ.symm)]
    constructor
    · rintro (((⟨⟨u, v⟩, hmem, rfl, rfl⟩ | hmem) | hmem) | hmem)
      · exact Or.inl (Or.inl (Or.inr hmem))
      · exact Or.inl (Or.inl (Or.inl ⟨(r, c), hmem, rfl, rfl⟩))
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr hmem
    · rintro (((⟨⟨u, v⟩, hmem, rfl, rfl⟩ | hmem) | hmem) | hmem)
      · exact Or.inl (Or.inl (Or.inr hmem))
      · exact Or.inl (Or.inl (Or.inl ⟨(c, r), hmem, rfl, rfl⟩))
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr hmem
  have hedge_iff : ∀ {es : List (Fin 5 × Fin 5)}, (es.map Prod.fst).Nodup →
      ∀ r c : Fin 5, matchingOfEdges es r = ⟨c.1 + 1, by omega⟩ ↔ (r, c) ∈ es := by
    intro es
    induction es with
    | nil =>
      intro _ r c; simp [matchingOfEdges]
    | cons pr rest ih =>
      rcases pr with ⟨r0, c0⟩
      intro hnd r c
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hr : r = r0
      · subst hr
        simp only [matchingOfEdges, ↓reduceIte, Fin.mk.injEq, Nat.add_right_cancel_iff,
          List.mem_cons, Prod.mk.injEq, true_and]
        constructor
        · intro hc; left; exact (Fin.ext hc).symm
        · rintro (rfl | hrest)
          · rfl
          · exact absurd (List.mem_map.mpr ⟨(r, c), hrest, rfl⟩) hnd.1
      · simp only [matchingOfEdges, List.mem_cons, Prod.mk.injEq, hr, false_and, false_or]
        exact ih hnd.2 r c
  have hval_ab' : IsValidMatching (matchingOfEdges (pairEdges a b)) := by
    rwa [← codeOfMatching_matchingOfEdges hnd_ab.1, matchingOfCode_codeOfMatching] at hval_ab
  by_cases hex : ∃ i : Fin 5, matchingOfEdges (pairEdges a b) i = ⟨j.1 + 1, by omega⟩
  · rcases hex with ⟨i, hi⟩
    rw [(transposeMatching_spec hval_ab' j).1 i hi]
    have hmem_ba : (j, i) ∈ pairEdges b a :=
      (hswap_mem i j).mp ((hedge_iff hnd_ab.1 i j).mp hi)
    exact ((hedge_iff hnd_ba.1 j i).mpr hmem_ba).symm
  · push Not at hex
    rw [(transposeMatching_spec hval_ab' j).2 hex]
    have hnot : j ∉ (pairEdges b a).map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨r, c⟩, hrc, rfl⟩
      have hmem_ab : (c, r) ∈ pairEdges a b := (hswap_mem c r).mpr hrc
      exact hex c ((hedge_iff hnd_ab.1 c r).mpr hmem_ab)
    exact (matchingOfEdges_eq_zero_of_not_mem hnot).symm

/-- **Lemma 8.2 (Multilinear Mixed-Degree WB-Schur Rank-1 Vector-Norm SOS Positivity):**
For any `5 × 5` Hermitian PSD matrix `S`, any sector `(J, p, q)`, and any list `entries` of
admissible `Entry5` basis elements,
`0 ≤ (∑ a ∈ entries, ∑ b ∈ entries, (a.c * b.c) * monoOfCode S (fastPairCode a b)).re`. -/
theorem rank1_term_nonneg {S : Matrix (Fin 5) (Fin 5) ℂ} (hS : S.PosSemidef)
    (J : Fin 5 → Bool) (p q : ℕ) (entries : List Entry5)
    (hadm : entries.all (Entry5.admissible J p q) = true) :
    0 ≤ (entries.map fun a => (entries.map fun b =>
      ((a.c * b.c : ℤ) : ℂ) * monoOfCode S (fastPairCode a b)).sum).sum.re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hS
  let idx := (Fin p → Fin 5) × (Fin q → Fin 5)
  let psi : Entry5 → idx → ℂ := fun e t =>
    (e.c : ℂ) *
    (e.pairs.map fun pr => S pr.1 pr.2).prod *
    (∏ k : Fin p, U (t.1 k) (e.P.getD k.1 0)) *
    (∏ l : Fin q, star (U (t.2 l) (e.Q.getD l.1 0)))
  have hzip_prod : ∀ (f : Fin 5 → Fin 5 → ℂ) (k : ℕ) (l₁ l₂ : List (Fin 5)),
      l₁.length = k → l₂.length = k →
      (∏ i : Fin k, f (l₁.getD i.1 0) (l₂.getD i.1 0)) =
      ((l₁.zip l₂).map fun pr => f pr.1 pr.2).prod := by
    intro f k
    induction k with
    | zero =>
      intro l₁ l₂ h1 h2
      cases l₁ <;> cases l₂ <;> simp at h1 h2 ⊢
    | succ k ih =>
      intro l₁ l₂ h1 h2
      cases l₁ with
      | nil => simp at h1
      | cons x xs =>
        cases l₂ with
        | nil => simp at h2
        | cons y ys =>
          rw [Fin.prod_univ_succ]
          simp only [List.zip_cons_cons, List.map_cons, List.prod_cons]
          congr 1
          exact ih xs ys (Nat.succ.inj h1) (Nat.succ.inj h2)
  have hgram : ∀ a b : Entry5, a ∈ entries → b ∈ entries →
      ∑ t : idx, star (psi a t) * psi b t =
      ((a.c * b.c : ℤ) : ℂ) * monoOfCode S (fastPairCode a b) := fun a b ha hb => by
    have ha_adm := List.all_eq_true.mp hadm a ha
    have hb_adm := List.all_eq_true.mp hadm b hb
    rcases admissible_elim ha_adm with ⟨haP, haQ, _⟩
    rcases admissible_elim hb_adm with ⟨hbP, hbQ, _⟩
    have hfactor :
        ∑ t : idx, star (psi a t) * psi b t =
        ((a.c * b.c : ℤ) : ℂ) *
        (a.pairs.map fun pr => S pr.2 pr.1).prod *
        (b.pairs.map fun pr => S pr.1 pr.2).prod *
        ((∑ t₁ : Fin p → Fin 5,
            ∏ k : Fin p, (star (U (t₁ k) (a.P.getD k.1 0)) * U (t₁ k) (b.P.getD k.1 0))) *
         (∑ t₂ : Fin q → Fin 5,
            ∏ l : Fin q, (U (t₂ l) (a.Q.getD l.1 0) * star (U (t₂ l) (b.Q.getD l.1 0))))) := by
      have hstar_pairs :
          star (a.pairs.map fun pr => S pr.1 pr.2).prod = (a.pairs.map fun pr => S pr.2 pr.1).prod := by
        induction a.pairs with
        | nil => simp
        | cons pr rest ih =>
          simp only [List.map_cons, List.prod_cons, star_mul', star_gram_entry_eq hU, ih]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      simp only [psi, star_mul', star_prod, star_star, hstar_pairs, Finset.prod_mul_distrib,
        Int.cast_mul]
      have hsc : star (a.c : ℂ) = (a.c : ℂ) := by simp
      rw [hsc]; ring
    have hps1 :
        (∑ t₁ : Fin p → Fin 5,
            ∏ k : Fin p, (star (U (t₁ k) (a.P.getD k.1 0)) * U (t₁ k) (b.P.getD k.1 0))) =
        ∏ k : Fin p, ∑ u : Fin 5, star (U u (a.P.getD k.1 0)) * U u (b.P.getD k.1 0) :=
      (Fintype.prod_sum (fun (k : Fin p) (u : Fin 5) =>
        star (U u (a.P.getD k.1 0)) * U u (b.P.getD k.1 0))).symm
    have hps2 :
        (∑ t₂ : Fin q → Fin 5,
            ∏ l : Fin q, (U (t₂ l) (a.Q.getD l.1 0) * star (U (t₂ l) (b.Q.getD l.1 0)))) =
        ∏ l : Fin q, ∑ u : Fin 5, U u (a.Q.getD l.1 0) * star (U u (b.Q.getD l.1 0)) :=
      (Fintype.prod_sum (fun (l : Fin q) (u : Fin 5) =>
        U u (a.Q.getD l.1 0) * star (U u (b.Q.getD l.1 0)))).symm
    rw [hfactor, hps1, hps2]
    have hP_eq :
        (∏ k : Fin p, ∑ u : Fin 5, star (U u (a.P.getD k.1 0)) * U u (b.P.getD k.1 0)) =
        ((a.P.zip b.P).map fun pr => S pr.1 pr.2).prod := by
      have h1 : ∀ k : Fin p,
          ∑ u : Fin 5, star (U u (a.P.getD k.1 0)) * U u (b.P.getD k.1 0) =
          S (a.P.getD k.1 0) (b.P.getD k.1 0) := fun k => (gram_entry_eq hU _ _).symm
      simp_rw [h1]
      exact hzip_prod S p a.P b.P haP hbP
    have hQ_eq :
        (∏ l : Fin q, ∑ u : Fin 5, U u (a.Q.getD l.1 0) * star (U u (b.Q.getD l.1 0))) =
        ((b.Q.zip a.Q).map fun pr => S pr.1 pr.2).prod := by
      have h1 : ∀ l : Fin q,
          ∑ u : Fin 5, U u (a.Q.getD l.1 0) * star (U u (b.Q.getD l.1 0)) =
          S (b.Q.getD l.1 0) (a.Q.getD l.1 0) := fun l => (gram_entry_swap_eq hU _ _).symm
      simp_rw [h1]
      exact hzip_prod S q b.Q a.Q hbQ haQ
    rw [hP_eq, hQ_eq, fastPairCode_eq_edgesCode]
    have hnd := (pairEdges_nodup ha_adm hb_adm).1
    rw [← prod_edges_eq_monoOfCode S hnd]
    unfold pairEdges
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def]
    ring
  -- Convert the list double sum to `∑ t, star (∑ a, psi a t) * (∑ b, psi b t)`
  have hsum_list :
      (entries.map fun a => (entries.map fun b =>
        ((a.c * b.c : ℤ) : ℂ) * monoOfCode S (fastPairCode a b)).sum).sum =
      ∑ t : idx, star ((entries.map fun a => psi a t).sum) * (entries.map fun b => psi b t).sum := by
    have hmap_sum : ∀ (l₁ l₂ : List Entry5),
        (∀ a ∈ l₁, a ∈ entries) → (∀ b ∈ l₂, b ∈ entries) →
        (l₁.map fun a => (l₂.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * monoOfCode S (fastPairCode a b)).sum).sum =
        ∑ t : idx, star ((l₁.map fun a => psi a t).sum) * (l₂.map fun b => psi b t).sum := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; simp
      | cons a l₁ ih1 =>
        intro l₂ hl1 hl2
        simp only [List.map_cons, List.sum_cons, star_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · clear ih1
          induction l₂ with
          | nil => simp
          | cons b l₂ ih2 =>
            simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
            congr 1
            · exact (hgram a b (hl1 a (by simp)) (hl2 b (by simp))).symm
            · exact ih2 fun x hx => hl2 x (by simp [hx])
        · exact ih1 l₂ (fun x hx => hl1 x (by simp [hx])) hl2
    exact hmap_sum entries entries (fun _ h => h) (fun _ h => h)
  rw [hsum_list, Complex.re_sum]
  exact Finset.sum_nonneg fun t _ => re_star_mul_self_nonneg _

/-- `(G₀ × {id, T})`-averaged rank-1 term positivity. -/
theorem rank1_term_avg_nonneg (G₀ : Subgroup (Equiv.Perm (Fin 5)))
    {S : Matrix (Fin 5) (Fin 5) ℂ} (hS : S.PosSemidef)
    (J : Fin 5 → Bool) (p q : ℕ) (entries : List Entry5)
    (hadm : entries.all (Entry5.admissible J p q) = true) :
    0 ≤ (entries.map fun a => (entries.map fun b =>
      ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum.re := by
  have hswap :
      (entries.map fun a => (entries.map fun b =>
        ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum =
      ∑ g : G₀, ∑ tr : Bool,
        (entries.map fun a => (entries.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * monoOfCode (actMatrix g.1 tr S) (fastPairCode a b)).sum).sum := by
    have hlist_sum : ∀ (l : List Entry5) (f : Entry5 → G₀ → Bool → ℂ),
        (l.map fun x => ∑ g : G₀, ∑ tr : Bool, f x g tr).sum =
        ∑ g : G₀, ∑ tr : Bool, (l.map fun x => f x g tr).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    trans (entries.map fun a => ∑ g : G₀, ∑ tr : Bool,
        (entries.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * monoOfCode (actMatrix g.1 tr S) (fastPairCode a b)).sum).sum
    · congr 1
      refine List.map_congr_left fun a _ => ?_
      have h1 := hlist_sum entries (fun (b : Entry5) g tr =>
        ((a.c * b.c : ℤ) : ℂ) * monoOfCode (actMatrix g.1 tr S) (fastPairCode a b))
      rw [← h1]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      simp [avgMono, Finset.mul_sum, mul_add]
    · exact hlist_sum entries (fun (a : Entry5) g tr =>
        (entries.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * monoOfCode (actMatrix g.1 tr S) (fastPairCode a b)).sum)
  rw [hswap, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun tr _ =>
    rank1_term_nonneg (actMatrix_posSemidef hS g.1 tr) J p q entries hadm

/-! ## 5. Depth-`d` Binary Tree Accumulator (`IntTree`) & Universal Master Bridge -/

/-- Fixed-depth complete binary tree of integers for `O(d)` kernel accumulation. -/
inductive IntTree where
  | leaf : ℤ → IntTree
  | node : IntTree → IntTree → IntTree
  deriving DecidableEq

namespace IntTree

def zero : Nat → IntTree
  | 0 => leaf 0
  | d + 1 => node (zero d) (zero d)

def get : Nat → IntTree → Nat → ℤ
  | 0, leaf v, _ => v
  | d + 1, node l r, i => if i % 2 = 0 then get d l (i / 2) else get d r (i / 2)
  | _, _, _ => 0

def addAt : Nat → IntTree → Nat → ℤ → IntTree
  | 0, leaf v, _, x => leaf (v + x)
  | d + 1, node l r, i, x =>
      if i % 2 = 0 then node (addAt d l (i / 2) x) r else node l (addAt d r (i / 2) x)
  | _, t, _, _ => t

def isDepth : Nat → IntTree → Prop
  | 0, leaf _ => True
  | d + 1, node l r => isDepth d l ∧ isDepth d r
  | _, _ => False

lemma zero_isDepth : ∀ d : Nat, (zero d).isDepth d
  | 0 => trivial
  | d + 1 => ⟨zero_isDepth d, zero_isDepth d⟩

lemma get_zero : ∀ (d i : Nat), (zero d).get d i = 0
  | 0, _ => rfl
  | d + 1, i => by
    simp only [zero, get]
    split_ifs <;> exact get_zero d _

lemma addAt_isDepth : ∀ {d : Nat} {t : IntTree}, t.isDepth d →
    ∀ (i : Nat) (x : ℤ), (t.addAt d i x).isDepth d
  | 0, leaf _, _, _, _ => trivial
  | d + 1, node l r, ⟨hl, hr⟩, i, x => by
    simp only [addAt]
    split_ifs
    · exact ⟨addAt_isDepth hl _ _, hr⟩
    · exact ⟨hl, addAt_isDepth hr _ _⟩

lemma get_addAt : ∀ {d : Nat} {t : IntTree}, t.isDepth d →
    ∀ {i j : Nat}, i < 2 ^ d → j < 2 ^ d → ∀ (x : ℤ),
      (t.addAt d i x).get d j = t.get d j + if i = j then x else 0
  | 0, leaf v, _, i, j, hi, hj, x => by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [addAt, get]
  | d + 1, node l r, ⟨hl, hr⟩, i, j, hi, hj, x => by
    have hi' : i / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hj' : j / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    simp only [addAt, get]
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0
    · simp only [if_pos h1, if_pos h2, get, get_addAt hl hi' hj' x]
      congr 1; split_ifs with hdiv heq
      · rfl
      · exfalso; exact heq (by omega)
      · exfalso; exact hdiv (by omega)
      · rfl
    · have hne : i ≠ j := fun h => h2 (h ▸ h1)
      simp only [if_pos h1, if_neg h2, get, if_neg hne, add_zero]
    · have hne : i ≠ j := fun h => h1 (h ▸ h2)
      simp only [if_neg h1, if_pos h2, get, if_neg hne, add_zero]
    · simp only [if_neg h1, if_neg h2, get, get_addAt hr hi' hj' x]
      congr 1; split_ifs with hdiv heq
      · rfl
      · exfalso; exact heq (by omega)
      · exfalso; exact hdiv (by omega)
      · rfl

/-- Evaluate a depth-`d` tree against an orbit-value function `val : Nat → ℂ`. -/
def evalTree (d : Nat) (t : IntTree) (val : Nat → ℂ) : ℂ :=
  ∑ o ∈ Finset.range (2 ^ d), (t.get d o : ℂ) * val o

lemma evalTree_zero (d : Nat) (val : Nat → ℂ) :
    evalTree d (zero d) val = 0 := by
  unfold evalTree
  exact Finset.sum_eq_zero fun o _ => by rw [get_zero]; simp

lemma evalTree_addAt {d : Nat} {t : IntTree} (ht : t.isDepth d)
    {i : Nat} (hi : i < 2 ^ d) (x : ℤ) (val : Nat → ℂ) :
    evalTree d (t.addAt d i x) val = evalTree d t val + (x : ℂ) * val i := by
  unfold evalTree
  have hrew : ∀ o ∈ Finset.range (2 ^ d),
      ((t.addAt d i x).get d o : ℂ) * val o =
      (t.get d o : ℂ) * val o + (if i = o then (x : ℂ) * val o else 0) := fun o ho => by
    rw [get_addAt ht hi (Finset.mem_range.mp ho) x]
    split_ifs <;> simp [add_mul]
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hi)]

/-- Build a depth-`d` tree from a sparse list of `(orbit_id, coeff)` pairs. -/
def ofSparse (d : Nat) (l : List (Nat × ℤ)) : IntTree :=
  l.foldl (fun t p => t.addAt d p.1 p.2) (zero d)

lemma ofSparse_isDepth (d : Nat) (l : List (Nat × ℤ)) :
    (ofSparse d l).isDepth d := by
  unfold ofSparse
  suffices h : ∀ (acc : IntTree), acc.isDepth d →
      (l.foldl (fun t p => t.addAt d p.1 p.2) acc).isDepth d from h _ (zero_isDepth d)
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons p ps ih =>
    intro acc hacc
    exact ih _ (addAt_isDepth hacc p.1 p.2)

def add : IntTree → IntTree → IntTree
  | leaf a, leaf b => leaf (a + b)
  | node l₁ r₁, node l₂ r₂ => node (add l₁ l₂) (add r₁ r₂)
  | t, _ => t

def scale (k : ℤ) : IntTree → IntTree
  | leaf a => leaf (k * a)
  | node l r => node (scale k l) (scale k r)

lemma add_isDepth : ∀ {d : Nat} {t₁ t₂ : IntTree}, t₁.isDepth d → t₂.isDepth d →
    (t₁.add t₂).isDepth d
  | 0, leaf _, leaf _, _, _ => trivial
  | _ + 1, node _ _, node _ _, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
      ⟨add_isDepth hl1 hl2, add_isDepth hr1 hr2⟩

lemma get_add : ∀ {d : Nat} {t₁ t₂ : IntTree}, t₁.isDepth d → t₂.isDepth d →
    ∀ i : Nat, (t₁.add t₂).get d i = t₁.get d i + t₂.get d i
  | 0, leaf _, leaf _, _, _, _ => rfl
  | d + 1, node _ _, node _ _, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩, i => by
    simp only [add, get]
    split_ifs
    · exact get_add hl1 hl2 _
    · exact get_add hr1 hr2 _

lemma evalTree_add {d : Nat} {t₁ t₂ : IntTree} (h1 : t₁.isDepth d) (h2 : t₂.isDepth d)
    (val : Nat → ℂ) :
    evalTree d (t₁.add t₂) val = evalTree d t₁ val + evalTree d t₂ val := by
  unfold evalTree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [get_add h1 h2 o, Int.cast_add, add_mul]

lemma scale_isDepth : ∀ {d : Nat} {t : IntTree}, t.isDepth d → ∀ k : ℤ, (t.scale k).isDepth d
  | 0, leaf _, _, _ => trivial
  | _ + 1, node _ _, ⟨hl, hr⟩, k => ⟨scale_isDepth hl k, scale_isDepth hr k⟩

lemma get_scale : ∀ {d : Nat} {t : IntTree}, t.isDepth d → ∀ (k : ℤ) (i : Nat),
    (t.scale k).get d i = k * t.get d i
  | 0, leaf _, _, _, _ => rfl
  | d + 1, node _ _, ⟨hl, hr⟩, k, i => by
    simp only [scale, get]
    split_ifs
    · exact get_scale hl k _
    · exact get_scale hr k _

lemma get_foldl_addAt (d : Nat) (k : ℤ) (l : List (Nat × ℤ))
    (hl : ∀ p ∈ l, p.1 < 2 ^ d) (t : IntTree) (ht : t.isDepth d) :
    (l.foldl (fun acc p => acc.addAt d p.1 (k * p.2)) t).isDepth d ∧
    ∀ o : Nat, o < 2 ^ d →
      (l.foldl (fun acc p => acc.addAt d p.1 (k * p.2)) t).get d o =
      t.get d o + k * (l.map fun p => if p.1 = o then p.2 else 0).sum := by
  induction l generalizing t with
  | nil => exact ⟨ht, fun o _ => by simp⟩
  | cons p ps ih =>
    have hp : p.1 < 2 ^ d := hl p (by simp)
    have ht1 : (t.addAt d p.1 (k * p.2)).isDepth d := addAt_isDepth ht _ _
    have hrec := ih (fun q hq => hl q (by simp [hq])) _ ht1
    refine ⟨hrec.1, fun o ho => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hrec.2 o ho, get_addAt ht hp ho]
    split_ifs <;> ring

lemma get_ofSparse (d : Nat) (l : List (Nat × ℤ)) (hl : ∀ p ∈ l, p.1 < 2 ^ d)
    {o : Nat} (ho : o < 2 ^ d) :
    (ofSparse d l).get d o = (l.map fun p => if p.1 = o then p.2 else 0).sum := by
  have h := (get_foldl_addAt d 1 l hl (zero d) (zero_isDepth d)).2 o ho
  simpa [ofSparse, get_zero] using h

end IntTree

/-- Upper-triangle tree accumulation of a rank-1 term's orbit histogram (hoisting `revA` and `2*a.c`). -/
def accumTermRow (d : Nat) (orb : Nat → Nat) (a : Entry5) (revA : Nat) (twoAC : ℤ) :
    List Entry5 → IntTree → IntTree
  | [], t => t
  | b :: rest, t =>
      let code := revA + entryFwdPairsCode b + zipCode a.P b.P + zipCode b.Q a.Q
      accumTermRow d orb a revA twoAC rest (t.addAt d (orb code) (twoAC * b.c))

def accumTerm (d : Nat) (orb : Nat → Nat) : List Entry5 → IntTree → IntTree
  | [], t => t
  | a :: rest, t =>
      let revA := entryRevPairsCode a
      let codeAA := revA + entryFwdPairsCode a + zipCode a.P a.P + zipCode a.Q a.Q
      let t1 := t.addAt d (orb codeAA) (a.c * a.c)
      let t2 := accumTermRow d orb a revA (2 * a.c) rest t1
      accumTerm d orb rest t2

/-- Run `k` outer rows of `accumTerm` so large terms can be split into small `decide` chunks. -/
def accumTermSteps (d : Nat) (orb : Nat → Nat) : Nat → List Entry5 → IntTree → IntTree
  | 0, _, t => t
  | _ + 1, [], t => t
  | k + 1, a :: rest, t =>
      let revA := entryRevPairsCode a
      let codeAA := revA + entryFwdPairsCode a + zipCode a.P a.P + zipCode a.Q a.Q
      let t1 := t.addAt d (orb codeAA) (a.c * a.c)
      let t2 := accumTermRow d orb a revA (2 * a.c) rest t1
      accumTermSteps d orb k rest t2

lemma accumTerm_eq_steps (d : Nat) (orb : Nat → Nat) :
    ∀ (k : Nat) (l : List Entry5) (t : IntTree),
      accumTerm d orb l t = accumTerm d orb (l.drop k) (accumTermSteps d orb k l t)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, a :: rest, t => by
      simp only [accumTerm, accumTermSteps, List.drop_succ_cons]
      exact accumTerm_eq_steps d orb k rest _

lemma accumTermRow_eval (d : Nat) (orb : Nat → Nat) (val : Nat → ℂ)
    (a : Entry5) (rest : List Entry5) (t : IntTree) (ht : t.isDepth d)
    (hbnd : ∀ b ∈ rest, orb (fastPairCode a b) < 2 ^ d) :
    (accumTermRow d orb a (entryRevPairsCode a) (2 * a.c) rest t).isDepth d ∧
    IntTree.evalTree d (accumTermRow d orb a (entryRevPairsCode a) (2 * a.c) rest t) val =
      IntTree.evalTree d t val +
      (rest.map fun b => ((2 * a.c * b.c : ℤ) : ℂ) * val (orb (fastPairCode a b))).sum := by
  induction rest generalizing t with
  | nil => simp [accumTermRow, ht]
  | cons b bs ih =>
    have hb_lt := hbnd b (by simp)
    have ht1 : (t.addAt d (orb (fastPairCode a b)) (2 * a.c * b.c)).isDepth d :=
      IntTree.addAt_isDepth ht _ _
    have hrec := ih _ ht1 (fun x hx => hbnd x (by simp [hx]))
    refine ⟨hrec.1, ?_⟩
    simp only [accumTermRow, List.map_cons, List.sum_cons]
    change IntTree.evalTree d
        (accumTermRow d orb a (entryRevPairsCode a) (2 * a.c) bs
          (t.addAt d (orb (fastPairCode a b)) (2 * a.c * b.c))) val = _
    rw [hrec.2, IntTree.evalTree_addAt ht hb_lt]
    ring

lemma accumTerm_eval (d : Nat) (orb : Nat → Nat) (val : Nat → ℂ)
    (G₀ : Subgroup (Equiv.Perm (Fin 5))) (S : Matrix (Fin 5) (Fin 5) ℂ)
    (J : Fin 5 → Bool) (p q : ℕ) (entries : List Entry5)
    (hadm : entries.all (Entry5.admissible J p q) = true)
    (horb_lt : ∀ a ∈ entries, ∀ b ∈ entries, orb (fastPairCode a b) < 2 ^ d)
    (horb_val : ∀ a ∈ entries, ∀ b ∈ entries,
      val (orb (fastPairCode a b)) = avgMono G₀ S (fastPairCode a b)) :
    IntTree.evalTree d (accumTerm d orb entries (IntTree.zero d)) val =
      (entries.map fun a => (entries.map fun b =>
        ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum := by
  have haux : ∀ (l : List Entry5) (t : IntTree), t.isDepth d →
      (∀ x ∈ l, x ∈ entries) →
      IntTree.evalTree d (accumTerm d orb l t) val =
        IntTree.evalTree d t val +
        (l.map fun a => (l.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum := by
    intro l
    induction l with
    | nil => intro t _ _; simp [accumTerm]
    | cons a rest ih =>
      intro t ht hsub
      have ha_in : a ∈ entries := hsub a (by simp)
      have ha_adm := List.all_eq_true.mp hadm a ha_in
      have haa_lt : orb (fastPairCode a a) < 2 ^ d := horb_lt a ha_in a ha_in
      let t1 := t.addAt d (orb (fastPairCode a a)) (a.c * a.c)
      have ht1 : t1.isDepth d := IntTree.addAt_isDepth ht _ _
      have hrow := accumTermRow_eval d orb val a rest t1 ht1
        (fun b hb => horb_lt a ha_in b (hsub b (by simp [hb])))
      have hrec := ih _ hrow.1 (fun x hx => hsub x (by simp [hx]))
      simp only [accumTerm]
      change IntTree.evalTree d
          (accumTerm d orb rest (accumTermRow d orb a (entryRevPairsCode a) (2 * a.c) rest t1)) val = _
      rw [hrec, hrow.2, IntTree.evalTree_addAt ht haa_lt, horb_val a ha_in a ha_in]
      -- Expand double sum on `a :: rest` and use transpose symmetry `avgMono (fastPairCode b a) = avgMono (fastPairCode a b)`
      simp only [List.map_cons, List.sum_cons]
      have hba_eq : ∀ b ∈ rest,
          ((b.c * a.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode b a) =
          ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b) := fun b hb => by
        have hb_in : b ∈ entries := hsub b (by simp [hb])
        have hb_adm := List.all_eq_true.mp hadm b hb_in
        have htr := fastPairCode_swap_eq_transpose ha_adm hb_adm
        have hvalid := fastPairCode_isValid ha_adm hb_adm
        rw [← htr, avgMono_transpose G₀ S hvalid]
        push_cast; ring
      have hsplit_rest :
          (rest.map fun b =>
            ((b.c * a.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode b a) +
            (rest.map fun b' => ((b.c * b'.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode b b')).sum).sum =
          (rest.map fun b => ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum +
          (rest.map fun b => (rest.map fun b' =>
            ((b.c * b'.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode b b')).sum).sum := by
        have hadd : ∀ (l : List Entry5) (f g : Entry5 → ℂ),
            (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g
          induction l with
          | nil => simp
          | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
        rw [hadd rest]
        congr 1
        congr 1
        exact List.map_congr_left hba_eq
      have h2sum :
          (rest.map fun b => ((2 * a.c * b.c : ℤ) : ℂ) * val (orb (fastPairCode a b))).sum =
          2 * (rest.map fun b => ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum := by
        have hmul : ∀ (l : List Entry5) (f : Entry5 → ℂ) (k : ℂ),
            (l.map fun x => k * f x).sum = k * (l.map f).sum := by
          intro l f k
          induction l with
          | nil => simp
          | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
        rw [← hmul rest]
        congr 1
        refine List.map_congr_left fun b hb => ?_
        rw [horb_val a ha_in b (hsub b (by simp [hb]))]
        push_cast; ring
      rw [hsplit_rest, h2sum]
      ring
  have h := haux entries (IntTree.zero d) (IntTree.zero_isDepth d) (fun _ h => h)
  rw [IntTree.evalTree_zero, zero_add] at h
  exact h

/-- Accumulate the target polynomial over a list of `Fin 720` permutations (all 720 elements of `S_6`)
into a depth-`d` `IntTree`. -/
def accumPermMasks (d : Nat) (orb : Nat → Nat) (σ : Equiv.Perm (Fin 6)) (coeff : ℤ)
    (t : IntTree) : IntTree :=
  (List.finRange 32).foldl (fun acc mask =>
    if permMaskValid σ mask then acc.addAt d (orb (permMaskCode σ mask)) coeff else acc) t

lemma accumPermMasks_eval (d : Nat) (orb : Nat → Nat) (val : Nat → ℂ)
    (σ : Equiv.Perm (Fin 6)) (coeff : ℤ) (t : IntTree) (ht : t.isDepth d)
    (hbnd : ∀ mask : Fin 32, permMaskValid σ mask = true → orb (permMaskCode σ mask) < 2 ^ d) :
    (accumPermMasks d orb σ coeff t).isDepth d ∧
    IntTree.evalTree d (accumPermMasks d orb σ coeff t) val =
      IntTree.evalTree d t val +
      ∑ mask : Fin 32, if permMaskValid σ mask then (coeff : ℂ) * val (orb (permMaskCode σ mask)) else 0 := by
  unfold accumPermMasks
  have haux : ∀ (l : List (Fin 32)) (acc : IntTree), acc.isDepth d →
      (∀ m ∈ l, permMaskValid σ m = true → orb (permMaskCode σ m) < 2 ^ d) →
      (l.foldl (fun a mask =>
        if permMaskValid σ mask then a.addAt d (orb (permMaskCode σ mask)) coeff else a) acc).isDepth d ∧
      IntTree.evalTree d (l.foldl (fun a mask =>
        if permMaskValid σ mask then a.addAt d (orb (permMaskCode σ mask)) coeff else a) acc) val =
      IntTree.evalTree d acc val +
      (l.map fun mask => if permMaskValid σ mask then (coeff : ℂ) * val (orb (permMaskCode σ mask)) else 0).sum := by
    intro l
    induction l with
    | nil => intro acc hacc _; simp [hacc]
    | cons m ms ih =>
      intro acc hacc hml
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hv : permMaskValid σ m = true
      · rw [if_pos hv, if_pos hv]
        have hm_lt := hml m (by simp) hv
        have hrec := ih (acc.addAt d (orb (permMaskCode σ m)) coeff)
          (IntTree.addAt_isDepth hacc (orb (permMaskCode σ m)) coeff)
          (fun x hx => hml x (by simp [hx]))
        refine ⟨hrec.1, ?_⟩
        rw [hrec.2, IntTree.evalTree_addAt hacc hm_lt]
        ring
      · rw [if_neg hv, if_neg hv, zero_add]
        exact ih acc hacc (fun x hx => hml x (by simp [hx]))
  have h := haux (List.finRange 32) t ht (fun m _ => hbnd m)
  refine ⟨h.1, ?_⟩
  rw [h.2, ← Fin.sum_univ_def]

/-- A rank-1 WB-Schur certificate term with integer weight `W`, sector `(J, p, q)`,
entry list `entries`, and precomputed sparse orbit histogram `hist`. -/
structure Rank1Term where
  weight : ℕ
  J : Fin 5 → Bool
  p : ℕ
  q : ℕ
  entries : List Entry5
  hist : List (Nat × ℤ)

/-- **Universal Master Theorem for Rank-1 WB-Schur Certificates (`Core2`, `Core3`, `Core4`):**
Given:
- symmetry subgroup `G₀ ≤ S_5` stabilizing `c_perm : Perm (Fin 6) → ℤ` (plus inversion invariance),
- orbit map `orb : Nat → Nat` (< `2 ^ d`) and orbit representative map `rep : Nat → Nat` such that
  every valid matching code `c` is moved to `rep (orb c)` by some `(g, tr) ∈ G₀ × Bool`,
- positive integer common denominator `D > 0`,
- target orbit tree `targetTree` matching `∑ σ, c_perm σ * permProd (j6PlusSchur S) σ`,
- list of `Rank1Term`s where each term is admissible and its `accumTerm` tree equals `ofSparse d hist`,
- exact integer identity on every orbit `o < 2 ^ d`:
  `∑ tm ∈ terms, (tm.weight : ℤ) * (ofSparse d tm.hist).get d o = (D : ℤ) * targetTree.get d o`,
then `0 ≤ (∑ σ : Equiv.Perm (Fin 6), (c_perm σ : ℂ) * permProd A σ).re` for ALL `A.PosSemidef`! -/
theorem master_rank1_schur
    (G₀ : Subgroup (Equiv.Perm (Fin 5)))
    (c_perm : Equiv.Perm (Fin 6) → ℤ)
    (hconj : ∀ (g : G₀) (σ : Equiv.Perm (Fin 6)),
      c_perm (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) = c_perm σ)
    (hinv : ∀ σ : Equiv.Perm (Fin 6), c_perm σ⁻¹ = c_perm σ)
    (d : Nat) (orb : Nat → Nat) (rep : Nat → Nat)
    (horb_sound : ∀ c : Nat, c < 7776 → IsValidMatching (matchingOfCode c) →
      orb c < 2 ^ d ∧ ∃ (g₀ : G₀) (tr₀ : Bool), actCode g₀.1 tr₀ c = rep (orb c))
    (D : ℕ) (hD : 0 < D)
    (targetTree : IntTree)
    (htarget : ∀ val : Nat → ℂ,
      IntTree.evalTree d targetTree val =
        ∑ σ : Equiv.Perm (Fin 6), ∑ mask : Fin 32,
          if permMaskValid σ mask then (c_perm σ : ℂ) * val (orb (permMaskCode σ mask)) else 0)
    (terms : List Rank1Term)
    (hterms_adm : ∀ tm ∈ terms, tm.entries.all (Entry5.admissible tm.J tm.p tm.q) = true)
    (hterms_tree : ∀ tm ∈ terms,
      accumTerm d orb tm.entries (IntTree.zero d) = IntTree.ofSparse d tm.hist)
    (hmatch_orbs : ∀ o ∈ Finset.range (2 ^ d),
      (terms.map fun tm => (tm.weight : ℤ) * (IntTree.ofSparse d tm.hist).get d o).sum =
        (D : ℤ) * targetTree.get d o)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ σ : Equiv.Perm (Fin 6), (c_perm σ : ℂ) * permProd A σ).re := by
  refine schur_complement_reduction (fun σ => (c_perm σ : ℂ)) (fun {S} hS => ?_) hA
  let val : Nat → ℂ := fun o => avgMono G₀ S (rep o)
  have hcode_ok : ∀ {c : Nat}, c < 7776 → IsValidMatching (matchingOfCode c) →
      orb c < 2 ^ d ∧ val (orb c) = avgMono G₀ S c := fun hc_lt hc_val => by
    rcases horb_sound _ hc_lt hc_val with ⟨hlt, g₀, tr₀, hact⟩
    exact ⟨hlt, (avgMono_eq_of_actCode G₀ S hc_val g₀ tr₀ hact).symm⟩
  -- Step 1: Target polynomial multiplied by `2 * |G₀| * D`
  have havg_tgt := target_avg_eq_card_mul G₀ (fun σ => (c_perm σ : ℂ))
    (fun g σ => by exact_mod_cast hconj g σ)
    (fun σ => by exact_mod_cast hinv σ) S
  have htgt_eval :
      ((2 * Fintype.card G₀ : ℕ) : ℂ) *
        (∑ σ : Equiv.Perm (Fin 6), (c_perm σ : ℂ) * permProd (j6PlusSchur S) σ) =
      IntTree.evalTree d targetTree val := by
    rw [havg_tgt, htarget val]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun mask _ => ?_
    split_ifs with hv
    · congr 1
      exact (hcode_ok (permMaskCode_lt σ mask) (permMaskCode_isValid σ mask)).2.symm
    · rfl
  -- Step 2: Weighted sum of SOS terms equals `(D : ℂ) * evalTree d targetTree val`
  have hsos_eq :
      (terms.map fun tm => ((tm.weight : ℕ) : ℂ) *
        (tm.entries.map fun a => (tm.entries.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum).sum =
      ((D : ℕ) : ℂ) * IntTree.evalTree d targetTree val := by
    have htm_eval : ∀ tm ∈ terms,
        (tm.entries.map fun a => (tm.entries.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum =
        IntTree.evalTree d (IntTree.ofSparse d tm.hist) val := fun tm htm => by
      have hadm := hterms_adm tm htm
      rw [← hterms_tree tm htm]
      symm
      refine accumTerm_eval d orb val G₀ S tm.J tm.p tm.q tm.entries hadm ?_ ?_
      · intro a ha b hb
        have ha' := List.all_eq_true.mp hadm a ha
        have hb' := List.all_eq_true.mp hadm b hb
        have hlt : fastPairCode a b < 7776 := by
          rw [fastPairCode_eq_edgesCode, ← codeOfMatching_matchingOfEdges (pairEdges_nodup ha' hb').1]
          exact codeOfMatching_lt _
        exact (hcode_ok hlt (fastPairCode_isValid ha' hb')).1
      · intro a ha b hb
        have ha' := List.all_eq_true.mp hadm a ha
        have hb' := List.all_eq_true.mp hadm b hb
        have hlt : fastPairCode a b < 7776 := by
          rw [fastPairCode_eq_edgesCode, ← codeOfMatching_matchingOfEdges (pairEdges_nodup ha' hb').1]
          exact codeOfMatching_lt _
        exact (hcode_ok hlt (fastPairCode_isValid ha' hb')).2
    have h1 :
        (terms.map fun tm => ((tm.weight : ℕ) : ℂ) *
          (tm.entries.map fun a => (tm.entries.map fun b =>
            ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum).sum =
        (terms.map fun tm => ((tm.weight : ℕ) : ℂ) *
          IntTree.evalTree d (IntTree.ofSparse d tm.hist) val).sum := by
      congr 1; exact List.map_congr_left fun tm htm => by rw [htm_eval tm htm]
    rw [h1]
    unfold IntTree.evalTree
    rw [Finset.mul_sum]
    have hswap_list : ∀ (l : List Rank1Term),
        (l.map fun tm => ((tm.weight : ℕ) : ℂ) *
          ∑ o ∈ Finset.range (2 ^ d), ((IntTree.ofSparse d tm.hist).get d o : ℂ) * val o).sum =
        ∑ o ∈ Finset.range (2 ^ d),
          ((l.map fun tm => (tm.weight : ℤ) * (IntTree.ofSparse d tm.hist).get d o).sum : ℂ) * val o := by
      intro l
      induction l with
      | nil => simp
      | cons tm tms ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => by ring
    rw [hswap_list terms]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [hmatch_orbs o ho]
    push_cast; ring
  -- Step 3: Each rank-1 SOS term has nonnegative real part, so dividing by `D * 2 * |G₀| > 0` finishes!
  have hsos_nn :
      0 ≤ (terms.map fun tm => ((tm.weight : ℕ) : ℂ) *
        (tm.entries.map fun a => (tm.entries.map fun b =>
          ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum).sum.re := by
    have hlist_re : ∀ (l : List Rank1Term), (∀ tm ∈ l, tm ∈ terms) →
        0 ≤ (l.map fun tm => ((tm.weight : ℕ) : ℂ) *
          (tm.entries.map fun a => (tm.entries.map fun b =>
            ((a.c * b.c : ℤ) : ℂ) * avgMono G₀ S (fastPairCode a b)).sum).sum).sum.re := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons tm tms ih =>
        intro hsub
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        refine add_nonneg ?_ (ih fun x hx => hsub x (by simp [hx]))
        have hcast : ((tm.weight : ℕ) : ℂ) = ((tm.weight : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.re_ofReal_mul]
        exact mul_nonneg (Nat.cast_nonneg _)
          (rank1_term_avg_nonneg G₀ hS tm.J tm.p tm.q tm.entries (hterms_adm tm (hsub tm (by simp))))
    exact hlist_re terms (fun _ h => h)
  rw [hsos_eq, ← htgt_eval, ← mul_assoc] at hsos_nn
  have hfac_eq : ((D : ℕ) : ℂ) * ((2 * Fintype.card G₀ : ℕ) : ℂ) =
      (((D * (2 * Fintype.card G₀) : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [hfac_eq, Complex.re_ofReal_mul] at hsos_nn
  have hcard_pos : 0 < Fintype.card G₀ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hfac_pos : (0 : ℝ) < ((D * (2 * Fintype.card G₀) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hD (Nat.mul_pos (by decide : 0 < 2) hcard_pos)
  exact nonneg_of_mul_nonneg_right hsos_nn hfac_pos

/-! ## 6. Fast Kernel Utilities: Lehmer Enumeration, Chunked Steps & Sparse Balance Bridge -/

private lemma list_drop_drop_add {α : Type*} (l : List α) (s k : Nat) :
    (l.drop s).drop k = l.drop (s + k) := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    cases l with
    | nil => simp
    | cons _ xs => simp [Nat.succ_add, ih]

/-- Chain one chunk of `k` rows of `accumTerm` starting at offset `s`. -/
lemma accumTerm_step_eq (d : Nat) (orb : Nat → Nat) (l : List Entry5)
    (s k : Nat) (t t' tgt : IntTree)
    (hstep : accumTermSteps d orb k (l.drop s) t = t')
    (hrest : accumTerm d orb (l.drop (s + k)) t' = tgt) :
    accumTerm d orb (l.drop s) t = tgt := by
  rw [accumTerm_eq_steps d orb k, hstep, list_drop_drop_add]
  exact hrest

/-- Base-6 code of `(σ 0, σ 1, σ 2, σ 3, σ 4)` (uniquely determines `σ ∈ Perm (Fin 6)`). -/
def perm6Code5 (σ : Equiv.Perm (Fin 6)) : Nat :=
  (σ 0).1 + 6 * (σ 1).1 + 36 * (σ 2).1 + 216 * (σ 3).1 + 1296 * (σ 4).1

lemma perm6Code5_injective : Function.Injective perm6Code5 := by
  intro σ τ h
  have h0 : (σ 0).1 = (τ 0).1 := by
    unfold perm6Code5 at h
    have := (σ 0).2; have := (σ 1).2; have := (σ 2).2; have := (σ 3).2; have := (σ 4).2
    have := (τ 0).2; have := (τ 1).2; have := (τ 2).2; have := (τ 3).2; have := (τ 4).2
    omega
  have h1 : (σ 1).1 = (τ 1).1 := by
    unfold perm6Code5 at h
    have := (σ 0).2; have := (σ 1).2; have := (σ 2).2; have := (σ 3).2; have := (σ 4).2
    have := (τ 0).2; have := (τ 1).2; have := (τ 2).2; have := (τ 3).2; have := (τ 4).2
    omega
  have h2 : (σ 2).1 = (τ 2).1 := by
    unfold perm6Code5 at h
    have := (σ 0).2; have := (σ 1).2; have := (σ 2).2; have := (σ 3).2; have := (σ 4).2
    have := (τ 0).2; have := (τ 1).2; have := (τ 2).2; have := (τ 3).2; have := (τ 4).2
    omega
  have h3 : (σ 3).1 = (τ 3).1 := by
    unfold perm6Code5 at h
    have := (σ 0).2; have := (σ 1).2; have := (σ 2).2; have := (σ 3).2; have := (σ 4).2
    have := (τ 0).2; have := (τ 1).2; have := (τ 2).2; have := (τ 3).2; have := (τ 4).2
    omega
  have h4 : (σ 4).1 = (τ 4).1 := by
    unfold perm6Code5 at h
    have := (σ 0).2; have := (σ 1).2; have := (σ 2).2; have := (σ 3).2; have := (σ 4).2
    have := (τ 0).2; have := (τ 1).2; have := (τ 2).2; have := (τ 3).2; have := (τ 4).2
    omega
  have hsum_σ : ∑ i : Fin 6, (σ i).1 = ∑ i : Fin 6, i.1 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have hsum_τ : ∑ i : Fin 6, (τ i).1 = ∑ i : Fin 6, i.1 := Fintype.sum_equiv τ _ _ (fun _ => rfl)
  have hsum_eq : ∑ i : Fin 6, (σ i).1 = ∑ i : Fin 6, (τ i).1 := hsum_σ.trans hsum_τ.symm
  simp only [Fin.sum_univ_six] at hsum_eq
  have h5 : (σ 5).1 = (τ 5).1 := by omega
  exact Equiv.ext fun i => Fin.ext (by fin_cases i <;> assumption)

/-- Decode a Lehmer code `(a, b, c, d, e)` into the 6 image values `(σ 0, ..., σ 5)`. -/
def lehmer6Tuple (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) :
    Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  let l0 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  let p0 := l0.getD a.1 0; let l1 := l0.eraseIdx a.1
  let p1 := l1.getD b.1 0; let l2 := l1.eraseIdx b.1
  let p2 := l2.getD c.1 0; let l3 := l2.eraseIdx c.1
  let p3 := l3.getD d.1 0; let l4 := l3.eraseIdx d.1
  let p4 := l4.getD e.1 0; let p5 := (l4.eraseIdx e.1).getD 0 0
  (p0, p1, p2, p3, p4, p5)

def fin6Fun (p0 p1 p2 p3 p4 p5 : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4
  | ⟨5, _⟩ => p5

def fin6InvFun (p0 p1 p2 p3 p4 _p5 : Fin 6) (y : Fin 6) : Fin 6 :=
  if y = p0 then 0 else if y = p1 then 1 else if y = p2 then 2
  else if y = p3 then 3 else if y = p4 then 4 else 5

private lemma lehmer6_inv_ok (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) :
    let t := lehmer6Tuple a b c d e
    let f := fin6Fun t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
    let g := fin6InvFun t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
    (∀ x : Fin 6, g (f x) = x) ∧ (∀ y : Fin 6, f (g y) = y) := by
  revert b c d e
  fin_cases a <;> decide

/-- Explicit Lehmer-code construction of a permutation in `Equiv.Perm (Fin 6)`. -/
def perm6OfLehmer (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) :
    Equiv.Perm (Fin 6) :=
  let t := lehmer6Tuple a b c d e
  ⟨fin6Fun t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2,
   fin6InvFun t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2,
   (lehmer6_inv_ok a b c d e).1,
   (lehmer6_inv_ok a b c d e).2⟩

private def perm6LehmerNats (σ : Equiv.Perm (Fin 6)) : Nat × Nat × Nat × Nat × Nat :=
  let s0 := (σ 0).1; let s1 := (σ 1).1; let s2 := (σ 2).1; let s3 := (σ 3).1; let s4 := (σ 4).1
  let b := s1 - (if s0 < s1 then 1 else 0)
  let c := s2 - (if s0 < s2 then 1 else 0) - (if s1 < s2 then 1 else 0)
  let d := s3 - (if s0 < s3 then 1 else 0) - (if s1 < s3 then 1 else 0) - (if s2 < s3 then 1 else 0)
  let e := s4 - (if s0 < s4 then 1 else 0) - (if s1 < s4 then 1 else 0) - (if s2 < s4 then 1 else 0) - (if s3 < s4 then 1 else 0)
  (s0, b, c, d, e)

private lemma perm6LehmerNats_ofLehmer (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) :
    perm6LehmerNats (perm6OfLehmer a b c d e) = (a.1, b.1, c.1, d.1, e.1) := by
  revert b c d e
  fin_cases a <;> decide

/-- Bijection `(Fin 6 × Fin 5 × Fin 4 × Fin 3 × Fin 2) ≃ Equiv.Perm (Fin 6)` via Lehmer codes. -/
noncomputable def perm6LehmerEquiv :
    (Fin 6 × Fin 5 × Fin 4 × Fin 3 × Fin 2) ≃ Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (fun t => perm6OfLehmer t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro ⟨a₁, b₁, c₁, d₁, e₁⟩ ⟨a₂, b₂, c₂, d₂, e₂⟩ h
      have h1 := congr_arg perm6LehmerNats h
      rw [perm6LehmerNats_ofLehmer, perm6LehmerNats_ofLehmer] at h1
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨ha, hb, hc, hd, he⟩
      exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Prod.ext (Fin.ext hc)
        (Prod.ext (Fin.ext hd) (Fin.ext he))))
    · simp [Fintype.card_perm, Nat.factorial]

private lemma foldl_tree_eval {α : Type*} (d : Nat) (val : Nat → ℂ)
    (l : List α) (step : IntTree → α → IntTree) (f : α → ℂ)
    (hstep : ∀ x ∈ l, ∀ t : IntTree, t.isDepth d →
      (step t x).isDepth d ∧ IntTree.evalTree d (step t x) val = IntTree.evalTree d t val + f x)
    (t₀ : IntTree) (ht₀ : t₀.isDepth d) :
    (l.foldl step t₀).isDepth d ∧
    IntTree.evalTree d (l.foldl step t₀) val = IntTree.evalTree d t₀ val + (l.map f).sum := by
  induction l generalizing t₀ with
  | nil => simp [ht₀]
  | cons x xs ih =>
    have hx := hstep x (by simp) t₀ ht₀
    have hrec := ih (fun y hy => hstep y (by simp [hy])) _ hx.1
    refine ⟨hrec.1, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hrec.2, hx.2]
    ring

/-- Accumulate one Lehmer slice `a : Fin 6` (120 permutations) of the target polynomial into a
depth-`d` `IntTree`. Skips `accumPermMasks` whenever `c_perm σ = 0`. -/
def accumTargetSlice (d : Nat) (orb : Nat → Nat) (c_perm : Equiv.Perm (Fin 6) → ℤ)
    (a : Fin 6) : IntTree :=
  (List.finRange 5).foldl (fun t1 b =>
  (List.finRange 4).foldl (fun t2 c =>
  (List.finRange 3).foldl (fun t3 d' =>
  (List.finRange 2).foldl (fun t4 e =>
    let σ := perm6OfLehmer a b c d' e
    let cp := c_perm σ
    if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t3) t2) t1) (IntTree.zero d)

lemma accumTargetSlice_eval (d : Nat) (orb : Nat → Nat) (c_perm : Equiv.Perm (Fin 6) → ℤ)
    (horb_lt : ∀ c : Nat, c < 7776 → IsValidMatching (matchingOfCode c) → orb c < 2 ^ d)
    (a : Fin 6) (val : Nat → ℂ) :
    (accumTargetSlice d orb c_perm a).isDepth d ∧
    IntTree.evalTree d (accumTargetSlice d orb c_perm a) val =
      ∑ b : Fin 5, ∑ c : Fin 4, ∑ d' : Fin 3, ∑ e : Fin 2, ∑ mask : Fin 32,
        if permMaskValid (perm6OfLehmer a b c d' e) mask then
          (c_perm (perm6OfLehmer a b c d' e) : ℂ) * val (orb (permMaskCode (perm6OfLehmer a b c d' e) mask))
        else 0 := by
  have he : ∀ (b : Fin 5) (c : Fin 4) (d' : Fin 3) (e : Fin 2) (t : IntTree), t.isDepth d →
      let σ := perm6OfLehmer a b c d' e
      let cp := c_perm σ
      let res := if cp == 0 then t else accumPermMasks d orb σ cp t
      res.isDepth d ∧
      IntTree.evalTree d res val = IntTree.evalTree d t val +
        ∑ mask : Fin 32, if permMaskValid σ mask then (cp : ℂ) * val (orb (permMaskCode σ mask)) else 0 := by
    intro b c d' e t ht
    dsimp only
    by_cases h0 : c_perm (perm6OfLehmer a b c d' e) = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, ite_self,
        Finset.sum_const_zero, add_zero, ht, and_self]
    · have hbeq : (c_perm (perm6OfLehmer a b c d' e) == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact accumPermMasks_eval d orb val _ _ t ht fun mask _ =>
        horb_lt _ (permMaskCode_lt _ mask) (permMaskCode_isValid _ mask)
  have hd' : ∀ (b : Fin 5) (c : Fin 4) (d' : Fin 3) (t : IntTree), t.isDepth d →
      ((List.finRange 2).foldl (fun t4 e =>
        let σ := perm6OfLehmer a b c d' e
        let cp := c_perm σ
        if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t).isDepth d ∧
      IntTree.evalTree d ((List.finRange 2).foldl (fun t4 e =>
        let σ := perm6OfLehmer a b c d' e
        let cp := c_perm σ
        if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t) val =
        IntTree.evalTree d t val +
        ∑ e : Fin 2, ∑ mask : Fin 32,
          if permMaskValid (perm6OfLehmer a b c d' e) mask then
            (c_perm (perm6OfLehmer a b c d' e) : ℂ) * val (orb (permMaskCode (perm6OfLehmer a b c d' e) mask))
          else 0 := fun b c d' t ht => by
    have h := foldl_tree_eval d val (List.finRange 2) _ _ (fun e _ t' ht' => he b c d' e t' ht') t ht
    refine ⟨h.1, ?_⟩
    rw [h.2, ← Fin.sum_univ_def]
  have hc : ∀ (b : Fin 5) (c : Fin 4) (t : IntTree), t.isDepth d →
      ((List.finRange 3).foldl (fun t3 d' =>
        (List.finRange 2).foldl (fun t4 e =>
          let σ := perm6OfLehmer a b c d' e
          let cp := c_perm σ
          if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t3) t).isDepth d ∧
      IntTree.evalTree d ((List.finRange 3).foldl (fun t3 d' =>
        (List.finRange 2).foldl (fun t4 e =>
          let σ := perm6OfLehmer a b c d' e
          let cp := c_perm σ
          if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t3) t) val =
        IntTree.evalTree d t val +
        ∑ d' : Fin 3, ∑ e : Fin 2, ∑ mask : Fin 32,
          if permMaskValid (perm6OfLehmer a b c d' e) mask then
            (c_perm (perm6OfLehmer a b c d' e) : ℂ) * val (orb (permMaskCode (perm6OfLehmer a b c d' e) mask))
          else 0 := fun b c t ht => by
    have h := foldl_tree_eval d val (List.finRange 3) _ _ (fun d' _ t' ht' => hd' b c d' t' ht') t ht
    refine ⟨h.1, ?_⟩
    rw [h.2, ← Fin.sum_univ_def]
  have hb : ∀ (b : Fin 5) (t : IntTree), t.isDepth d →
      ((List.finRange 4).foldl (fun t2 c =>
        (List.finRange 3).foldl (fun t3 d' =>
          (List.finRange 2).foldl (fun t4 e =>
            let σ := perm6OfLehmer a b c d' e
            let cp := c_perm σ
            if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t3) t2) t).isDepth d ∧
      IntTree.evalTree d ((List.finRange 4).foldl (fun t2 c =>
        (List.finRange 3).foldl (fun t3 d' =>
          (List.finRange 2).foldl (fun t4 e =>
            let σ := perm6OfLehmer a b c d' e
            let cp := c_perm σ
            if cp == 0 then t4 else accumPermMasks d orb σ cp t4) t3) t2) t) val =
        IntTree.evalTree d t val +
        ∑ c : Fin 4, ∑ d' : Fin 3, ∑ e : Fin 2, ∑ mask : Fin 32,
          if permMaskValid (perm6OfLehmer a b c d' e) mask then
            (c_perm (perm6OfLehmer a b c d' e) : ℂ) * val (orb (permMaskCode (perm6OfLehmer a b c d' e) mask))
          else 0 := fun b t ht => by
    have h := foldl_tree_eval d val (List.finRange 4) _ _ (fun c _ t' ht' => hc b c t' ht') t ht
    refine ⟨h.1, ?_⟩
    rw [h.2, ← Fin.sum_univ_def]
  unfold accumTargetSlice
  have h := foldl_tree_eval d val (List.finRange 5) _ _
    (fun b _ t' ht' => hb b t' ht') (IntTree.zero d) (IntTree.zero_isDepth d)
  refine ⟨h.1, ?_⟩
  rw [h.2, IntTree.evalTree_zero, zero_add, ← Fin.sum_univ_def]

/-- Assemble the 6 Lehmer target slices into the full target tree identity. -/
theorem evalTree_target_of_chunks (d : Nat) (orb : Nat → Nat) (c_perm : Equiv.Perm (Fin 6) → ℤ)
    (horb_lt : ∀ c : Nat, c < 7776 → IsValidMatching (matchingOfCode c) → orb c < 2 ^ d)
    (ch0 ch1 ch2 ch3 ch4 ch5 tot : List (Nat × ℤ))
    (h0 : accumTargetSlice d orb c_perm 0 = IntTree.ofSparse d ch0)
    (h1 : accumTargetSlice d orb c_perm 1 = IntTree.ofSparse d ch1)
    (h2 : accumTargetSlice d orb c_perm 2 = IntTree.ofSparse d ch2)
    (h3 : accumTargetSlice d orb c_perm 3 = IntTree.ofSparse d ch3)
    (h4 : accumTargetSlice d orb c_perm 4 = IntTree.ofSparse d ch4)
    (h5 : accumTargetSlice d orb c_perm 5 = IntTree.ofSparse d ch5)
    (htot : IntTree.add (IntTree.ofSparse d ch0)
      (IntTree.add (IntTree.ofSparse d ch1)
        (IntTree.add (IntTree.ofSparse d ch2)
          (IntTree.add (IntTree.ofSparse d ch3)
            (IntTree.add (IntTree.ofSparse d ch4)
              (IntTree.ofSparse d ch5))))) = IntTree.ofSparse d tot)
    (val : Nat → ℂ) :
    IntTree.evalTree d (IntTree.ofSparse d tot) val =
      ∑ σ : Equiv.Perm (Fin 6), ∑ mask : Fin 32,
        if permMaskValid σ mask then (c_perm σ : ℂ) * val (orb (permMaskCode σ mask)) else 0 := by
  rw [← htot]
  have hd0 := IntTree.ofSparse_isDepth d ch0
  have hd1 := IntTree.ofSparse_isDepth d ch1
  have hd2 := IntTree.ofSparse_isDepth d ch2
  have hd3 := IntTree.ofSparse_isDepth d ch3
  have hd4 := IntTree.ofSparse_isDepth d ch4
  have hd5 := IntTree.ofSparse_isDepth d ch5
  rw [IntTree.evalTree_add hd0 (IntTree.add_isDepth hd1 (IntTree.add_isDepth hd2 (IntTree.add_isDepth hd3 (IntTree.add_isDepth hd4 hd5)))),
      IntTree.evalTree_add hd1 (IntTree.add_isDepth hd2 (IntTree.add_isDepth hd3 (IntTree.add_isDepth hd4 hd5))),
      IntTree.evalTree_add hd2 (IntTree.add_isDepth hd3 (IntTree.add_isDepth hd4 hd5)),
      IntTree.evalTree_add hd3 (IntTree.add_isDepth hd4 hd5),
      IntTree.evalTree_add hd4 hd5,
      ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  rw [(accumTargetSlice_eval d orb c_perm horb_lt 0 val).2,
      (accumTargetSlice_eval d orb c_perm horb_lt 1 val).2,
      (accumTargetSlice_eval d orb c_perm horb_lt 2 val).2,
      (accumTargetSlice_eval d orb c_perm horb_lt 3 val).2,
      (accumTargetSlice_eval d orb c_perm horb_lt 4 val).2,
      (accumTargetSlice_eval d orb c_perm horb_lt 5 val).2]
  symm
  rw [← Fintype.sum_equiv perm6LehmerEquiv _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_six, perm6LehmerEquiv, Equiv.ofBijective_apply]
  ring

/-- Fast sparse weighted accumulator: adds `(tm.weight : ℤ) * v` for each `(o, v) ∈ tm.hist`
directly into a single depth-`d` `IntTree`. -/
def accumWeightedSparse (d : Nat) (terms : List Rank1Term) : IntTree :=
  terms.foldl (fun acc tm =>
    tm.hist.foldl (fun t p => t.addAt d p.1 ((tm.weight : ℤ) * p.2)) acc) (IntTree.zero d)

lemma get_accumWeightedSparse (d : Nat) (terms : List Rank1Term)
    (hbnd : ∀ tm ∈ terms, ∀ p ∈ tm.hist, p.1 < 2 ^ d)
    {o : Nat} (ho : o < 2 ^ d) :
    (accumWeightedSparse d terms).get d o =
      (terms.map fun tm => (tm.weight : ℤ) * (IntTree.ofSparse d tm.hist).get d o).sum := by
  suffices h : ∀ (l : List Rank1Term) (acc : IntTree), acc.isDepth d →
      (∀ tm ∈ l, ∀ p ∈ tm.hist, p.1 < 2 ^ d) →
      (l.foldl (fun a tm => tm.hist.foldl (fun t p => t.addAt d p.1 ((tm.weight : ℤ) * p.2)) a) acc).get d o =
      acc.get d o + (l.map fun tm => (tm.weight : ℤ) * (IntTree.ofSparse d tm.hist).get d o).sum by
    have h0 := h terms (IntTree.zero d) (IntTree.zero_isDepth d) hbnd
    simpa [accumWeightedSparse, IntTree.get_zero] using h0
  intro l
  induction l with
  | nil => intro acc _ _; simp
  | cons tm tms ih =>
    intro acc hacc hsub
    have htm := IntTree.get_foldl_addAt d (tm.weight : ℤ) tm.hist (hsub tm (by simp)) acc hacc
    have hrec := ih _ htm.1 (fun x hx => hsub x (by simp [hx]))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hrec, htm.2 o ho,
      IntTree.get_ofSparse d tm.hist (hsub tm (by simp)) ho]
    ring

/-- Combined admissibility, orbit-bound, and histogram-tree check for a `Rank1Term`. -/
def checkRank1Term (d : Nat) (orb : Nat → Nat) (tm : Rank1Term) : Bool :=
  tm.entries.all (Entry5.admissible tm.J tm.p tm.q) &&
  tm.hist.all (fun p => decide (p.1 < 2 ^ d)) &&
  (accumTerm d orb tm.entries (IntTree.zero d) == IntTree.ofSparse d tm.hist)

/-- Admissibility + orbit-bound check (for large terms whose `accumTerm` equality is proved via
chunked `accumTerm_step_eq` lemmas). -/
def checkRank1TermMeta (d : Nat) (tm : Rank1Term) : Bool :=
  tm.entries.all (Entry5.admissible tm.J tm.p tm.q) &&
  tm.hist.all (fun p => decide (p.1 < 2 ^ d))

lemma checkRank1Term_sound {d : Nat} {orb : Nat → Nat} {tm : Rank1Term}
    (h : checkRank1Term d orb tm = true) :
    tm.entries.all (Entry5.admissible tm.J tm.p tm.q) = true ∧
    (∀ p ∈ tm.hist, p.1 < 2 ^ d) ∧
    accumTerm d orb tm.entries (IntTree.zero d) = IntTree.ofSparse d tm.hist := by
  unfold checkRank1Term at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨List.all_eq_true.mpr h.1.1, h.1.2, h.2⟩

lemma checkRank1TermMeta_sound {d : Nat} {tm : Rank1Term}
    (h : checkRank1TermMeta d tm = true) :
    tm.entries.all (Entry5.admissible tm.J tm.p tm.q) = true ∧
    (∀ p ∈ tm.hist, p.1 < 2 ^ d) := by
  unfold checkRank1TermMeta at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨List.all_eq_true.mpr h.1, h.2⟩

/-- Fast wrapper around `master_rank1_schur` using `accumWeightedSparse` tree balance. -/
theorem master_rank1_schur_fast
    (G₀ : Subgroup (Equiv.Perm (Fin 5)))
    (c_perm : Equiv.Perm (Fin 6) → ℤ)
    (hconj : ∀ (g : G₀) (σ : Equiv.Perm (Fin 6)),
      c_perm (liftPerm0 g.1 * σ * (liftPerm0 g.1)⁻¹) = c_perm σ)
    (hinv : ∀ σ : Equiv.Perm (Fin 6), c_perm σ⁻¹ = c_perm σ)
    (d : Nat) (orb : Nat → Nat) (rep : Nat → Nat)
    (horb_sound : ∀ c : Nat, c < 7776 → IsValidMatching (matchingOfCode c) →
      orb c < 2 ^ d ∧ ∃ (g₀ : G₀) (tr₀ : Bool), actCode g₀.1 tr₀ c = rep (orb c))
    (D : ℕ) (hD : 0 < D)
    (targetTree : IntTree) (htgt_depth : targetTree.isDepth d)
    (htarget : ∀ val : Nat → ℂ,
      IntTree.evalTree d targetTree val =
        ∑ σ : Equiv.Perm (Fin 6), ∑ mask : Fin 32,
          if permMaskValid σ mask then (c_perm σ : ℂ) * val (orb (permMaskCode σ mask)) else 0)
    (terms : List Rank1Term)
    (hterms_ok : ∀ tm ∈ terms,
      tm.entries.all (Entry5.admissible tm.J tm.p tm.q) = true ∧
      (∀ p ∈ tm.hist, p.1 < 2 ^ d) ∧
      accumTerm d orb tm.entries (IntTree.zero d) = IntTree.ofSparse d tm.hist)
    (hbalance : accumWeightedSparse d terms = targetTree.scale (D : ℤ))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ σ : Equiv.Perm (Fin 6), (c_perm σ : ℂ) * permProd A σ).re := by
  refine master_rank1_schur G₀ c_perm hconj hinv d orb rep horb_sound D hD targetTree htarget
    terms (fun tm htm => (hterms_ok tm htm).1) (fun tm htm => (hterms_ok tm htm).2.2) ?_ hA
  intro o ho
  have ho_lt : o < 2 ^ d := Finset.mem_range.mp ho
  rw [← get_accumWeightedSparse d terms (fun tm htm => (hterms_ok tm htm).2.1) ho_lt,
      hbalance, IntTree.get_scale htgt_depth]

end LiebOrder6
