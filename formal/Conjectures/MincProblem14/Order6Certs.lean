import Conjectures.MincProblem14.Defs
import Conjectures.CholletOrder10.BernsteinReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort

/-!
# Minc Problem 14 (`C_6` and `C_7`): Exact Zero-Float Certificates in Lean 4

This file proves in kernel-checked arithmetic (`0 sorry`, `0 axiom`, `0 native_decide`):
1. **Ryser's Formula & Exact Stationary Permanents**:
   - `ryser_eq_permanent` for arbitrary `n` and `CommRing R`.
   - `per_XStar_6 : (XStar 6).permanent = 4600150423 / 274877906944`.
   - `per_XStar_7 : (XStar 7).permanent = 46134598580990973 / 7032365665416200000`.
2. **Symmetric Boundary-Face Certificates (`C_6` and `C_7`)**:
   - 1D `F_2^(S_4 × Z_2)` (`x_{12}=0`, `r_1=r_2`) strictly `> per(X*(6))` on `[0, 1/2]`
     certified in 2 exact rational Bernstein subintervals `[0, 1/4]` and `[1/4, 1/2]`.
   - 2D `F_2^(S_4)` (`x_{12}=0`, independent `t_1, t_2 ≥ 0, t_1+t_2 ≤ 1`) strictly `> per(X*(6))`
     certified via Duffy square reparameterization in 4 exact 2D Bernstein boxes.
   - 2D `F_2^(S_5)` for `C_7` strictly `> per(X*(7))` certified via Duffy square
     reparameterization in 4 exact 2D Bernstein boxes.
3. **`S_5`-Isotypic Hessian Positivity & Strict Local Minimality Ball `B(X*(6), 1/35)`**:
   - Exact 20D mutually orthogonal rational eigenbasis of `T Ω(C_6)` with spanning witness.
   - `hessian_XStar_6_lower_bound`: `λ_min = 4615187 / 243269632`.
   - `XStar_6_strict_local_min_ball`: `(XStar 6).permanent < (XStar 6 + Δ).permanent` for all
     `Δ ∈ T Ω(C_6)` with `0 < ‖Δ‖_F^2 ≤ (1/35)^2`.
-/

open scoped Matrix BigOperators
open Matrix Finset CholletOrder10

namespace MincProblem14

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ## Section 1: Ryser's Formula & Exact Stationary Permanents (`XStar 6`, `XStar 7`) -/

/-- Ryser's alternating row-sum permanent expression over subsets `S : Finset (Fin n)`. -/
def ryserSum {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, M i j

theorem ryser_eq_permanent {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = ryserSum M := by
  classical
  rw [← Matrix.permanent_transpose]
  unfold ryserSum Matrix.permanent
  have hprod : ∀ S : Finset (Fin n),
      (∏ i : Fin n, ∑ j ∈ S, M i j) =
        ∑ f : Fin n → Fin n, if (∀ i : Fin n, f i ∈ S) then ∏ i : Fin n, M i (f i) else 0 := by
    intro S
    have hrow : ∀ i : Fin n,
        (∑ j ∈ S, M i j) = ∑ j : Fin n, (if j ∈ S then M i j else 0) := by
      intro i
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ S), M i j) =
          ∑ j ∈ S, M i j := Finset.sum_congr (by ext j; simp) fun _ _ => rfl
      rw [← h1, Finset.sum_filter]
    simp_rw [hrow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∀ i : Fin n, f i ∈ S
    · rw [if_pos hf]
      exact Finset.prod_congr rfl fun i _ => if_pos (hf i)
    · rw [if_neg hf]
      push Not at hf
      obtain ⟨i₀, hi₀⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ f : Fin n → Fin n,
      (∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) *
        if (∀ i : Fin n, f i ∈ S) then ∏ i : Fin n, M i (f i) else 0) =
      (if Function.Bijective f then ∏ i : Fin n, M i (f i) else 0) := by
    intro f
    have hsub : (∀ i : Fin n, f i ∈ (Finset.univ : Finset (Fin n))) ↔ True := by simp
    have hmul : ∀ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) *
          (if (∀ i : Fin n, f i ∈ S) then ∏ i : Fin n, M i (f i) else 0) =
        (∏ i : Fin n, M i (f i)) *
          (if (Finset.image f Finset.univ ⊆ S) then (-1 : R) ^ (n - S.card) else 0) := by
      intro S
      have him : (∀ i : Fin n, f i ∈ S) ↔ Finset.image f Finset.univ ⊆ S := by
        simp [Finset.subset_iff]
      by_cases hfS : ∀ i : Fin n, f i ∈ S
      · simp [hfS, him.mp hfS, mul_comm]
      · have him' : ¬ Finset.image f Finset.univ ⊆ S := fun h => hfS (him.mpr h)
        simp [hfS, him']
    simp_rw [hmul, ← Finset.mul_sum]
    set A : Finset (Fin n) := Finset.image f Finset.univ
    let B : Finset (Fin n) := Finset.univ \ A
    have hfilt : (∑ S : Finset (Fin n), if A ⊆ S then (-1 : R) ^ (n - S.card) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S), (-1 : R) ^ (n - S.card) := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    have hpow : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S),
        (-1 : R) ^ (n - S.card)) =
        ∑ T ∈ B.powerset, (-1 : R) ^ T.card := by
      refine Finset.sum_bij' (fun S _ => Finset.univ \ S) (fun T _ => Finset.univ \ T)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        have hAS : A ⊆ S := (Finset.mem_filter.mp hS).2
        intro x hx
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact fun hxA => hx (hAS hxA)
      · intro T hT
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_powerset] at hT
        intro x hxA
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hxT
        have := hT hxT
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        exact this hxA
      · intro S _
        ext x; simp
      · intro T _
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      · intro S _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    have hsumT : (∑ T ∈ B.powerset, (-1 : R) ^ T.card) = if B = ∅ then (1 : R) else 0 := by
      have h1 := Finset.sum_pow_mul_eq_add_pow (-1 : R) (1 : R) B
      simp only [one_pow, mul_one, neg_add_cancel] at h1
      by_cases hB : B = ∅
      · rw [if_pos hB, hB]; simp
      · have hpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
        rw [if_neg hB, h1, zero_pow hpos.ne']
    rw [hsumT]
    have hB_iff : B = ∅ ↔ Function.Bijective f := by
      have hsurj : B = ∅ ↔ Function.Surjective f := by
        rw [show B = Finset.univ \ A from rfl, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff]
        constructor
        · intro h y
          have hy : y ∈ A := h ▸ Finset.mem_univ y
          simpa [A] using hy
        · intro h
          ext y
          simpa [A] using h y
      exact hsurj.trans Finite.surjective_iff_bijective
    by_cases hbij : Function.Bijective f
    · rw [if_pos (hB_iff.mpr hbij), mul_one, if_pos hbij]
    · rw [if_neg (mt hB_iff.mp hbij), mul_zero, if_neg hbij]
  simp_rw [hswap]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun σ _ => ⇑σ)
    (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    ?_ ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro _ _
    exact Finset.mem_univ _
  · intro σ _
    ext x; rfl
  · intro f _
    ext x; rfl
  · intro σ _
    simp [Matrix.transpose_apply]

theorem RingHom.map_permanent {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map φ).permanent = φ M.permanent := by
  simp only [Matrix.permanent, map_sum, map_prod, Matrix.map_apply]

/-- Canonical list of all Boolean indicator functions `Fin n → Bool` with no duplicates. -/
def allBools : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    let prev := allBools n
    prev.map (fun f => Fin.cases false f) ++ prev.map (fun f => Fin.cases true f)

lemma mem_allBools : ∀ (n : ℕ) (f : Fin n → Bool), f ∈ allBools n
  | 0, f => by
    simp only [allBools, List.mem_singleton]
    ext i; exact i.elim0
  | n + 1, f => by
    simp only [allBools, List.mem_append, List.mem_map]
    have hf : f = Fin.cases (f 0) (fun i => f i.succ) := by
      ext i; refine Fin.cases rfl (fun j => rfl) i
    cases h0 : f 0
    · left
      refine ⟨fun i => f i.succ, mem_allBools n _, ?_⟩
      rw [← h0, ← hf]
    · right
      refine ⟨fun i => f i.succ, mem_allBools n _, ?_⟩
      rw [← h0, ← hf]

lemma nodup_allBools : ∀ (n : ℕ), (allBools n).Nodup
  | 0 => by simp [allBools]
  | n + 1 => by
    have ih := nodup_allBools n
    simp only [allBools, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map (fun f g h => by
        ext i; exact congrFun h i.succ)
    · exact ih.map (fun f g h => by
        ext i; exact congrFun h i.succ)
    · intro x hx1 y hx2 hxy
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨f, _, rfl⟩
      rcases hx2 with ⟨g, _, rfl⟩
      have h0 : (Fin.cases false f : Fin (n + 1) → Bool) 0 =
          (Fin.cases true g : Fin (n + 1) → Bool) 0 := congrFun hxy 0
      simp at h0

/-- Executable Ryser sum over any `CommRing R` using `allBools n`. -/
def ryserExec {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ((allBools n).map (fun S =>
    let pop := (List.finRange n).foldl (fun c j => if S j then c + 1 else c) 0
    let sgn : R := if (n - pop) % 2 == 1 then -1 else 1
    let prod := (List.finRange n).foldl (fun p i =>
      let rs := (List.finRange n).foldl (fun s j => if S j then s + M i j else s) 0
      p * rs) 1
    sgn * prod)).sum

private lemma foldl_add_list {α R : Type*} [AddCommMonoid R] (l : List α) (f : α → R) (init : R) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, add_assoc]

private lemma foldl_mul_list {α R : Type*} [Monoid R] (l : List α) (f : α → R) (init : R) :
    l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, mul_assoc]

private lemma foldl_count_finRange {n : ℕ} (S : Fin n → Bool) (init : ℕ) :
    (List.finRange n).foldl (fun c j => if S j then c + 1 else c) init =
      init + (Finset.univ.filter (fun j : Fin n => S j = true)).card := by
  have hfun : (fun c (j : Fin n) => if S j then c + 1 else c) =
      (fun c j => c + (if S j = true then 1 else 0)) := by
    ext c j; cases S j <;> simp
  rw [hfun, foldl_add_list]
  congr 1
  have hsum : ((List.finRange n).map (fun j : Fin n => if S j = true then (1 : ℕ) else 0)).sum =
      ∑ j : Fin n, if S j = true then (1 : ℕ) else 0 := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    simp [List.toFinset_finRange]
  rw [hsum, Finset.card_eq_sum_ones, ← Finset.sum_filter]

theorem ryserExec_eq_ryserSum {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    ryserExec M = ryserSum M := by
  classical
  unfold ryserExec ryserSum
  have hrhs : ∀ (S : Fin n → Bool),
      (let pop := (List.finRange n).foldl (fun c j => if S j then c + 1 else c) 0
       let sgn : R := if (n - pop) % 2 == 1 then -1 else 1
       let prod := (List.finRange n).foldl (fun p i =>
         let rs := (List.finRange n).foldl (fun s j => if S j then s + M i j else s) 0
         p * rs) 1
       sgn * prod) =
      (-1 : R) ^ (n - (Finset.univ.filter (fun j : Fin n => S j = true)).card) *
        ∏ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => S j = true), M i j := by
    intro S
    have hpop : (List.finRange n).foldl (fun c j => if S j then c + 1 else c) 0 =
        (Finset.univ.filter (fun j : Fin n => S j = true)).card := by
      rw [foldl_count_finRange, zero_add]
    have hsgn : (if (n - (Finset.univ.filter (fun j : Fin n => S j = true)).card) % 2 == 1
        then (-1 : R) else 1) =
        (-1 : R) ^ (n - (Finset.univ.filter (fun j : Fin n => S j = true)).card) := by
      set k := n - (Finset.univ.filter (fun j : Fin n => S j = true)).card
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hev : Even k := Nat.even_iff.mpr hk
        simp [hk, hev.neg_one_pow]
      · have hod : Odd k := Nat.odd_iff.mpr hk
        simp [hk, hod.neg_one_pow]
    have hrow : ∀ i : Fin n,
        (List.finRange n).foldl (fun s j => if S j then s + M i j else s) 0 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => S j = true), M i j := by
      intro i
      have hf : (fun s (j : Fin n) => if S j then s + M i j else s) =
          (fun s j => s + if S j = true then M i j else 0) := by
        ext s j; cases S j <;> simp
      rw [hf, foldl_add_list, zero_add]
      have hfin : ((List.finRange n).map (fun j : Fin n => if S j = true then M i j else 0)).sum =
          ∑ j : Fin n, if S j = true then M i j else 0 := by
        rw [← List.sum_toFinset _ (List.nodup_finRange n)]
        simp [List.toFinset_finRange]
      rw [hfin, ← Finset.sum_filter]
    have hprod : (List.finRange n).foldl (fun p i =>
        p * (List.finRange n).foldl (fun s j => if S j then s + M i j else s) 0) 1 =
        ∏ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => S j = true), M i j := by
      simp_rw [hrow, foldl_mul_list, one_mul]
      rw [← List.prod_toFinset _ (List.nodup_finRange n)]
      simp [List.toFinset_finRange]
    dsimp only
    rw [hpop, hsgn, hprod]
  simp_rw [hrhs]
  have hsumL : ((allBools n).map (fun S =>
      (-1 : R) ^ (n - (Finset.univ.filter (fun j : Fin n => S j = true)).card) *
        ∏ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => S j = true), M i j)).sum =
      ∑ S ∈ (allBools n).toFinset,
        (-1 : R) ^ (n - (Finset.univ.filter (fun j : Fin n => S j = true)).card) *
          ∏ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => S j = true), M i j := by
    rw [← List.sum_toFinset _ (nodup_allBools n)]
  rw [hsumL]
  refine Finset.sum_bij'
    (fun S _ => Finset.univ.filter (fun j : Fin n => S j = true))
    (fun T _ => fun j => decide (j ∈ T))
    ?_ ?_ ?_ ?_ ?_
  · intro S _; exact Finset.mem_univ _
  · intro T _; exact List.mem_toFinset.mpr (mem_allBools n _)
  · intro S _; ext j; simp
  · intro T _; ext j; simp
  · intro S _; rfl

theorem ryserExec_eq_permanent {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = ryserExec M :=
  (ryser_eq_permanent M).trans (ryserExec_eq_ryserSum M).symm

/-- Integer scaled matrix `256 • X*(6)` with entries in `{0, 36, 44, 53}`. -/
def XStar6Z : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 36
    else if i.val = 0 ∨ j.val = 0 then 44
    else if i = j then 0
    else 53

/-- Integer scaled matrix `1810 • X*(7)` with entries in `{0, 220, 265, 309}`. -/
def XStar7Z : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 220
    else if i.val = 0 ∨ j.val = 0 then 265
    else if i = j then 0
    else 309

private theorem ryserExec_XStar6Z : ryserExec XStar6Z = 4710554033152 := by
  decide

private theorem ryserExec_XStar7Z : ryserExec XStar7Z = 417518117157968305650 := by
  decide

private lemma XStar6_eq_smul :
    XStar 6 = ((1 / 256 : ℝ)) • (XStar6Z.map (Int.cast : ℤ → ℝ)) := by
  ext i j
  simp only [XStar, brualdiLine, XStar6Z, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    smul_eq_mul, aLine_tStar (by decide : 4 ≤ 6), bLine_tStar (by decide : 4 ≤ 6)]
  have ht : tStar 6 = 9 / 64 := by
    unfold tStar tStarQ D_denom; norm_num [derangement]
  have ha : aStar 6 = 11 / 64 := by
    unfold aStar aStarQ D_denom; norm_num [derangement]
  have hb : bStar 6 = 53 / 256 := by
    unfold bStar bStarQ D_denom; norm_num [derangement]
  rw [ht, ha, hb]
  split_ifs <;> norm_num

private lemma XStar7_eq_smul :
    XStar 7 = ((1 / 1810 : ℝ)) • (XStar7Z.map (Int.cast : ℤ → ℝ)) := by
  ext i j
  simp only [XStar, brualdiLine, XStar7Z, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    smul_eq_mul, aLine_tStar (by decide : 4 ≤ 7), bLine_tStar (by decide : 4 ≤ 7)]
  have ht : tStar 7 = 22 / 181 := by
    unfold tStar tStarQ D_denom; norm_num [derangement]
  have ha : aStar 7 = 53 / 362 := by
    unfold aStar aStarQ D_denom; norm_num [derangement]
  have hb : bStar 7 = 309 / 1810 := by
    unfold bStar bStarQ D_denom; norm_num [derangement]
  rw [ht, ha, hb]
  split_ifs <;> norm_num

theorem per_XStar_6 : (XStar 6).permanent = 4600150423 / 274877906944 := by
  rw [XStar6_eq_smul, Matrix.permanent_smul]
  change (1 / 256 : ℝ) ^ Fintype.card (Fin 6) *
    (XStar6Z.map (Int.castRingHom ℝ)).permanent = 4600150423 / 274877906944
  rw [RingHom.map_permanent (Int.castRingHom ℝ) XStar6Z,
    ryserExec_eq_permanent XStar6Z, ryserExec_XStar6Z]
  norm_num

theorem per_XStar_7 : (XStar 7).permanent = 46134598580990973 / 7032365665416200000 := by
  rw [XStar7_eq_smul, Matrix.permanent_smul]
  change (1 / 1810 : ℝ) ^ Fintype.card (Fin 7) *
    (XStar7Z.map (Int.castRingHom ℝ)).permanent = 46134598580990973 / 7032365665416200000
  rw [RingHom.map_permanent (Int.castRingHom ℝ) XStar7Z,
    ryserExec_eq_permanent XStar7Z, ryserExec_XStar7Z]
  norm_num

/-! ## Section 2: Exact 1D and 2D Bernstein Certificates (`C_6 F_2` and `C_7 F_2`) -/

/-! ### Part 2A: Univariate `IPoly` Ryser Evaluator & 1D `C_6 F_2^(S_4 × Z_2)` Certificate -/

private lemma foldl_add_eval {α : Type*} (l : List α) (f : α → IPoly) (x : ℝ) (init : IPoly) :
    (l.foldl (fun acc a => IPoly.add acc (f a)) init).toPoly.eval x =
      init.toPoly.eval x + (l.map (fun a => (f a).toPoly.eval x)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, IPoly.toPoly_add,
      Polynomial.eval_add]
    ring

private lemma foldl_mul_eval {α : Type*} (l : List α) (f : α → IPoly) (x : ℝ) (init : IPoly) :
    (l.foldl (fun acc a => IPoly.mul acc (f a)) init).toPoly.eval x =
      init.toPoly.eval x * (l.map (fun a => (f a).toPoly.eval x)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, IPoly.toPoly_mul,
      Polynomial.eval_mul]
    ring

/-- Executable Ryser sum over univariate integer polynomials `IPoly`. -/
def ryserPoly1 {n : ℕ} (M : Matrix (Fin n) (Fin n) IPoly) : IPoly :=
  (allBools n).foldl (fun acc S =>
    let pop := (List.finRange n).foldl (fun c j => if S j then c + 1 else c) 0
    let sgn : ℤ := if (n - pop) % 2 == 1 then -1 else 1
    let prod := (List.finRange n).foldl (fun p i =>
      let rs := (List.finRange n).foldl (fun s j => if S j then IPoly.add s (M i j) else s) []
      IPoly.mul p rs) [1]
    IPoly.add acc (IPoly.scale sgn prod)) []

theorem eval_ryserPoly1 {n : ℕ} (M : Matrix (Fin n) (Fin n) IPoly) (x : ℝ) :
    (ryserPoly1 M).toPoly.eval x = ryserExec (M.map (fun p => p.toPoly.eval x)) := by
  unfold ryserPoly1 ryserExec
  rw [foldl_add_eval]
  simp only [IPoly.toPoly_nil, Polynomial.eval_zero, zero_add]
  congr 1
  refine List.map_congr_left fun S _ => ?_
  split_ifs with hpop
  · simp only [IPoly.toPoly_scale, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_neg,
      Int.cast_one]
    congr 1
    rw [foldl_mul_eval]
    simp only [IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero, Polynomial.eval_C,
      Int.cast_one, ← foldl_mul_list (List.finRange n) _ (1 : ℝ)]
    congr 1; funext p i; congr 1
    have hf1 : (fun s (j : Fin n) => if S j then IPoly.add s (M i j) else s) =
        (fun s j => IPoly.add s (if S j then M i j else [])) := by
      ext s j; cases S j <;> cases s <;> rfl
    have hf2 : (fun s (j : Fin n) => if S j then s + M.map (fun p => p.toPoly.eval x) i j else s) =
        (fun s j => s + if S j then (M i j).toPoly.eval x else 0) := by
      ext s j; cases S j <;> simp [Matrix.map_apply]
    rw [hf1, hf2, foldl_add_eval, foldl_add_list]
    simp only [IPoly.toPoly_nil, Polynomial.eval_zero, zero_add]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    cases S j <;> simp
  · simp only [IPoly.toPoly_scale, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_one, one_mul]
    rw [foldl_mul_eval]
    simp only [IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero, Polynomial.eval_C,
      Int.cast_one, ← foldl_mul_list (List.finRange n) _ (1 : ℝ)]
    congr 1; funext p i; congr 1
    have hf1 : (fun s (j : Fin n) => if S j then IPoly.add s (M i j) else s) =
        (fun s j => IPoly.add s (if S j then M i j else [])) := by
      ext s j; cases S j <;> cases s <;> rfl
    have hf2 : (fun s (j : Fin n) => if S j then s + M.map (fun p => p.toPoly.eval x) i j else s) =
        (fun s j => s + if S j then (M i j).toPoly.eval x else 0) := by
      ext s j; cases S j <;> simp [Matrix.map_apply]
    rw [hf1, hf2, foldl_add_eval, foldl_add_list]
    simp only [IPoly.toPoly_nil, Polynomial.eval_zero, zero_add]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    cases S j <;> simp

/-- `S_4`-invariant boundary family `F_2^(S_4)(t_1, t_2)` (`x_{01} = x_{11} = 0`) in `Ω(C_6)`. -/
noncomputable def F2_S4_mat (t1 t2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then t1
    else if i.val = 1 ∧ j.val = 0 then t2
    else if i.val = 0 ∧ 2 ≤ j.val then (1 - t1) / 4
    else if i.val = 1 ∧ 2 ≤ j.val then (1 - t2) / 4
    else if 2 ≤ i.val ∧ j.val = 0 then (1 - t1 - t2) / 4
    else if 2 ≤ i.val ∧ j.val = 1 then 1 / 4
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then (2 + t1 + t2) / 12
    else 0

/-- `S_4 × Z_2`-symmetric line inside `F_2^(S_4)`: `t_1 = t_2 = t`. -/
noncomputable def F2_S4_symm_mat (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  F2_S4_mat t t

private def F2_S4_symm_polyZ : Matrix (Fin 6) (Fin 6) IPoly :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then [0, 12]
    else if i.val = 1 ∧ j.val = 0 then [0, 12]
    else if i.val = 0 ∧ 2 ≤ j.val then [3, -3]
    else if i.val = 1 ∧ 2 ≤ j.val then [3, -3]
    else if 2 ≤ i.val ∧ j.val = 0 then [3, -6]
    else if 2 ≤ i.val ∧ j.val = 1 then [3]
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then [2, 2]
    else []

private def poly1D_C6 : IPoly :=
  [299360026881, -2203318222848, 2899102924800, 14611478740992, -6551972610048, -12408160518144]

private def bern1D_L : IPoly :=
  [306544667526144, 968673872581632, 994791402252288, 471561306384384, 274512668267520, 123205398561792]

private def bern1D_R : IPoly :=
  [123205398561792, 957541317350400, 3203675902715904, 5102704282576896, 3720270440567808, 974497981400064]

private theorem poly1D_C6_eq :
    IPoly.eqBool
      (IPoly.sub (IPoly.scale 67108864 (ryserPoly1 F2_S4_symm_polyZ)) [729 * 4600150423])
      poly1D_C6 = true := by
  decide

private theorem poly1D_C6_pos_check :
    IPoly.checkPosOnIcc 0 1 1 2 poly1D_C6
      [(0, 1, 4, 1, bern1D_L), (1, 2, 4, 1, bern1D_R)] = true := by
  decide

theorem c6_f2_s4z2_gt_XStar6 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (XStar 6).permanent < (F2_S4_symm_mat t).permanent := by
  have hmat : F2_S4_symm_mat t = ((1 / 12 : ℝ)) • (F2_S4_symm_polyZ.map (fun p => p.toPoly.eval t)) := by
    ext i j
    simp only [F2_S4_symm_mat, F2_S4_mat, F2_S4_symm_polyZ, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp [IPoly.toPoly] <;> ring
  have hperm : (F2_S4_symm_mat t).permanent =
      (1 / 12 : ℝ) ^ 6 * (ryserPoly1 F2_S4_symm_polyZ).toPoly.eval t := by
    rw [hmat, Matrix.permanent_smul, Fintype.card_fin, ryserExec_eq_permanent, eval_ryserPoly1]
  have heq : (IPoly.sub (IPoly.scale 67108864 (ryserPoly1 F2_S4_symm_polyZ))
      [729 * 4600150423]).toPoly = poly1D_C6.toPoly :=
    IPoly.toPoly_eq_of_eqBool _ _ poly1D_C6_eq
  have hpos := IPoly.pos_of_checkPosOnIcc 0 1 1 2 poly1D_C6
    [(0, 1, 4, 1, bern1D_L), (1, 2, 4, 1, bern1D_R)] poly1D_C6_pos_check t
    ⟨by norm_num [ht0], by norm_num [ht1]⟩
  rw [← heq, IPoly.toPoly_sub, IPoly.toPoly_scale] at hpos
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, IPoly.toPoly_cons,
    IPoly.toPoly_nil, mul_zero, add_zero] at hpos
  rw [per_XStar_6, hperm]
  push_cast at hpos
  norm_num at hpos hperm ⊢
  linarith

/-! ### Part 2B: Bivariate `IPoly2` Ryser + 2D Bernstein for `C_6 F_2^(S_4)` and `C_7 F_2^(S_5)` -/

/-- Little-endian bivariate integer polynomial `∑ᵢ (pᵢ(Y)) Xⁱ`. -/
abbrev IPoly2 := List IPoly

noncomputable def IPoly2.eval2 (P : IPoly2) (u v : ℝ) : ℝ :=
  match P with
  | [] => 0
  | r :: rs => r.toPoly.eval v + u * IPoly2.eval2 rs u v

@[simp] lemma IPoly2.eval2_nil (u v : ℝ) : IPoly2.eval2 [] u v = 0 := rfl
@[simp] lemma IPoly2.eval2_cons (r : IPoly) (rs : IPoly2) (u v : ℝ) :
    IPoly2.eval2 (r :: rs) u v = r.toPoly.eval v + u * IPoly2.eval2 rs u v := rfl

def IPoly2.allZero : IPoly2 → Bool
  | [] => true
  | r :: rs => r.allZero && IPoly2.allZero rs

lemma IPoly2.eval2_eq_zero_of_allZero (u v : ℝ) :
    ∀ (P : IPoly2), P.allZero = true → P.eval2 u v = 0
  | [], _ => rfl
  | r :: rs, h => by
    simp only [IPoly2.allZero, Bool.and_eq_true] at h
    rw [IPoly2.eval2_cons, IPoly.toPoly_eq_zero_of_allZero r h.1, Polynomial.eval_zero, zero_add,
      IPoly2.eval2_eq_zero_of_allZero u v rs h.2, mul_zero]

def IPoly2.eqBool : IPoly2 → IPoly2 → Bool
  | [], Q => Q.allZero
  | P, [] => P.allZero
  | a :: as, b :: bs => a.eqBool b && IPoly2.eqBool as bs

theorem IPoly2.eval2_eq_of_eqBool (u v : ℝ) :
    ∀ (P Q : IPoly2), IPoly2.eqBool P Q = true → P.eval2 u v = Q.eval2 u v
  | [], Q, h => by rw [IPoly2.eval2_nil, IPoly2.eval2_eq_zero_of_allZero u v Q h]
  | a :: as, [], h => by rw [IPoly2.eval2_nil, IPoly2.eval2_eq_zero_of_allZero u v (a :: as) h]
  | a :: as, b :: bs, h => by
    simp only [IPoly2.eqBool, Bool.and_eq_true] at h
    rw [IPoly2.eval2_cons, IPoly2.eval2_cons, IPoly.toPoly_eq_of_eqBool a b h.1,
      IPoly2.eval2_eq_of_eqBool u v as bs h.2]

def IPoly2.add : IPoly2 → IPoly2 → IPoly2
  | [], Q => Q
  | P, [] => P
  | a :: as, b :: bs => IPoly.add a b :: IPoly2.add as bs

lemma IPoly2.eval2_add (u v : ℝ) :
    ∀ (P Q : IPoly2), (IPoly2.add P Q).eval2 u v = P.eval2 u v + Q.eval2 u v
  | [], Q => by simp [IPoly2.add]
  | a :: as, [] => by simp [IPoly2.add]
  | a :: as, b :: bs => by
    simp only [IPoly2.add, IPoly2.eval2_cons, IPoly.toPoly_add, Polynomial.eval_add,
      IPoly2.eval2_add u v as bs]
    ring

def IPoly2.neg : IPoly2 → IPoly2
  | [] => []
  | a :: as => IPoly.neg a :: IPoly2.neg as

lemma IPoly2.eval2_neg (u v : ℝ) :
    ∀ (P : IPoly2), (IPoly2.neg P).eval2 u v = -(P.eval2 u v)
  | [] => by simp [IPoly2.neg]
  | a :: as => by
    simp only [IPoly2.neg, IPoly2.eval2_cons, IPoly.toPoly_neg, Polynomial.eval_neg,
      IPoly2.eval2_neg u v as]
    ring

def IPoly2.sub : IPoly2 → IPoly2 → IPoly2
  | [], Q => IPoly2.neg Q
  | P, [] => P
  | a :: as, b :: bs => IPoly.sub a b :: IPoly2.sub as bs

lemma IPoly2.eval2_sub (u v : ℝ) :
    ∀ (P Q : IPoly2), (IPoly2.sub P Q).eval2 u v = P.eval2 u v - Q.eval2 u v
  | [], Q => by simp [IPoly2.sub, IPoly2.eval2_neg, sub_eq_add_neg]
  | a :: as, [] => by simp [IPoly2.sub]
  | a :: as, b :: bs => by
    simp only [IPoly2.sub, IPoly2.eval2_cons, IPoly.toPoly_sub, Polynomial.eval_sub,
      IPoly2.eval2_sub u v as bs]
    ring

def IPoly2.scale (k : ℤ) : IPoly2 → IPoly2
  | [] => []
  | a :: as => IPoly.scale k a :: IPoly2.scale k as

lemma IPoly2.eval2_scale (k : ℤ) (u v : ℝ) :
    ∀ (P : IPoly2), (IPoly2.scale k P).eval2 u v = (k : ℝ) * P.eval2 u v
  | [] => by simp [IPoly2.scale]
  | a :: as => by
    simp only [IPoly2.scale, IPoly2.eval2_cons, IPoly.toPoly_scale, Polynomial.eval_mul,
      Polynomial.eval_C, IPoly2.eval2_scale k u v as]
    ring

def IPoly2.scalePoly (c : IPoly) : IPoly2 → IPoly2
  | [] => []
  | a :: as => IPoly.mul c a :: IPoly2.scalePoly c as

lemma IPoly2.eval2_scalePoly (c : IPoly) (u v : ℝ) :
    ∀ (P : IPoly2), (IPoly2.scalePoly c P).eval2 u v = c.toPoly.eval v * P.eval2 u v
  | [] => by simp [IPoly2.scalePoly]
  | a :: as => by
    simp only [IPoly2.scalePoly, IPoly2.eval2_cons, IPoly.toPoly_mul, Polynomial.eval_mul,
      IPoly2.eval2_scalePoly c u v as]
    ring

def IPoly2.mul : IPoly2 → IPoly2 → IPoly2
  | [], _ => []
  | a :: as, Q =>
    if a.allZero then [] :: IPoly2.mul as Q
    else IPoly2.add (IPoly2.scalePoly a Q) ([] :: IPoly2.mul as Q)

lemma IPoly2.eval2_mul (u v : ℝ) :
    ∀ (P Q : IPoly2), (IPoly2.mul P Q).eval2 u v = P.eval2 u v * Q.eval2 u v
  | [], Q => by simp [IPoly2.mul]
  | a :: as, Q => by
    simp only [IPoly2.mul]
    split
    · rename_i ha
      simp only [IPoly2.eval2_cons, IPoly.toPoly_eq_zero_of_allZero a ha, Polynomial.eval_zero,
        zero_add, IPoly2.eval2_mul u v as Q, IPoly.toPoly_nil]
      ring
    · simp only [IPoly2.eval2_add, IPoly2.eval2_scalePoly, IPoly2.eval2_cons, IPoly.toPoly_nil,
        Polynomial.eval_zero, zero_add, IPoly2.eval2_mul u v as Q]
      ring

private lemma foldl_add_eval2 {α : Type*} (l : List α) (f : α → IPoly2) (u v : ℝ) (init : IPoly2) :
    (l.foldl (fun acc a => IPoly2.add acc (f a)) init).eval2 u v =
      init.eval2 u v + (l.map (fun a => (f a).eval2 u v)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, IPoly2.eval2_add]
    ring

private lemma foldl_mul_eval2 {α : Type*} (l : List α) (f : α → IPoly2) (u v : ℝ) (init : IPoly2) :
    (l.foldl (fun acc a => IPoly2.mul acc (f a)) init).eval2 u v =
      init.eval2 u v * (l.map (fun a => (f a).eval2 u v)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, IPoly2.eval2_mul]
    ring

/-- Executable Ryser sum over bivariate integer polynomials `IPoly2`. -/
def ryserPoly2 {n : ℕ} (M : Matrix (Fin n) (Fin n) IPoly2) : IPoly2 :=
  (allBools n).foldl (fun acc S =>
    let pop := (List.finRange n).foldl (fun c j => if S j then c + 1 else c) 0
    let sgn : ℤ := if (n - pop) % 2 == 1 then -1 else 1
    let prod := (List.finRange n).foldl (fun p i =>
      let rs := (List.finRange n).foldl (fun s j => if S j then IPoly2.add s (M i j) else s) []
      IPoly2.mul p rs) [[1]]
    IPoly2.add acc (IPoly2.scale sgn prod)) []

theorem eval2_ryserPoly2 {n : ℕ} (M : Matrix (Fin n) (Fin n) IPoly2) (u v : ℝ) :
    (ryserPoly2 M).eval2 u v = ryserExec (M.map (fun P => P.eval2 u v)) := by
  unfold ryserPoly2 ryserExec
  rw [foldl_add_eval2]
  simp only [IPoly2.eval2_nil, zero_add]
  congr 1
  refine List.map_congr_left fun S _ => ?_
  split_ifs
  · simp only [IPoly2.eval2_scale, Int.cast_neg, Int.cast_one]
    congr 1
    rw [foldl_mul_eval2]
    simp only [IPoly2.eval2_cons, IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero,
      Polynomial.eval_C, Int.cast_one, IPoly2.eval2_nil, mul_zero,
      ← foldl_mul_list (List.finRange n) _ (1 : ℝ)]
    congr 1; funext p i; congr 1
    have hf1 : (fun s (j : Fin n) => if S j then IPoly2.add s (M i j) else s) =
        (fun s j => IPoly2.add s (if S j then M i j else [])) := by
      ext s j; cases S j <;> cases s <;> rfl
    have hf2 : (fun s (j : Fin n) => if S j then s + M.map (fun P => P.eval2 u v) i j else s) =
        (fun s j => s + if S j then (M i j).eval2 u v else 0) := by
      ext s j; cases S j <;> simp [Matrix.map_apply]
    rw [hf1, hf2, foldl_add_eval2, foldl_add_list]
    simp only [IPoly2.eval2_nil, zero_add]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    cases S j <;> simp
  · simp only [IPoly2.eval2_scale, Int.cast_one, one_mul]
    rw [foldl_mul_eval2]
    simp only [IPoly2.eval2_cons, IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero,
      Polynomial.eval_C, Int.cast_one, IPoly2.eval2_nil, mul_zero,
      ← foldl_mul_list (List.finRange n) _ (1 : ℝ)]
    congr 1; funext p i; congr 1
    have hf1 : (fun s (j : Fin n) => if S j then IPoly2.add s (M i j) else s) =
        (fun s j => IPoly2.add s (if S j then M i j else [])) := by
      ext s j; cases S j <;> cases s <;> rfl
    have hf2 : (fun s (j : Fin n) => if S j then s + M.map (fun P => P.eval2 u v) i j else s) =
        (fun s j => s + if S j then (M i j).eval2 u v else 0) := by
      ext s j; cases S j <;> simp [Matrix.map_apply]
    rw [hf1, hf2, foldl_add_eval2, foldl_add_list]
    simp only [IPoly2.eval2_nil, zero_add]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    cases S j <;> simp

/-! ### 2D Affine Reparameterization & Unnormalized 2D Bernstein Positivity -/

def padTo (m : ℕ) (r : IPoly) : IPoly :=
  if r.length < m then r ++ List.replicate (m - r.length) 0 else r

lemma length_padTo {m : ℕ} {r : IPoly} (hr : r.length ≤ m) : (padTo m r).length = m := by
  unfold padTo
  split_ifs with h
  · simp; omega
  · omega

lemma toPoly_append_zeros (k : ℕ) :
    ∀ (r : IPoly), (r ++ List.replicate k 0).toPoly = r.toPoly
  | [] => by
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih
      simp only [List.nil_append, IPoly.toPoly_nil] at ih'
      simp only [List.nil_append, List.replicate_succ, IPoly.toPoly_cons, Int.cast_zero,
        map_zero, zero_add, ih', mul_zero, IPoly.toPoly_nil]
  | c :: cs => by
    simp only [List.cons_append, IPoly.toPoly_cons, toPoly_append_zeros k cs]

lemma toPoly_padTo (m : ℕ) (r : IPoly) : (padTo m r).toPoly = r.toPoly := by
  unfold padTo
  split_ifs
  · exact toPoly_append_zeros _ r
  · rfl

/-- Transpose a rectangular `IPoly2` grid (`nrows × ncols` → `ncols × nrows`). -/
def transpose2 (nrows ncols : ℕ) (P : IPoly2) : IPoly2 :=
  (List.range ncols).map fun j =>
    (List.range nrows).map fun i =>
      (P.getD i []).getD j 0

private lemma eval_range_map_poly (l : IPoly) (x : ℝ) :
    (IPoly.toPoly l).eval x = ∑ i ∈ Finset.range l.length, (l.getD i 0 : ℝ) * x ^ i := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
    simp only [IPoly.toPoly_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one]
    rw [ih x, Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring

private lemma eval_map_range (n : ℕ) (f : ℕ → ℤ) (x : ℝ) :
    (IPoly.toPoly ((List.range n).map f)).eval x = ∑ i ∈ Finset.range n, (f i : ℝ) * x ^ i := by
  rw [eval_range_map_poly, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  simp [List.getD, hin]

private lemma eval2_map_range (m : ℕ) (g : ℕ → IPoly) (u v : ℝ) :
    IPoly2.eval2 ((List.range m).map g) u v = ∑ i ∈ Finset.range m, (g i).toPoly.eval v * u ^ i := by
  have hgen : ∀ (k : ℕ) (h : ℕ → IPoly),
      IPoly2.eval2 ((List.range k).map h) u v = ∑ i ∈ Finset.range k, (h i).toPoly.eval v * u ^ i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [IPoly2.eval2_cons, Function.comp_def, Finset.sum_range_succ', pow_zero, mul_one]
      rw [ih (fun i => h (i + 1)), Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
  exact hgen m g

theorem eval2_transpose2 (nrows ncols : ℕ) (P : IPoly2)
    (hlen : P.length = nrows) (hrows : ∀ r ∈ P, r.length = ncols) (u v : ℝ) :
    (transpose2 nrows ncols P).eval2 v u = P.eval2 u v := by
  have hP : P = (List.range nrows).map (fun i => P.getD i []) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [List.getD, hi1]
  have hL : (transpose2 nrows ncols P).eval2 v u =
      ∑ j ∈ Finset.range ncols, ∑ i ∈ Finset.range nrows,
        ((P.getD i []).getD j 0 : ℝ) * u ^ i * v ^ j := by
    unfold transpose2
    rw [eval2_map_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_map_range, Finset.sum_mul]
  have hR : P.eval2 u v =
      ∑ i ∈ Finset.range nrows, ∑ j ∈ Finset.range ncols,
        ((P.getD i []).getD j 0 : ℝ) * u ^ i * v ^ j := by
    conv_lhs => rw [hP]
    rw [eval2_map_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiP : P.getD i [] ∈ P := by
      have hi' : i < P.length := by rw [hlen]; exact Finset.mem_range.mp hi
      simp [List.getD, hi']
    have hrlen : (P.getD i []).length = ncols := hrows _ hiP
    rw [eval_range_map_poly, hrlen, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR, Finset.sum_comm]

/-- Unnormalized 2D Bernstein expansion `∑ᵢ (fromBernstein rowᵢ)(Y) Xⁱ (1 - X)^(du - i)`. -/
def IPoly2.bernStepAux (prev b : IPoly) : IPoly2 → IPoly2
  | [] => [IPoly.sub b prev]
  | c :: cs => IPoly.sub c prev :: IPoly2.bernStepAux c b cs

lemma IPoly2.eval2_bernStepAux (b : IPoly) (u v : ℝ) :
    ∀ (prev : IPoly) (cs : IPoly2),
      (IPoly2.bernStepAux prev b cs).eval2 u v =
        (1 - u) * cs.eval2 u v - prev.toPoly.eval v + b.toPoly.eval v * u ^ cs.length
  | prev, [] => by
    simp only [IPoly2.bernStepAux, IPoly2.eval2_cons, IPoly2.eval2_nil, mul_zero, add_zero,
      IPoly.toPoly_sub, Polynomial.eval_sub, List.length_nil, pow_zero, mul_one]
    ring
  | prev, c :: cs => by
    simp only [IPoly2.bernStepAux, IPoly2.eval2_cons, IPoly.toPoly_sub, Polynomial.eval_sub,
      IPoly2.eval2_bernStepAux b u v c cs]
    have hlen : (c :: cs).length = cs.length + 1 := rfl
    rw [hlen, pow_succ']
    ring

def IPoly2.bernStep (acc : IPoly2) (b : IPoly) : IPoly2 :=
  match acc with
  | [] => [b]
  | c :: cs => c :: IPoly2.bernStepAux c b cs

lemma IPoly2.eval2_bernStep (acc : IPoly2) (b : IPoly) (u v : ℝ) :
    (IPoly2.bernStep acc b).eval2 u v =
      (1 - u) * acc.eval2 u v + b.toPoly.eval v * u ^ acc.length := by
  cases acc with
  | nil => simp [IPoly2.bernStep]
  | cons c cs =>
    simp only [IPoly2.bernStep, IPoly2.eval2_cons, IPoly2.eval2_bernStepAux]
    rw [List.length_cons, pow_succ']
    ring

lemma IPoly2.length_bernStepAux (prev b : IPoly) :
    ∀ (cs : IPoly2), (IPoly2.bernStepAux prev b cs).length = cs.length + 1
  | [] => rfl
  | c :: cs => by simp [IPoly2.bernStepAux, IPoly2.length_bernStepAux c b cs]

lemma IPoly2.length_bernStep (acc : IPoly2) (b : IPoly) :
    (IPoly2.bernStep acc b).length = acc.length + 1 := by
  cases acc with
  | nil => rfl
  | cons c cs => simp [IPoly2.bernStep, IPoly2.length_bernStepAux]

def IPoly2.fromBernsteinAux (acc : IPoly2) : List IPoly → IPoly2
  | [] => acc
  | b :: bs => IPoly2.fromBernsteinAux (IPoly2.bernStep acc b) bs

def IPoly2.fromBernstein (G : List (List ℤ)) : IPoly2 :=
  match G.map IPoly.fromBernstein with
  | [] => []
  | b :: bs => IPoly2.fromBernsteinAux [b] bs

private lemma IPoly2.eval2_fromBernsteinAux_pos :
    ∀ (bs : List IPoly) (acc : IPoly2) (v : ℝ),
      0 < acc.length →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < acc.eval2 u v) →
      (∀ b ∈ bs, 0 < b.toPoly.eval v) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (IPoly2.fromBernsteinAux acc bs).eval2 u v
  | [], acc, _, _, hacc, _, u, hu => hacc u hu
  | b :: bs, acc, v, hlen, hacc, hbpos, u, hu => by
    have hb : 0 < b.toPoly.eval v := hbpos b (by simp)
    apply IPoly2.eval2_fromBernsteinAux_pos bs (IPoly2.bernStep acc b) v
    · rw [IPoly2.length_bernStep]; omega
    · intro s hs
      rw [IPoly2.eval2_bernStep]
      have hs_acc := hacc s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [zero_pow (Nat.ne_of_gt hlen), mul_zero, add_zero, sub_zero, one_mul]
        exact hs_acc
      · have h1 : 0 ≤ (1 - s) * acc.eval2 s v := mul_nonneg (sub_nonneg.mpr hs.2) hs_acc.le
        have h2 : 0 < b.toPoly.eval v * s ^ acc.length := mul_pos hb (pow_pos hs_pos acc.length)
        linarith
    · exact fun x hx => hbpos x (by simp [hx])
    · exact hu

theorem IPoly2.eval2_fromBernstein_pos (G : List (List ℤ)) (hne : G ≠ [])
    (hrows_ne : ∀ r ∈ G, r ≠ []) (hpos : ∀ r ∈ G, allIntPos r = true) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 < (IPoly2.fromBernstein G).eval2 u v := by
  intro u hu v hv
  have hmapped_pos : ∀ p ∈ G.map IPoly.fromBernstein, 0 < p.toPoly.eval v := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨r, hrG, rfl⟩ := hp
    exact IPoly.eval_fromBernstein_pos r (hrows_ne r hrG) ((allIntPos_iff r).mp (hpos r hrG)) v hv
  unfold IPoly2.fromBernstein
  cases hG : G.map IPoly.fromBernstein with
  | nil =>
    have := congrArg List.length hG
    simp [List.length_map] at this
    exact (hne this).elim
  | cons b bs =>
    apply IPoly2.eval2_fromBernsteinAux_pos bs [b] v (by simp)
    · intro s _
      simp only [IPoly2.eval2_cons, IPoly2.eval2_nil, mul_zero, add_zero]
      exact hmapped_pos b (by simp [hG])
    · intro x hx
      exact hmapped_pos x (by simp [hG, hx])
    · exact hu

/-- Checks a rectangular 2D unnormalized Bernstein certificate on `[α1/D1, β1/D1] × [α2/D2, β2/D2]`. -/
def IPoly2.checkBox (du dv : ℕ) (α1 β1 D1 α2 β2 D2 : ℤ) (P : IPoly2) (G : List (List ℤ)) : Bool :=
  intPos D1 && intPos D2 && intLt α1 β1 && intLt α2 β2 &&
  (0 < du + 1) && (0 < dv + 1) &&
  (P.length == du + 1) && P.all (fun r => r.length ≤ dv + 1) &&
  (!G.isEmpty) && G.all (fun r => !r.isEmpty && allIntPos r) &&
  let P_v := P.map (fun r => IPoly.hornerAffine α2 (β2 - α2) D2 (padTo (dv + 1) r))
  let P_uv := transpose2 (dv + 1) (du + 1)
    ((transpose2 (du + 1) (dv + 1) P_v).map (fun c => IPoly.hornerAffine α1 (β1 - α1) D1 c))
  IPoly2.eqBool P_uv (IPoly2.fromBernstein G)

private lemma length_mulLinAux (a b : ℤ) :
    ∀ (prev : ℤ) (cs : IPoly), (IPoly.mulLinAux a b prev cs).length = cs.length + 1
  | _, [] => rfl
  | prev, c :: cs => by simp [IPoly.mulLinAux, length_mulLinAux a b c cs]

private lemma length_mulLin (a b : ℤ) :
    ∀ (p : IPoly), p ≠ [] → (IPoly.mulLin a b p).length = p.length + 1
  | [], hp => (hp rfl).elim
  | _ :: cs, _ => by simp [IPoly.mulLin, length_mulLinAux]

private lemma length_addConst (k : ℤ) :
    ∀ (p : IPoly), p ≠ [] → (IPoly.addConst k p).length = p.length
  | [], hp => (hp rfl).elim
  | _ :: _, _ => rfl

private lemma hornerAffineAux_fst_ne_nil (α h D : ℤ) :
    ∀ (p : IPoly), p ≠ [] → (IPoly.hornerAffineAux α h D p).1 ≠ []
  | [], hp => (hp rfl).elim
  | [_], _ => by simp [IPoly.hornerAffineAux]
  | c :: c' :: cs, _ => by
    simp only [IPoly.hornerAffineAux]
    cases h1 : (IPoly.hornerAffineAux α h D (c' :: cs)).1 with
    | nil => exact (hornerAffineAux_fst_ne_nil α h D (c' :: cs) (List.cons_ne_nil _ _) h1).elim
    | cons a as => simp [IPoly.mulLin, IPoly.addConst]

private lemma hornerAffine_length (α h D : ℤ) :
    ∀ (p : IPoly), p ≠ [] → (IPoly.hornerAffine α h D p).length = p.length
  | [], hp => (hp rfl).elim
  | [_], _ => rfl
  | c :: c' :: cs, _ => by
    have ih := hornerAffine_length α h D (c' :: cs) (List.cons_ne_nil c' cs)
    have hne := hornerAffineAux_fst_ne_nil α h D (c' :: cs) (List.cons_ne_nil c' cs)
    have hne_mul : IPoly.mulLin α h (IPoly.hornerAffineAux α h D (c' :: cs)).1 ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [length_mulLin _ _ _ hne] at this
      simp at this
    unfold IPoly.hornerAffine at ih ⊢
    change (IPoly.addConst (c * (IPoly.hornerAffineAux α h D (c' :: cs)).2)
      (IPoly.mulLin α h (IPoly.hornerAffineAux α h D (c' :: cs)).1)).length = (c :: c' :: cs).length
    rw [length_addConst _ _ hne_mul, length_mulLin _ _ _ hne, ih]
    rfl

private lemma length_transpose2 (nrows ncols : ℕ) (P : IPoly2) :
    (transpose2 nrows ncols P).length = ncols := by
  simp [transpose2]

private lemma row_length_transpose2 (nrows ncols : ℕ) (P : IPoly2) :
    ∀ r ∈ transpose2 nrows ncols P, r.length = nrows := by
  intro r hr
  simp only [transpose2, List.mem_map, List.mem_range] at hr
  obtain ⟨j, _, rfl⟩ := hr
  simp

private lemma eval2_map_hornerAffine (α h D : ℤ) (hD : (D : ℝ) ≠ 0) (ncols : ℕ)
    (P : IPoly2) (hlen : ∀ r ∈ P, r.length = ncols) (hne : 0 < ncols) (u t : ℝ) :
    IPoly2.eval2 (P.map (fun r => IPoly.hornerAffine α h D r)) u t =
      (D : ℝ) ^ (ncols - 1) * P.eval2 u (((α : ℝ) + (h : ℝ) * t) / (D : ℝ)) := by
  induction P with
  | nil => simp
  | cons r rs ih =>
    have hrlen : r.length = ncols := hlen r (by simp)
    have hrne : r ≠ [] := by intro h0; subst h0; simp at hrlen; omega
    have ihr := ih (fun x hx => hlen x (by simp [hx]))
    simp only [List.map_cons, IPoly2.eval2_cons, IPoly.hornerAffine,
      IPoly.eval_hornerAffineAux α h D hD t r hrne, hrlen] at ihr ⊢
    rw [ihr]
    ring

theorem IPoly2.pos_of_checkBox (du dv : ℕ) (α1 β1 D1 α2 β2 D2 : ℤ)
    (P : IPoly2) (G : List (List ℤ))
    (h : IPoly2.checkBox du dv α1 β1 D1 α2 β2 D2 P G = true) :
    ∀ u ∈ Set.Icc ((α1 : ℝ) / (D1 : ℝ)) ((β1 : ℝ) / (D1 : ℝ)),
    ∀ v ∈ Set.Icc ((α2 : ℝ) / (D2 : ℝ)) ((β2 : ℝ) / (D2 : ℝ)),
      0 < P.eval2 u v := by
  simp only [IPoly2.checkBox, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1_b, hD2_b⟩, hlt1_b⟩, hlt2_b⟩, _⟩, _⟩, hPlen⟩, hProws⟩, hGne⟩, hGrows⟩, heq⟩ := h
  have hD1 : (0 : ℝ) < (D1 : ℝ) := intPos_real hD1_b
  have hD2 : (0 : ℝ) < (D2 : ℝ) := intPos_real hD2_b
  have hdiff1 : (0 : ℝ) < (β1 : ℝ) - (α1 : ℝ) :=
    sub_pos.mpr (Int.cast_lt.mpr ((intLt_iff α1 β1).mp hlt1_b))
  have hdiff2 : (0 : ℝ) < (β2 : ℝ) - (α2 : ℝ) :=
    sub_pos.mpr (Int.cast_lt.mpr ((intLt_iff α2 β2).mp hlt2_b))
  intro u hu v hv
  let s : ℝ := ((D1 : ℝ) * u - (α1 : ℝ)) / ((β1 : ℝ) - (α1 : ℝ))
  let t : ℝ := ((D2 : ℝ) * v - (α2 : ℝ)) / ((β2 : ℝ) - (α2 : ℝ))
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    have hu1 : (α1 : ℝ) ≤ (D1 : ℝ) * u := by have := (div_le_iff₀ hD1).mp hu.1; linarith
    have hu2 : (D1 : ℝ) * u ≤ (β1 : ℝ) := by have := (le_div_iff₀ hD1).mp hu.2; linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hu1) hdiff1.le, (div_le_one hdiff1).mpr (by linarith)⟩
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    have hv1 : (α2 : ℝ) ≤ (D2 : ℝ) * v := by have := (div_le_iff₀ hD2).mp hv.1; linarith
    have hv2 : (D2 : ℝ) * v ≤ (β2 : ℝ) := by have := (le_div_iff₀ hD2).mp hv.2; linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hv1) hdiff2.le, (div_le_one hdiff2).mpr (by linarith)⟩
  have hsu : ((α1 : ℝ) + ((β1 - α1 : ℤ) : ℝ) * s) / (D1 : ℝ) = u := by
    simp only [s, Int.cast_sub]
    field_simp [hD1.ne', hdiff1.ne']
    ring
  have htv : ((α2 : ℝ) + ((β2 - α2 : ℤ) : ℝ) * t) / (D2 : ℝ) = v := by
    simp only [t, Int.cast_sub]
    field_simp [hD2.ne', hdiff2.ne']
    ring
  have hGpos := IPoly2.eval2_fromBernstein_pos G hGne
    (fun r hr => (hGrows r hr).1) (fun r hr => (hGrows r hr).2) s hs t ht
  rw [← IPoly2.eval2_eq_of_eqBool s t _ _ heq] at hGpos
  set P_pad : IPoly2 := P.map (fun r => padTo (dv + 1) r)
  have hPpad_eval : ∀ x y, IPoly2.eval2 P_pad x y = P.eval2 x y := by
    intro x y
    clear hGpos heq hPlen hProws
    induction P with
    | nil => simp [P_pad]
    | cons r rs ih =>
      simp only [P_pad, List.map_cons, IPoly2.eval2_cons, toPoly_padTo]
      rw [ih]
  have hPpad_len : P_pad.length = du + 1 := by simp [P_pad, hPlen]
  have hPpad_rows : ∀ r ∈ P_pad, r.length = dv + 1 := by
    intro r hr
    simp only [P_pad, List.mem_map] at hr
    obtain ⟨r₀, hr₀, rfl⟩ := hr
    exact length_padTo (hProws r₀ hr₀)
  set P_v := P.map (fun r => IPoly.hornerAffine α2 (β2 - α2) D2 (padTo (dv + 1) r))
  have hPv_eq : P_v = P_pad.map (fun r => IPoly.hornerAffine α2 (β2 - α2) D2 r) := by
    simp [P_v, P_pad, List.map_map]
  have hPv_len : P_v.length = du + 1 := by simp [P_v, hPlen]
  have hPv_rows : ∀ r ∈ P_v, r.length = dv + 1 := by
    intro r hr
    rw [hPv_eq, List.mem_map] at hr
    obtain ⟨r₀, hr₀, rfl⟩ := hr
    have hr₀len := hPpad_rows r₀ hr₀
    rw [hornerAffine_length _ _ _ _ (by intro h0; subst h0; simp at hr₀len), hr₀len]
  set Q1 := transpose2 (du + 1) (dv + 1) P_v
  set Q2 := Q1.map (fun c => IPoly.hornerAffine α1 (β1 - α1) D1 c)
  have hQ2_len : Q2.length = dv + 1 := by simp [Q2, Q1, length_transpose2]
  have hQ2_rows : ∀ c ∈ Q2, c.length = du + 1 := by
    intro c hc
    simp only [Q2, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    have hc₀len := row_length_transpose2 (du + 1) (dv + 1) P_v c₀ hc₀
    rw [hornerAffine_length _ _ _ _ (by intro h0; subst h0; simp at hc₀len), hc₀len]
  change 0 < (transpose2 (dv + 1) (du + 1) Q2).eval2 s t at hGpos
  rw [eval2_transpose2 (dv + 1) (du + 1) Q2 hQ2_len hQ2_rows t s] at hGpos
  rw [show Q2 = Q1.map (fun c => IPoly.hornerAffine α1 (β1 - α1) D1 c) from rfl,
    eval2_map_hornerAffine α1 (β1 - α1) D1 hD1.ne' (du + 1) Q1
      (row_length_transpose2 (du + 1) (dv + 1) P_v) (by omega) t s, hsu] at hGpos
  rw [show Q1 = transpose2 (du + 1) (dv + 1) P_v from rfl,
    eval2_transpose2 (du + 1) (dv + 1) P_v hPv_len hPv_rows u t,
    hPv_eq, eval2_map_hornerAffine α2 (β2 - α2) D2 hD2.ne' (dv + 1) P_pad hPpad_rows
      (by omega) u t, htv, hPpad_eval] at hGpos
  have hpos_scale : 0 < (D1 : ℝ) ^ (du + 1 - 1) * ((D2 : ℝ) ^ (dv + 1 - 1)) :=
    mul_pos (pow_pos hD1 _) (pow_pos hD2 _)
  rw [← mul_assoc] at hGpos
  exact pos_of_mul_pos_right hGpos hpos_scale.le

private def F2_S4_duffyZ : Matrix (Fin 6) (Fin 6) IPoly2 :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then [[], [12]]
    else if i.val = 1 ∧ j.val = 0 then [[0, 12], [0, -12]]
    else if i.val = 0 ∧ 2 ≤ j.val then [[3], [-3]]
    else if i.val = 1 ∧ 2 ≤ j.val then [[3, -3], [0, 3]]
    else if 2 ≤ i.val ∧ j.val = 0 then [[3, -3], [-3, 3]]
    else if 2 ≤ i.val ∧ j.val = 1 then [[3]]
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then [[2, 1], [1, -1]]
    else []

private def polyC6 : IPoly2 :=
  [[299360026881, -1101659111424, 1087163596800, 3739842772992, 1232118743040],
   [-1101659111424, 1826434842624, 1391569403904, -12857521471488, -6479495036928],
   [1087163596800, 2841120866304, -11784853389312, 11480447582208, 13596792717312],
   [3739842772992, -5203889750016, 10393283985408, 5305358352384, -14234595360768],
   [1232118743040, 86973087744, 3565896597504, -12321187430400, 7436199002112],
   [0, 1551020064768, -4653060194304, 4653060194304, -1551020064768]]

private def gridC6_0 : List (List ℤ) :=
  [[4904714680418304, 10594067280887808, 6806935852646400, 9109726583390208, 9253832924086272],
   [20011177681698816, 38661292080562176, 19606887683555328, 34987548854255616, 38680472804474880],
   [32110819445735424, 54612171489411072, 18384764529475584, 53105565681451008, 64074240940474368],
   [26269938801082368, 40972935905280000, 9993601023934464, 43820086905667584, 53576705213890560],
   [11807412189216768, 20102394797162496, 9764317289742336, 23064350273372160, 23453282584313856],
   [2541829832589312, 5686813742137344, 5374141205151744, 6481312898678784, 4525729450573824]]

private def gridC6_1 : List (List ℤ) :=
  [[2541829832589312, 5686813742137344, 5374141205151744, 6481312898678784, 4525729450573824],
   [13610886136676352, 36765742624210944, 43977094761775104, 41748778713415680, 21804011921424384],
   [33483834590920704, 107626327213473792, 146844710912065536, 118557800665841664, 46979622562332672],
   [45477307426701312, 163713068181356544, 237164523072454656, 174775581085925376, 56565564365242368],
   [32316362063953920, 123556302848065536, 183464184993251328, 128852152142856192, 36857284957126656],
   [9253832924086272, 36403041158627328, 54560031517016064, 37376212028424192, 9994611703431168]]

private def gridC6_2 : List (List ℤ) :=
  [[289182278877696, 2028779275290624, 5445017704074240, 6357487834368000, 2691494926483968],
   [971618155891200, 7009618222393344, 18900720346217472, 21818235962271744, 9048982760851968],
   [1230984705217536, 9109779587813376, 24638585700907008, 28156653875515392, 11485227714352128],
   [979690463695872, 6523547850657792, 16458244960057344, 17949492297879552, 7076735842784256],
   [741922231159296, 3722151469787136, 7468281908444160, 6914527646459904, 2436244953500160],
   [312331615732224, 1330646299969536, 2192920007150592, 1660941096192000, 487248990700032]]

private def gridC6_3 : List (List ℤ) :=
  [[18073892429856, 69903809806464, 108095462228160, 85805389348992, 30453061918752],
   [144872597135520, 588216688345728, 893240155030464, 602799176057472, 152265309593760],
   [467112311210304, 1904108210816256, 2859380320470912, 1864680411038976, 442295990174016],
   [737656596152640, 2976718310933760, 4458293565556608, 2937058582922496, 717826732147008],
   [565561422553248, 2262245690212992, 3393368535319488, 2262245690212992, 565561422553248],
   [168218432905248, 672873731620992, 1009310597431488, 672873731620992, 168218432905248]]

private theorem polyC6_eq :
    IPoly2.eqBool
      (IPoly2.sub (IPoly2.scale 67108864 (ryserPoly2 F2_S4_duffyZ)) [[729 * 4600150423]])
      polyC6 = true := by
  decide

private theorem polyC6_boxes_ok :
    (IPoly2.checkBox 5 4 0 1 4 0 1 2 polyC6 gridC6_0 &&
     IPoly2.checkBox 5 4 1 2 4 0 1 2 polyC6 gridC6_1 &&
     IPoly2.checkBox 5 4 0 1 2 1 2 2 polyC6 gridC6_2 &&
     IPoly2.checkBox 5 4 1 2 2 0 1 1 polyC6 gridC6_3) = true := by
  decide

theorem c6_f2_s4_gt_XStar6 (t1 t2 : ℝ) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h12 : t1 + t2 ≤ 1) :
    (XStar 6).permanent < (F2_S4_mat t1 t2).permanent := by
  let u : ℝ := t1
  let v : ℝ := if t1 = 1 then 0 else t2 / (1 - t1)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases ht : t1 = 1
    · simp [v, ht]
    · have h1m : 0 < 1 - t1 := by
        have hle : t1 ≤ 1 := by linarith
        exact sub_pos.mpr (lt_of_le_of_ne hle ht)
      simp only [v, ht, ↓reduceIte]
      exact ⟨div_nonneg h2 h1m.le, (div_le_one h1m).mpr (by linarith)⟩
  have ht1_eq : u = t1 := rfl
  have ht2_eq : (1 - u) * v = t2 := by
    by_cases ht : t1 = 1
    · have ht20 : t2 = 0 := by linarith
      simp [u, v, ht, ht20]
    · have h1m : 1 - t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      simp only [u, v, ht, ↓reduceIte]
      field_simp [h1m]
  have hmat : F2_S4_mat t1 t2 = ((1 / 12 : ℝ)) • (F2_S4_duffyZ.map (fun P => P.eval2 u v)) := by
    ext i j
    simp only [F2_S4_mat, F2_S4_duffyZ, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul]
    split_ifs <;> simp [IPoly2.eval2, IPoly.toPoly] <;> (try rw [← ht2_eq]) <;> (try rw [← ht1_eq]) <;> ring
  have hperm : (F2_S4_mat t1 t2).permanent =
      (1 / 12 : ℝ) ^ 6 * (ryserPoly2 F2_S4_duffyZ).eval2 u v := by
    rw [hmat, Matrix.permanent_smul, Fintype.card_fin, ryserExec_eq_permanent, eval2_ryserPoly2]
  have hboxes := polyC6_boxes_ok
  simp only [Bool.and_eq_true] at hboxes
  rcases hboxes with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩
  have hpos : 0 < polyC6.eval2 u v := by
    rcases le_or_gt u (1 / 2 : ℝ) with hu_le | hu_ge
    · rcases le_or_gt v (1 / 2 : ℝ) with hv_le | hv_ge
      · rcases le_or_gt u (1 / 4 : ℝ) with hu4 | hu4
        · exact IPoly2.pos_of_checkBox 5 4 0 1 4 0 1 2 polyC6 gridC6_0 hb0 u
            ⟨by norm_num [hu.1], by norm_num [hu4]⟩ v ⟨by norm_num [hv.1], by norm_num [hv_le]⟩
        · exact IPoly2.pos_of_checkBox 5 4 1 2 4 0 1 2 polyC6 gridC6_1 hb1 u
            ⟨by norm_num [hu4.le], by norm_num [hu_le]⟩ v ⟨by norm_num [hv.1], by norm_num [hv_le]⟩
      · exact IPoly2.pos_of_checkBox 5 4 0 1 2 1 2 2 polyC6 gridC6_2 hb2 u
          ⟨by norm_num [hu.1], by norm_num [hu_le]⟩ v ⟨by norm_num [hv_ge.le], by norm_num [hv.2]⟩
    · exact IPoly2.pos_of_checkBox 5 4 1 2 2 0 1 1 polyC6 gridC6_3 hb3 u
        ⟨by norm_num [hu_ge.le], by norm_num [hu.2]⟩ v ⟨by norm_num [hv.1], by norm_num [hv.2]⟩
  rw [← IPoly2.eval2_eq_of_eqBool u v _ _ polyC6_eq, IPoly2.eval2_sub, IPoly2.eval2_scale] at hpos
  simp only [IPoly2.eval2_cons, IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero,
    Polynomial.eval_C, IPoly2.eval2_nil] at hpos
  rw [per_XStar_6, hperm]
  push_cast at hpos
  norm_num at hpos hperm ⊢
  linarith

/-- `S_5`-invariant boundary family `F_2^(S_5)(t_1, t_2)` (`x_{01} = x_{11} = 0`) in `Ω(C_7)`. -/
noncomputable def F2_S5_mat (t1 t2 : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then t1
    else if i.val = 1 ∧ j.val = 0 then t2
    else if i.val = 0 ∧ 2 ≤ j.val then (1 - t1) / 5
    else if i.val = 1 ∧ 2 ≤ j.val then (1 - t2) / 5
    else if 2 ≤ i.val ∧ j.val = 0 then (1 - t1 - t2) / 5
    else if 2 ≤ i.val ∧ j.val = 1 then 1 / 5
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then (3 + t1 + t2) / 20
    else 0

private def F2_S5_duffyZ : Matrix (Fin 7) (Fin 7) IPoly2 :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then [[], [20]]
    else if i.val = 1 ∧ j.val = 0 then [[0, 20], [0, -20]]
    else if i.val = 0 ∧ 2 ≤ j.val then [[4], [-4]]
    else if i.val = 1 ∧ 2 ≤ j.val then [[4, -4], [0, 4]]
    else if 2 ≤ i.val ∧ j.val = 0 then [[4, -4], [-4, 4]]
    else if 2 ≤ i.val ∧ j.val = 1 then [[4]]
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then [[3, 1], [1, -1]]
    else []

private def polyC7 : IPoly2 :=
  [[15827922549541128960, -69569787054829383360, 114633186238816392960, 276231323337548336000, 116433471849162940160, 14503550948354370880],
   [-69569787054829383360, 126886380174237579840, -44624579566465038720, -892379073478654115200, -556952108915898374080, -90003028732262694080],
   [114633186238816392960, 127325199791759550720, -614887550213863196160, 673576861111160634880, 993532621210000736000, 232461879435997907200],
   [276231323337548336000, -248326896377176854400, 558943674872344241920, 466318980220014388480, -733278832664278006400, -319888249388452105600],
   [116433471849162940160, -27533118053237506240, 262166592006715936000, -660097222603690862720, 61659782154369241600, 247370494646680251200],
   [14503550948354370880, 73732947528755773760, -206290227375584977280, 31437487470676580480, 188546162328606821440, -101929920900808569280],
   [0, 17485273990490839680, -69941095961963358720, 104911643942945038080, -69941095961963358720, 17485273990490839680]]

private def gridC7_0 : List (List ℤ) :=
  [[2074597464413454855045120, 5813661757641975807344640, 6264972633106890243440640, 9184695999165756373729280, 13409956808899813777080320, 6810575694296886197616640],
   [10167922004268079896330240, 25562563087563317182464000, 22743269231805201556439040, 40033108537122284904120320, 67829351797012131351756800, 35409147575084730737950720],
   [20659723116806960547102720, 45824788399875915377541120, 29959313649656689695129600, 71826871022155053557350400, 142889183238394759917076480, 76346353487120764241838080],
   [23017343463011439318138880, 46521079885796271694151680, 22630264638639261862461440, 75779730894864352429670400, 164277246056765120795033600, 88108111373807618849136640],
   [15713563702258302234787840, 33326234978849085856890880, 22194517626184368016424960, 59550886191021123528417280, 112928832991464497969152000, 58228861136930938259747840],
   [6623820702371847711662080, 17471540189097074240122880, 20239824467198279257968640, 34040274230488928198318080, 45906511048794841747980800, 21338096116581507890686720],
   [1361201886172649289195520, 4590777790473533928396800, 7195113957462490428743680, 9291080096709403852764160, 8785275746004946158179840, 3469582232399259269411200]]

private def gridC7_1 : List (List ℤ) :=
  [[1361201886172649289195520, 4590777790473533928396800, 7195113957462490428743680, 9291080096709403852764160, 8785275746004946158179840, 3469582232399259269411200],
   [9710601931699943758684160, 37617793296585332900638720, 66101543022351605886955520, 77452686930023918034851840, 59516797903264512150177280, 20296890672209603342247680],
   [31147469848898782469898240, 134057500516290379159470080, 251503110401951001161359360, 276612949688696072711086080, 180980267263812849980134400, 53022833915071415517552640],
   [55530639847804956364963840, 255751638856878874099548160, 496551130876902980549181440, 525589204887252124307210240, 308537095283948578347724800, 79332090242261054707169280],
   [56463987684625590747136000, 270591403163358549383413760, 534487541261381313175552000, 553007039008618572459294720, 303462993830551724531220480, 70842398979919162784716800],
   [30541993334489008580198400, 149629271848708406460743680, 298031296197986013081436160, 304211403054892936943861760, 160375143531611716321075200, 35114585563634072823705600],
   [6810575694296886197616640, 33759302296433998843084800, 67498764005213490458787840, 68342645724720702042931200, 35200639760647210076160000, 7408768835988883792281600]]

private def gridC7_2 : List (List ℤ) :=
  [[106415245223388846837760, 854621877094828878110720, 2723876082810042094714880, 4247660867063172080599040, 3229649388658755410329600, 958586199794880072908800],
   [468044390381064754534400, 3817960110988375982202880, 12211874664527699419463680, 18960370574790211718348800, 14283957952678723337584640, 4188235588453635483238400],
   [835196462688891289876480, 6876768265686492073656320, 21992956972700092975349760, 33943846228317643510906880, 25333244494733715987496960, 7344025750502798799667200],
   [863979262691962714536960, 6821371745637577783173120, 21167680981852809514024960, 31923082656663049856614400, 23376183240819931453849600, 6665471113372441824460800],
   [677426137862018434156800, 4616290497123342371934720, 12880994264949055531745280, 18030980576072661640806400, 12523921450963400657469440, 3435821724713686414131200],
   [402758720489606920214400, 2315923947093879011750400, 5516526065939593748398080, 6752210423854721647247360, 4210377726960786677432320, 1061672367822345574809600],
   [115762013062326309254400, 607610134363150435104000, 1298254391860912080076800, 1413175983854505989898240, 783703586103569413570560, 176945394637057595801600]]

private def gridC7_3 : List (List ℤ) :=
  [[3325476413230901463680, 16340686582706819676800, 33216012984546305208320, 36016537280001394032640, 21333756219432839004160, 5529543582408049868800],
   [30032410072444303904640, 151018513737773760021760, 304420515609365831208960, 308993961173890199715840, 158742774170386396774400, 33177261494448299212800],
   [111828061247027217900800, 564876556275383292847360, 1132651482369144009359360, 1125533873180077900349440, 553300314736592666378240, 107369428897302700441600],
   [217860529683537942978560, 1097346324524718087782400, 2195080070512782752522240, 2177859258478451820625920, 1070560955099738019921920, 208295972292888807014400],
   [233665945491310234091520, 1171797797656322758983680, 2342898524724319334891520, 2334568243148123791687680, 1159302375292029444177920, 229500804703212462489600],
   [130882362139176108851200, 654411810695880544256000, 1308823621391761088512000, 1308823621391761088512000, 654411810695880544256000, 130882362139176108851200],
   [29955818743590002278400, 149779093717950011392000, 299558187435900022784000, 299558187435900022784000, 149779093717950011392000, 29955818743590002278400]]

private theorem polyC7_eq :
    IPoly2.eqBool
      (IPoly2.sub (IPoly2.scale 35161828327081 (ryserPoly2 F2_S5_duffyZ))
        [[6400 * 46134598580990973]])
      polyC7 = true := by
  decide

private theorem polyC7_boxes_ok :
    (IPoly2.checkBox 6 5 0 1 4 0 1 2 polyC7 gridC7_0 &&
     IPoly2.checkBox 6 5 1 2 4 0 1 2 polyC7 gridC7_1 &&
     IPoly2.checkBox 6 5 0 1 2 1 2 2 polyC7 gridC7_2 &&
     IPoly2.checkBox 6 5 1 2 2 0 1 1 polyC7 gridC7_3) = true := by
  decide

theorem c7_f2_s5_gt_XStar7 (t1 t2 : ℝ) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h12 : t1 + t2 ≤ 1) :
    (XStar 7).permanent < (F2_S5_mat t1 t2).permanent := by
  let u : ℝ := t1
  let v : ℝ := if t1 = 1 then 0 else t2 / (1 - t1)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases ht : t1 = 1
    · simp [v, ht]
    · have h1m : 0 < 1 - t1 := by
        have hle : t1 ≤ 1 := by linarith
        exact sub_pos.mpr (lt_of_le_of_ne hle ht)
      simp only [v, ht, ↓reduceIte]
      exact ⟨div_nonneg h2 h1m.le, (div_le_one h1m).mpr (by linarith)⟩
  have ht1_eq : u = t1 := rfl
  have ht2_eq : (1 - u) * v = t2 := by
    by_cases ht : t1 = 1
    · have ht20 : t2 = 0 := by linarith
      simp [u, v, ht, ht20]
    · have h1m : 1 - t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      simp only [u, v, ht, ↓reduceIte]
      field_simp [h1m]
  have hmat : F2_S5_mat t1 t2 = ((1 / 20 : ℝ)) • (F2_S5_duffyZ.map (fun P => P.eval2 u v)) := by
    ext i j
    simp only [F2_S5_mat, F2_S5_duffyZ, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul]
    split_ifs <;> simp [IPoly2.eval2, IPoly.toPoly] <;> (try rw [← ht2_eq]) <;> (try rw [← ht1_eq]) <;> ring
  have hperm : (F2_S5_mat t1 t2).permanent =
      (1 / 20 : ℝ) ^ 7 * (ryserPoly2 F2_S5_duffyZ).eval2 u v := by
    rw [hmat, Matrix.permanent_smul, Fintype.card_fin, ryserExec_eq_permanent, eval2_ryserPoly2]
  have hboxes := polyC7_boxes_ok
  simp only [Bool.and_eq_true] at hboxes
  rcases hboxes with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩
  have hpos : 0 < polyC7.eval2 u v := by
    rcases le_or_gt u (1 / 2 : ℝ) with hu_le | hu_ge
    · rcases le_or_gt v (1 / 2 : ℝ) with hv_le | hv_ge
      · rcases le_or_gt u (1 / 4 : ℝ) with hu4 | hu4
        · exact IPoly2.pos_of_checkBox 6 5 0 1 4 0 1 2 polyC7 gridC7_0 hb0 u
            ⟨by norm_num [hu.1], by norm_num [hu4]⟩ v ⟨by norm_num [hv.1], by norm_num [hv_le]⟩
        · exact IPoly2.pos_of_checkBox 6 5 1 2 4 0 1 2 polyC7 gridC7_1 hb1 u
            ⟨by norm_num [hu4.le], by norm_num [hu_le]⟩ v ⟨by norm_num [hv.1], by norm_num [hv_le]⟩
      · exact IPoly2.pos_of_checkBox 6 5 0 1 2 1 2 2 polyC7 gridC7_2 hb2 u
          ⟨by norm_num [hu.1], by norm_num [hu_le]⟩ v ⟨by norm_num [hv_ge.le], by norm_num [hv.2]⟩
    · exact IPoly2.pos_of_checkBox 6 5 1 2 2 0 1 1 polyC7 gridC7_3 hb3 u
        ⟨by norm_num [hu_ge.le], by norm_num [hu.2]⟩ v ⟨by norm_num [hv.1], by norm_num [hv.2]⟩
  rw [← IPoly2.eval2_eq_of_eqBool u v _ _ polyC7_eq, IPoly2.eval2_sub, IPoly2.eval2_scale] at hpos
  simp only [IPoly2.eval2_cons, IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero,
    Polynomial.eval_C, IPoly2.eval2_nil] at hpos
  rw [per_XStar_7, hperm]
  push_cast at hpos
  norm_num at hpos hperm ⊢
  linarith

/-! ## Section 3: 20D Orthogonal Eigenbasis, Spanning Witness, & `S_5`-Isotypic Hessian Bound -/

private def coords31L : List (Fin 6 × Fin 6) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
   (1, 0), (1, 2), (1, 3), (1, 4), (1, 5),
   (2, 0), (2, 1), (2, 3), (2, 4), (2, 5),
   (3, 0), (3, 1), (3, 2), (3, 4), (3, 5),
   (4, 0), (4, 1), (4, 2), (4, 3), (4, 5),
   (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)]

private def BIntL : List (List ℤ) :=
  [[20, -4, -4, -4, -4, -4, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1],
   [0, 3, -3, 0, 0, 0, 3, 0, -1, -1, -1, -3, 0, 1, 1, 1, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0],
   [0, 5, -5, 0, 0, 0, -5, 2, 1, 1, 1, 5, -2, -1, -1, -1, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0],
   [0, 3, 3, -6, 0, 0, 3, -2, 1, -1, -1, 3, -2, 1, -1, -1, -6, 1, 1, 2, 2, 0, -1, -1, 2, 0, 0, -1, -1, 2, 0],
   [0, 5, 5, -10, 0, 0, -5, 0, 3, 1, 1, -5, 0, 3, 1, 1, 10, -3, -3, -2, -2, 0, -1, -1, 2, 0, 0, -1, -1, 2, 0],
   [0, 3, 3, 3, -9, 0, 3, -2, -2, 2, -1, 3, -2, -2, 2, -1, 3, -2, -2, 2, -1, -9, 2, 2, 2, 3, 0, -1, -1, -1, 3],
   [0, 5, 5, 5, -15, 0, -5, 0, 0, 4, 1, -5, 0, 0, 4, 1, -5, 0, 0, 4, 1, 15, -4, -4, -4, -3, 0, -1, -1, -1, 3],
   [0, 3, 3, 3, 3, -12, 3, -2, -2, -2, 3, 3, -2, -2, -2, 3, 3, -2, -2, -2, 3, 3, -2, -2, -2, 3, -12, 3, 3, 3, 3],
   [0, 1, 1, 1, 1, -4, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, 4, -1, -1, -1, -1],
   [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, -2, 0, 0, 1, -2, 1, 0, 0, 1, -2, 1, 0, 0, -2, 1, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, -2, 0, -1, 0, -1, 2, 0, 0, 1, -1, 0, 0, 0, -2, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, -4, 0, 1, -2, -1, 2, 0, 1, -2, -1, 2, 0, 2, -1, -1, 0, 0, -4, 2, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 1, 1, -1, -1, 0, 1, 1, -1, -1, 0, -1, -1, -1, 3, 0, -1, -1, -1, 3],
   [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2, 1, -3, 0, 0, -2, -1, 3, 0, 0, -1, 1, 0, 0, 0, 3, -3, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2, 1, 1, -4, 0, -2, -1, -1, 4, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, 4, -4, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, 0, -1, -1, 2, 0, 0, 1, 1, -2, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, -4, 0, 0, 3, 1, -4, 0, -3, -3, -2, 8, 0, -1, -1, 2, 0, 0, 4, 4, -8, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, -1, -1, -1, 3, 0, 1, 1, 1, -3]]

def normIntL : List ℕ :=
  [580, 48, 120, 144, 360, 288, 720, 480, 48, 8, 24, 24, 72, 36, 6, 48, 80, 16, 240, 30]

private def A_invZL : List (List ℤ) :=
  [[5760, -1440, -1440, -1440, -1440, -1440, 7200, 0, 0, 0, 0, 1440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5460, -60, -1800, -1800, -1800, -1800, 300, 8700, 0, 0, 0, -288, 2610, 1740, 870, 580, 435, 290, 261, 870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5460, -1800, -60, -1800, -1800, -1800, 300, 0, 8700, 0, 0, -288, -2610, -1740, 870, 580, 435, 290, 261, 870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5460, -1800, -1800, -60, -1800, -1800, 300, 0, 0, 8700, 0, -288, 0, 0, -1740, -1160, 435, 290, 261, 870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5460, -1800, -1800, -1800, -60, -1800, 300, 0, 0, 0, 8700, -288, 0, 0, 0, 0, -1305, -870, 261, 870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [14160, 6900, 6900, 6900, 6900, 8640, -8400, -8700, -8700, -8700, -8700, -288, 0, 0, 0, 0, 0, 0, -1044, -3480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1500, 6900, -1800, -1800, -1800, -1800, 7260, 1740, 0, 0, 0, -288, 2610, -1740, 870, -580, 435, -290, 261, -870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1800, 6540, -420, -2160, -2160, -2160, 360, 1740, 8700, 0, 0, 72, 0, 696, -580, 0, -290, 0, -174, 0, 5220, 1740, 1740, 580, 1160, 6960, 1740, 1044, 0, 0, 0],
   [-1800, 6540, -2160, -420, -2160, -2160, 360, 1740, 0, 8700, 0, 72, -870, 348, 290, 348, -290, 0, -174, 0, -5220, 1740, -1740, 580, 1160, -6960, 870, 522, 2610, 522, 0],
   [-1800, 6540, -2160, -2160, -420, -2160, 360, 1740, 0, 0, 8700, 72, -870, 348, -290, 116, 290, 232, -174, 0, 0, -3480, 0, 1160, -1160, 0, -2610, 522, -2610, 174, 1392],
   [6900, 15240, 6540, 6540, 6540, 8280, -8340, -6960, -8700, -8700, -8700, 72, -870, 348, -290, 116, -145, 58, 261, 870, 0, 0, 0, -2320, -1160, 0, 0, -2088, 0, -696, -1392],
   [-1500, -1800, 6900, -1800, -1800, -1800, 7260, 0, 1740, 0, 0, -288, -2610, 1740, 870, -580, 435, -290, 261, -870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1800, -420, 6540, -2160, -2160, -2160, 360, 8700, 1740, 0, 0, 72, 0, -696, -580, 0, -290, 0, -174, 0, 5220, 1740, 1740, 580, 1160, -6960, -1740, -1044, 0, 0, 0],
   [-1800, -2160, 6540, -420, -2160, -2160, 360, 0, 1740, 8700, 0, 72, 870, -348, 290, 348, -290, 0, -174, 0, 0, -3480, 0, -1160, 1160, 6960, -870, -522, 2610, 522, 0],
   [-1800, -2160, 6540, -2160, -420, -2160, 360, 0, 1740, 0, 8700, 72, 870, -348, -290, 116, 290, 232, -174, 0, -5220, 1740, 1740, -580, -1160, 0, 2610, -522, -2610, 174, 1392],
   [6900, 6540, 15240, 6540, 6540, 8280, -8340, -8700, -6960, -8700, -8700, 72, 870, -348, -290, 116, -145, 58, 261, 870, 0, 0, -3480, 1160, -1160, 0, 0, 2088, 0, -696, -1392],
   [-1500, -1800, -1800, 6900, -1800, -1800, 7260, 0, 0, 1740, 0, -288, 0, 0, -1740, 1160, 435, -290, 261, -870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1800, -420, -2160, 6540, -2160, -2160, 360, 8700, 0, 1740, 0, 72, -870, -348, 290, -348, -290, 0, -174, 0, -5220, 1740, -1740, 580, 1160, 6960, -870, -522, -2610, -522, 0],
   [-1800, -2160, -420, 6540, -2160, -2160, 360, 0, 8700, 1740, 0, 72, 870, 348, 290, -348, -290, 0, -174, 0, 0, -3480, 0, -1160, 1160, -6960, 870, 522, -2610, -522, 0],
   [-1800, -2160, -2160, 6540, -420, -2160, 360, 0, 0, 1740, 8700, 72, 0, 0, 580, -232, 290, 232, -174, 0, 5220, 1740, -1740, -580, -1160, 0, 0, 0, 5220, -348, 1392],
   [6900, 6540, 6540, 15240, 6540, 8280, -8340, -8700, -8700, -6960, -8700, 72, 0, 0, 580, -232, -145, 58, 261, 870, 0, 0, 3480, 1160, -1160, 0, 0, 0, 0, 1392, -1392],
   [-1500, -1800, -1800, -1800, 6900, -1800, 7260, 0, 0, 0, 1740, -288, 0, 0, 0, 0, -1305, 870, 261, -870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1800, -420, -2160, -2160, 6540, -2160, 360, 8700, 0, 0, 1740, 72, -870, -348, -290, -116, 290, -232, -174, 0, 0, -3480, 0, 1160, -1160, 0, 2610, -522, 2610, -174, -1392],
   [-1800, -2160, -420, -2160, 6540, -2160, 360, 0, 8700, 0, 1740, 72, 870, 348, -290, -116, 290, -232, -174, 0, -5220, 1740, 1740, -580, -1160, 0, -2610, 522, 2610, -174, -1392],
   [-1800, -2160, -2160, -420, 6540, -2160, 360, 0, 0, 8700, 1740, 72, 0, 0, 580, 232, 290, -232, -174, 0, 5220, 1740, -1740, -580, -1160, 0, 0, 0, -5220, 348, -1392],
   [6900, 6540, 6540, 6540, 15240, 8280, -8340, -8700, -8700, -8700, -6960, 72, 0, 0, 0, 0, 435, -174, 261, 870, 0, 0, 0, 0, 3480, 0, 0, 0, 0, 0, 4176],
   [240, -60, -60, -60, -60, 8640, 5520, -1740, -1740, -1740, -1740, -288, 0, 0, 0, 0, 0, 0, -1044, 3480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-60, 1320, -420, -420, -420, 8280, -1380, 6960, -1740, -1740, -1740, 72, -870, -348, -290, -116, -145, -58, 261, -870, 0, 0, 0, -2320, -1160, 0, 0, 2088, 0, 696, 1392],
   [-60, -420, 1320, -420, -420, 8280, -1380, -1740, 6960, -1740, -1740, 72, 870, 348, -290, -116, -145, -58, 261, -870, 0, 0, -3480, 1160, -1160, 0, 0, -2088, 0, 696, 1392],
   [-60, -420, -420, 1320, -420, 8280, -1380, -1740, -1740, 6960, -1740, 72, 0, 0, 580, 232, -145, -58, 261, -870, 0, 0, 3480, 1160, -1160, 0, 0, 0, 0, -1392, 1392],
   [-60, -420, -420, -420, 1320, 8280, -1380, -1740, -1740, -1740, 6960, 72, 0, 0, 0, 0, 435, 174, 261, -870, 0, 0, 0, 0, 3480, 0, 0, 0, 0, 0, -4176]]

private def H_diagL : List ℤ :=
  [47259514880, 4393028808, 10242175800, 13179086424, 30726527400, 26358172848, 61453054800,
   43930288080, 4096870320, 824093184, 2472279552, 2472279552, 7416838656, 3708419328,
   552811200, 4422489600, 7370816000, 1474163200, 22112448000, 2764056000]

/-- Fast index map from `(i, j) : Fin 6 × Fin 6` (`¬(1 ≤ i ∧ i = j)`) into `Fin 31`. -/
def coordIdx (i j : Fin 6) : Option (Fin 31) :=
  if h0 : i.val = 0 then some ⟨j.val, by omega⟩
  else if hlt : j.val < i.val then some ⟨6 + 5 * (i.val - 1) + j.val, by omega⟩
  else if heq : j.val = i.val then none
  else some ⟨6 + 5 * (i.val - 1) + (j.val - 1), by omega⟩

def basisMatZ (p : Fin 20) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    match coordIdx i j with
    | none => 0
    | some m => (BIntL.getD p.val []).getD m.val 0

/-- Orthogonal rational eigenbasis of `T Ω(C_6)` (represented with cleared integer denominators). -/
noncomputable def basisMat (p : Fin 20) : Matrix (Fin 6) (Fin 6) ℝ :=
  basisMatZ p |>.map Int.cast

def normInt (p : Fin 20) : ℕ :=
  normIntL.getD p.val 1

private def A_eqZ (k m : Fin 31) : ℤ :=
  let (r, c) := coords31L.getD m.val (0, 0)
  if k.val < 6 then if r.val == k.val then 1 else 0
  else if k.val < 11 then if c.val == k.val - 6 then 1 else 0
  else (BIntL.getD (k.val - 11) []).getD m.val 0

private def checkCoordBijection : Bool :=
  (List.finRange 31).all (fun m =>
    let p := coords31L.getD m.val (0, 0)
    coordIdx p.1 p.2 == some m) &&
  (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
    match coordIdx i j with
    | none => (1 ≤ i.val && i == j)
    | some m => coords31L.getD m.val (0, 0) == (i, j))

private def checkBasisProps : Bool :=
  (List.finRange 20).all (fun p =>
    let normSum : ℤ := ((List.finRange 31).map fun m =>
      let v := (BIntL.getD p.val []).getD m.val 0; v * v).sum
    let rowOk := (List.finRange 6).all fun i =>
      ((List.finRange 6).map fun j => basisMatZ p i j).sum == 0
    let colOk := (List.finRange 6).all fun j =>
      ((List.finRange 6).map fun i => basisMatZ p i j).sum == 0
    normSum == (normInt p : ℤ) && 0 < normInt p && rowOk && colOk) &&
  (List.finRange 20).all (fun p => (List.finRange 20).all fun q =>
    if p == q then true else
      let d : ℤ := ((List.finRange 31).map fun m =>
        (BIntL.getD p.val []).getD m.val 0 * (BIntL.getD q.val []).getD m.val 0).sum
      d == 0) &&
  (List.finRange 31).all (fun i => (List.finRange 31).all fun j =>
    let s : ℤ := ((List.finRange 31).map fun k =>
      ((A_invZL.getD i.val []).getD k.val 0) * A_eqZ k j).sum
    s == if i == j then 41760 else 0)

private theorem basisProps_ok : checkCoordBijection = true ∧ checkBasisProps = true := by
  decide

private lemma coordIdx_coords31 (m : Fin 31) :
    coordIdx (coords31L.getD m.val (0, 0)).1 (coords31L.getD m.val (0, 0)).2 = some m := by
  have h := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp basisProps_ok.1).1) m (List.mem_finRange m)
  simpa using h

private lemma coordIdx_none_iff (i j : Fin 6) :
    coordIdx i j = none ↔ i.val ≠ 0 ∧ i = j := by
  have h := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp basisProps_ok.1).2) i (List.mem_finRange i)
  have h2 := (List.all_eq_true.mp h) j (List.mem_finRange j)
  cases hc : coordIdx i j with
  | none =>
    simp only [hc, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨fun _ => ⟨by omega, h2.2⟩, fun _ => rfl⟩
  | some m =>
    simp only [hc, beq_iff_eq] at h2
    constructor
    · intro h0; cases h0
    · intro hij
      exfalso
      have : coords31L.getD m.val (0, 0) = (i, j) := h2
      have hm := coordIdx_coords31 m
      rw [this] at hm
      unfold coordIdx at hc
      split_ifs at hc <;> omega

private lemma coords31_of_coordIdx_some {i j : Fin 6} {m : Fin 31} (h : coordIdx i j = some m) :
    coords31L.getD m.val (0, 0) = (i, j) := by
  have h1 := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp basisProps_ok.1).2) i (List.mem_finRange i)
  have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
  simp only [h, beq_iff_eq] at h2
  exact h2

lemma normInt_pos (p : Fin 20) : 0 < normInt p := by
  have h := (List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp basisProps_ok.2).1).1)
    p (List.mem_finRange p)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

lemma basisMat_tangentBrualdi (p : Fin 20) : TangentBrualdi 6 (basisMat p) := by
  have h := (List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp basisProps_ok.2).1).1)
    p (List.mem_finRange p)
  simp only [Bool.and_eq_true] at h
  refine ⟨fun i => ?_, fun j => ?_, fun i hi => ?_⟩
  · have hr := (List.all_eq_true.mp h.1.2) i (List.mem_finRange i)
    simp only [beq_iff_eq] at hr
    have heq : (∑ j : Fin 6, basisMatZ p i j) = 0 := by
      simpa [← List.sum_toFinset _ (List.nodup_finRange 6), List.toFinset_finRange] using hr
    have hcast : (∑ j : Fin 6, basisMat p i j) = ((∑ j : Fin 6, basisMatZ p i j : ℤ) : ℝ) := by
      simp [basisMat, Int.cast_sum]
    rw [hcast, heq, Int.cast_zero]
  · have hc := (List.all_eq_true.mp h.2) j (List.mem_finRange j)
    simp only [beq_iff_eq] at hc
    have heq : (∑ i : Fin 6, basisMatZ p i j) = 0 := by
      simpa [← List.sum_toFinset _ (List.nodup_finRange 6), List.toFinset_finRange] using hc
    have hcast : (∑ i : Fin 6, basisMat p i j) = ((∑ i : Fin 6, basisMatZ p i j : ℤ) : ℝ) := by
      simp [basisMat, Int.cast_sum]
    rw [hcast, heq, Int.cast_zero]
  · have hnone := (coordIdx_none_iff i i).mpr ⟨hi, rfl⟩
    simp [basisMat, basisMatZ, hnone]

private lemma sum_fin6_eq_fin31 (f : Fin 6 → Fin 6 → ℝ)
    (hf0 : ∀ i j : Fin 6, i.val ≠ 0 → i = j → f i j = 0) :
    (∑ i : Fin 6, ∑ j : Fin 6, f i j) =
      ∑ m : Fin 31, f (coords31L.getD m.val (0, 0)).1 (coords31L.getD m.val (0, 0)).2 := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => coords31L.getD m.val (0, 0))
    (fun _ _ _ => Finset.mem_univ _)
    (fun m₁ _ _ m₂ _ _ h => by
      have hm1 := coordIdx_coords31 m₁
      have hm2 := coordIdx_coords31 m₂
      rw [h] at hm1
      rw [hm1] at hm2
      exact Option.some.inj hm2)
    (fun ⟨i, j⟩ _ hij => by
      cases hc : coordIdx i j with
      | none =>
        have h0 := (coordIdx_none_iff i j).mp hc
        exact absurd (hf0 i j h0.1 h0.2) hij
      | some m =>
        refine ⟨m, Finset.mem_univ _, ?_, ?_⟩
        · rw [coords31_of_coordIdx_some hc]; exact hij
        · exact coords31_of_coordIdx_some hc)
    (fun _ _ _ => rfl)

lemma basisMat_sum_eq (p q : Fin 20) :
    (∑ i : Fin 6, ∑ j : Fin 6, basisMat p i j * basisMat q i j) =
      if p = q then (normInt p : ℝ) else 0 := by
  rw [sum_fin6_eq_fin31 _ (fun i j hi hij => by
    have hnone := (coordIdx_none_iff i j).mpr ⟨hi, hij⟩
    simp [basisMat, basisMatZ, hnone])]
  have hint : ∀ m : Fin 31,
      basisMat p (coords31L.getD m.val (0, 0)).1 (coords31L.getD m.val (0, 0)).2 *
        basisMat q (coords31L.getD m.val (0, 0)).1 (coords31L.getD m.val (0, 0)).2 =
      (((BIntL.getD p.val []).getD m.val 0 * (BIntL.getD q.val []).getD m.val 0 : ℤ) : ℝ) := by
    intro m
    simp only [basisMat, basisMatZ, Matrix.map_apply, Matrix.of_apply]
    rw [coordIdx_coords31]
    dsimp only
    rw [← Int.cast_mul]
  simp_rw [hint, ← Int.cast_sum]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have h := (List.all_eq_true.mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp basisProps_ok.2).1).1)
      p (List.mem_finRange p)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have heq : (∑ m : Fin 31, (BIntL.getD p.val []).getD m.val 0 * (BIntL.getD p.val []).getD m.val 0) =
        (normInt p : ℤ) := by
      simpa [← List.sum_toFinset _ (List.nodup_finRange 31), List.toFinset_finRange] using h.1.1.1
    exact_mod_cast heq
  · rw [if_neg hpq]
    have h1 := (List.all_eq_true.mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp basisProps_ok.2).1).2) p (List.mem_finRange p)
    have h2 := (List.all_eq_true.mp h1) q (List.mem_finRange q)
    simp only [beq_iff_eq, hpq, ↓reduceIte] at h2
    have heq : (∑ m : Fin 31, (BIntL.getD p.val []).getD m.val 0 * (BIntL.getD q.val []).getD m.val 0) = 0 := by
      simpa [← List.sum_toFinset _ (List.nodup_finRange 31), List.toFinset_finRange] using h2
    exact_mod_cast heq

lemma basisMat_frobNormSq (p : Fin 20) :
    GyiresConjecture20.frobNormSq (basisMat p) = (normInt p : ℝ) := by
  unfold GyiresConjecture20.frobNormSq
  simpa [sq] using basisMat_sum_eq p p

/-- Spanning theorem: every tangent matrix `V ∈ TangentBrualdi 6` is the exact orthogonal
projection onto `basisMat 0 .. basisMat 19`. -/
theorem tangentBrualdi_eq_basis_sum (V : Matrix (Fin 6) (Fin 6) ℝ) (hV : TangentBrualdi 6 V) :
    V = ∑ p : Fin 20, ((∑ i : Fin 6, ∑ j : Fin 6, V i j * basisMat p i j) / (normInt p : ℝ)) • basisMat p := by
  let α : Fin 20 → ℝ := fun p => (∑ i : Fin 6, ∑ j : Fin 6, V i j * basisMat p i j) / (normInt p : ℝ)
  let W : Matrix (Fin 6) (Fin 6) ℝ := V - ∑ p : Fin 20, α p • basisMat p
  have hWrow : ∀ i : Fin 6, ∑ j : Fin 6, W i j = 0 := by
    intro i
    simp only [W, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, hV.1 i, zero_sub, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.mul_sum, (basisMat_tangentBrualdi p).1 i, mul_zero]
  have hWcol : ∀ j : Fin 6, ∑ i : Fin 6, W i j = 0 := by
    intro j
    simp only [W, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, hV.2.1 j, zero_sub, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.mul_sum, (basisMat_tangentBrualdi p).2.1 j, mul_zero]
  have hWdiag : ∀ i : Fin 6, i.val ≠ 0 → W i i = 0 := by
    intro i hi
    simp only [W, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hV.2.2 i hi, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [(basisMat_tangentBrualdi p).2.2 i hi, mul_zero]
  have hWorth : ∀ p : Fin 20, ∑ i : Fin 6, ∑ j : Fin 6, W i j * basisMat p i j = 0 := by
    intro p
    simp only [W, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hsum : (∑ i : Fin 6, ∑ j : Fin 6, ∑ q : Fin 20, α q * basisMat q i j * basisMat p i j) =
        ∑ q : Fin 20, α q * (∑ i : Fin 6, ∑ j : Fin 6, basisMat q i j * basisMat p i j) := by
      have hswap : ∀ i : Fin 6,
          (∑ j : Fin 6, ∑ q : Fin 20, α q * basisMat q i j * basisMat p i j) =
            ∑ q : Fin 20, ∑ j : Fin 6, α q * basisMat q i j * basisMat p i j :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    have hdiag : (∑ q : Fin 20, α q * (∑ i : Fin 6, ∑ j : Fin 6, basisMat q i j * basisMat p i j)) =
        α p * (normInt p : ℝ) := by
      simp_rw [basisMat_sum_eq]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    have hnp : (normInt p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normInt_pos p).ne'
    rw [hdiag]
    simp only [α, div_mul_cancel₀ _ hnp, sub_self]
  let wVec : Fin 31 → ℝ := fun m =>
    W (coords31L.getD m.val (0, 0)).1 (coords31L.getD m.val (0, 0)).2
  have hAeq_zero : ∀ k : Fin 31, ∑ m : Fin 31, (A_eqZ k m : ℝ) * wVec m = 0 := by
    intro k
    by_cases hk6 : k.val < 6
    · have heq := hWrow ⟨k.val, hk6⟩
      have hsum : (∑ m : Fin 31, (A_eqZ k m : ℝ) * wVec m) =
          ∑ i : Fin 6, ∑ j : Fin 6, if i.val = k.val then W i j else 0 := by
        rw [sum_fin6_eq_fin31 (fun i j => if i.val = k.val then W i j else 0)
          (fun i j hi hij => by subst hij; split_ifs <;> simp [hWdiag i hi])]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [A_eqZ, hk6, ↓reduceIte]
        by_cases h : (coords31L.getD m.val (0, 0)).1.val = k.val
        · simp [wVec]
        · simp [wVec]
      rw [hsum]
      have hf : (∑ i : Fin 6, ∑ j : Fin 6, if i.val = k.val then W i j else 0) =
          ∑ j : Fin 6, W ⟨k.val, hk6⟩ j := by
        rw [Finset.sum_eq_single ⟨k.val, hk6⟩]
        · simp
        · intro i _ hi
          have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hf, heq]
    · by_cases hk11 : k.val < 11
      · have hk5 : k.val - 6 < 6 := by omega
        have heq := hWcol ⟨k.val - 6, hk5⟩
        have hsum : (∑ m : Fin 31, (A_eqZ k m : ℝ) * wVec m) =
            ∑ i : Fin 6, ∑ j : Fin 6, if j.val = k.val - 6 then W i j else 0 := by
          rw [sum_fin6_eq_fin31 (fun i j => if j.val = k.val - 6 then W i j else 0)
            (fun i j hi hij => by subst hij; split_ifs <;> simp [hWdiag i hi])]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [A_eqZ, hk6, hk11, ↓reduceIte]
          by_cases h : (coords31L.getD m.val (0, 0)).2.val = k.val - 6
          · simp [wVec]
          · simp [wVec]
        rw [hsum]
        have hf : (∑ i : Fin 6, ∑ j : Fin 6, if j.val = k.val - 6 then W i j else 0) =
            ∑ i : Fin 6, W i ⟨k.val - 6, hk5⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single ⟨k.val - 6, hk5⟩]
          · simp
          · intro j _ hj
            have hne : j.val ≠ k.val - 6 := fun h => hj (Fin.ext h)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hf, heq]
      · have hk20 : k.val - 11 < 20 := by omega
        have heq := hWorth ⟨k.val - 11, hk20⟩
        rw [sum_fin6_eq_fin31 (fun i j => W i j * basisMat ⟨k.val - 11, hk20⟩ i j)
          (fun i j hi hij => by subst hij; simp [hWdiag i hi])] at heq
        refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) heq
        simp only [A_eqZ, hk6, hk11, ↓reduceIte, basisMat, basisMatZ, Matrix.map_apply,
          Matrix.of_apply, coordIdx_coords31]
        ring
  have hw_zero : ∀ i : Fin 31, wVec i = 0 := by
    intro i
    have hmul : (∑ k : Fin 31, ((A_invZL.getD i.val []).getD k.val 0 : ℝ) *
        ∑ m : Fin 31, (A_eqZ k m : ℝ) * wVec m) = 0 := by
      simp_rw [hAeq_zero, mul_zero, Finset.sum_const_zero]
    simp_rw [Finset.mul_sum] at hmul
    rw [Finset.sum_comm] at hmul
    have hinv_id : ∀ j : Fin 31,
        (∑ k : Fin 31, ((A_invZL.getD i.val []).getD k.val 0 : ℝ) * (A_eqZ k j : ℝ)) =
          if i = j then (41760 : ℝ) else 0 := by
      intro j
      have h1 := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp basisProps_ok.2).2) i (List.mem_finRange i)
      have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
      simp only [beq_iff_eq] at h2
      have heqZ : (∑ k : Fin 31, (A_invZL.getD i.val []).getD k.val 0 * A_eqZ k j) =
          if i = j then 41760 else 0 := by
        simpa [← List.sum_toFinset _ (List.nodup_finRange 31), List.toFinset_finRange] using h2
      have heqR : (∑ k : Fin 31, ((A_invZL.getD i.val []).getD k.val 0 : ℝ) * (A_eqZ k j : ℝ)) =
          (((∑ k : Fin 31, (A_invZL.getD i.val []).getD k.val 0 * A_eqZ k j : ℤ)) : ℝ) := by
        simp [Int.cast_sum, Int.cast_mul]
      rw [heqR, heqZ]
      split_ifs <;> simp
    have hsum2 : (∑ m : Fin 31, ∑ k : Fin 31,
        ((A_invZL.getD i.val []).getD k.val 0 : ℝ) * ((A_eqZ k m : ℝ) * wVec m)) =
        (41760 : ℝ) * wVec i := by
      have hre : ∀ m : Fin 31, (∑ k : Fin 31,
          ((A_invZL.getD i.val []).getD k.val 0 : ℝ) * ((A_eqZ k m : ℝ) * wVec m)) =
          (∑ k : Fin 31, ((A_invZL.getD i.val []).getD k.val 0 : ℝ) * (A_eqZ k m : ℝ)) * wVec m := by
        intro m; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hre, hinv_id]
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp [hmi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum2] at hmul
    linarith
  have hW_zero : W = 0 := by
    ext i j
    cases hc : coordIdx i j with
    | none =>
      have h0 := (coordIdx_none_iff i j).mp hc
      rw [← h0.2]
      exact hWdiag i h0.1
    | some m =>
      have hcs := coords31_of_coordIdx_some hc
      have hw := hw_zero m
      simp only [wVec, hcs] at hw
      exact hw
  exact sub_eq_zero.mp hW_zero

lemma frobNormSq_basis_sum (α : Fin 20 → ℝ) :
    GyiresConjecture20.frobNormSq (∑ p : Fin 20, α p • basisMat p) =
      ∑ p : Fin 20, α p ^ 2 * (normInt p : ℝ) := by
  unfold GyiresConjecture20.frobNormSq
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sq]
  have hexp : ∀ i j : Fin 6,
      (∑ p : Fin 20, α p * basisMat p i j) * (∑ q : Fin 20, α q * basisMat q i j) =
        ∑ p : Fin 20, ∑ q : Fin 20, (α p * α q) * (basisMat p i j * basisMat q i j) := by
    intro i j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hexp]
  have hswap1 : ∀ i : Fin 6,
      (∑ j : Fin 6, ∑ p : Fin 20, ∑ q : Fin 20, (α p * α q) * (basisMat p i j * basisMat q i j)) =
        ∑ p : Fin 20, ∑ j : Fin 6, ∑ q : Fin 20, (α p * α q) * (basisMat p i j * basisMat q i j) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have h1 : (∑ p : Fin 20, ∑ i : Fin 6, ∑ j : Fin 6, ∑ q : Fin 20,
      α p * α q * (basisMat p i j * basisMat q i j)) =
      ∑ p : Fin 20, ∑ q : Fin 20, α p * α q *
        (∑ i : Fin 6, ∑ j : Fin 6, basisMat p i j * basisMat q i j) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hswap2 : ∀ i : Fin 6,
        (∑ j : Fin 6, ∑ q : Fin 20, α p * α q * (basisMat p i j * basisMat q i j)) =
          ∑ q : Fin 20, ∑ j : Fin 6, α p * α q * (basisMat p i j * basisMat q i j) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [basisMat_sum_eq]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp.symm]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-! ### Taylor Expansion via `Finset.prod_add` & `Ryser` Coefficient Equivalence -/

noncomputable def T_perm (k : ℕ) (X D : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Equiv.Perm (Fin 6),
    (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r)

noncomputable def T_ryser (k : ℕ) (X D : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  ∑ S : Finset (Fin 6), (-1 : ℝ) ^ (6 - S.card) *
    ∑ I ∈ Finset.univ.powersetCard k,
      (∏ i ∈ I, ∑ j ∈ S, D i j) * (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, X i j)

private lemma perm_add_smul_expand (X D : Matrix (Fin 6) (Fin 6) ℝ) (h : ℝ) :
    (X + h • D).permanent = ∑ k ∈ Finset.range 7, T_perm k X D * h ^ k := by
  unfold Matrix.permanent T_perm
  have hprod : ∀ σ : Equiv.Perm (Fin 6),
      (∏ r : Fin 6, (X (σ r) r + h * D (σ r) r)) =
        ∑ S : Finset (Fin 6), (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) * h ^ S.card := by
    intro σ
    simp_rw [add_comm (X (σ _) _) (h * D (σ _) _)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hprod]
  rw [Finset.sum_comm]
  have hpart : (∑ S : Finset (Fin 6), ∑ σ : Equiv.Perm (Fin 6),
      (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) * h ^ S.card) =
      ∑ k ∈ Finset.range 7, ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Equiv.Perm (Fin 6),
        (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) * h ^ k := by
    have hhk : (∑ k ∈ Finset.range 7, ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Equiv.Perm (Fin 6),
        (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) * h ^ k) =
        ∑ k ∈ Finset.range 7, ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Equiv.Perm (Fin 6),
          (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) * h ^ S.card := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hhk, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun _ => ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S), rfl⟩, fun _ => trivial⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      simp only [Finset.mem_powersetCard] at hS1 hS2
      exact hne (hS1.2.symm.trans hS2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← Finset.sum_mul]

private lemma ryser_add_smul_expand (X D : Matrix (Fin 6) (Fin 6) ℝ) (h : ℝ) :
    ryserSum (X + h • D) = ∑ k ∈ Finset.range 7, T_ryser k X D * h ^ k := by
  unfold ryserSum T_ryser
  have hprod : ∀ S : Finset (Fin 6),
      (∏ i : Fin 6, ∑ j ∈ S, (X i j + h * D i j)) =
        ∑ I : Finset (Fin 6), (∏ i ∈ I, ∑ j ∈ S, D i j) *
          (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, X i j) * h ^ I.card := by
    intro S
    have hrow : ∀ i : Fin 6, (∑ j ∈ S, (X i j + h * D i j)) =
        h * (∑ j ∈ S, D i j) + (∑ j ∈ S, X i j) := by
      intro i; rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
    simp_rw [hrow, Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hprod]
  have hpart : ∀ S : Finset (Fin 6),
      (∑ I : Finset (Fin 6), (∏ i ∈ I, ∑ j ∈ S, D i j) *
        (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, X i j) * h ^ I.card) =
        ∑ k ∈ Finset.range 7, ∑ I ∈ Finset.univ.powersetCard k,
          (∏ i ∈ I, ∑ j ∈ S, D i j) * (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, X i j) * h ^ k := by
    intro S
    have hhk : (∑ k ∈ Finset.range 7, ∑ I ∈ Finset.univ.powersetCard k,
        (∏ i ∈ I, ∑ j ∈ S, D i j) * (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, X i j) * h ^ k) =
        ∑ k ∈ Finset.range 7, ∑ I ∈ Finset.univ.powersetCard k,
          (∏ i ∈ I, ∑ j ∈ S, D i j) * (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, X i j) * h ^ I.card := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun I hI => ?_
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [hhk, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext I
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun _ => ⟨I.card, Nat.lt_succ_of_le (Finset.card_le_univ I), rfl⟩, fun _ => trivial⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I hI1 hI2
      simp only [Finset.mem_powersetCard] at hI1 hI2
      exact hne (hI1.2.symm.trans hI2.2)
  simp_rw [hpart, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]

theorem T_perm_eq_T_ryser (X D : Matrix (Fin 6) (Fin 6) ℝ) {k : ℕ} (hk : k < 7) :
    T_perm k X D = T_ryser k X D := by
  let P1 : Polynomial ℝ := ∑ j ∈ Finset.range 7, Polynomial.C (T_perm j X D) * Polynomial.X ^ j
  let P2 : Polynomial ℝ := ∑ j ∈ Finset.range 7, Polynomial.C (T_ryser j X D) * Polynomial.X ^ j
  have heval : ∀ h : ℝ, P1.eval h = P2.eval h := by
    intro h
    simp only [P1, P2, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← perm_add_smul_expand, ← ryser_add_smul_expand, ryser_eq_permanent]
  have hpoly : P1 = P2 := Polynomial.funext heval
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) hpoly
  simpa [P1, P2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc

theorem T_perm_zero_eq (X D : Matrix (Fin 6) (Fin 6) ℝ) :
    T_perm 0 X D = X.permanent := by
  unfold T_perm Matrix.permanent
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp

private lemma sum_powersetCard_two {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α → ℝ) :
    (∑ S ∈ s.powersetCard 2, ∑ p ∈ S, ∑ q ∈ S.erase p, g p q) =
      ∑ p ∈ s, ∑ q ∈ s.erase p, g p q := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1.2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨S, p⟩, q⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hSp, hq⟩
    rcases Finset.mem_sigma.mp hSp with ⟨hS, hp⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSs, _⟩
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqS⟩
    exact Finset.mem_sigma.mpr ⟨hSs hp, Finset.mem_erase.mpr ⟨hqp, hSs hqS⟩⟩
  · rintro ⟨⟨S₁, p₁⟩, q₁⟩ h1 ⟨⟨S₂, p₂⟩, q₂⟩ h2 h
    have hp : p₁ = p₂ := congrArg Sigma.fst h
    have hq : q₁ = q₂ := by simpa [hp] using congrArg Sigma.snd h
    subst hp; subst hq
    rcases Finset.mem_sigma.mp h1 with ⟨hSp1, hq1⟩
    rcases Finset.mem_sigma.mp hSp1 with ⟨hS1', hp1⟩
    rcases Finset.mem_powersetCard.mp hS1' with ⟨_, hcard1⟩
    rcases Finset.mem_erase.mp hq1 with ⟨hqp1, hqS1⟩
    rcases Finset.mem_sigma.mp h2 with ⟨hSp2, hq2⟩
    rcases Finset.mem_sigma.mp hSp2 with ⟨hS2', hp2⟩
    rcases Finset.mem_powersetCard.mp hS2' with ⟨_, hcard2⟩
    rcases Finset.mem_erase.mp hq2 with ⟨_, hqS2⟩
    have hS1 : {p₁, q₁} ⊆ S₁ := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hp1
      · rw [Finset.mem_singleton.mp hr]; exact hqS1
    have hS2 : {p₁, q₁} ⊆ S₂ := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hp2
      · rw [Finset.mem_singleton.mp hr]; exact hqS2
    have hcard := Finset.card_pair hqp1.symm
    have heq1 := (Finset.eq_of_subset_of_card_le hS1 (by rw [hcard, hcard1])).symm
    have heq2 := (Finset.eq_of_subset_of_card_le hS2 (by rw [hcard, hcard2])).symm
    subst heq1; subst heq2; rfl
  · rintro ⟨p, q⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hp, hq⟩
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqs⟩
    have hsub : {p, q} ⊆ s := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hp
      · rw [Finset.mem_singleton.mp hr]; exact hqs
    refine ⟨⟨⟨{p, q}, p⟩, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hqp.symm⟩, by simp⟩,
      Finset.mem_erase.mpr ⟨hqp, by simp⟩⟩, rfl⟩
  · rintro ⟨⟨S, p⟩, q⟩ _; rfl

theorem two_mul_T_perm_two_eq_hessianQuad (X D : Matrix (Fin 6) (Fin 6) ℝ) :
    2 * T_perm 2 X D = hessianQuad X D := by
  unfold T_perm hessianQuad
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsplit : ∀ (p q : Fin 6) (hpq : p ≠ q),
      (∏ r ∈ ({p, q} : Finset (Fin 6)), D (σ r) r) *
        (∏ r ∈ Finset.univ \ ({p, q} : Finset (Fin 6)), X (σ r) r) =
      D (σ p) p * D (σ q) q * ∏ r ∈ (Finset.univ.erase p).erase q, X (σ r) r := by
    intro p q hpq
    rw [Finset.prod_pair hpq]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext r; simp [Finset.mem_erase, and_comm]
  rw [← sum_powersetCard_two (Finset.univ : Finset (Fin 6))
    (fun p q => D (σ p) p * D (σ q) q * ∏ r ∈ (Finset.univ.erase p).erase q, X (σ r) r)]
  have h2 : ∀ S ∈ Finset.univ.powersetCard 2,
      (∑ p ∈ S, ∑ q ∈ S.erase p, D (σ p) p * D (σ q) q * ∏ r ∈ (Finset.univ.erase p).erase q, X (σ r) r) =
      2 * ((∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r)) := by
    intro S hS
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    have herqp : ({p, q} : Finset (Fin 6)).erase q = {p} := by
      rw [Finset.pair_comm p q, Finset.erase_insert (Finset.notMem_singleton.mpr hpq.symm)]
    rw [Finset.sum_pair hpq, Finset.erase_insert (Finset.notMem_singleton.mpr hpq), herqp,
      Finset.sum_singleton, Finset.sum_singleton, hsplit p q hpq]
    have hcomm : D (σ q) q * D (σ p) p * ∏ r ∈ (Finset.univ.erase q).erase p, X (σ r) r =
        D (σ p) p * D (σ q) q * ∏ r ∈ (Finset.univ.erase p).erase q, X (σ r) r := by
      have her : (Finset.univ.erase q).erase p = (Finset.univ.erase p).erase q := by
        ext r; simp [Finset.mem_erase, and_comm]
      rw [her, mul_comm (D (σ q) q)]
    rw [hcomm]; ring
  exact (Finset.sum_congr rfl h2).symm

/-! ### Stationarity `T_1 = 0` and Isotypic Hessian Lower Bound `λ_min = 4615187/243269632` -/

abbrev V6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def dot6 (a b : V6) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 +
    a.2.2.2.1 * b.2.2.2.1 + a.2.2.2.2.1 * b.2.2.2.2.1 + a.2.2.2.2.2 * b.2.2.2.2.2

private def rxAllV6 : List (ℤ × V6) :=
  (allBools 6).map fun S =>
    let pop := (List.finRange 6).foldl (fun c j => if S j then c + 1 else c) 0
    let sgn : ℤ := if (6 - pop) % 2 == 1 then -1 else 1
    let r (i : Fin 6) : ℤ :=
      (List.finRange 6).foldl (fun s j => if S j then s + XStar6Z i j else s) 0
    (sgn, (r 0, r 1, r 2, r 3, r 4, r 5))

private def rbAllV6 : List (List V6) :=
  (List.finRange 20).map fun p =>
    (allBools 6).map fun S =>
      let r (i : Fin 6) : ℤ :=
        (List.finRange 6).foldl (fun s j => if S j then s + basisMatZ p i j else s) 0
      (r 0, r 1, r 2, r 3, r 4, r 5)

private def checkT1Zero : Bool :=
  (List.finRange 20).all fun p =>
    let rbp := rbAllV6.getD p.val []
    let t1 := (List.zipWith (fun (sgn, x) b =>
      let (x0, x1, x2, x3, x4, x5) := x
      let (b0, b1, b2, b3, b4, b5) := b
      sgn * (b0*x1*x2*x3*x4*x5 + x0*b1*x2*x3*x4*x5 + x0*x1*b2*x3*x4*x5 +
             x0*x1*x2*b3*x4*x5 + x0*x1*x2*x3*b4*x5 + x0*x1*x2*x3*x4*b5)) rxAllV6 rbp).sum
    t1 == 0

private def makeW2 (sgn : ℤ) (x a : V6) : V6 :=
  let (x0, x1, x2, x3, x4, x5) := x
  let (a0, a1, a2, a3, a4, a5) := a
  let w01 := sgn*x2*x3*x4*x5; let w02 := sgn*x1*x3*x4*x5; let w03 := sgn*x1*x2*x4*x5
  let w04 := sgn*x1*x2*x3*x5; let w05 := sgn*x1*x2*x3*x4
  let w12 := sgn*x0*x3*x4*x5; let w13 := sgn*x0*x2*x4*x5; let w14 := sgn*x0*x2*x3*x5
  let w15 := sgn*x0*x2*x3*x4
  let w23 := sgn*x0*x1*x4*x5; let w24 := sgn*x0*x1*x3*x5; let w25 := sgn*x0*x1*x3*x4
  let w34 := sgn*x0*x1*x2*x5; let w35 := sgn*x0*x1*x2*x4
  let w45 := sgn*x0*x1*x2*x3
  (w01*a1 + w02*a2 + w03*a3 + w04*a4 + w05*a5,
   w01*a0 + w12*a2 + w13*a3 + w14*a4 + w15*a5,
   w02*a0 + w12*a1 + w23*a3 + w24*a4 + w25*a5,
   w03*a0 + w13*a1 + w23*a2 + w34*a4 + w35*a5,
   w04*a0 + w14*a1 + w24*a2 + w34*a3 + w45*a5,
   w05*a0 + w15*a1 + w25*a2 + w35*a3 + w45*a4)

private def checkHessDiag : Bool :=
  (List.finRange 20).all fun p =>
    let rbp := rbAllV6.getD p.val []
    let wAll := List.zipWith (fun (sgn, x) a => makeW2 sgn x a) rxAllV6 rbp
    let diagOk := (List.zipWith dot6 wAll rbp).sum == H_diagL.getD p.val 0
    let offOk := (List.finRange 20).all fun q =>
      if q.val ≤ p.val then true
      else (List.zipWith dot6 wAll (rbAllV6.getD q.val [])).sum == 0
    let eigOk := (4615187 : ℤ) * (256 ^ 4) * (normInt p : ℤ) ≤ 243269632 * H_diagL.getD p.val 0
    diagOk && offOk && eigOk

private theorem T1_and_hess_ok : checkT1Zero = true ∧ checkHessDiag = true := by
  decide

private lemma sum_allBools_eq {R : Type*} [AddCommMonoid R] (g : (Fin 6 → Bool) → R) :
    ((allBools 6).map g).sum = ∑ S : Finset (Fin 6), g (fun j => decide (j ∈ S)) := by
  rw [← List.sum_toFinset _ (nodup_allBools 6)]
  refine Finset.sum_bij' (fun f _ => Finset.univ.filter (fun j : Fin 6 => f j = true))
    (fun S _ => fun j => decide (j ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro f _; exact Finset.mem_univ _
  · intro S _; exact List.mem_toFinset.mpr (mem_allBools 6 _)
  · intro f _; ext j; simp
  · intro S _; ext j; simp
  · intro f _
    congr 1; ext j; simp

private lemma foldl_finRange_if_add {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (init : ℤ),
      L.foldl (fun s j => if decide (j ∈ S) then s + f j else s) init =
        init + ∑ j ∈ L.toFinset.filter (· ∈ S), f j := by
  intro L hnd init
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.toFinset_cons]
    by_cases ha : a ∈ S
    · have hna : a ∉ L.toFinset.filter (· ∈ S) := by
        simp [Finset.mem_filter, List.mem_toFinset, hnd.1]
      have hfil : (insert a L.toFinset).filter (· ∈ S) = insert a (L.toFinset.filter (· ∈ S)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxS⟩
        · rintro (rfl | ⟨hx, hxS⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr hx, hxS⟩
      rw [if_pos (decide_eq_true ha), ih hnd.2 (init + f a), hfil, Finset.sum_insert hna]
      ring
    · have hfil : (insert a L.toFinset).filter (· ∈ S) = L.toFinset.filter (· ∈ S) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxS⟩
          · exact absurd hxS ha
          · exact ⟨hx, hxS⟩
        · rintro ⟨hx, hxS⟩; exact ⟨Or.inr hx, hxS⟩
      rw [if_neg (by simp [ha]), ih hnd.2 init, hfil]

private lemma foldl_finRange_sum (S : Finset (Fin 6)) (f : Fin 6 → ℤ) :
    (List.finRange 6).foldl (fun s j => if decide (j ∈ S) then s + f j else s) 0 =
      ∑ j ∈ S, f j := by
  rw [foldl_finRange_if_add S f _ (List.nodup_finRange 6) 0, zero_add]
  congr 1
  ext x; simp [List.toFinset_finRange]

private lemma foldl_finRange_if_count {n : ℕ} (S : Finset (Fin n)) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (init : ℕ),
      L.foldl (fun c j => if decide (j ∈ S) then c + 1 else c) init =
        init + (L.toFinset.filter (· ∈ S)).card := by
  intro L hnd init
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.toFinset_cons]
    by_cases ha : a ∈ S
    · have hna : a ∉ L.toFinset.filter (· ∈ S) := by
        simp [Finset.mem_filter, List.mem_toFinset, hnd.1]
      have hfil : (insert a L.toFinset).filter (· ∈ S) = insert a (L.toFinset.filter (· ∈ S)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxS⟩
        · rintro (rfl | ⟨hx, hxS⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr hx, hxS⟩
      rw [if_pos (decide_eq_true ha), ih hnd.2 (init + 1), hfil, Finset.card_insert_of_notMem hna]
      omega
    · have hfil : (insert a L.toFinset).filter (· ∈ S) = L.toFinset.filter (· ∈ S) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxS⟩
          · exact absurd hxS ha
          · exact ⟨hx, hxS⟩
        · rintro ⟨hx, hxS⟩; exact ⟨Or.inr hx, hxS⟩
      rw [if_neg (by simp [ha]), ih hnd.2 init, hfil]

private lemma foldl_finRange_count (S : Finset (Fin 6)) :
    (List.finRange 6).foldl (fun c j => if decide (j ∈ S) then c + 1 else c) 0 = S.card := by
  rw [foldl_finRange_if_count S _ (List.nodup_finRange 6) 0, zero_add]
  congr 1
  ext x; simp [List.toFinset_finRange]

private lemma sgn_eq_negOne_pow (k : ℕ) :
    (if k % 2 == 1 then (-1 : ℤ) else 1) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) % 2 = 0 := by omega
    rw [hm]; simp [show m + m = 2 * m by omega, pow_mul]
  · have hm : (2 * m + 1) % 2 = 1 := by omega
    rw [hm]; simp [pow_add, pow_mul]

private lemma zipWith_map {α β₁ β₂ γ : Type*} (f : β₁ → β₂ → γ)
    (l : List α) (g₁ : α → β₁) (g₂ : α → β₂) :
    List.zipWith f (l.map g₁) (l.map g₂) = l.map (fun x => f (g₁ x) (g₂ x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.zipWith_cons_cons, ih]

private lemma prod_erase_fin6 {α : Type*} [CommMonoid α] (f : Fin 6 → α) (i₀ : Fin 6) :
    (∏ i ∈ Finset.univ.erase i₀, f i) = ∏ i : Fin 6, if i = i₀ then 1 else f i := by
  rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin 6)) (fun i => if i = i₀ then 1 else f i) (Finset.mem_univ i₀)]
  simp only [↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [if_neg (Finset.mem_erase.mp hi).1]

private lemma prod_erase_erase_fin6 {α : Type*} [CommMonoid α] (f : Fin 6 → α) (i₀ k₀ : Fin 6) :
    (∏ i ∈ (Finset.univ.erase i₀).erase k₀, f i) =
      ∏ i : Fin 6, if decide (i ≠ i₀ ∧ i ≠ k₀) then f i else 1 := by
  have hs : (Finset.univ.erase i₀).erase k₀ =
      (Finset.univ : Finset (Fin 6)).filter (fun i => i ≠ i₀ ∧ i ≠ k₀) := by
    ext i; simp [Finset.mem_erase, and_comm]
  rw [hs, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => by simp

private lemma dot6_makeW2_eq (sgn : ℤ) (x a b : Fin 6 → ℤ) :
    dot6 (makeW2 sgn (x 0, x 1, x 2, x 3, x 4, x 5) (a 0, a 1, a 2, a 3, a 4, a 5))
      (b 0, b 1, b 2, b 3, b 4, b 5) =
    sgn * ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
      a i * b k * ∏ r ∈ (Finset.univ.erase i).erase k, x r := by
  simp_rw [prod_erase_erase_fin6]
  simp only [Fin.sum_univ_six, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.prod_univ_six]
  simp
  unfold dot6 makeW2
  ring

private lemma rxAllV6_eq :
    rxAllV6 = (allBools 6).map (fun S =>
      let pop := (List.finRange 6).foldl (fun c j => if S j then c + 1 else c) 0
      let sgn : ℤ := if (6 - pop) % 2 == 1 then -1 else 1
      let r (i : Fin 6) : ℤ :=
        (List.finRange 6).foldl (fun s j => if S j then s + XStar6Z i j else s) 0
      (sgn, (r 0, r 1, r 2, r 3, r 4, r 5))) := rfl

private lemma rbAllV6_getD (p : Fin 20) :
    rbAllV6.getD p.val [] = (allBools 6).map (fun S =>
      let r (i : Fin 6) : ℤ :=
        (List.finRange 6).foldl (fun s j => if S j then s + basisMatZ p i j else s) 0
      (r 0, r 1, r 2, r 3, r 4, r 5)) := by
  unfold rbAllV6
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [p.isLt]

private lemma T_ryser_one_basis (p : Fin 20) : T_ryser 1 (XStar 6) (basisMat p) = 0 := by
  have hchk := (List.all_eq_true.mp T1_and_hess_ok.1) p (List.mem_finRange p)
  simp only [beq_iff_eq] at hchk
  rw [rxAllV6_eq, rbAllV6_getD p, zipWith_map, sum_allBools_eq] at hchk
  have hsumZ : ∑ S : Finset (Fin 6), (-1 : ℤ) ^ (6 - S.card) *
      ∑ i₀ : Fin 6, (∑ j ∈ S, basisMatZ p i₀ j) *
        ∏ i ∈ Finset.univ.erase i₀, (∑ j ∈ S, XStar6Z i j) = 0 := by
    rw [← hchk]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [foldl_finRange_count, sgn_eq_negOne_pow, foldl_finRange_sum]
    congr 1
    simp_rw [prod_erase_fin6]
    simp only [Fin.sum_univ_six, Fin.prod_univ_six, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    norm_num
    ring
  have hsumR : ∑ S : Finset (Fin 6), (-1 : ℝ) ^ (6 - S.card) *
      ∑ i₀ : Fin 6, (∑ j ∈ S, basisMat p i₀ j) *
        ∏ i ∈ Finset.univ.erase i₀, (∑ j ∈ S, (XStar6Z i j : ℝ)) = 0 := by
    have hz := congrArg (Int.cast : ℤ → ℝ) hsumZ
    push_cast at hz
    simpa [basisMat, basisMatZ, Matrix.map_apply] using hz
  have htr : T_ryser 1 (XStar 6) (basisMat p) =
      (1 / 256 : ℝ) ^ 5 * ∑ S : Finset (Fin 6), (-1 : ℝ) ^ (6 - S.card) *
        ∑ i₀ : Fin 6, (∑ j ∈ S, basisMat p i₀ j) *
          ∏ i ∈ Finset.univ.erase i₀, (∑ j ∈ S, (XStar6Z i j : ℝ)) := by
    unfold T_ryser
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_left_comm]
    congr 1
    have hpow : (∑ I ∈ Finset.univ.powersetCard 1,
        (∏ i ∈ I, ∑ j ∈ S, basisMat p i j) *
          (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j)) =
        ∑ i₀ : Fin 6, (∑ j ∈ S, basisMat p i₀ j) *
          ∏ i ∈ Finset.univ.erase i₀, ∑ j ∈ S, XStar 6 i j := by
      symm
      refine Finset.sum_bij (fun i₀ _ => ({i₀} : Finset (Fin 6)))
        (fun i₀ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton _⟩)
        (fun a _ b _ h => Finset.singleton_injective h)
        (fun I hI => by
          obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hI).2
          exact ⟨i₀, Finset.mem_univ _, rfl⟩)
        (fun i₀ _ => by
          rw [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase])
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    have hprodX : (∏ i ∈ Finset.univ.erase i₀, ∑ j ∈ S, XStar 6 i j) =
        (1 / 256 : ℝ) ^ 5 * ∏ i ∈ Finset.univ.erase i₀, ∑ j ∈ S, (XStar6Z i j : ℝ) := by
      have hcard : (Finset.univ.erase i₀ : Finset (Fin 6)).card = 5 := by
        simp [Finset.card_erase_of_mem]
      have hX : ∀ i : Fin 6, (∑ j ∈ S, XStar 6 i j) =
          (1 / 256 : ℝ) * ∑ j ∈ S, (XStar6Z i j : ℝ) := by
        intro i
        simp_rw [XStar6_eq_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
      simp_rw [hX, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hprodX]; ring
  rw [htr, hsumR, mul_zero]

theorem T_perm_one_XStar6_eq_zero (V : Matrix (Fin 6) (Fin 6) ℝ) (hV : TangentBrualdi 6 V) :
    T_perm 1 (XStar 6) V = 0 := by
  let α : Fin 20 → ℝ := fun p =>
    (∑ i : Fin 6, ∑ j : Fin 6, V i j * basisMat p i j) / (normInt p : ℝ)
  have hVsum := tangentBrualdi_eq_basis_sum V hV
  change V = ∑ p : Fin 20, α p • basisMat p at hVsum
  rw [hVsum, T_perm_eq_T_ryser (XStar 6) (∑ p : Fin 20, α p • basisMat p) (by omega)]
  have hlin : T_ryser 1 (XStar 6) (∑ p : Fin 20, α p • basisMat p) =
      ∑ p : Fin 20, α p * T_ryser 1 (XStar 6) (basisMat p) := by
    unfold T_ryser
    have h1 : ∀ S : Finset (Fin 6),
        (∑ I ∈ Finset.univ.powersetCard 1,
          (∏ i ∈ I, ∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) *
            (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j)) =
        ∑ p : Fin 20, α p * ∑ I ∈ Finset.univ.powersetCard 1,
          (∏ i ∈ I, ∑ j ∈ S, basisMat p i j) *
            (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j) := by
      intro S
      have hexp : ∀ I ∈ Finset.univ.powersetCard 1,
          (∏ i ∈ I, ∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) *
            (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j) =
          ∑ p : Fin 20, α p * ((∏ i ∈ I, ∑ j ∈ S, basisMat p i j) *
            (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j)) := by
        intro I hI
        obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hI).2
        simp only [Finset.prod_singleton, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
    simp_rw [h1]
    have hpush : ∀ S : Finset (Fin 6),
        (-1 : ℝ) ^ (6 - S.card) * ∑ p : Fin 20, α p * ∑ I ∈ Finset.univ.powersetCard 1,
          (∏ i ∈ I, ∑ j ∈ S, basisMat p i j) * (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j) =
        ∑ p : Fin 20, α p * ((-1 : ℝ) ^ (6 - S.card) * ∑ I ∈ Finset.univ.powersetCard 1,
          (∏ i ∈ I, ∑ j ∈ S, basisMat p i j) * (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j)) := by
      intro S
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  rw [hlin]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [T_ryser_one_basis p, mul_zero]

private noncomputable def B_ryser (X D₁ D₂ : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  ∑ S : Finset (Fin 6), (-1 : ℝ) ^ (6 - S.card) *
    ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
      (∑ j ∈ S, D₁ i j) * (∑ j ∈ S, D₂ k j) *
        (∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j)

private lemma B_ryser_self (X D : Matrix (Fin 6) (Fin 6) ℝ) :
    B_ryser X D D = 2 * T_ryser 2 X D := by
  unfold B_ryser T_ryser
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_left_comm]
  congr 1
  symm
  rw [Finset.mul_sum]
  rw [← sum_powersetCard_two (Finset.univ : Finset (Fin 6))
    (fun i k => (∑ j ∈ S, D i j) * (∑ j ∈ S, D k j) *
      ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j)]
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨i, k, hik, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hI).2
  have herki : ({i, k} : Finset (Fin 6)).erase k = {i} := by
    rw [Finset.pair_comm i k, Finset.erase_insert (Finset.notMem_singleton.mpr hik.symm)]
  rw [Finset.sum_pair hik, Finset.erase_insert (Finset.notMem_singleton.mpr hik), herki,
    Finset.sum_singleton, Finset.sum_singleton]
  have hsdiff : Finset.univ \ ({i, k} : Finset (Fin 6)) = (Finset.univ.erase i).erase k := by
    ext r; simp [Finset.mem_erase, and_comm]
  have her : (Finset.univ.erase k).erase i = (Finset.univ.erase i).erase k := by
    ext r; simp [Finset.mem_erase, and_comm]
  rw [Finset.prod_pair hik, hsdiff, her]
  ring

private lemma B_ryser_sum_basis (X : Matrix (Fin 6) (Fin 6) ℝ) (α : Fin 20 → ℝ) :
    B_ryser X (∑ p : Fin 20, α p • basisMat p) (∑ q : Fin 20, α q • basisMat q) =
      ∑ p : Fin 20, ∑ q : Fin 20, α p * α q * B_ryser X (basisMat p) (basisMat q) := by
  unfold B_ryser
  have hexp : ∀ S : Finset (Fin 6),
      (∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
        (∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) *
          (∑ j ∈ S, (∑ q : Fin 20, α q • basisMat q) k j) *
            ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j) =
      ∑ p : Fin 20, ∑ q : Fin 20, α p * α q *
        ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
          (∑ j ∈ S, basisMat p i j) * (∑ j ∈ S, basisMat q k j) *
            ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j := by
    intro S
    have hrow : ∀ i : Fin 6, (∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) =
        ∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p i j := by
      intro i
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
    simp_rw [hrow]
    have hterm : ∀ i : Fin 6, ∀ k ∈ Finset.univ.erase i,
        (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p i j) *
          (∑ q : Fin 20, α q * ∑ j ∈ S, basisMat q k j) *
            (∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j) =
        ∑ p : Fin 20, ∑ q : Fin 20, α p * α q *
          ((∑ j ∈ S, basisMat p i j) * (∑ j ∈ S, basisMat q k j) *
            ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j) := by
      intro i k _
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hswapK : ∀ i : Fin 6,
        (∑ k ∈ Finset.univ.erase i,
          (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p i j) *
            (∑ q : Fin 20, α q * ∑ j ∈ S, basisMat q k j) *
              ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j) =
        ∑ p : Fin 20, ∑ q : Fin 20, α p * α q * ∑ k ∈ Finset.univ.erase i,
          (∑ j ∈ S, basisMat p i j) * (∑ j ∈ S, basisMat q k j) *
            ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j := by
      intro i
      rw [Finset.sum_congr rfl (hterm i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hswapK]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  have hpush : ∀ S : Finset (Fin 6),
      (-1 : ℝ) ^ (6 - S.card) * ∑ p : Fin 20, ∑ q : Fin 20, α p * α q *
          ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
            (∑ j ∈ S, basisMat p i j) * (∑ j ∈ S, basisMat q k j) *
              ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j =
      ∑ p : Fin 20, ∑ q : Fin 20, α p * α q * ((-1 : ℝ) ^ (6 - S.card) *
          ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
            (∑ j ∈ S, basisMat p i j) * (∑ j ∈ S, basisMat q k j) *
              ∏ r ∈ (Finset.univ.erase i).erase k, ∑ j ∈ S, X r j) := by
    intro S
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

private lemma B_ryser_basisMat_eq (p q : Fin 20) :
    (256 : ℝ) ^ 4 * B_ryser (XStar 6) (basisMat p) (basisMat q) =
      if p = q then (H_diagL.getD p.val 0 : ℝ) else 0 := by
  have hsumZ : ∀ a b : Fin 20, a.val ≤ b.val →
      ∑ S : Finset (Fin 6), (-1 : ℤ) ^ (6 - S.card) *
        ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
          (∑ j ∈ S, basisMatZ a i j) * (∑ j ∈ S, basisMatZ b k j) *
            ∏ r ∈ (Finset.univ.erase i).erase k, (∑ j ∈ S, XStar6Z r j) =
      if a = b then H_diagL.getD a.val 0 else 0 := by
    intro a b hab
    have hchk := (List.all_eq_true.mp T1_and_hess_ok.2) a (List.mem_finRange a)
    have hdiag := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1
    by_cases heq : a = b
    · subst heq
      rw [if_pos rfl]
      have hd := hdiag.1
      simp only [beq_iff_eq] at hd
      rw [rxAllV6_eq, rbAllV6_getD a, zipWith_map, zipWith_map, sum_allBools_eq] at hd
      rw [← hd]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [foldl_finRange_count, sgn_eq_negOne_pow, foldl_finRange_sum]
      exact (dot6_makeW2_eq _ _ _ _).symm
    · rw [if_neg heq]
      have hoff := (List.all_eq_true.mp hdiag.2) b (List.mem_finRange b)
      have hlt : ¬ (b.val ≤ a.val) := by
        intro hba; exact heq (Fin.ext (Nat.le_antisymm hab hba))
      simp only [hlt, ↓reduceIte, beq_iff_eq] at hoff
      rw [rxAllV6_eq, rbAllV6_getD a, rbAllV6_getD b, zipWith_map, zipWith_map, sum_allBools_eq] at hoff
      rw [← hoff]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [foldl_finRange_count, sgn_eq_negOne_pow, foldl_finRange_sum]
      exact (dot6_makeW2_eq _ _ _ _).symm
  have hsymm : B_ryser (XStar 6) (basisMat p) (basisMat q) =
      B_ryser (XStar 6) (basisMat q) (basisMat p) := by
    unfold B_ryser
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨i, k⟩ _ => ⟨k, i⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, k⟩ h
      have hik := (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1
      dsimp only at hik
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
    · intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
      have hk := congrArg Sigma.fst h
      have hi : i₁ = i₂ := by simpa [hk] using congrArg Sigma.snd h
      subst hi; subst hk; rfl
    · intro ⟨k, i⟩ h
      have hk : (⟨k, i⟩ : Σ _ : Fin 6, Fin 6).snd ≠ (⟨k, i⟩ : Σ _ : Fin 6, Fin 6).fst :=
        (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1
      dsimp only at hk
      exact ⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩⟩, rfl⟩
    · intro ⟨i, k⟩ _
      dsimp only
      have her : (Finset.univ.erase k).erase i = (Finset.univ.erase i).erase k := by
        ext r; simp [Finset.mem_erase, and_comm]
      rw [her, mul_comm (∑ j ∈ S, basisMat p i j)]
  have hscale : ∀ a b : Fin 20,
      (256 : ℝ) ^ 4 * B_ryser (XStar 6) (basisMat a) (basisMat b) =
        ((∑ S : Finset (Fin 6), (-1 : ℤ) ^ (6 - S.card) *
          ∑ i : Fin 6, ∑ k ∈ Finset.univ.erase i,
            (∑ j ∈ S, basisMatZ a i j) * (∑ j ∈ S, basisMatZ b k j) *
              ∏ r ∈ (Finset.univ.erase i).erase k, (∑ j ∈ S, XStar6Z r j) : ℤ) : ℝ) := by
    intro a b
    push_cast
    unfold B_ryser
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hcard : ((Finset.univ.erase i).erase k : Finset (Fin 6)).card = 4 := by
      have hik : k ∈ Finset.univ.erase i := hk
      rw [Finset.card_erase_of_mem hik, Finset.card_erase_of_mem (Finset.mem_univ i)]
      decide
    have hX : ∀ r : Fin 6, (∑ j ∈ S, XStar 6 r j) =
        (1 / 256 : ℝ) * ∑ j ∈ S, (XStar6Z r j : ℝ) := by
      intro r
      simp_rw [XStar6_eq_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
    simp_rw [hX, Finset.prod_mul_distrib, Finset.prod_const, hcard, basisMat, basisMatZ, Matrix.map_apply]
    ring
  rcases le_total p.val q.val with hpq | hqp
  · rw [hscale p q, hsumZ p q hpq]
    split_ifs <;> simp
  · rw [hsymm, hscale q p, hsumZ q p hqp]
    by_cases heq : p = q
    · subst heq; simp
    · have hne : q ≠ p := fun h => heq h.symm
      simp [heq, hne]

theorem hessian_XStar_6_lower_bound (V : Matrix (Fin 6) (Fin 6) ℝ) (hV : TangentBrualdi 6 V) :
    (4615187 / 243269632 : ℝ) * GyiresConjecture20.frobNormSq V ≤ hessianQuad (XStar 6) V := by
  let α : Fin 20 → ℝ := fun p =>
    (∑ i : Fin 6, ∑ j : Fin 6, V i j * basisMat p i j) / (normInt p : ℝ)
  have hVsum := tangentBrualdi_eq_basis_sum V hV
  change V = ∑ p : Fin 20, α p • basisMat p at hVsum
  rw [hVsum, frobNormSq_basis_sum α, ← two_mul_T_perm_two_eq_hessianQuad,
    T_perm_eq_T_ryser (XStar 6) (∑ p : Fin 20, α p • basisMat p) (by omega),
    ← B_ryser_self, B_ryser_sum_basis]
  have h256 : (0 : ℝ) < (256 : ℝ) ^ 4 := by norm_num
  have heq : (∑ p : Fin 20, ∑ q : Fin 20, α p * α q * B_ryser (XStar 6) (basisMat p) (basisMat q)) =
      ∑ p : Fin 20, α p ^ 2 * ((H_diagL.getD p.val 0 : ℝ) / (256 : ℝ) ^ 4) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hinner : ∀ q : Fin 20,
        α p * α q * B_ryser (XStar 6) (basisMat p) (basisMat q) =
          if p = q then α p ^ 2 * ((H_diagL.getD p.val 0 : ℝ) / (256 : ℝ) ^ 4) else 0 := by
      intro q
      have hb := B_ryser_basisMat_eq p q
      have hbd : B_ryser (XStar 6) (basisMat p) (basisMat q) =
          (if p = q then (H_diagL.getD p.val 0 : ℝ) else 0) / (256 : ℝ) ^ 4 := by
        rw [← hb]; field_simp [h256.ne']
      rw [hbd]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte]; ring
      · simp [hpq]
    simp_rw [hinner]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  rw [heq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hchk := (List.all_eq_true.mp T1_and_hess_ok.2) p (List.mem_finRange p)
  have heig := ((Bool.and_eq_true _ _).mp hchk).2
  simp only [decide_eq_true_eq] at heig
  have heigR : (4615187 : ℝ) * (256 : ℝ) ^ 4 * (normInt p : ℝ) ≤
      (243269632 : ℝ) * (H_diagL.getD p.val 0 : ℝ) := by
    exact_mod_cast heig
  have hlam : (4615187 / 243269632 : ℝ) * (normInt p : ℝ) ≤
      (H_diagL.getD p.val 0 : ℝ) / (256 : ℝ) ^ 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) h256]
    linarith
  nlinarith [sq_nonneg (α p)]

/-! ### Section 4: `T_3..T_6` Upper Bounds and Strict Local Minimality Ball `B(X*(6), 1/35)` -/

lemma frobNormSq_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ GyiresConjecture20.frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma permanent_sq_le_frobNormSq_pow {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) ℝ) :
    M.permanent ^ 2 ≤ GyiresConjecture20.frobNormSq M ^ m := by
  have habs : |M.permanent| ≤ ∏ j : Fin m, ∑ i : Fin m, |M i j| := by
    calc |M.permanent|
        ≤ ∑ σ : Equiv.Perm (Fin m), |∏ j : Fin m, M (σ j) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ j : Fin m, |M (σ j) j| := by
          refine Finset.sum_congr rfl fun σ _ => Finset.abs_prod _ _
      _ = ∑ f ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)),
            ∏ j : Fin m, |M (f j) j| := by
          symm
          exact Finset.sum_image (fun σ₁ _ σ₂ _ h => DFunLike.coe_injective h)
      _ ≤ ∑ f : Fin m → Fin m, ∏ j : Fin m, |M (f j) j| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro f _ _; exact Finset.prod_nonneg fun j _ => abs_nonneg _
      _ = ∏ j : Fin m, ∑ i : Fin m, |M i j| := by
          rw [Fintype.prod_sum (fun j i => |M i j|)]
  have hsq : M.permanent ^ 2 ≤ (∏ j : Fin m, ∑ i : Fin m, |M i j|) ^ 2 := by
    rw [← sq_abs M.permanent]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs : ∀ j : Fin m, (∑ i : Fin m, |M i j|) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (M i j) ^ 2 := by
    intro j
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun i => |M i j|)
    simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using h
  have hprod_cs : (∏ j : Fin m, ∑ i : Fin m, |M i j|) ^ 2 ≤
      (m : ℝ) ^ m * ∏ j : Fin m, ∑ i : Fin m, (M i j) ^ 2 := by
    rw [← Finset.prod_pow]
    calc ∏ j : Fin m, (∑ i : Fin m, |M i j|) ^ 2
        ≤ ∏ j : Fin m, ((m : ℝ) * ∑ i : Fin m, (M i j) ^ 2) := by
          refine Finset.prod_le_prod (fun j _ => sq_nonneg _) fun j _ => hcs j
      _ = (m : ℝ) ^ m * ∏ j : Fin m, ∑ i : Fin m, (M i j) ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ham : ∏ j : Fin m, ∑ i : Fin m, (M i j) ^ 2 ≤
      (GyiresConjecture20.frobNormSq M / (m : ℝ)) ^ m := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hw_sum : ∑ _j : Fin m, (1 / (m : ℝ)) = 1 := by
      simp [Finset.sum_const, hm_pos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m))
      (fun _ => (1 / (m : ℝ))) (fun j => ∑ i : Fin m, (M i j) ^ 2)
      (fun _ _ => by positivity) hw_sum (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hgm_pow := pow_le_pow_left₀ (by positivity) hgm m
    have hlhs : (∏ j : Fin m, (∑ i : Fin m, (M i j) ^ 2) ^ (1 / (m : ℝ))) ^ m =
        ∏ j : Fin m, ∑ i : Fin m, (M i j) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp [hm_pos.ne']
    have hrhs : (∑ j : Fin m, (1 / (m : ℝ)) * ∑ i : Fin m, (M i j) ^ 2) =
        GyiresConjecture20.frobNormSq M / (m : ℝ) := by
      unfold GyiresConjecture20.frobNormSq
      rw [← Finset.mul_sum, Finset.sum_comm]
      ring
    rwa [hlhs, hrhs] at hgm_pow
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc M.permanent ^ 2
      ≤ (∏ j : Fin m, ∑ i : Fin m, |M i j|) ^ 2 := hsq
    _ ≤ (m : ℝ) ^ m * ∏ j : Fin m, ∑ i : Fin m, (M i j) ^ 2 := hprod_cs
    _ ≤ (m : ℝ) ^ m * (GyiresConjecture20.frobNormSq M / (m : ℝ)) ^ m := by
        refine mul_le_mul_of_nonneg_left ham (by positivity)
    _ = GyiresConjecture20.frobNormSq M ^ m := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hm_ne)]

lemma frobNormSq_submatrix_le {k m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (r c : Fin k → Fin m) (hr : Function.Injective r) (hc : Function.Injective c) :
    GyiresConjecture20.frobNormSq (M.submatrix r c) ≤ GyiresConjecture20.frobNormSq M := by
  unfold GyiresConjecture20.frobNormSq
  have hrow : ∀ i : Fin k, (∑ j : Fin k, (M (r i) (c j)) ^ 2) ≤ ∑ y : Fin m, (M (r i) y) ^ 2 := by
    intro i
    rw [← Finset.sum_image (f := fun y => (M (r i) y) ^ 2) (fun a _ b _ h => hc h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc ∑ i : Fin k, ∑ j : Fin k, (M (r i) (c j)) ^ 2
      ≤ ∑ i : Fin k, ∑ y : Fin m, (M (r i) y) ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ x ∈ Finset.univ.image r, ∑ y : Fin m, (M x y) ^ 2 := by
        symm; exact Finset.sum_image (fun a _ b _ h => hr h)
    _ ≤ ∑ x : Fin m, ∑ y : Fin m, (M x y) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _

private def sumComplSdiff (S : Finset (Fin 6)) : {x // ¬ x ∈ S} ≃ {x // x ∈ Finset.univ \ S} where
  toFun x := ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
  invFun x := ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def mkFullEquiv {k : ℕ} (S : Finset (Fin 6)) (hS : S.card = k)
    (hSc : (Finset.univ \ S).card = 6 - k) : Fin k ⊕ Fin (6 - k) ≃ Fin 6 :=
  (Equiv.sumCongr (S.orderIsoOfFin hS).toEquiv
    (((Finset.univ \ S).orderIsoOfFin hSc).toEquiv.trans (sumComplSdiff S).symm)).trans
    (Equiv.sumCompl (· ∈ S))

private lemma mkFullEquiv_inl {k : ℕ} (S : Finset (Fin 6)) (hS : S.card = k)
    (hSc : (Finset.univ \ S).card = 6 - k) (a : Fin k) :
    mkFullEquiv S hS hSc (Sum.inl a) = (S.orderIsoOfFin hS a).1 := rfl

private lemma mkFullEquiv_inr {k : ℕ} (S : Finset (Fin 6)) (hS : S.card = k)
    (hSc : (Finset.univ \ S).card = 6 - k) (b : Fin (6 - k)) :
    mkFullEquiv S hS hSc (Sum.inr b) = ((Finset.univ \ S).orderIsoOfFin hSc b).1 := rfl

private lemma perm_split_fin6 (k : ℕ) (X D : Matrix (Fin 6) (Fin 6) ℝ)
    (S : Finset (Fin 6)) (hS : S.card = k) :
    (∑ σ : Equiv.Perm (Fin 6),
      (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r)) =
    ∑ T ∈ (Finset.univ.powersetCard k).attach,
      let hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
      let hSc : (Finset.univ \ S).card = 6 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
      let hTc : (Finset.univ \ T.1).card = 6 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
      let eS : Fin k ≃ {x // x ∈ S} := (S.orderIsoOfFin hS).toEquiv
      let eT : Fin k ≃ {x // x ∈ T.1} := (T.1.orderIsoOfFin hT).toEquiv
      let eSc : Fin (6 - k) ≃ {x // x ∈ Finset.univ \ S} :=
        ((Finset.univ \ S).orderIsoOfFin hSc).toEquiv
      let eTc : Fin (6 - k) ≃ {x // x ∈ Finset.univ \ T.1} :=
        ((Finset.univ \ T.1).orderIsoOfFin hTc).toEquiv
      (D.submatrix (fun i => (eT i).1) (fun j => (eS j).1)).permanent *
      (X.submatrix (fun i => (eTc i).1) (fun j => (eSc j).1)).permanent := by
  have hSc : (Finset.univ \ S).card = 6 - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
  let eFullS := mkFullEquiv S hS hSc
  have hrhs : ∀ T ∈ (Finset.univ.powersetCard k).attach,
      (let hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
      let hTc : (Finset.univ \ T.1).card = 6 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
      (D.submatrix (fun i => (T.1.orderIsoOfFin hT i).1) (fun j => (S.orderIsoOfFin hS j).1)).permanent *
      (X.submatrix (fun i => ((Finset.univ \ T.1).orderIsoOfFin hTc i).1)
        (fun j => ((Finset.univ \ S).orderIsoOfFin hSc j).1)).permanent) =
      ∑ τ : Equiv.Perm (Fin k) × Equiv.Perm (Fin (6 - k)),
        let hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
        let hTc : (Finset.univ \ T.1).card = 6 - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
        let σ : Equiv.Perm (Fin 6) :=
          eFullS.symm.trans ((Equiv.sumCongr τ.1 τ.2).trans (mkFullEquiv T.1 hT hTc))
        (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) := by
    intro T _
    dsimp only
    unfold Matrix.permanent
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [Matrix.submatrix_apply]
    congr 1
    · refine Finset.prod_bij (fun a _ => (S.orderIsoOfFin hS a).1)
        (fun a _ => (S.orderIsoOfFin hS a).2)
        (fun a₁ _ a₂ _ h => (S.orderIsoOfFin hS).injective (Subtype.ext h))
        (fun r hr => ⟨(S.orderIsoOfFin hS).symm ⟨r, hr⟩, Finset.mem_univ _,
          congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨r, hr⟩)⟩)
        (fun a _ => by
          have hs : eFullS.symm (S.orderIsoOfFin hS a).1 = Sum.inl a := by
            rw [← mkFullEquiv_inl S hS hSc a]; exact eFullS.symm_apply_apply (Sum.inl a)
          dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
          rw [hs, Equiv.sumCongr_apply, Sum.map_inl, mkFullEquiv_inl])
    · refine Finset.prod_bij (fun b _ => ((Finset.univ \ S).orderIsoOfFin hSc b).1)
        (fun b _ => ((Finset.univ \ S).orderIsoOfFin hSc b).2)
        (fun b₁ _ b₂ _ h => ((Finset.univ \ S).orderIsoOfFin hSc).injective (Subtype.ext h))
        (fun r hr => ⟨((Finset.univ \ S).orderIsoOfFin hSc).symm ⟨r, hr⟩, Finset.mem_univ _,
          congrArg Subtype.val (((Finset.univ \ S).orderIsoOfFin hSc).apply_symm_apply ⟨r, hr⟩)⟩)
        (fun b _ => by
          have hs : eFullS.symm ((Finset.univ \ S).orderIsoOfFin hSc b).1 = Sum.inr b := by
            rw [← mkFullEquiv_inr S hS hSc b]; exact eFullS.symm_apply_apply (Sum.inr b)
          dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
          rw [hs, Equiv.sumCongr_apply, Sum.map_inr, mkFullEquiv_inr])
  have hrhs_sum : (∑ T ∈ (Finset.univ.powersetCard k).attach,
      let hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
      let hSc : (Finset.univ \ S).card = 6 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
      let hTc : (Finset.univ \ T.1).card = 6 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
      let eS : Fin k ≃ {x // x ∈ S} := (S.orderIsoOfFin hS).toEquiv
      let eT : Fin k ≃ {x // x ∈ T.1} := (T.1.orderIsoOfFin hT).toEquiv
      let eSc : Fin (6 - k) ≃ {x // x ∈ Finset.univ \ S} :=
        ((Finset.univ \ S).orderIsoOfFin hSc).toEquiv
      let eTc : Fin (6 - k) ≃ {x // x ∈ Finset.univ \ T.1} :=
        ((Finset.univ \ T.1).orderIsoOfFin hTc).toEquiv
      (D.submatrix (fun i => (eT i).1) (fun j => (eS j).1)).permanent *
      (X.submatrix (fun i => (eTc i).1) (fun j => (eSc j).1)).permanent) =
      ∑ T ∈ (Finset.univ.powersetCard k).attach,
      ∑ τ : Equiv.Perm (Fin k) × Equiv.Perm (Fin (6 - k)),
        let hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
        let hTc : (Finset.univ \ T.1).card = 6 - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
        let σ : Equiv.Perm (Fin 6) :=
          eFullS.symm.trans ((Equiv.sumCongr τ.1 τ.2).trans (mkFullEquiv T.1 hT hTc))
        (∏ r ∈ S, D (σ r) r) * (∏ r ∈ Finset.univ \ S, X (σ r) r) :=
    Finset.sum_congr rfl hrhs
  rw [hrhs_sum, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ =>
      let hT : x.1.1.card = k := (Finset.mem_powersetCard.mp x.1.2).2
      let hTc : (Finset.univ \ x.1.1).card = 6 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
      eFullS.symm.trans ((Equiv.sumCongr x.2.1 x.2.2).trans (mkFullEquiv x.1.1 hT hTc)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨T₁, τ₁⟩ _ ⟨T₂, τ₂⟩ _ h
    have him : ∀ (T : {T // T ∈ Finset.univ.powersetCard k}) (τ : Equiv.Perm (Fin k) × Equiv.Perm (Fin (6 - k))),
        let hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
        let hTc : (Finset.univ \ T.1).card = 6 - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
        S.image (eFullS.symm.trans ((Equiv.sumCongr τ.1 τ.2).trans (mkFullEquiv T.1 hT hTc))) = T.1 := by
      intro T τ hT hTc
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨a, ha⟩ := (S.orderIsoOfFin hS).surjective ⟨r, hr⟩
        have hr' : r = (S.orderIsoOfFin hS a).1 := congrArg Subtype.val ha.symm
        have hs : eFullS.symm r = Sum.inl a := by
          rw [hr', ← mkFullEquiv_inl S hS hSc a]; exact eFullS.symm_apply_apply (Sum.inl a)
        simp [hs, mkFullEquiv_inl]
      · intro hy
        let a := τ.1.symm ((T.1.orderIsoOfFin hT).symm ⟨y, hy⟩)
        refine ⟨(S.orderIsoOfFin hS a).1, (S.orderIsoOfFin hS a).2, ?_⟩
        have hs : eFullS.symm (S.orderIsoOfFin hS a).1 = Sum.inl a := by
          rw [← mkFullEquiv_inl S hS hSc a]; exact eFullS.symm_apply_apply (Sum.inl a)
        dsimp only [Equiv.trans_apply]
        rw [hs, Equiv.sumCongr_apply, Sum.map_inl, mkFullEquiv_inl]
        dsimp only [a]
        rw [Equiv.apply_symm_apply]
        exact congrArg Subtype.val ((T.1.orderIsoOfFin hT).apply_symm_apply ⟨y, hy⟩)
    have hTeq : T₁ = T₂ := Subtype.ext (by rw [← him T₁ τ₁, ← him T₂ τ₂, h])
    subst hTeq
    have hτ : Equiv.sumCongr τ₁.1 τ₁.2 = Equiv.sumCongr τ₂.1 τ₂.2 := by
      ext x
      have hx := Equiv.ext_iff.mp h (eFullS x)
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hx
      exact (mkFullEquiv T₁.1 _ _).injective hx
    have h1 : τ₁.1 = τ₂.1 := DFunLike.ext τ₁.1 τ₂.1 fun a => by
      have hx := Equiv.ext_iff.mp hτ (Sum.inl a)
      simpa using hx
    have h2 : τ₁.2 = τ₂.2 := DFunLike.ext τ₁.2 τ₂.2 fun b => by
      have hx := Equiv.ext_iff.mp hτ (Sum.inr b)
      simpa using hx
    exact Sigma.ext rfl (heq_of_eq (Prod.ext h1 h2))
  · intro σ _
    let Tset : Finset (Fin 6) := S.image σ
    have hTmem : Tset ∈ Finset.univ.powersetCard k := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective S σ.injective, hS]⟩
    let T : {T // T ∈ Finset.univ.powersetCard k} := ⟨Tset, hTmem⟩
    have hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
    have hTc : (Finset.univ \ T.1).card = 6 - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
    let f : Fin k ⊕ Fin (6 - k) ≃ Fin k ⊕ Fin (6 - k) :=
      eFullS.trans (σ.trans (mkFullEquiv T.1 hT hTc).symm)
    have hf_inl : ∀ a : Fin k, ∃ a' : Fin k, f (Sum.inl a) = Sum.inl a' := by
      intro a
      have hmem : σ (eFullS (Sum.inl a)) ∈ T.1 := by
        rw [mkFullEquiv_inl]
        exact Finset.mem_image_of_mem σ (S.orderIsoOfFin hS a).2
      let a' := (T.1.orderIsoOfFin hT).symm ⟨σ (eFullS (Sum.inl a)), hmem⟩
      refine ⟨a', ?_⟩
      dsimp only [f, Equiv.trans_apply]
      rw [Equiv.symm_apply_eq, mkFullEquiv_inl]
      exact congrArg Subtype.val ((T.1.orderIsoOfFin hT).apply_symm_apply ⟨σ (eFullS (Sum.inl a)), hmem⟩).symm
    have hf_inr : ∀ b : Fin (6 - k), ∃ b' : Fin (6 - k), f (Sum.inr b) = Sum.inr b' := by
      intro b
      have hnmem : σ (eFullS (Sum.inr b)) ∉ T.1 := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨r, hr, hrσ⟩
        have heq := σ.injective hrσ
        rw [mkFullEquiv_inr] at heq
        have hns := (Finset.mem_sdiff.mp ((Finset.univ \ S).orderIsoOfFin hSc b).2).2
        rw [← heq] at hns
        exact hns hr
      have hmem : σ (eFullS (Sum.inr b)) ∈ Finset.univ \ T.1 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnmem⟩
      let b' := ((Finset.univ \ T.1).orderIsoOfFin hTc).symm ⟨σ (eFullS (Sum.inr b)), hmem⟩
      refine ⟨b', ?_⟩
      dsimp only [f, Equiv.trans_apply]
      rw [Equiv.symm_apply_eq, mkFullEquiv_inr]
      exact congrArg Subtype.val (((Finset.univ \ T.1).orderIsoOfFin hTc).apply_symm_apply ⟨σ (eFullS (Sum.inr b)), hmem⟩).symm
    let τ₁ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun a => (hf_inl a).choose) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ h => ?_, rfl⟩
      dsimp only at h
      have h' : f (Sum.inl a₁) = f (Sum.inl a₂) := by
        rw [(hf_inl a₁).choose_spec, (hf_inl a₂).choose_spec, h]
      exact Sum.inl.inj (f.injective h'))
    let τ₂ : Equiv.Perm (Fin (6 - k)) := Equiv.ofBijective (fun b => (hf_inr b).choose) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun b₁ b₂ h => ?_, rfl⟩
      dsimp only at h
      have h' : f (Sum.inr b₁) = f (Sum.inr b₂) := by
        rw [(hf_inr b₁).choose_spec, (hf_inr b₂).choose_spec, h]
      exact Sum.inr.inj (f.injective h'))
    refine ⟨⟨T, (τ₁, τ₂)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
    refine DFunLike.ext _ _ fun r => ?_
    obtain ⟨x, rfl⟩ := eFullS.surjective r
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases x with
    | inl a =>
      have hfa := (hf_inl a).choose_spec
      dsimp only [f, Equiv.trans_apply] at hfa
      have hτ : τ₁ a = (hf_inl a).choose := rfl
      rw [Equiv.sumCongr_apply, Sum.map_inl, hτ]
      rw [Equiv.symm_apply_eq] at hfa
      exact hfa.symm
    | inr b =>
      have hfb := (hf_inr b).choose_spec
      dsimp only [f, Equiv.trans_apply] at hfb
      have hτ : τ₂ b = (hf_inr b).choose := rfl
      rw [Equiv.sumCongr_apply, Sum.map_inr, hτ]
      rw [Equiv.symm_apply_eq] at hfb
      exact hfb.symm

private theorem xstar6Z_bounds_ok :
    ((List.finRange 6).all fun i => (List.finRange 6).all fun j =>
      decide (0 ≤ XStar6Z i j ∧ XStar6Z i j ≤ 53)) &&
    (((List.finRange 6).map fun i =>
      ((List.finRange 6).map fun j => XStar6Z i j).sum).sum == 6 * 256) = true := by
  decide

private lemma XStar6_nonneg (i j : Fin 6) : 0 ≤ XStar 6 i j := by
  have h1 := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp xstar6Z_bounds_ok).1) i (List.mem_finRange i)
  have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
  simp only [decide_eq_true_eq] at h2
  rw [XStar6_eq_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hz : (0 : ℝ) ≤ (XStar6Z i j : ℝ) := by exact_mod_cast h2.1
  positivity

private lemma XStar6_le (i j : Fin 6) : XStar 6 i j ≤ 53 / 256 := by
  have h1 := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp xstar6Z_bounds_ok).1) i (List.mem_finRange i)
  have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
  simp only [decide_eq_true_eq] at h2
  rw [XStar6_eq_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hz : (XStar6Z i j : ℝ) ≤ 53 := by exact_mod_cast h2.2
  linarith

private lemma XStar6_sum_eq : ∑ i : Fin 6, ∑ j : Fin 6, XStar 6 i j = 6 := by
  have hs := ((Bool.and_eq_true _ _).mp xstar6Z_bounds_ok).2
  simp only [beq_iff_eq] at hs
  have heq : (∑ i : Fin 6, ∑ j : Fin 6, XStar6Z i j) = 6 * 256 := by
    simpa [← List.sum_toFinset _ (List.nodup_finRange 6), List.toFinset_finRange] using hs
  simp_rw [XStar6_eq_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
  have hz : (∑ i : Fin 6, ∑ j : Fin 6, (XStar6Z i j : ℝ)) = 6 * 256 := by exact_mod_cast heq
  rw [hz]; ring

private lemma card_powersetCard5_sdiff_mem (i : Fin 6) :
    ((Finset.univ.powersetCard 5).filter (fun S => i ∈ Finset.univ \ S)).card = 1 := by
  fin_cases i <;> decide

private lemma card_powersetCard4_mem (i : Fin 6) :
    ((Finset.univ.powersetCard 4).filter (fun S => i ∈ S)).card = 10 := by
  fin_cases i <;> decide

private lemma sum_powersetCard5_sdiff (f : Fin 6 → ℝ) :
    (∑ S ∈ Finset.univ.powersetCard 5, ∑ j ∈ Finset.univ \ S, f j) = ∑ j : Fin 6, f j := by
  have hf : ∀ S : Finset (Fin 6), (∑ j ∈ Finset.univ \ S, f j) =
      ∑ j : Fin 6, if j ∈ Finset.univ \ S then f j else 0 :=
    fun S => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hL : (∑ S ∈ Finset.univ.powersetCard 5, ∑ j ∈ Finset.univ \ S, f j) =
      ∑ S ∈ Finset.univ.powersetCard 5, ∑ j : Fin 6, if j ∈ Finset.univ \ S then f j else 0 :=
    Finset.sum_congr rfl fun S _ => hf S
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsum : (∑ S ∈ Finset.univ.powersetCard 5, if j ∈ Finset.univ \ S then f j else 0) =
      ∑ S ∈ (Finset.univ.powersetCard 5).filter (fun S => j ∈ Finset.univ \ S), f j :=
    (Finset.sum_filter (fun S => j ∈ Finset.univ \ S) (fun _ => f j)).symm
  rw [hsum, Finset.sum_const, nsmul_eq_mul, card_powersetCard5_sdiff_mem j]
  simp

private lemma sum_powersetCard4_mem (f : Fin 6 → ℝ) :
    (∑ S ∈ Finset.univ.powersetCard 4, ∑ j ∈ S, f j) = 10 * ∑ j : Fin 6, f j := by
  have hf : ∀ S : Finset (Fin 6), (∑ j ∈ S, f j) =
      ∑ j : Fin 6, if j ∈ S then f j else 0 :=
    fun S => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hL : (∑ S ∈ Finset.univ.powersetCard 4, ∑ j ∈ S, f j) =
      ∑ S ∈ Finset.univ.powersetCard 4, ∑ j : Fin 6, if j ∈ S then f j else 0 :=
    Finset.sum_congr rfl fun S _ => hf S
  rw [hL, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsum : (∑ S ∈ Finset.univ.powersetCard 4, if j ∈ S then f j else 0) =
      ∑ S ∈ (Finset.univ.powersetCard 4).filter (fun S => j ∈ S), f j :=
    (Finset.sum_filter (fun S => j ∈ S) (fun _ => f j)).symm
  rw [hsum, Finset.sum_const, nsmul_eq_mul, card_powersetCard4_mem j]
  ring

lemma T6_bound (X Δ : Matrix (Fin 6) (Fin 6) ℝ) :
    |T_perm 6 X Δ| ≤ GyiresConjecture20.frobNormSq Δ ^ 3 := by
  have h6 : T_perm 6 X Δ = Δ.permanent := by
    have hp6 : (Finset.univ : Finset (Fin 6)).powersetCard 6 = {Finset.univ} := by decide
    unfold T_perm Matrix.permanent
    rw [hp6, Finset.sum_singleton, Finset.sdiff_self]
    simp
  rw [h6]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by
    calc Δ.permanent ^ 2 ≤ GyiresConjecture20.frobNormSq Δ ^ 6 :=
          permanent_sq_le_frobNormSq_pow (by omega) Δ
      _ = (GyiresConjecture20.frobNormSq Δ ^ 3) ^ 2 := by ring)
    (pow_nonneg (frobNormSq_nonneg Δ) 3))

lemma T5_bound (Δ : Matrix (Fin 6) (Fin 6) ℝ) :
    |T_perm 5 (XStar 6) Δ| ≤ 6 * Real.sqrt (GyiresConjecture20.frobNormSq Δ) ^ 5 := by
  let r := Real.sqrt (GyiresConjecture20.frobNormSq Δ)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = GyiresConjecture20.frobNormSq Δ := Real.sq_sqrt (frobNormSq_nonneg Δ)
  unfold T_perm
  rw [← Finset.sum_attach (Finset.univ.powersetCard 5)]
  have hsplit : ∀ S ∈ (Finset.univ.powersetCard 5).attach,
      |∑ σ : Equiv.Perm (Fin 6), (∏ r ∈ S.1, Δ (σ r) r) * (∏ r ∈ Finset.univ \ S.1, XStar 6 (σ r) r)| ≤
        r ^ 5 * ∑ T ∈ (Finset.univ.powersetCard 5).attach,
          ∑ i ∈ Finset.univ \ T.1, ∑ j ∈ Finset.univ \ S.1, XStar 6 i j := by
    intro S _
    have hS : S.1.card = 5 := (Finset.mem_powersetCard.mp S.2).2
    rw [perm_split_fin6 5 (XStar 6) Δ S.1 hS]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    dsimp only
    have hT : T.1.card = 5 := (Finset.mem_powersetCard.mp T.2).2
    have hSc : (Finset.univ \ S.1).card = 6 - 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
    have hTc : (Finset.univ \ T.1).card = 6 - 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
    let Dsub := Δ.submatrix (fun i => (T.1.orderIsoOfFin hT i).1) (fun j => (S.1.orderIsoOfFin hS j).1)
    let Xsub := (XStar 6).submatrix (fun i => ((Finset.univ \ T.1).orderIsoOfFin hTc i).1)
      (fun j => ((Finset.univ \ S.1).orderIsoOfFin hSc j).1)
    have hD : |Dsub.permanent| ≤ r ^ 5 := by
      refine abs_le.mpr (abs_le_of_sq_le_sq' (by
        calc Dsub.permanent ^ 2 ≤ GyiresConjecture20.frobNormSq Dsub ^ 5 :=
              permanent_sq_le_frobNormSq_pow (by omega) Dsub
          _ ≤ GyiresConjecture20.frobNormSq Δ ^ 5 := by
              refine pow_le_pow_left₀ (frobNormSq_nonneg Dsub) ?_ 5
              exact frobNormSq_submatrix_le Δ _ _
                (fun a b h => (T.1.orderIsoOfFin hT).injective (Subtype.ext h))
                (fun a b h => (S.1.orderIsoOfFin hS).injective (Subtype.ext h))
          _ = (r ^ 5) ^ 2 := by rw [← hr_sq]; ring) (pow_nonneg hr_nn 5))
    have hX : Xsub.permanent = ∑ i ∈ Finset.univ \ T.1, ∑ j ∈ Finset.univ \ S.1, XStar 6 i j := by
      let z0 : Fin (6 - 5) := ⟨0, by decide⟩
      have hx1 : Xsub.permanent = Xsub z0 z0 := by
        unfold Matrix.permanent
        have hu : (Finset.univ : Finset (Fin (6 - 5))) = {z0} := by
          ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
        have hp : ∀ σ : Equiv.Perm (Fin (6 - 5)), σ = 1 := fun σ =>
          Equiv.ext fun a => Fin.ext (by omega)
        have hpu : (Finset.univ : Finset (Equiv.Perm (Fin (6 - 5)))) = {1} := by
          ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hp σ
        rw [hpu, Finset.sum_singleton, hu, Finset.prod_singleton]
        rfl
      have ht_eq : Finset.univ \ T.1 = {((Finset.univ \ T.1).orderIsoOfFin hTc z0).1} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨((Finset.univ \ T.1).orderIsoOfFin hTc z0).2, fun x hx => ?_⟩
        obtain ⟨a, ha⟩ := ((Finset.univ \ T.1).orderIsoOfFin hTc).surjective ⟨x, hx⟩
        have ha0 : a = z0 := Fin.ext (by omega)
        rw [ha0] at ha
        exact congrArg Subtype.val ha.symm
      have hs_eq : Finset.univ \ S.1 = {((Finset.univ \ S.1).orderIsoOfFin hSc z0).1} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨((Finset.univ \ S.1).orderIsoOfFin hSc z0).2, fun x hx => ?_⟩
        obtain ⟨a, ha⟩ := ((Finset.univ \ S.1).orderIsoOfFin hSc).surjective ⟨x, hx⟩
        have ha0 : a = z0 := Fin.ext (by omega)
        rw [ha0] at ha
        exact congrArg Subtype.val ha.symm
      rw [hx1, ht_eq, hs_eq, Finset.sum_singleton, Finset.sum_singleton]
      rfl
    have hXnn : 0 ≤ Xsub.permanent := by
      rw [hX]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => XStar6_nonneg i j
    change |Dsub.permanent * Xsub.permanent| ≤ r ^ 5 * ∑ i ∈ Finset.univ \ T.1, ∑ j ∈ Finset.univ \ S.1, XStar 6 i j
    rw [abs_mul, abs_of_nonneg hXnn, hX]
    exact mul_le_mul_of_nonneg_right hD (by rw [← hX]; exact hXnn)
  calc |∑ S ∈ (Finset.univ.powersetCard 5).attach,
          ∑ σ : Equiv.Perm (Fin 6), (∏ r ∈ S.1, Δ (σ r) r) * (∏ r ∈ Finset.univ \ S.1, XStar 6 (σ r) r)|
      ≤ ∑ S ∈ (Finset.univ.powersetCard 5).attach,
          |∑ σ : Equiv.Perm (Fin 6), (∏ r ∈ S.1, Δ (σ r) r) * (∏ r ∈ Finset.univ \ S.1, XStar 6 (σ r) r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ.powersetCard 5).attach,
          r ^ 5 * ∑ T ∈ (Finset.univ.powersetCard 5).attach,
            ∑ i ∈ Finset.univ \ T.1, ∑ j ∈ Finset.univ \ S.1, XStar 6 i j :=
          Finset.sum_le_sum hsplit
    _ = r ^ 5 * ∑ S ∈ Finset.univ.powersetCard 5, ∑ T ∈ Finset.univ.powersetCard 5,
          ∑ i ∈ Finset.univ \ T, ∑ j ∈ Finset.univ \ S, XStar 6 i j := by
          rw [← Finset.mul_sum]
          congr 1
    _ = 6 * r ^ 5 := by
          have hsumS : ∀ T : Finset (Fin 6), (∑ S ∈ Finset.univ.powersetCard 5,
              ∑ i ∈ Finset.univ \ T, ∑ j ∈ Finset.univ \ S, XStar 6 i j) =
              ∑ i ∈ Finset.univ \ T, ∑ j : Fin 6, XStar 6 i j := by
            intro T
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => sum_powersetCard5_sdiff (fun j => XStar 6 i j)
          rw [Finset.sum_comm]
          simp_rw [hsumS]
          rw [sum_powersetCard5_sdiff (fun i => ∑ j : Fin 6, XStar 6 i j), XStar6_sum_eq, mul_comm]

lemma T4_bound (Δ : Matrix (Fin 6) (Fin 6) ℝ) :
    |T_perm 4 (XStar 6) Δ| ≤ 200 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ ^ 2 := by
  have h2card : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  unfold T_perm
  rw [← Finset.sum_attach (Finset.univ.powersetCard 4)]
  have hsplit : ∀ S ∈ (Finset.univ.powersetCard 4).attach,
      |∑ σ : Equiv.Perm (Fin 6), (∏ r ∈ S.1, Δ (σ r) r) * (∏ r ∈ Finset.univ \ S.1, XStar 6 (σ r) r)| ≤
        2 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ *
          ∑ T ∈ (Finset.univ.powersetCard 4).attach, ∑ i ∈ T.1, ∑ j ∈ S.1, Δ i j ^ 2 := by
    intro S _
    have hS : S.1.card = 4 := (Finset.mem_powersetCard.mp S.2).2
    rw [perm_split_fin6 4 (XStar 6) Δ S.1 hS]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    dsimp only
    have hT : T.1.card = 4 := (Finset.mem_powersetCard.mp T.2).2
    have hSc : (Finset.univ \ S.1).card = 6 - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
    have hTc : (Finset.univ \ T.1).card = 6 - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
    let Dsub := Δ.submatrix (fun i => (T.1.orderIsoOfFin hT i).1) (fun j => (S.1.orderIsoOfFin hS j).1)
    let Xsub := (XStar 6).submatrix (fun i => ((Finset.univ \ T.1).orderIsoOfFin hTc i).1)
      (fun j => ((Finset.univ \ S.1).orderIsoOfFin hSc j).1)
    have hDfrob : GyiresConjecture20.frobNormSq Dsub = ∑ i ∈ T.1, ∑ j ∈ S.1, Δ i j ^ 2 := by
      unfold GyiresConjecture20.frobNormSq
      refine Finset.sum_bij (fun a _ => (T.1.orderIsoOfFin hT a).1)
        (fun a _ => (T.1.orderIsoOfFin hT a).2)
        (fun a₁ _ a₂ _ h => (T.1.orderIsoOfFin hT).injective (Subtype.ext h))
        (fun i hi => ⟨(T.1.orderIsoOfFin hT).symm ⟨i, hi⟩, Finset.mem_univ _,
          congrArg Subtype.val ((T.1.orderIsoOfFin hT).apply_symm_apply ⟨i, hi⟩)⟩)
        (fun a _ => ?_)
      refine Finset.sum_bij (fun b _ => (S.1.orderIsoOfFin hS b).1)
        (fun b _ => (S.1.orderIsoOfFin hS b).2)
        (fun b₁ _ b₂ _ h => (S.1.orderIsoOfFin hS).injective (Subtype.ext h))
        (fun j hj => ⟨(S.1.orderIsoOfFin hS).symm ⟨j, hj⟩, Finset.mem_univ _,
          congrArg Subtype.val ((S.1.orderIsoOfFin hS).apply_symm_apply ⟨j, hj⟩)⟩)
        (fun b _ => rfl)
    have hD : |Dsub.permanent| ≤ GyiresConjecture20.frobNormSq Δ * GyiresConjecture20.frobNormSq Dsub := by
      have hsub := frobNormSq_submatrix_le Δ (fun i => (T.1.orderIsoOfFin hT i).1)
        (fun j => (S.1.orderIsoOfFin hS j).1)
        (fun a b h => (T.1.orderIsoOfFin hT).injective (Subtype.ext h))
        (fun a b h => (S.1.orderIsoOfFin hS).injective (Subtype.ext h))
      have hp := permanent_sq_le_frobNormSq_pow (by omega : 0 < 4) Dsub
      have hsq : Dsub.permanent ^ 2 ≤ (GyiresConjecture20.frobNormSq Dsub ^ 2) ^ 2 := by
        calc Dsub.permanent ^ 2 ≤ GyiresConjecture20.frobNormSq Dsub ^ 4 := hp
          _ = (GyiresConjecture20.frobNormSq Dsub ^ 2) ^ 2 := by ring
      have habs := abs_le.mpr (abs_le_of_sq_le_sq' hsq (sq_nonneg _))
      calc |Dsub.permanent| ≤ GyiresConjecture20.frobNormSq Dsub ^ 2 := habs
        _ = GyiresConjecture20.frobNormSq Dsub * GyiresConjecture20.frobNormSq Dsub := by ring
        _ ≤ GyiresConjecture20.frobNormSq Δ * GyiresConjecture20.frobNormSq Dsub :=
            mul_le_mul_of_nonneg_right hsub (frobNormSq_nonneg Dsub)
    have hXnn : 0 ≤ Xsub.permanent := by
      unfold Matrix.permanent
      exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun b _ => XStar6_nonneg _ _
    have hXle : Xsub.permanent ≤ 2 * (53 / 256 : ℝ) ^ 2 := by
      unfold Matrix.permanent
      calc ∑ σ : Equiv.Perm (Fin (6 - 4)), ∏ j : Fin (6 - 4), Xsub (σ j) j
          ≤ ∑ _σ : Equiv.Perm (Fin (6 - 4)), (53 / 256 : ℝ) ^ (6 - 4) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hprod : ∏ j : Fin (6 - 4), Xsub (σ j) j ≤ ∏ _j : Fin (6 - 4), (53 / 256 : ℝ) :=
              Finset.prod_le_prod (fun j _ => XStar6_nonneg _ _) (fun j _ => XStar6_le _ _)
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
            exact hprod
        _ = 2 * (53 / 256 : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, show (6 - 4 : ℕ) = 2 by rfl, h2card]
            norm_num
    change |Dsub.permanent * Xsub.permanent| ≤
      2 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ * ∑ i ∈ T.1, ∑ j ∈ S.1, Δ i j ^ 2
    rw [abs_mul, abs_of_nonneg hXnn, ← hDfrob]
    calc |Dsub.permanent| * Xsub.permanent
        ≤ (GyiresConjecture20.frobNormSq Δ * GyiresConjecture20.frobNormSq Dsub) * (2 * (53 / 256 : ℝ) ^ 2) :=
          mul_le_mul hD hXle hXnn (mul_nonneg (frobNormSq_nonneg Δ) (frobNormSq_nonneg Dsub))
      _ = 2 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ * GyiresConjecture20.frobNormSq Dsub := by ring
  calc |∑ S ∈ (Finset.univ.powersetCard 4).attach,
          ∑ σ : Equiv.Perm (Fin 6), (∏ r ∈ S.1, Δ (σ r) r) * (∏ r ∈ Finset.univ \ S.1, XStar 6 (σ r) r)|
      ≤ ∑ S ∈ (Finset.univ.powersetCard 4).attach,
          |∑ σ : Equiv.Perm (Fin 6), (∏ r ∈ S.1, Δ (σ r) r) * (∏ r ∈ Finset.univ \ S.1, XStar 6 (σ r) r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ.powersetCard 4).attach,
          2 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ *
            ∑ T ∈ (Finset.univ.powersetCard 4).attach, ∑ i ∈ T.1, ∑ j ∈ S.1, Δ i j ^ 2 :=
          Finset.sum_le_sum hsplit
    _ = 2 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ *
          ∑ S ∈ Finset.univ.powersetCard 4, ∑ T ∈ Finset.univ.powersetCard 4,
            ∑ i ∈ T, ∑ j ∈ S, Δ i j ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
    _ = 200 * (53 / 256 : ℝ) ^ 2 * GyiresConjecture20.frobNormSq Δ ^ 2 := by
          have hT : ∀ S : Finset (Fin 6),
              (∑ T ∈ Finset.univ.powersetCard 4, ∑ i ∈ T, ∑ j ∈ S, Δ i j ^ 2) =
                10 * ∑ i : Fin 6, ∑ j ∈ S, Δ i j ^ 2 :=
            fun S => sum_powersetCard4_mem (fun i => ∑ j ∈ S, Δ i j ^ 2)
          simp_rw [hT, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hS : (∑ i : Fin 6, ∑ S ∈ Finset.univ.powersetCard 4, ∑ j ∈ S, Δ i j ^ 2) =
              10 * GyiresConjecture20.frobNormSq Δ := by
            have h1 : ∀ i : Fin 6, (∑ S ∈ Finset.univ.powersetCard 4, ∑ j ∈ S, Δ i j ^ 2) =
                10 * ∑ j : Fin 6, Δ i j ^ 2 :=
              fun i => sum_powersetCard4_mem (fun j => Δ i j ^ 2)
            simp_rw [h1, ← Finset.mul_sum]
            rfl
          rw [hS]
          ring

structure U15 where
  m01 : ℤ
  m02 : ℤ
  m03 : ℤ
  m04 : ℤ
  m05 : ℤ
  m12 : ℤ
  m13 : ℤ
  m14 : ℤ
  m15 : ℤ
  m23 : ℤ
  m24 : ℤ
  m25 : ℤ
  m34 : ℤ
  m35 : ℤ
  m45 : ℤ

def makeU15 (sgn : ℤ) (x a : V6) : U15 :=
  let (x0, x1, x2, x3, x4, x5) := x
  let (a0, a1, a2, a3, a4, a5) := a
  let w012 := sgn*x3*x4*x5; let w013 := sgn*x2*x4*x5; let w014 := sgn*x2*x3*x5; let w015 := sgn*x2*x3*x4
  let w023 := sgn*x1*x4*x5; let w024 := sgn*x1*x3*x5; let w025 := sgn*x1*x3*x4
  let w034 := sgn*x1*x2*x5; let w035 := sgn*x1*x2*x4; let w045 := sgn*x1*x2*x3
  let w123 := sgn*x0*x4*x5; let w124 := sgn*x0*x3*x5; let w125 := sgn*x0*x3*x4
  let w134 := sgn*x0*x2*x5; let w135 := sgn*x0*x2*x4; let w145 := sgn*x0*x2*x3
  let w234 := sgn*x0*x1*x5; let w235 := sgn*x0*x1*x4; let w245 := sgn*x0*x1*x3
  let w345 := sgn*x0*x1*x2
  { m01 := w012*a2 + w013*a3 + w014*a4 + w015*a5
    m02 := w012*a1 + w023*a3 + w024*a4 + w025*a5
    m03 := w013*a1 + w023*a2 + w034*a4 + w035*a5
    m04 := w014*a1 + w024*a2 + w034*a3 + w045*a5
    m05 := w015*a1 + w025*a2 + w035*a3 + w045*a4
    m12 := w012*a0 + w123*a3 + w124*a4 + w125*a5
    m13 := w013*a0 + w123*a2 + w134*a4 + w135*a5
    m14 := w014*a0 + w124*a2 + w134*a3 + w145*a5
    m15 := w015*a0 + w125*a2 + w135*a3 + w145*a4
    m23 := w023*a0 + w123*a1 + w234*a4 + w235*a5
    m24 := w024*a0 + w124*a1 + w234*a3 + w245*a5
    m25 := w025*a0 + w125*a1 + w235*a3 + w245*a4
    m34 := w034*a0 + w134*a1 + w234*a2 + w345*a5
    m35 := w035*a0 + w135*a1 + w235*a2 + w345*a4
    m45 := w045*a0 + w145*a1 + w245*a2 + w345*a3 }

def applyU15 (u : U15) (b : V6) : V6 :=
  let (b0, b1, b2, b3, b4, b5) := b
  (u.m01*b1 + u.m02*b2 + u.m03*b3 + u.m04*b4 + u.m05*b5,
   u.m01*b0 + u.m12*b2 + u.m13*b3 + u.m14*b4 + u.m15*b5,
   u.m02*b0 + u.m12*b1 + u.m23*b3 + u.m24*b4 + u.m25*b5,
   u.m03*b0 + u.m13*b1 + u.m23*b2 + u.m34*b4 + u.m35*b5,
   u.m04*b0 + u.m14*b1 + u.m24*b2 + u.m34*b3 + u.m45*b5,
   u.m05*b0 + u.m15*b1 + u.m25*b2 + u.m35*b3 + u.m45*b4)

def lcmNormProd3 : ℤ := 72825163776000

def sliceS3 (p0 : ℕ) : ℤ :=
  let u0 := List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0 [])
  let n0 : ℤ := normIntL.getD p0 1
  (List.range 20).foldl (fun acc1 p1 =>
    if p1 < p0 then acc1 else
    let v1 := List.zipWith applyU15 u0 (rbAllV6.getD p1 [])
    let n01 : ℤ := n0 * (normIntL.getD p1 1 : ℤ)
    acc1 + (List.range 20).foldl (fun acc2 p2 =>
      if p2 < p1 then acc2 else
      let c := (List.zipWith dot6 v1 (rbAllV6.getD p2 [])).sum
      if c == 0 then acc2 else
      let mult : ℤ := if p0 == p1 && p1 == p2 then 1 else if p0 == p1 || p1 == p2 then 3 else 6
      let w : ℤ := lcmNormProd3 / (n01 * (normIntL.getD p2 1 : ℤ))
      acc2 + mult * c * c * w) 0) 0

private def triples3L : List (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2, 3,4,5), (0,1,3, 2,4,5), (0,1,4, 2,3,5), (0,1,5, 2,3,4),
   (0,2,3, 1,4,5), (0,2,4, 1,3,5), (0,2,5, 1,3,4), (0,3,4, 1,2,5),
   (0,3,5, 1,2,4), (0,4,5, 1,2,3), (1,2,3, 0,4,5), (1,2,4, 0,3,5),
   (1,2,5, 0,3,4), (1,3,4, 0,2,5), (1,3,5, 0,2,4), (1,4,5, 0,2,3),
   (2,3,4, 0,1,5), (2,3,5, 0,1,4), (2,4,5, 0,1,3), (3,4,5, 0,1,2)]

private theorem triples3L_ok :
    (triples3L.map fun t => ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6))).toFinset =
      Finset.univ.powersetCard 3 ∧
    (triples3L.map fun t => ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6))).Nodup ∧
    triples3L.all (fun t =>
      decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧
        ({t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2} : Finset (Fin 6)) =
          Finset.univ \ {t.1, t.2.1, t.2.2.1} ∧
        t.2.2.2.1 ≠ t.2.2.2.2.1 ∧ t.2.2.2.1 ≠ t.2.2.2.2.2 ∧ t.2.2.2.2.1 ≠ t.2.2.2.2.2)) = true := by
  decide

private lemma dot6_applyU15_makeU15_eq (sgn : ℤ) (x a b c : Fin 6 → ℤ) :
    dot6 (applyU15 (makeU15 sgn (x 0, x 1, x 2, x 3, x 4, x 5) (a 0, a 1, a 2, a 3, a 4, a 5))
      (b 0, b 1, b 2, b 3, b 4, b 5)) (c 0, c 1, c 2, c 3, c 4, c 5) =
    sgn * (triples3L.map fun t =>
      (a t.1 * (b t.2.1 * c t.2.2.1 + b t.2.2.1 * c t.2.1) +
       a t.2.1 * (b t.1 * c t.2.2.1 + b t.2.2.1 * c t.1) +
       a t.2.2.1 * (b t.1 * c t.2.1 + b t.2.1 * c t.1)) *
      (x t.2.2.2.1 * x t.2.2.2.2.1 * x t.2.2.2.2.2)).sum := by
  unfold triples3L dot6 applyU15 makeU15
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma dot6_applyU15_makeU15_swap01 (sgn : ℤ) (x a b c : V6) :
    dot6 (applyU15 (makeU15 sgn x a) b) c = dot6 (applyU15 (makeU15 sgn x b) a) c := by
  unfold dot6 applyU15 makeU15
  ring

private lemma dot6_applyU15_makeU15_swap12 (sgn : ℤ) (x a b c : V6) :
    dot6 (applyU15 (makeU15 sgn x a) b) c = dot6 (applyU15 (makeU15 sgn x a) c) b := by
  unfold dot6 applyU15 makeU15
  ring

private def C3Z (p0 p1 p2 : Fin 20) : ℤ :=
  let u0 := List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0.val [])
  let v1 := List.zipWith applyU15 u0 (rbAllV6.getD p1.val [])
  (List.zipWith dot6 v1 (rbAllV6.getD p2.val [])).sum

private lemma C3Z_swap01 (p0 p1 p2 : Fin 20) : C3Z p0 p1 p2 = C3Z p1 p0 p2 := by
  unfold C3Z
  rw [rxAllV6_eq, rbAllV6_getD p0, rbAllV6_getD p1, rbAllV6_getD p2]
  simp_rw [zipWith_map]
  congr 1
  refine List.map_congr_left fun S _ => dot6_applyU15_makeU15_swap01 _ _ _ _ _

private lemma C3Z_swap12 (p0 p1 p2 : Fin 20) : C3Z p0 p1 p2 = C3Z p0 p2 p1 := by
  unfold C3Z
  rw [rxAllV6_eq, rbAllV6_getD p0, rbAllV6_getD p1, rbAllV6_getD p2]
  simp_rw [zipWith_map]
  congr 1
  refine List.map_congr_left fun S _ => dot6_applyU15_makeU15_swap12 _ _ _ _ _

private lemma list_sum_map_comm {α β : Type*} [AddCommMonoid β] (s : Finset α)
    {γ : Type*} (L : List γ) (f : α → γ → β) :
    (∑ a ∈ s, (L.map (f a)).sum) = (L.map (fun x => ∑ a ∈ s, f a x)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma sum_powersetCard3_triples3L (f : Finset (Fin 6) → ℝ) :
    (∑ I ∈ Finset.univ.powersetCard 3, f I) =
      (triples3L.map fun t => f {t.1, t.2.1, t.2.2.1}).sum := by
  have h1 := triples3L_ok.1
  have h2 := triples3L_ok.2.1
  rw [← h1, List.sum_toFinset _ h2, List.map_map]
  rfl

private lemma six_mul_triple_sum (α r0 r1 r2 : Fin 20 → ℝ) :
    6 * (∑ p : Fin 20, α p * r0 p) * (∑ p : Fin 20, α p * r1 p) * (∑ p : Fin 20, α p * r2 p) =
      ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 *
        (r0 p0 * (r1 p1 * r2 p2 + r1 p2 * r2 p1) +
         r0 p1 * (r1 p0 * r2 p2 + r1 p2 * r2 p0) +
         r0 p2 * (r1 p0 * r2 p1 + r1 p1 * r2 p0)) := by
  let T : ℝ := ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
    α p0 * α p1 * α p2 * (r0 p0 * r1 p1 * r2 p2)
  have hT : (∑ p : Fin 20, α p * r0 p) * (∑ p : Fin 20, α p * r1 p) * (∑ p : Fin 20, α p * r2 p) = T := by
    dsimp only [T]
    have h12 : (∑ p : Fin 20, α p * r1 p) * (∑ p : Fin 20, α p * r2 p) =
        ∑ p1 : Fin 20, ∑ p2 : Fin 20, (α p1 * r1 p1) * (α p2 * r2 p2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p1 _ => Finset.mul_sum _ _ _
    rw [mul_assoc, h12, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => by ring
  have t012 : T = ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      α p0 * α p1 * α p2 * (r0 p0 * r1 p1 * r2 p2) := rfl
  have t021 : T = ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      α p0 * α p1 * α p2 * (r0 p0 * r1 p2 * r2 p1) := by
    dsimp only [T]
    refine Finset.sum_congr rfl fun p0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
  have t102 : T = ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      α p0 * α p1 * α p2 * (r0 p1 * r1 p0 * r2 p2) := by
    dsimp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ =>
      Finset.sum_congr rfl fun p2 _ => by ring
  have t120 : T = ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      α p0 * α p1 * α p2 * (r0 p1 * r1 p2 * r2 p0) := by
    rw [t021, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ =>
      Finset.sum_congr rfl fun p2 _ => by ring
  have t201 : T = ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      α p0 * α p1 * α p2 * (r0 p2 * r1 p0 * r2 p1) := by
    rw [t102]
    refine Finset.sum_congr rfl fun p0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
  have t210 : T = ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      α p0 * α p1 * α p2 * (r0 p2 * r1 p1 * r2 p0) := by
    rw [t201, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ =>
      Finset.sum_congr rfl fun p2 _ => by ring
  have h6sum : T + T + T + T + T + T =
      (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (r0 p0 * r1 p1 * r2 p2)) +
      (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (r0 p0 * r1 p2 * r2 p1)) +
      (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (r0 p1 * r1 p0 * r2 p2)) +
      (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (r0 p1 * r1 p2 * r2 p0)) +
      (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (r0 p2 * r1 p0 * r2 p1)) +
      (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (r0 p2 * r1 p1 * r2 p0)) := by
    symm
    rw [← t012, ← t021, ← t102, ← t120, ← t201, ← t210]
  calc 6 * (∑ p : Fin 20, α p * r0 p) * (∑ p : Fin 20, α p * r1 p) * (∑ p : Fin 20, α p * r2 p)
      = 6 * T := by rw [← hT]; ring
    _ = T + T + T + T + T + T := by ring
    _ = _ := by
        rw [h6sum]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ =>
          Finset.sum_congr rfl fun p2 _ => by ring

private noncomputable def T3_elem (S : Finset (Fin 6)) (p0 p1 p2 : Fin 20)
    (t : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) : ℝ :=
  ((∑ j ∈ S, basisMat p0 t.1 j) * ((∑ j ∈ S, basisMat p1 t.2.1 j) * (∑ j ∈ S, basisMat p2 t.2.2.1 j) +
     (∑ j ∈ S, basisMat p1 t.2.2.1 j) * (∑ j ∈ S, basisMat p2 t.2.1 j)) +
   (∑ j ∈ S, basisMat p0 t.2.1 j) * ((∑ j ∈ S, basisMat p1 t.1 j) * (∑ j ∈ S, basisMat p2 t.2.2.1 j) +
     (∑ j ∈ S, basisMat p1 t.2.2.1 j) * (∑ j ∈ S, basisMat p2 t.1 j)) +
   (∑ j ∈ S, basisMat p0 t.2.2.1 j) * ((∑ j ∈ S, basisMat p1 t.1 j) * (∑ j ∈ S, basisMat p2 t.2.1 j) +
     (∑ j ∈ S, basisMat p1 t.2.1 j) * (∑ j ∈ S, basisMat p2 t.1 j))) *
  ((∑ j ∈ S, (XStar6Z t.2.2.2.1 j : ℝ)) * (∑ j ∈ S, (XStar6Z t.2.2.2.2.1 j : ℝ)) *
    (∑ j ∈ S, (XStar6Z t.2.2.2.2.2 j : ℝ)))

private lemma basisMatZ_cast (p : Fin 20) (i j : Fin 6) :
    (basisMatZ p i j : ℝ) = basisMat p i j := rfl

private noncomputable def T3_sumS (S : Finset (Fin 6)) (p0 p1 p2 : Fin 20) : ℝ :=
  (-1 : ℝ) ^ (6 - S.card) * (triples3L.map (T3_elem S p0 p1 p2)).sum

private lemma C3Z_eq_T3 (α : Fin 20 → ℝ) :
    6 * (256 : ℝ) ^ 3 * T_ryser 3 (XStar 6) (∑ p : Fin 20, α p • basisMat p) =
      ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (C3Z p0 p1 p2 : ℝ) := by
  have hC3R : ∀ p0 p1 p2 : Fin 20, (C3Z p0 p1 p2 : ℝ) =
      ∑ S : Finset (Fin 6), T3_sumS S p0 p1 p2 := by
    intro p0 p1 p2
    have hZ : C3Z p0 p1 p2 = ∑ S : Finset (Fin 6), (-1 : ℤ) ^ (6 - S.card) * (triples3L.map fun t =>
        ((∑ j ∈ S, basisMatZ p0 t.1 j) * ((∑ j ∈ S, basisMatZ p1 t.2.1 j) * (∑ j ∈ S, basisMatZ p2 t.2.2.1 j) +
           (∑ j ∈ S, basisMatZ p1 t.2.2.1 j) * (∑ j ∈ S, basisMatZ p2 t.2.1 j)) +
         (∑ j ∈ S, basisMatZ p0 t.2.1 j) * ((∑ j ∈ S, basisMatZ p1 t.1 j) * (∑ j ∈ S, basisMatZ p2 t.2.2.1 j) +
           (∑ j ∈ S, basisMatZ p1 t.2.2.1 j) * (∑ j ∈ S, basisMatZ p2 t.1 j)) +
         (∑ j ∈ S, basisMatZ p0 t.2.2.1 j) * ((∑ j ∈ S, basisMatZ p1 t.1 j) * (∑ j ∈ S, basisMatZ p2 t.2.1 j) +
           (∑ j ∈ S, basisMatZ p1 t.2.1 j) * (∑ j ∈ S, basisMatZ p2 t.1 j))) *
        ((∑ j ∈ S, XStar6Z t.2.2.2.1 j) * (∑ j ∈ S, XStar6Z t.2.2.2.2.1 j) *
          (∑ j ∈ S, XStar6Z t.2.2.2.2.2 j))).sum := by
      unfold C3Z
      rw [rxAllV6_eq, rbAllV6_getD p0, rbAllV6_getD p1, rbAllV6_getD p2]
      simp_rw [zipWith_map]
      rw [sum_allBools_eq]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [foldl_finRange_count, sgn_eq_negOne_pow, foldl_finRange_sum]
      exact dot6_applyU15_makeU15_eq ((-1 : ℤ) ^ (6 - S.card)) (fun i => ∑ j ∈ S, XStar6Z i j)
        (fun i => ∑ j ∈ S, basisMatZ p0 i j) (fun i => ∑ j ∈ S, basisMatZ p1 i j)
        (fun i => ∑ j ∈ S, basisMatZ p2 i j)
    have hcast := congrArg (Int.castRingHom ℝ) hZ
    simp only [map_sum, map_list_sum, List.map_map, Function.comp_def,
      map_mul, map_add, map_pow, map_neg, map_one] at hcast
    simp only [Int.coe_castRingHom, basisMatZ_cast] at hcast
    exact hcast
  simp_rw [hC3R, Finset.mul_sum]
  have hS2 : ∀ p0 p1 : Fin 20,
      (∑ p2 : Fin 20, ∑ S : Finset (Fin 6), α p0 * α p1 * α p2 * T3_sumS S p0 p1 p2) =
      ∑ S : Finset (Fin 6), ∑ p2 : Fin 20, α p0 * α p1 * α p2 * T3_sumS S p0 p1 p2 :=
    fun _ _ => Finset.sum_comm
  simp_rw [hS2]
  have hS1 : ∀ p0 : Fin 20,
      (∑ p1 : Fin 20, ∑ S : Finset (Fin 6), ∑ p2 : Fin 20, α p0 * α p1 * α p2 * T3_sumS S p0 p1 p2) =
      ∑ S : Finset (Fin 6), ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * T3_sumS S p0 p1 p2 :=
    fun _ => Finset.sum_comm
  simp_rw [hS1]
  rw [Finset.sum_comm]
  unfold T_ryser
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmul_list : ∀ (c : ℝ) (L : List ℝ), c * L.sum = (L.map (c * ·)).sum := by
    intro c L; induction L with | nil => simp | cons a as ih => simp [mul_add, ih]
  have hr_sum_p : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 *
      T3_sumS S p0 p1 p2) =
      (-1 : ℝ) ^ (6 - S.card) * (triples3L.map fun t =>
        6 * ((∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.1 j) *
             (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.1 j) *
             (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.2.1 j)) *
          ((∑ j ∈ S, (XStar6Z t.2.2.2.1 j : ℝ)) * (∑ j ∈ S, (XStar6Z t.2.2.2.2.1 j : ℝ)) *
            (∑ j ∈ S, (XStar6Z t.2.2.2.2.2 j : ℝ)))).sum := by
    have hfactor : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 *
        T3_sumS S p0 p1 p2) =
        (-1 : ℝ) ^ (6 - S.card) * ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
          (triples3L.map fun t => α p0 * α p1 * α p2 * T3_elem S p0 p1 p2 t).sum := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      unfold T3_sumS
      rw [mul_left_comm (α p0 * α p1 * α p2) ((-1 : ℝ) ^ (6 - S.card)),
        hmul_list (α p0 * α p1 * α p2), List.map_map]
      rfl
    rw [hfactor]
    congr 1
    simp_rw [list_sum_map_comm (Finset.univ : Finset (Fin 20)) triples3L]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    have h6 := six_mul_triple_sum α (fun p => ∑ j ∈ S, basisMat p t.1 j)
      (fun p => ∑ j ∈ S, basisMat p t.2.1 j) (fun p => ∑ j ∈ S, basisMat p t.2.2.1 j)
    have hpull : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
        α p0 * α p1 * α p2 * T3_elem S p0 p1 p2 t) =
        (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 *
          ((∑ j ∈ S, basisMat p0 t.1 j) * ((∑ j ∈ S, basisMat p1 t.2.1 j) * (∑ j ∈ S, basisMat p2 t.2.2.1 j) +
             (∑ j ∈ S, basisMat p2 t.2.1 j) * (∑ j ∈ S, basisMat p1 t.2.2.1 j)) +
           (∑ j ∈ S, basisMat p1 t.1 j) * ((∑ j ∈ S, basisMat p0 t.2.1 j) * (∑ j ∈ S, basisMat p2 t.2.2.1 j) +
             (∑ j ∈ S, basisMat p2 t.2.1 j) * (∑ j ∈ S, basisMat p0 t.2.2.1 j)) +
           (∑ j ∈ S, basisMat p2 t.1 j) * ((∑ j ∈ S, basisMat p0 t.2.1 j) * (∑ j ∈ S, basisMat p1 t.2.2.1 j) +
             (∑ j ∈ S, basisMat p1 t.2.1 j) * (∑ j ∈ S, basisMat p0 t.2.2.1 j)))) *
          ((∑ j ∈ S, (XStar6Z t.2.2.2.1 j : ℝ)) * (∑ j ∈ S, (XStar6Z t.2.2.2.2.1 j : ℝ)) *
            (∑ j ∈ S, (XStar6Z t.2.2.2.2.2 j : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      unfold T3_elem
      ring
    rw [hpull]
    have h6eq : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 *
          ((∑ j ∈ S, basisMat p0 t.1 j) * ((∑ j ∈ S, basisMat p1 t.2.1 j) * (∑ j ∈ S, basisMat p2 t.2.2.1 j) +
             (∑ j ∈ S, basisMat p2 t.2.1 j) * (∑ j ∈ S, basisMat p1 t.2.2.1 j)) +
           (∑ j ∈ S, basisMat p1 t.1 j) * ((∑ j ∈ S, basisMat p0 t.2.1 j) * (∑ j ∈ S, basisMat p2 t.2.2.1 j) +
             (∑ j ∈ S, basisMat p2 t.2.1 j) * (∑ j ∈ S, basisMat p0 t.2.2.1 j)) +
           (∑ j ∈ S, basisMat p2 t.1 j) * ((∑ j ∈ S, basisMat p0 t.2.1 j) * (∑ j ∈ S, basisMat p1 t.2.2.1 j) +
             (∑ j ∈ S, basisMat p1 t.2.1 j) * (∑ j ∈ S, basisMat p0 t.2.2.1 j)))) =
        6 * (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.1 j) *
            (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.1 j) *
            (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.2.1 j) := h6.symm
    rw [h6eq]
    ring
  rw [hr_sum_p]
  have hL_sum : (6 * (256 : ℝ) ^ 3 * ((-1 : ℝ) ^ (6 - S.card) *
      ∑ I ∈ Finset.univ.powersetCard 3,
        (∏ i ∈ I, ∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) *
          (∏ i ∈ Finset.univ \ I, ∑ j ∈ S, XStar 6 i j))) =
      (-1 : ℝ) ^ (6 - S.card) * (triples3L.map fun t =>
        6 * ((∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.1 j) *
             (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.1 j) *
             (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.2.1 j)) *
          ((∑ j ∈ S, (XStar6Z t.2.2.2.1 j : ℝ)) * (∑ j ∈ S, (XStar6Z t.2.2.2.2.1 j : ℝ)) *
            (∑ j ∈ S, (XStar6Z t.2.2.2.2.2 j : ℝ)))).sum := by
    rw [sum_powersetCard3_triples3L]
    have hmul : 6 * (256 : ℝ) ^ 3 * ((-1 : ℝ) ^ (6 - S.card) *
        (triples3L.map fun t =>
          (∏ i ∈ ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6)), ∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) *
          (∏ i ∈ Finset.univ \ ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6)), ∑ j ∈ S, XStar 6 i j)).sum) =
        (-1 : ℝ) ^ (6 - S.card) *
          (triples3L.map fun t => (6 * (256 : ℝ) ^ 3) *
            ((∏ i ∈ ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6)), ∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) *
             (∏ i ∈ Finset.univ \ ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6)), ∑ j ∈ S, XStar 6 i j))).sum := by
      rw [mul_left_comm (6 * (256 : ℝ) ^ 3) ((-1 : ℝ) ^ (6 - S.card)),
        hmul_list (6 * (256 : ℝ) ^ 3), List.map_map]
      rfl
    rw [hmul]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have htok := (List.all_eq_true.mp triples3L_ok.2.2) t ht
    simp only [decide_eq_true_eq] at htok
    rcases htok with ⟨h01, h02, h12, hsdiff, h34, h35, h45⟩
    have hprodD : (∏ i ∈ ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6)),
        ∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) =
        (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.1 j) *
        (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.1 j) *
        (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.2.1 j) := by
      have hm1 : t.1 ∉ ({t.2.1, t.2.2.1} : Finset (Fin 6)) := by simp [h01, h02]
      have hm2 : t.2.1 ∉ ({t.2.2.1} : Finset (Fin 6)) := by simp [h12]
      rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_singleton]
      have hrow : ∀ i : Fin 6, (∑ j ∈ S, (∑ p : Fin 20, α p • basisMat p) i j) =
          ∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p i j := by
        intro i
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
      rw [hrow, hrow, hrow]
      ring
    have hprodX : (256 : ℝ) ^ 3 *
        (∏ i ∈ Finset.univ \ ({t.1, t.2.1, t.2.2.1} : Finset (Fin 6)), ∑ j ∈ S, XStar 6 i j) =
        (∑ j ∈ S, (XStar6Z t.2.2.2.1 j : ℝ)) * (∑ j ∈ S, (XStar6Z t.2.2.2.2.1 j : ℝ)) *
          (∑ j ∈ S, (XStar6Z t.2.2.2.2.2 j : ℝ)) := by
      have hm3 : t.2.2.2.1 ∉ ({t.2.2.2.2.1, t.2.2.2.2.2} : Finset (Fin 6)) := by simp [h34, h35]
      have hm4 : t.2.2.2.2.1 ∉ ({t.2.2.2.2.2} : Finset (Fin 6)) := by simp [h45]
      rw [← hsdiff, Finset.prod_insert hm3, Finset.prod_insert hm4, Finset.prod_singleton]
      have hX : ∀ i : Fin 6, (∑ j ∈ S, XStar 6 i j) =
          (1 / 256 : ℝ) * ∑ j ∈ S, (XStar6Z i j : ℝ) := by
        intro i
        simp_rw [XStar6_eq_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hX, hX, hX]
      ring
    rw [hprodD]
    calc (6 * (256 : ℝ) ^ 3) *
          (((∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.1 j) *
            (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.1 j) *
            (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.2.1 j)) *
           ∏ i ∈ Finset.univ \ {t.1, t.2.1, t.2.2.1}, ∑ j ∈ S, XStar 6 i j)
        = 6 * ((∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.1 j) *
               (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.1 j) *
               (∑ p : Fin 20, α p * ∑ j ∈ S, basisMat p t.2.2.1 j)) *
            ((256 : ℝ) ^ 3 * ∏ i ∈ Finset.univ \ {t.1, t.2.1, t.2.2.1}, ∑ j ∈ S, XStar 6 i j) := by ring
      _ = _ := by rw [hprodX]
  exact hL_sum

private theorem s3_chunkA : sliceS3 0 = 232925236068846710498918400 := by decide
private theorem s3_chunkB : sliceS3 1 = 488687647593659901459609600 := by decide
private theorem s3_chunkC : sliceS3 2 + sliceS3 3 = 613242914048557974841927680 := by decide
private theorem s3_chunkD : sliceS3 4 + sliceS3 5 = 539582877163330356157056000 := by decide
private theorem s3_chunkE : sliceS3 6 + sliceS3 7 + sliceS3 8 = 549653480361035949464017920 := by decide
private theorem s3_chunkF :
    ((List.range 11).map fun k => sliceS3 (k + 9)).sum = 1459731697709032229201510400 := by decide

private theorem norm_single_dvd_41760 :
    (List.finRange 20).all (fun p => (41760 : ℤ) % (normInt p : ℤ) == 0) = true := by
  decide

private lemma norm_triple_dvd (p0 p1 p2 : Fin 20) :
    ((normInt p0 : ℤ) * normInt p1 * normInt p2) ∣ lcmNormProd3 := by
  have h1 : ∀ p : Fin 20, (normInt p : ℤ) ∣ 41760 := fun p => by
    have h := (List.all_eq_true.mp norm_single_dvd_41760) p (List.mem_finRange p)
    simp only [beq_iff_eq] at h
    exact Int.dvd_of_emod_eq_zero h
  have hlcm : lcmNormProd3 = 41760 * 41760 * 41760 := by norm_num [lcmNormProd3]
  rw [hlcm]
  exact mul_dvd_mul (mul_dvd_mul (h1 p0) (h1 p1)) (h1 p2)

private def mult3Z (p0 p1 p2 : Fin 20) : ℤ :=
  if p0.val == p1.val && p1.val == p2.val then 1
  else if p0.val == p1.val || p1.val == p2.val then 3 else 6

private lemma foldl_add_listZ {α : Type*} (L : List α) (g : α → ℤ) :
    ∀ init : ℤ, L.foldl (fun acc x => acc + g x) init = init + (L.map g).sum := by
  induction L with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring

private def C3ZNat (p0 p1 p2 : ℕ) : ℤ :=
  let u0 := List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0 [])
  let v1 := List.zipWith applyU15 u0 (rbAllV6.getD p1 [])
  (List.zipWith dot6 v1 (rbAllV6.getD p2 [])).sum

private def sliceTermNat (p0 p1 p2 : ℕ) : ℤ :=
  let c := C3ZNat p0 p1 p2
  let mult : ℤ := if p0 == p1 && p1 == p2 then 1 else if p0 == p1 || p1 == p2 then 3 else 6
  let w : ℤ := lcmNormProd3 / ((normIntL.getD p0 1 : ℤ) * (normIntL.getD p1 1 : ℤ) * (normIntL.getD p2 1 : ℤ))
  mult * c * c * w

private lemma sliceS3_eq (p0 : Fin 20) :
    sliceS3 p0.val =
      ∑ p1 : Fin 20, if p1.val < p0.val then 0 else
        ∑ p2 : Fin 20, if p2.val < p1.val then 0 else
          mult3Z p0 p1 p2 * C3Z p0 p1 p2 ^ 2 *
            (lcmNormProd3 / ((normInt p0 : ℤ) * normInt p1 * normInt p2)) := by
  unfold sliceS3
  have hf2 : ∀ (p1 : ℕ),
      (List.range 20).foldl (fun acc2 p2 =>
        if p2 < p1 then acc2 else
        let c := (List.zipWith dot6 (List.zipWith applyU15
          (List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0.val []))
          (rbAllV6.getD p1 [])) (rbAllV6.getD p2 [])).sum
        if c == 0 then acc2 else
        let mult : ℤ := if p0.val == p1 && p1 == p2 then 1 else if p0.val == p1 || p1 == p2 then 3 else 6
        let w : ℤ := lcmNormProd3 / ((normIntL.getD p0.val 1 : ℤ) * (normIntL.getD p1 1 : ℤ) * (normIntL.getD p2 1 : ℤ))
        acc2 + mult * c * c * w) 0 =
      ((List.range 20).map fun p2 =>
        if p2 < p1 then 0 else sliceTermNat p0.val p1 p2).sum := by
    intro p1
    have hstep : (List.range 20).foldl (fun acc2 p2 =>
        if p2 < p1 then acc2 else
        let c := (List.zipWith dot6 (List.zipWith applyU15
          (List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0.val []))
          (rbAllV6.getD p1 [])) (rbAllV6.getD p2 [])).sum
        if c == 0 then acc2 else
        let mult : ℤ := if p0.val == p1 && p1 == p2 then 1 else if p0.val == p1 || p1 == p2 then 3 else 6
        let w : ℤ := lcmNormProd3 / ((normIntL.getD p0.val 1 : ℤ) * (normIntL.getD p1 1 : ℤ) * (normIntL.getD p2 1 : ℤ))
        acc2 + mult * c * c * w) 0 =
        (List.range 20).foldl (fun acc2 p2 => acc2 +
          if p2 < p1 then 0 else sliceTermNat p0.val p1 p2) 0 := by
      congr 1
      ext acc2 p2
      dsimp only [sliceTermNat, C3ZNat]
      by_cases hlt : p2 < p1
      · rw [if_pos hlt, if_pos hlt, add_zero]
      · rw [if_neg hlt, if_neg hlt]
        set c := (List.zipWith dot6 (List.zipWith applyU15
          (List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0.val []))
          (rbAllV6.getD p1 [])) (rbAllV6.getD p2 [])).sum
        by_cases hc : c = 0
        · have hb : (c == 0) = true := beq_iff_eq.mpr hc
          rw [if_pos hb, hc]
          ring
        · have hb : (c == 0) ≠ true := by simp [hc]
          rw [if_neg hb]
    rw [hstep, foldl_add_listZ, zero_add]
  have hf1 : (List.range 20).foldl (fun acc1 p1 =>
      if p1 < p0.val then acc1 else
      let v1 := List.zipWith applyU15
        (List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0.val []))
        (rbAllV6.getD p1 [])
      let n01 : ℤ := (normIntL.getD p0.val 1 : ℤ) * (normIntL.getD p1 1 : ℤ)
      acc1 + (List.range 20).foldl (fun acc2 p2 =>
        if p2 < p1 then acc2 else
        let c := (List.zipWith dot6 v1 (rbAllV6.getD p2 [])).sum
        if c == 0 then acc2 else
        let mult : ℤ := if p0.val == p1 && p1 == p2 then 1 else if p0.val == p1 || p1 == p2 then 3 else 6
        let w : ℤ := lcmNormProd3 / (n01 * (normIntL.getD p2 1 : ℤ))
        acc2 + mult * c * c * w) 0) 0 =
      ((List.range 20).map fun p1 =>
        if p1 < p0.val then 0 else
        ((List.range 20).map fun p2 =>
          if p2 < p1 then 0 else sliceTermNat p0.val p1 p2).sum).sum := by
    have hstep : (List.range 20).foldl (fun acc1 p1 =>
        if p1 < p0.val then acc1 else
        let v1 := List.zipWith applyU15
          (List.zipWith (fun (sgn, x) a => makeU15 sgn x a) rxAllV6 (rbAllV6.getD p0.val []))
          (rbAllV6.getD p1 [])
        let n01 : ℤ := (normIntL.getD p0.val 1 : ℤ) * (normIntL.getD p1 1 : ℤ)
        acc1 + (List.range 20).foldl (fun acc2 p2 =>
          if p2 < p1 then acc2 else
          let c := (List.zipWith dot6 v1 (rbAllV6.getD p2 [])).sum
          if c == 0 then acc2 else
          let mult : ℤ := if p0.val == p1 && p1 == p2 then 1 else if p0.val == p1 || p1 == p2 then 3 else 6
          let w : ℤ := lcmNormProd3 / (n01 * (normIntL.getD p2 1 : ℤ))
          acc2 + mult * c * c * w) 0) 0 =
        (List.range 20).foldl (fun acc1 p1 => acc1 +
          if p1 < p0.val then 0 else
          ((List.range 20).map fun p2 =>
            if p2 < p1 then 0 else sliceTermNat p0.val p1 p2).sum) 0 := by
      congr 1
      ext acc1 p1
      split_ifs with hlt
      · simp
      · have h := hf2 p1
        dsimp only at h ⊢
        rw [h]
    rw [hstep, foldl_add_listZ, zero_add]
  rw [hf1]
  have hsum20 : ∀ g : ℕ → ℤ, ((List.range 20).map g).sum = ∑ p : Fin 20, g p.val := by
    intro g
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Fin.sum_univ_eq_sum_range]
  rw [hsum20]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  split_ifs with h10
  · rfl
  · rw [hsum20]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    split_ifs with h21
    · rfl
    · simp only [sliceTermNat, C3ZNat, C3Z, mult3Z, normInt, sq]
      ring

private def sort3 (t : Fin 20 × Fin 20 × Fin 20) : Fin 20 × Fin 20 × Fin 20 :=
  let (x, y, z) := t
  if x.val ≤ y.val then
    if y.val ≤ z.val then (x, y, z)
    else if x.val ≤ z.val then (x, z, y)
    else (z, x, y)
  else
    if x.val ≤ z.val then (y, x, z)
    else if y.val ≤ z.val then (y, z, x)
    else (z, y, x)

private lemma symm_sum3 (g : Fin 20 → Fin 20 → Fin 20 → ℤ)
    (h01 : ∀ a b c, g a b c = g b a c) (h12 : ∀ a b c, g a b c = g a c b) :
    (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, g p0 p1 p2) =
      ∑ p0 : Fin 20, ∑ p1 : Fin 20, if p1.val < p0.val then 0 else
        ∑ p2 : Fin 20, if p2.val < p1.val then 0 else mult3Z p0 p1 p2 * g p0 p1 p2 := by
  have h20 : ∀ a b c, g a b c = g c b a := fun a b c => by
    rw [h01, h12, h01]
  have hgsort : ∀ t : Fin 20 × Fin 20 × Fin 20,
      g t.1 t.2.1 t.2.2 = g (sort3 t).1 (sort3 t).2.1 (sort3 t).2.2 := by
    rintro ⟨x, y, z⟩
    dsimp only [sort3]
    split_ifs
    · rfl
    · exact h12 x y z
    · rw [h12 x y z, h01 x z y]
    · exact h01 x y z
    · rw [h01 x y z, h12 y x z]
    · exact h20 x y z
  let Sord := Finset.univ.filter (fun s : Fin 20 × Fin 20 × Fin 20 => s.1.val ≤ s.2.1.val ∧ s.2.1.val ≤ s.2.2.val)
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin 20 × Fin 20 × Fin 20)), sort3 t ∈ Sord := by
    rintro ⟨x, y, z⟩ _
    simp only [Sord, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [sort3]
    split_ifs <;> dsimp only <;> omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun t => g t.1 t.2.1 t.2.2)
  have hL : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, g p0 p1 p2) =
      ∑ t : Fin 20 × Fin 20 × Fin 20, g t.1 t.2.1 t.2.2 := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p0 _ => Fintype.sum_prod_type _
  have hfib2 : (∑ s ∈ Sord, ∑ t ∈ Finset.univ with sort3 t = s, g t.1 t.2.1 t.2.2) =
      ∑ s ∈ Sord, mult3Z s.1 s.2.1 s.2.2 * g s.1 s.2.1 s.2.2 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases s with ⟨a, b, c⟩
    simp only [Sord, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hconst : (∑ t ∈ Finset.univ with sort3 t = (a, b, c), g t.1 t.2.1 t.2.2) =
        (Finset.univ.filter (fun t => sort3 t = (a, b, c))).card • g a b c := by
      have h1 : ∀ t ∈ Finset.univ.filter (fun t => sort3 t = (a, b, c)), g t.1 t.2.1 t.2.2 = g a b c := by
        intro t ht
        have heq := (Finset.mem_filter.mp ht).2
        rw [hgsort t, heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_const]
    rw [hconst, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun t => sort3 t = (a, b, c))).card =
        (mult3Z a b c).toNat := by
      rcases lt_or_eq_of_le hs.1 with hab | hab <;> rcases lt_or_eq_of_le hs.2 with hbc | hbc
      · have hflt : Finset.univ.filter (fun t => sort3 t = (a, b, c)) =
            {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
          ext ⟨x, y, z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro h
            dsimp only [sort3] at h
            split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨rfl, rfl, rfl⟩ <;> simp
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            dsimp only [sort3] <;> split_ifs <;> first | omega | rfl
        have hne1 : a ≠ b := Fin.ne_of_lt hab
        have hne2 : b ≠ c := Fin.ne_of_lt hbc
        have hne3 : a ≠ c := Fin.ne_of_lt (lt_trans hab hbc)
        rw [hflt, Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne2]),
          Finset.card_insert_of_notMem (by simp [hne1]),
          Finset.card_singleton]
        have hf1 : (a.val == b.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne1)
        have hf2 : (b.val == c.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne2)
        simp [mult3Z, hf1, hf2]
      · obtain rfl : b = c := Fin.ext hbc
        have hflt : Finset.univ.filter (fun t => sort3 t = (a, b, b)) =
            {(a, b, b), (b, a, b), (b, b, a)} := by
          ext ⟨x, y, z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro h; dsimp only [sort3] at h
            split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨rfl, rfl, rfl⟩ <;> simp
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            dsimp only [sort3] <;> split_ifs <;> first | omega | rfl
        have hne : a ≠ b := Fin.ne_of_lt hab
        rw [hflt, Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
        have hf1 : (a.val == b.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne)
        simp [mult3Z, hf1]
      · obtain rfl : a = b := Fin.ext hab
        have hflt : Finset.univ.filter (fun t => sort3 t = (a, a, c)) =
            {(a, a, c), (a, c, a), (c, a, a)} := by
          ext ⟨x, y, z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro h; dsimp only [sort3] at h
            split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨rfl, rfl, rfl⟩ <;> simp
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            dsimp only [sort3] <;> split_ifs <;> first | omega | rfl
        have hne : a ≠ c := Fin.ne_of_lt hbc
        rw [hflt, Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
        have hf2 : (a.val == c.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne)
        simp [mult3Z, hf2]
      · obtain rfl : a = b := Fin.ext hab
        obtain rfl : a = c := Fin.ext hbc
        have hflt : Finset.univ.filter (fun t => sort3 t = (a, a, a)) = {(a, a, a)} := by
          ext ⟨x, y, z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro h; dsimp only [sort3] at h
            split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨rfl, rfl, rfl⟩ <;> simp
          · rintro ⟨rfl, rfl, rfl⟩; dsimp only [sort3]; split_ifs <;> first | omega | rfl
        rw [hflt, Finset.card_singleton]
        simp [mult3Z]
    have hnn : 0 ≤ mult3Z a b c := by
      unfold mult3Z; split_ifs <;> omega
    rw [hcard, Int.ofNat_toNat, max_eq_left hnn]
  have hR : (∑ p0 : Fin 20, ∑ p1 : Fin 20, if p1.val < p0.val then 0 else
        ∑ p2 : Fin 20, if p2.val < p1.val then 0 else mult3Z p0 p1 p2 * g p0 p1 p2) =
      ∑ s ∈ Sord, mult3Z s.1 s.2.1 s.2.2 * g s.1 s.2.1 s.2.2 := by
    have h1 : ∀ p0 p1 : Fin 20,
        (if p1.val < p0.val then 0 else ∑ p2 : Fin 20, if p2.val < p1.val then 0 else
          mult3Z p0 p1 p2 * g p0 p1 p2) =
        ∑ p2 : Fin 20, if p0.val ≤ p1.val ∧ p1.val ≤ p2.val then mult3Z p0 p1 p2 * g p0 p1 p2 else 0 := by
      intro p0 p1
      split_ifs with h10
      · symm
        refine Finset.sum_eq_zero fun p2 _ => ?_
        rw [if_neg (by omega)]
      · refine Finset.sum_congr rfl fun p2 _ => ?_
        split_ifs <;> first | rfl | omega
    simp_rw [h1]
    have h2 : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
        if p0.val ≤ p1.val ∧ p1.val ≤ p2.val then mult3Z p0 p1 p2 * g p0 p1 p2 else 0) =
        ∑ s : Fin 20 × Fin 20 × Fin 20,
          if s.1.val ≤ s.2.1.val ∧ s.2.1.val ≤ s.2.2.val then mult3Z s.1 s.2.1 s.2.2 * g s.1 s.2.1 s.2.2 else 0 := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p0 _ => Fintype.sum_prod_type _
    rw [h2, ← Finset.sum_filter]
  rw [hL, ← hfib, hfib2, hR]

theorem T3_bound (Δ : Matrix (Fin 6) (Fin 6) ℝ) (hΔ : TangentBrualdi 6 Δ) :
    |T_perm 3 (XStar 6) Δ| ≤ (1 / 13 : ℝ) * Real.sqrt (GyiresConjecture20.frobNormSq Δ) ^ 3 := by
  let r := Real.sqrt (GyiresConjecture20.frobNormSq Δ)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = GyiresConjecture20.frobNormSq Δ := Real.sq_sqrt (frobNormSq_nonneg Δ)
  let α : Fin 20 → ℝ := fun p =>
    (∑ i : Fin 6, ∑ j : Fin 6, Δ i j * basisMat p i j) / (normInt p : ℝ)
  have hΔsum := tangentBrualdi_eq_basis_sum Δ hΔ
  change Δ = ∑ p : Fin 20, α p • basisMat p at hΔsum
  have hT3 : 6 * (256 : ℝ) ^ 3 * T_perm 3 (XStar 6) Δ =
      ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20, α p0 * α p1 * α p2 * (C3Z p0 p1 p2 : ℝ) := by
    rw [hΔsum, T_perm_eq_T_ryser (XStar 6) _ (by omega), C3Z_eq_T3 α]
  have hfrob3 : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      (α p0 ^ 2 * (normInt p0 : ℝ)) * (α p1 ^ 2 * (normInt p1 : ℝ)) * (α p2 ^ 2 * (normInt p2 : ℝ))) =
      GyiresConjecture20.frobNormSq Δ ^ 3 := by
    have hsum : (∑ p : Fin 20, α p ^ 2 * (normInt p : ℝ)) = GyiresConjecture20.frobNormSq Δ := by
      rw [← frobNormSq_basis_sum α, ← hΔsum]
    have hprod : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
        (α p0 ^ 2 * (normInt p0 : ℝ)) * (α p1 ^ 2 * (normInt p1 : ℝ)) * (α p2 ^ 2 * (normInt p2 : ℝ))) =
        (∑ p : Fin 20, α p ^ 2 * (normInt p : ℝ)) ^ 3 := by
      have h1 : ∀ p0 p1 : Fin 20,
          (∑ p2 : Fin 20, (α p0 ^ 2 * (normInt p0 : ℝ)) * (α p1 ^ 2 * (normInt p1 : ℝ)) *
            (α p2 ^ 2 * (normInt p2 : ℝ))) =
          ((α p0 ^ 2 * (normInt p0 : ℝ)) * (α p1 ^ 2 * (normInt p1 : ℝ))) *
            ∑ p2 : Fin 20, α p2 ^ 2 * (normInt p2 : ℝ) :=
        fun _ _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1, ← Finset.sum_mul]
      have h2 : ∀ p0 : Fin 20,
          (∑ p1 : Fin 20, (α p0 ^ 2 * (normInt p0 : ℝ)) * (α p1 ^ 2 * (normInt p1 : ℝ))) =
          (α p0 ^ 2 * (normInt p0 : ℝ)) * ∑ p1 : Fin 20, α p1 ^ 2 * (normInt p1 : ℝ) :=
        fun _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h2, ← Finset.sum_mul]
      ring
    rw [hprod, hsum]
  have hs3_int : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      C3Z p0 p1 p2 ^ 2 * (lcmNormProd3 / ((normInt p0 : ℤ) * normInt p1 * normInt p2))) =
      3883823852944463121623040000 := by
    have h01 : ∀ a b c : Fin 20,
        C3Z a b c ^ 2 * (lcmNormProd3 / ((normInt a : ℤ) * normInt b * normInt c)) =
        C3Z b a c ^ 2 * (lcmNormProd3 / ((normInt b : ℤ) * normInt a * normInt c)) := by
      intro a b c; rw [C3Z_swap01 a b c, mul_comm (normInt a : ℤ) (normInt b : ℤ)]
    have h12 : ∀ a b c : Fin 20,
        C3Z a b c ^ 2 * (lcmNormProd3 / ((normInt a : ℤ) * normInt b * normInt c)) =
        C3Z a c b ^ 2 * (lcmNormProd3 / ((normInt a : ℤ) * normInt c * normInt b)) := by
      intro a b c
      rw [C3Z_swap12 a b c, mul_assoc (normInt a : ℤ), mul_comm (normInt b : ℤ) (normInt c : ℤ),
        ← mul_assoc (normInt a : ℤ)]
    rw [symm_sum3 _ h01 h12]
    have hslice : (∑ p0 : Fin 20, ∑ p1 : Fin 20, if p1.val < p0.val then 0 else
        ∑ p2 : Fin 20, if p2.val < p1.val then 0 else
          mult3Z p0 p1 p2 * (C3Z p0 p1 p2 ^ 2 *
            (lcmNormProd3 / ((normInt p0 : ℤ) * normInt p1 * normInt p2)))) =
        ∑ p0 : Fin 20, sliceS3 p0.val := by
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [sliceS3_eq p0]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      split_ifs with h10
      · rfl
      · refine Finset.sum_congr rfl fun p2 _ => ?_
        split_ifs with h21
        · rfl
        · ring
    rw [hslice]
    have hsum20 : (∑ p0 : Fin 20, sliceS3 p0.val) =
        sliceS3 0 + sliceS3 1 + (sliceS3 2 + sliceS3 3) + (sliceS3 4 + sliceS3 5) +
        (sliceS3 6 + sliceS3 7 + sliceS3 8) + ((List.range 11).map fun k => sliceS3 (k + 9)).sum := by
      have hr : List.range 20 = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ (List.range 11).map (· + 9) := by decide
      rw [Fin.sum_univ_eq_sum_range (fun k => sliceS3 k), ← List.toFinset_range 20,
        List.sum_toFinset _ List.nodup_range, hr, List.map_append, List.sum_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def]
      ring
    rw [hsum20, s3_chunkA, s3_chunkB, s3_chunkC, s3_chunkD, s3_chunkE, s3_chunkF]
    norm_num
  have hs3_real : (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
      (C3Z p0 p1 p2 : ℝ) ^ 2 / ((normInt p0 : ℝ) * normInt p1 * normInt p2)) <
      36 * (256 : ℝ) ^ 6 / 169 := by
    have hlcm_pos : (0 : ℝ) < (lcmNormProd3 : ℝ) := by norm_num [lcmNormProd3]
    have hmul : (lcmNormProd3 : ℝ) * (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
        (C3Z p0 p1 p2 : ℝ) ^ 2 / ((normInt p0 : ℝ) * normInt p1 * normInt p2)) =
        ((∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
          C3Z p0 p1 p2 ^ 2 * (lcmNormProd3 / ((normInt p0 : ℤ) * normInt p1 * normInt p2)) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      have hdvd := norm_triple_dvd p0 p1 p2
      have hnp : ((normInt p0 : ℝ) * normInt p1 * normInt p2) ≠ 0 := by
        have h0 : (0 : ℝ) < normInt p0 := Nat.cast_pos.mpr (normInt_pos p0)
        have h1 : (0 : ℝ) < normInt p1 := Nat.cast_pos.mpr (normInt_pos p1)
        have h2 : (0 : ℝ) < normInt p2 := Nat.cast_pos.mpr (normInt_pos p2)
        positivity
      have hdivZ : ((lcmNormProd3 / ((normInt p0 : ℤ) * normInt p1 * normInt p2) : ℤ) : ℝ) =
          (lcmNormProd3 : ℝ) / ((normInt p0 : ℝ) * normInt p1 * normInt p2) := by
        have hm := Int.ediv_mul_cancel hdvd
        have hmR : ((lcmNormProd3 / ((normInt p0 : ℤ) * normInt p1 * normInt p2) : ℤ) : ℝ) *
            ((normInt p0 : ℝ) * normInt p1 * normInt p2) = (lcmNormProd3 : ℝ) := by
          exact_mod_cast hm
        exact eq_div_of_mul_eq hnp hmR
      rw [hdivZ]; ring
    have hlt : (lcmNormProd3 : ℝ) * (∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
        (C3Z p0 p1 p2 : ℝ) ^ 2 / ((normInt p0 : ℝ) * normInt p1 * normInt p2)) <
        (lcmNormProd3 : ℝ) * (36 * (256 : ℝ) ^ 6 / 169) := by
      rw [hmul, hs3_int]
      norm_num [lcmNormProd3]
    exact lt_of_mul_lt_mul_left hlt hlcm_pos.le
  have hcs : (6 * (256 : ℝ) ^ 3 * T_perm 3 (XStar 6) Δ) ^ 2 ≤
      GyiresConjecture20.frobNormSq Δ ^ 3 * (36 * (256 : ℝ) ^ 6 / 169) := by
    let f : Fin 20 × Fin 20 × Fin 20 → ℝ := fun ⟨p0, p1, p2⟩ =>
      α p0 * α p1 * α p2 * Real.sqrt ((normInt p0 : ℝ) * normInt p1 * normInt p2)
    let g : Fin 20 × Fin 20 × Fin 20 → ℝ := fun ⟨p0, p1, p2⟩ =>
      (C3Z p0 p1 p2 : ℝ) / Real.sqrt ((normInt p0 : ℝ) * normInt p1 * normInt p2)
    have hsq_pos : ∀ p0 p1 p2 : Fin 20, 0 < (normInt p0 : ℝ) * normInt p1 * normInt p2 := by
      intro p0 p1 p2
      have h0 : (0 : ℝ) < normInt p0 := Nat.cast_pos.mpr (normInt_pos p0)
      have h1 : (0 : ℝ) < normInt p1 := Nat.cast_pos.mpr (normInt_pos p1)
      have h2 : (0 : ℝ) < normInt p2 := Nat.cast_pos.mpr (normInt_pos p2)
      positivity
    have hfg : (∑ t : Fin 20 × Fin 20 × Fin 20, f t * g t) =
        6 * (256 : ℝ) ^ 3 * T_perm 3 (XStar 6) Δ := by
      rw [hT3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      refine Finset.sum_congr rfl fun p2 _ => ?_
      have hne : Real.sqrt ((normInt p0 : ℝ) * normInt p1 * normInt p2) ≠ 0 :=
        (Real.sqrt_pos.mpr (hsq_pos p0 p1 p2)).ne'
      dsimp only [f, g]
      field_simp [hne]
    have hf2 : (∑ t : Fin 20 × Fin 20 × Fin 20, f t ^ 2) = GyiresConjecture20.frobNormSq Δ ^ 3 := by
      rw [← hfrob3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      refine Finset.sum_congr rfl fun p2 _ => ?_
      dsimp only [f]
      rw [mul_pow, Real.sq_sqrt (hsq_pos p0 p1 p2).le]
      ring
    have hg2 : (∑ t : Fin 20 × Fin 20 × Fin 20, g t ^ 2) ≤ 36 * (256 : ℝ) ^ 6 / 169 := by
      have heq : (∑ t : Fin 20 × Fin 20 × Fin 20, g t ^ 2) =
          ∑ p0 : Fin 20, ∑ p1 : Fin 20, ∑ p2 : Fin 20,
            (C3Z p0 p1 p2 : ℝ) ^ 2 / ((normInt p0 : ℝ) * normInt p1 * normInt p2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p0 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        refine Finset.sum_congr rfl fun p2 _ => ?_
        dsimp only [g]
        rw [div_pow, Real.sq_sqrt (hsq_pos p0 p1 p2).le]
      rw [heq]
      exact hs3_real.le
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 20 × Fin 20 × Fin 20)) f g
    rw [hfg, hf2] at hcs0
    exact le_trans hcs0 (mul_le_mul_of_nonneg_left hg2 (pow_nonneg (frobNormSq_nonneg Δ) 3))
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (by positivity))
  have h256_pos : (0 : ℝ) < (6 * (256 : ℝ) ^ 3) ^ 2 := by norm_num
  have hsq_le : T_perm 3 (XStar 6) Δ ^ 2 ≤ ((1 / 13 : ℝ) * r ^ 3) ^ 2 := by
    have hmul := le_trans hcs (le_of_eq (by rw [← hr_sq]; ring :
      GyiresConjecture20.frobNormSq Δ ^ 3 * (36 * (256 : ℝ) ^ 6 / 169) =
        (6 * (256 : ℝ) ^ 3) ^ 2 * ((1 / 13 : ℝ) * r ^ 3) ^ 2))
    rw [mul_pow] at hmul
    exact le_of_mul_le_mul_left hmul h256_pos
  exact hsq_le

/-- Strict local uniqueness ball around `X*(6)` in `Ω(C_6)` of Frobenius radius `1/35`. -/
theorem XStar_6_strict_local_min_ball (Δ : Matrix (Fin 6) (Fin 6) ℝ)
    (hΔ : TangentBrualdi 6 Δ) (hpos : 0 < GyiresConjecture20.frobNormSq Δ)
    (hle : GyiresConjecture20.frobNormSq Δ ≤ (1 / 35 : ℝ) ^ 2) :
    (XStar 6).permanent < (XStar 6 + Δ).permanent := by
  let r := Real.sqrt (GyiresConjecture20.frobNormSq Δ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = GyiresConjecture20.frobNormSq Δ := Real.sq_sqrt hpos.le
  have hr_le : r ≤ 1 / 35 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 35)]
    exact Real.sqrt_le_sqrt hle
  have hexp : (XStar 6 + Δ).permanent =
      (XStar 6).permanent + T_perm 2 (XStar 6) Δ + T_perm 3 (XStar 6) Δ +
        T_perm 4 (XStar 6) Δ + T_perm 5 (XStar 6) Δ + T_perm 6 (XStar 6) Δ := by
    have h := perm_add_smul_expand (XStar 6) Δ 1
    rw [one_smul] at h
    rw [h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow,
      mul_one, T_perm_zero_eq, T_perm_one_XStar6_eq_zero Δ hΔ, add_zero]
  have h2 : (4615187 / 486539264 : ℝ) * r ^ 2 ≤ T_perm 2 (XStar 6) Δ := by
    have hhess := hessian_XStar_6_lower_bound Δ hΔ
    rw [← two_mul_T_perm_two_eq_hessianQuad] at hhess
    rw [← hr_sq] at hhess
    linarith
  have h3 : -(1 / 13 : ℝ) * r ^ 3 ≤ T_perm 3 (XStar 6) Δ := by
    have ht3 := (abs_le.mp (T3_bound Δ hΔ)).1
    linarith
  have h4 : -(200 * (53 / 256 : ℝ) ^ 2) * r ^ 4 ≤ T_perm 4 (XStar 6) Δ := by
    have ht4 := (abs_le.mp (T4_bound Δ)).1
    have hr4 : GyiresConjecture20.frobNormSq Δ ^ 2 = r ^ 4 := by rw [← hr_sq]; ring
    rw [hr4] at ht4
    linarith
  have h5 : -6 * r ^ 5 ≤ T_perm 5 (XStar 6) Δ := by
    have ht5 := (abs_le.mp (T5_bound Δ)).1
    linarith
  have h6 : -r ^ 6 ≤ T_perm 6 (XStar 6) Δ := by
    have ht6 := (abs_le.mp (T6_bound (XStar 6) Δ)).1
    have hr6 : GyiresConjecture20.frobNormSq Δ ^ 3 = r ^ 6 := by rw [← hr_sq]; ring
    rw [hr6] at ht6
    linarith
  have hdiff : r ^ 2 * ((4615187 / 486539264 : ℝ) - (1 / 13 : ℝ) * r -
      200 * (53 / 256 : ℝ) ^ 2 * r ^ 2 - 6 * r ^ 3 - r ^ 4) ≤
      (XStar 6 + Δ).permanent - (XStar 6).permanent := by
    rw [hexp]
    linarith
  have hr2_le : r ^ 2 ≤ (1 / 35 : ℝ) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
  have hr3_le : r ^ 3 ≤ (1 / 35 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_le 3
  have hr4_le : r ^ 4 ≤ (1 / 35 : ℝ) ^ 4 := pow_le_pow_left₀ hr_pos.le hr_le 4
  have hcoef : (0 : ℝ) < (4615187 / 486539264 : ℝ) - (1 / 13 : ℝ) * r -
      200 * (53 / 256 : ℝ) ^ 2 * r ^ 2 - 6 * r ^ 3 - r ^ 4 := by
    have hconst : (0 : ℝ) < (4615187 / 486539264 : ℝ) - (1 / 13 : ℝ) * (1 / 35) -
        200 * (53 / 256 : ℝ) ^ 2 * (1 / 35) ^ 2 - 6 * (1 / 35) ^ 3 - (1 / 35) ^ 4 := by
      norm_num
    nlinarith
  have hpos_diff : 0 < r ^ 2 * ((4615187 / 486539264 : ℝ) - (1 / 13 : ℝ) * r -
      200 * (53 / 256 : ℝ) ^ 2 * r ^ 2 - 6 * r ^ 3 - r ^ 4) :=
    mul_pos (pow_pos hr_pos 2) hcoef
  linarith

end MincProblem14
