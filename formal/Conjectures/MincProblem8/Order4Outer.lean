/-
Copyright 2026 Jon McBee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Conjectures.MincProblem8.WalshBounds

/-!
# Minc Problem 8 (`n = 4`): Exact Q20 Outer Branch-and-Bound Certifier

This module defines the `Q20` (`SCALE = 1048576 = 2^20`) fixed-point 4D outer branch-and-bound
certificate tree (`CertTree`, `TopTree`), explicit zero-`isqrt` witnesses (`O1`, `sep2`, `jcol`,
`sk2x2`), and the pure kernel `Bool` verifier `checkTree` / `checkTop` with zero `Int.fdiv` inside
column-cell checks (`ColCell`), together with full soundness theorems bridging to `bernA2 A > 0`
on `{A ∈ Ω_4 | s(A) > 1/5} \ B_{1/4000}(4-cycle)`.
-/

noncomputable section

open Matrix Finset
open GyiresConjecture20
open GyiresConjecture20.Order4

namespace MincProblem8

/-! ## 1. Fixed-Point Q20 Constants, Rounding, and Box Tightening -/

def SCALE : Int := 1048576
def S0_LO : Int := 209715
def EPS_BALL : Int := 262

def divFloor (n d : Int) : Int := n / d
def divCeil (n d : Int) : Int := -((-n) / d)
def mulLo (a b : Int) : Int := divFloor (a * b) SCALE
def mulHi (a b : Int) : Int := divCeil (a * b) SCALE
def ratLo (p q : Int) : Int := divFloor (p * SCALE) q
def ratHi (p q : Int) : Int := divCeil (p * SCALE) q

private lemma scale_pos_int : (0 : Int) < SCALE := by decide
private lemma scale_pos_R : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; norm_num

def toR (x : Int) : ℝ := (x : ℝ) / (SCALE : ℝ)

@[simp] lemma toR_add (x y : Int) : toR (x + y) = toR x + toR y := by
  simp only [toR, Int.cast_add]; ring

@[simp] lemma toR_sub (x y : Int) : toR (x - y) = toR x - toR y := by
  simp only [toR, Int.cast_sub]; ring

@[simp] lemma toR_neg (x : Int) : toR (-x) = -toR x := by
  simp only [toR, Int.cast_neg]; ring

lemma toR_mono {x y : Int} (h : x ≤ y) : toR x ≤ toR y := by
  unfold toR
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos_R.le

lemma divFloor_le {n d : Int} (hd : 0 < d) : ((divFloor n d : Int) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  unfold divFloor
  have h1 : d * (n / d) ≤ n := by
    have := Int.mul_ediv_add_emod n d
    have hm : 0 ≤ n % d := Int.emod_nonneg n hd.ne'
    linarith
  have h1R : (d : ℝ) * ((n / d : Int) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact (le_div_iff₀ hdR).mpr (by linarith)

lemma le_divCeil {n d : Int} (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ ((divCeil n d : Int) : ℝ) := by
  unfold divCeil
  have h := divFloor_le hd (n := -n)
  unfold divFloor at h
  have h1 : (-n : ℝ) / (d : ℝ) = -((n : ℝ) / (d : ℝ)) := by ring
  rw [Int.cast_neg] at h ⊢
  rw [h1] at h
  linarith

lemma toR_divFloor_le {n d : Int} (hd : 0 < d) :
    toR (divFloor n d) ≤ toR n / (d : ℝ) := by
  have h := divFloor_le hd (n := n)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  unfold toR
  rw [div_div, le_div_iff₀ (mul_pos hS hdR)]
  have h1 : ((divFloor n d : Int) : ℝ) * (d : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hdR).mp h
  calc ((divFloor n d : Int) : ℝ) / (SCALE : ℝ) * ((SCALE : ℝ) * (d : ℝ))
      = ((divFloor n d : Int) : ℝ) * (d : ℝ) := by field_simp [hS.ne']
    _ ≤ (n : ℝ) := h1

lemma le_toR_divCeil {n d : Int} (hd : 0 < d) :
    toR n / (d : ℝ) ≤ toR (divCeil n d) := by
  have h := toR_divFloor_le hd (n := -n)
  rw [toR_neg] at h
  have hneg : -toR n / (d : ℝ) = -(toR n / (d : ℝ)) := by ring
  rw [hneg] at h
  change toR n / (d : ℝ) ≤ toR (-divFloor (-n) d)
  rw [toR_neg]
  linarith

lemma mulLo_le {a b : Int} : toR (mulLo a b) ≤ toR a * toR b := by
  unfold mulLo toR
  have h := divFloor_le scale_pos_int (n := a * b)
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  rw [div_mul_div_comm]
  have hcast : ((a * b : Int) : ℝ) = (a : ℝ) * (b : ℝ) := by push_cast; ring
  rw [hcast] at h
  have hdiv : ((divFloor (a * b) SCALE : Int) : ℝ) / (SCALE : ℝ) ≤ ((a : ℝ) * (b : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right h hS.le
  linarith [show ((a : ℝ) * (b : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) = (a : ℝ) * (b : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ)) by ring]

lemma le_mulHi {a b : Int} : toR a * toR b ≤ toR (mulHi a b) := by
  unfold mulHi toR
  have h := le_divCeil scale_pos_int (n := a * b)
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  rw [div_mul_div_comm]
  have hcast : ((a * b : Int) : ℝ) = (a : ℝ) * (b : ℝ) := by push_cast; ring
  rw [hcast] at h
  have hdiv : ((a : ℝ) * (b : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) ≤ ((divCeil (a * b) SCALE : Int) : ℝ) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right h hS.le
  linarith [show ((a : ℝ) * (b : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) = (a : ℝ) * (b : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ)) by ring]

lemma real_of_div_432S2_le {x : ℝ} {q : Int} (h : x ≤ (q : ℝ) / (432 * (SCALE : ℝ) ^ 2)) :
    432 * (SCALE : ℝ) ^ 2 * x ≤ (q : ℝ) := by
  have hc : (0 : ℝ) < 432 * (SCALE : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos scale_pos_R 2)
  have h1 := (le_div_iff₀ hc).mp h
  linarith

def realInBox (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Box4) : Prop :=
  toR B.aLo ≤ walshZ A 0 0 ∧ walshZ A 0 0 ≤ toR B.aHi ∧
  toR B.bLo ≤ walshZ A 1 1 ∧ walshZ A 1 1 ≤ toR B.bHi ∧
  toR B.cLo ≤ walshZ A 2 2 ∧ walshZ A 2 2 ≤ toR B.cHi ∧
  toR B.kLo ≤ walshK A ∧ walshK A ≤ toR B.kHi

def in4CycleBall (B : Box4) : Bool :=
  let half := SCALE / 2
  half - EPS_BALL ≤ B.aLo && B.aHi ≤ half + EPS_BALL &&
  half - EPS_BALL ≤ B.bLo && B.bHi ≤ half + EPS_BALL &&
  B.cHi ≤ EPS_BALL && B.kHi ≤ EPS_BALL

def in4CycleBallReal (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  1 / 2 - 1 / 4000 ≤ walshZ A 1 1 ∧ walshZ A 0 0 ≤ 1 / 2 + 1 / 4000 ∧
  walshZ A 2 2 ≤ 1 / 4000 ∧ walshK A ≤ 1 / 4000

lemma in4CycleBall_implies {A : Matrix (Fin 4) (Fin 4) ℝ} {B : Box4}
    (hb : in4CycleBall B = true) (hIn : realInBox A B) : in4CycleBallReal A := by
  unfold in4CycleBall at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨ha0, ha1⟩, hb0⟩, hb1⟩, hc1⟩, hk1⟩
  have hS : (SCALE : ℝ) = 1048576 := by unfold SCALE; norm_num
  have hE : (EPS_BALL : ℝ) = 262 := by unfold EPS_BALL; norm_num
  have h1 : (1 / 2 - 1 / 4000 : ℝ) ≤ toR (SCALE / 2 - EPS_BALL) := by
    unfold toR; rw [Int.cast_sub]; norm_num [hS, hE, show (SCALE / 2 : Int) = 524288 by decide]
  have h2 : toR (SCALE / 2 + EPS_BALL) ≤ (1 / 2 + 1 / 4000 : ℝ) := by
    unfold toR; rw [Int.cast_add]; norm_num [hS, hE, show (SCALE / 2 : Int) = 524288 by decide]
  have h3 : toR EPS_BALL ≤ (1 / 4000 : ℝ) := by
    unfold toR; norm_num [hS, hE]
  exact ⟨h1.trans ((toR_mono hb0).trans hIn.2.2.1),
    hIn.2.1.trans ((toR_mono ha1).trans h2),
    hIn.2.2.2.2.2.1.trans ((toR_mono hc1).trans h3),
    hIn.2.2.2.2.2.2.2.trans ((toR_mono hk1).trans h3)⟩

def uMaxHi (s : Int) : Int :=
  if s ≤ SCALE then mulHi s s
  else if s ≤ 2 * SCALE then SCALE + mulHi (s - SCALE) (s - SCALE)
  else 2 * SCALE + mulHi (s - 2 * SCALE) (s - 2 * SCALE)

lemma walshU_le_uMax {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshU A ≤ uMax (walshS A) := by
  obtain ⟨l0, l1, l2, h00, h01, h10, h11, h20, h21, htr, hfrob, _⟩ := walshZ_exists_eigs hA
  have he := eig3_bounds h00 h01 h10 h11 h20 h21
  have hS : walshS A = l0 + l1 + l2 := by
    have htr' : (walshBlock A * (walshBlock A)ᵀ).trace = walshS A := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      exact (walshS_eq_trace_Z A).symm
    linarith [htr, htr']
  have hU : walshU A = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 := by
    change frobNormSq (walshBlock A * (walshBlock A)ᵀ) = _
    exact hfrob
  rw [hU, hS]
  exact he.2.1

lemma uMax_le_uMaxHi {s : ℝ} {sHi : Int} (hs0 : 0 ≤ s) (hs : s ≤ toR sHi) :
    uMax s ≤ toR (uMaxHi sHi) := by
  have hmono : uMax s ≤ uMax (toR sHi) := uMax_mono hs0 hs
  refine hmono.trans ?_
  unfold uMax uMaxHi
  have hsHi_nn : (0 : ℝ) ≤ toR sHi := hs0.trans hs
  by_cases h1 : sHi ≤ SCALE
  · rw [if_pos h1, if_pos (by
      have := toR_mono h1
      have h1r : toR SCALE = 1 := by unfold toR; field_simp [scale_pos_R.ne']
      linarith)]
    have hmul := le_mulHi (a := sHi) (b := sHi)
    linarith [show toR sHi * toR sHi = (toR sHi) ^ 2 by ring]
  · rw [if_neg h1, if_neg (by
      intro hle; apply h1
      have h1r : toR SCALE = 1 := by unfold toR; field_simp [scale_pos_R.ne']
      have : toR sHi ≤ toR SCALE := hle.trans_eq h1r.symm
      unfold toR at this
      exact_mod_cast (div_le_div_iff_of_pos_right scale_pos_R).mp this)]
    by_cases h2 : sHi ≤ 2 * SCALE
    · rw [if_pos h2, if_pos (by
        have := toR_mono h2
        have h2r : toR (2 * SCALE) = 2 := by unfold toR; push_cast; field_simp [scale_pos_R.ne']
        linarith)]
      have hsub : toR sHi - 1 = toR (sHi - SCALE) := by
        unfold toR; push_cast; field_simp [scale_pos_R.ne']
      have h1r : (1 : ℝ) = toR SCALE := by unfold toR; field_simp [scale_pos_R.ne']
      have hadd := toR_add SCALE (mulHi (sHi - SCALE) (sHi - SCALE))
      have hmul := le_mulHi (a := sHi - SCALE) (b := sHi - SCALE)
      rw [← hsub] at hmul
      linarith
    · rw [if_neg h2, if_neg (by
        intro hle; apply h2
        have h2r : toR (2 * SCALE) = 2 := by unfold toR; push_cast; field_simp [scale_pos_R.ne']
        have : toR sHi ≤ toR (2 * SCALE) := hle.trans_eq h2r.symm
        unfold toR at this
        exact_mod_cast (div_le_div_iff_of_pos_right scale_pos_R).mp this)]
      have hsub : toR sHi - 2 = toR (sHi - 2 * SCALE) := by
        unfold toR; push_cast; field_simp [scale_pos_R.ne']
      have h2r : (2 : ℝ) = toR (2 * SCALE) := by
        unfold toR; push_cast; field_simp [scale_pos_R.ne']
      have hadd := toR_add (2 * SCALE) (mulHi (sHi - 2 * SCALE) (sHi - 2 * SCALE))
      have hmul := le_mulHi (a := sHi - 2 * SCALE) (b := sHi - 2 * SCALE)
      rw [← hsub] at hmul
      linarith

def tightenStep (B : Box4) : Box4 :=
  let aLo := max 0 B.aLo
  let aHi := min SCALE B.aHi
  let bLo := max 0 B.bLo
  let bHi := min SCALE B.bHi
  let cLo := max 0 B.cLo
  let cHi := min SCALE B.cHi
  let kLo := max 0 B.kLo
  let aLo1 := max aLo bLo
  let bHi1 := min bHi aHi
  let bLo1 := max bLo cLo
  let cHi1 := min cHi bHi1
  let aLo2 := max aLo1 (S0_LO - bHi1 - cHi1)
  let bLo2 := max bLo1 (S0_LO - aHi - cHi1)
  let cLo2 := max cLo (S0_LO - aHi - bHi1)
  let Ud := min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2))
  let Ue := min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2))
  let Uf := min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2))
  let Dlo := mulLo aLo2 aLo2 + mulLo bLo2 bLo2 + mulLo cLo2 cLo2
  let umHi := uMaxHi (aHi + bHi1 + cHi1)
  let e2Hi := mulHi aHi bHi1 + mulHi aHi cHi1 + mulHi bHi1 cHi1
  let kHi1 := min B.kHi (min (2 * (Ud + Ue + Uf)) (min (umHi - Dlo) (2 * e2Hi)))
  ⟨aLo2, aHi, bLo2, bHi1, cLo2, cHi1, kLo, kHi1⟩

def boxEmpty (B : Box4) : Bool :=
  B.aLo > B.aHi || B.bLo > B.bHi || B.cLo > B.cHi || B.kLo > B.kHi ||
  B.aHi + B.bHi + B.cHi < S0_LO

def tightenN : Nat → Box4 → Option Box4
  | 0, B => if boxEmpty B then none else some B
  | n + 1, B =>
      let B' := tightenStep B
      if boxEmpty B' then none else tightenN n B'

def tighten4 (B : Box4) : Option Box4 := tightenN 6 B

lemma tightenStep_sound {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hs : 1 / 5 < walshS A) {B : Box4} (hIn : realInBox A B) :
    realInBox A (tightenStep B) := by
  have h0_nn : 0 ≤ walshZ A 0 0 := by
    have := walshZ_quad_bounds hA (fun i => if i = 0 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.1
  have h1_nn : 0 ≤ walshZ A 1 1 := by
    have := walshZ_quad_bounds hA (fun i => if i = 1 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.1
  have h2_nn : 0 ≤ walshZ A 2 2 := by
    have := walshZ_quad_bounds hA (fun i => if i = 2 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.1
  have h0_le : walshZ A 0 0 ≤ 1 := by
    have := walshZ_quad_bounds hA (fun i => if i = 0 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.2
  have h1_le : walshZ A 1 1 ≤ 1 := by
    have := walshZ_quad_bounds hA (fun i => if i = 1 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.2
  have h2_le : walshZ A 2 2 ≤ 1 := by
    have := walshZ_quad_bounds hA (fun i => if i = 2 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.2
  have hS0 : toR S0_LO ≤ 1 / 5 := by
    unfold toR S0_LO SCALE; norm_num
  have hS : walshS A = walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := walshS_eq_trace_Z A
  have h1r : (1 : ℝ) = toR SCALE := by unfold toR; field_simp [scale_pos_R.ne']
  have h0r : (0 : ℝ) = toR 0 := by unfold toR; simp
  have haLo : toR (max 0 B.aLo) ≤ walshZ A 0 0 := by
    rw [max_def]; split_ifs <;> [exact hIn.1; exact h0r ▸ h0_nn]
  have haHi : walshZ A 0 0 ≤ toR (min SCALE B.aHi) := by
    rw [min_def]; split_ifs <;> [exact h1r ▸ h0_le; exact hIn.2.1]
  have hbLo : toR (max 0 B.bLo) ≤ walshZ A 1 1 := by
    rw [max_def]; split_ifs <;> [exact hIn.2.2.1; exact h0r ▸ h1_nn]
  have hbHi : walshZ A 1 1 ≤ toR (min SCALE B.bHi) := by
    rw [min_def]; split_ifs <;> [exact h1r ▸ h1_le; exact hIn.2.2.2.1]
  have hcLo : toR (max 0 B.cLo) ≤ walshZ A 2 2 := by
    rw [max_def]; split_ifs <;> [exact hIn.2.2.2.2.1; exact h0r ▸ h2_nn]
  have hcHi : walshZ A 2 2 ≤ toR (min SCALE B.cHi) := by
    rw [min_def]; split_ifs <;> [exact h1r ▸ h2_le; exact hIn.2.2.2.2.2.1]
  have haLo1 : toR (max (max 0 B.aLo) (max 0 B.bLo)) ≤ walshZ A 0 0 := by
    rw [max_def]; split_ifs <;> [exact hbLo.trans h10; exact haLo]
  have hbHi1 : walshZ A 1 1 ≤ toR (min (min SCALE B.bHi) (min SCALE B.aHi)) := by
    rw [min_def]; split_ifs <;> [exact hbHi; exact h10.trans haHi]
  have hbLo1 : toR (max (max 0 B.bLo) (max 0 B.cLo)) ≤ walshZ A 1 1 := by
    rw [max_def]; split_ifs <;> [exact hcLo.trans h21; exact hbLo]
  have hcHi1 : walshZ A 2 2 ≤ toR (min (min SCALE B.cHi) (min (min SCALE B.bHi) (min SCALE B.aHi))) := by
    rw [min_def]; split_ifs <;> [exact hcHi; exact h21.trans hbHi1]
  have hs_ge : toR S0_LO ≤ walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := by linarith
  have haLo2 : toR (max (max (max 0 B.aLo) (max 0 B.bLo))
      (S0_LO - min (min SCALE B.bHi) (min SCALE B.aHi) -
        min (min SCALE B.cHi) (min (min SCALE B.bHi) (min SCALE B.aHi)))) ≤ walshZ A 0 0 := by
    rw [max_def]; split_ifs
    · simp only [toR_sub]; linarith
    · exact haLo1
  have hbLo2 : toR (max (max (max 0 B.bLo) (max 0 B.cLo))
      (S0_LO - min SCALE B.aHi -
        min (min SCALE B.cHi) (min (min SCALE B.bHi) (min SCALE B.aHi)))) ≤ walshZ A 1 1 := by
    rw [max_def]; split_ifs
    · simp only [toR_sub]; linarith
    · exact hbLo1
  have hcLo2 : toR (max (max 0 B.cLo)
      (S0_LO - min SCALE B.aHi - min (min SCALE B.bHi) (min SCALE B.aHi))) ≤ walshZ A 2 2 := by
    rw [max_def]; split_ifs
    · simp only [toR_sub]; linarith
    · exact hcLo
  -- Now K bounds
  set aLo2 := (tightenStep B).aLo
  set aHi := (tightenStep B).aHi
  set bLo2 := (tightenStep B).bLo
  set bHi1 := (tightenStep B).bHi
  set cLo2 := (tightenStep B).cLo
  set cHi1 := (tightenStep B).cHi
  change toR aLo2 ≤ walshZ A 0 0 at haLo2
  change walshZ A 0 0 ≤ toR aHi at haHi
  change toR bLo2 ≤ walshZ A 1 1 at hbLo2
  change walshZ A 1 1 ≤ toR bHi1 at hbHi1
  change toR cLo2 ≤ walshZ A 2 2 at hcLo2
  change walshZ A 2 2 ≤ toR cHi1 at hcHi1
  have hZ01 := walshZ_minor_bounds hA 0 1 (by decide)
  have hZ02 := walshZ_minor_bounds hA 0 2 (by decide)
  have hZ12 := walshZ_minor_bounds hA 1 2 (by decide)
  have hUd : (walshZ A 0 1) ^ 2 ≤ toR (min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2))) := by
    rw [min_def]; split_ifs
    · have hmul : walshZ A 0 0 * walshZ A 1 1 ≤ toR aHi * toR bHi1 :=
        mul_le_mul haHi hbHi1 h1_nn (h0_nn.trans haHi)
      exact hZ01.1.trans (hmul.trans le_mulHi)
    · have hmul : (1 - walshZ A 0 0) * (1 - walshZ A 1 1) ≤ toR (SCALE - aLo2) * toR (SCALE - bLo2) := by
        have h1a : 1 - walshZ A 0 0 ≤ toR (SCALE - aLo2) := by rw [toR_sub, ← h1r]; linarith
        have h1b : 1 - walshZ A 1 1 ≤ toR (SCALE - bLo2) := by rw [toR_sub, ← h1r]; linarith
        exact mul_le_mul h1a h1b (by linarith) (by linarith)
      exact hZ01.2.trans (hmul.trans le_mulHi)
  have hUe : (walshZ A 0 2) ^ 2 ≤ toR (min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2))) := by
    rw [min_def]; split_ifs
    · have hmul : walshZ A 0 0 * walshZ A 2 2 ≤ toR aHi * toR cHi1 :=
        mul_le_mul haHi hcHi1 h2_nn (h0_nn.trans haHi)
      exact hZ02.1.trans (hmul.trans le_mulHi)
    · have hmul : (1 - walshZ A 0 0) * (1 - walshZ A 2 2) ≤ toR (SCALE - aLo2) * toR (SCALE - cLo2) := by
        have h1a : 1 - walshZ A 0 0 ≤ toR (SCALE - aLo2) := by rw [toR_sub, ← h1r]; linarith
        have h1c : 1 - walshZ A 2 2 ≤ toR (SCALE - cLo2) := by rw [toR_sub, ← h1r]; linarith
        exact mul_le_mul h1a h1c (by linarith) (by linarith)
      exact hZ02.2.trans (hmul.trans le_mulHi)
  have hUf : (walshZ A 1 2) ^ 2 ≤ toR (min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2))) := by
    rw [min_def]; split_ifs
    · have hmul : walshZ A 1 1 * walshZ A 2 2 ≤ toR bHi1 * toR cHi1 :=
        mul_le_mul hbHi1 hcHi1 h2_nn (h1_nn.trans hbHi1)
      exact hZ12.1.trans (hmul.trans le_mulHi)
    · have hmul : (1 - walshZ A 1 1) * (1 - walshZ A 2 2) ≤ toR (SCALE - bLo2) * toR (SCALE - cLo2) := by
        have h1b : 1 - walshZ A 1 1 ≤ toR (SCALE - bLo2) := by rw [toR_sub, ← h1r]; linarith
        have h1c : 1 - walshZ A 2 2 ≤ toR (SCALE - cLo2) := by rw [toR_sub, ← h1r]; linarith
        exact mul_le_mul h1b h1c (by linarith) (by linarith)
      exact hZ12.2.trans (hmul.trans le_mulHi)
  have hK_U : walshK A ≤ toR (2 * (min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2)) +
      min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2)) +
      min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2)))) := by
    have hKeq : walshK A = 2 * (walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2) := rfl
    rw [hKeq]
    simp only [toR, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hUd hUe hUf ⊢
    have hsum : walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2 ≤
        (↑(min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2))) +
          ↑(min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2))) +
          ↑(min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2)))) / (SCALE : ℝ) := by
      rw [add_div, add_div]; linarith
    linarith [show 2 * (↑(min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2))) +
      ↑(min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2))) +
      ↑(min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2)))) / (SCALE : ℝ) =
      2 * ((↑(min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2))) +
      ↑(min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2))) +
      ↑(min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2)))) / (SCALE : ℝ)) by ring]
  have hK_e2 : walshK A ≤ toR (2 * (mulHi aHi bHi1 + mulHi aHi cHi1 + mulHi bHi1 cHi1)) := by
    have hm1 : walshZ A 0 1 ^ 2 ≤ toR (mulHi aHi bHi1) :=
      hZ01.1.trans ((mul_le_mul haHi hbHi1 h1_nn (h0_nn.trans haHi)).trans le_mulHi)
    have hm2 : walshZ A 0 2 ^ 2 ≤ toR (mulHi aHi cHi1) :=
      hZ02.1.trans ((mul_le_mul haHi hcHi1 h2_nn (h0_nn.trans haHi)).trans le_mulHi)
    have hm3 : walshZ A 1 2 ^ 2 ≤ toR (mulHi bHi1 cHi1) :=
      hZ12.1.trans ((mul_le_mul hbHi1 hcHi1 h2_nn (h1_nn.trans hbHi1)).trans le_mulHi)
    have hKeq : walshK A = 2 * (walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2) := rfl
    rw [hKeq]; simp only [toR, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hm1 hm2 hm3 ⊢
    have hsum : walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2 ≤ (↑(mulHi aHi bHi1) + ↑(mulHi aHi cHi1) + ↑(mulHi bHi1 cHi1)) / (SCALE : ℝ) := by rw [add_div, add_div]; linarith
    linarith [show 2 * (↑(mulHi aHi bHi1) + ↑(mulHi aHi cHi1) + ↑(mulHi bHi1 cHi1)) / (SCALE : ℝ) =
      2 * ((↑(mulHi aHi bHi1) + ↑(mulHi aHi cHi1) + ↑(mulHi bHi1 cHi1)) / (SCALE : ℝ)) by ring]
  have hK_um : walshK A ≤ toR (uMaxHi (aHi + bHi1 + cHi1) -
      (mulLo aLo2 aLo2 + mulLo bLo2 bLo2 + mulLo cLo2 cLo2)) := by
    have hu_le : walshU A ≤ toR (uMaxHi (aHi + bHi1 + cHi1)) :=
      (walshU_le_uMax hA).trans (uMax_le_uMaxHi (walshS_nonneg A) (by
        rw [hS, toR_add, toR_add]; linarith))
    have haLo2_nn : 0 ≤ toR aLo2 := by
      have ha_nn : (0 : Int) ≤ aLo2 := le_max_of_le_left (le_max_of_le_left (le_max_left 0 B.aLo))
      exact (toR_mono ha_nn).trans_eq' h0r.symm
    have hbLo2_nn : 0 ≤ toR bLo2 := by
      have hb_nn : (0 : Int) ≤ bLo2 := le_max_of_le_left (le_max_of_le_left (le_max_left 0 B.bLo))
      exact (toR_mono hb_nn).trans_eq' h0r.symm
    have hcLo2_nn : 0 ≤ toR cLo2 := by
      have hc_nn : (0 : Int) ≤ cLo2 := le_max_of_le_left (le_max_left 0 B.cLo)
      exact (toR_mono hc_nn).trans_eq' h0r.symm
    have hD_lo : toR (mulLo aLo2 aLo2 + mulLo bLo2 bLo2 + mulLo cLo2 cLo2) ≤ walshD A := by
      have hda : toR (mulLo aLo2 aLo2) ≤ walshZ A 0 0 ^ 2 :=
        mulLo_le.trans (by simpa [sq] using mul_self_le_mul_self haLo2_nn haLo2)
      have hdb : toR (mulLo bLo2 bLo2) ≤ walshZ A 1 1 ^ 2 :=
        mulLo_le.trans (by simpa [sq] using mul_self_le_mul_self hbLo2_nn hbLo2)
      have hdc : toR (mulLo cLo2 cLo2) ≤ walshZ A 2 2 ^ 2 :=
        mulLo_le.trans (by simpa [sq] using mul_self_le_mul_self hcLo2_nn hcLo2)
      have hD_eq : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
      rw [toR_add, toR_add, hD_eq]; linarith
    have hUDK := walshU_eq_D_add_K A
    rw [toR_sub]; linarith
  have hkLo : toR (max 0 B.kLo) ≤ walshK A := by
    rw [max_def]; split_ifs <;> [exact hIn.2.2.2.2.2.2.1; exact h0r ▸ walshK_nonneg A]
  refine ⟨haLo2, haHi, hbLo2, hbHi1, hcLo2, hcHi1, hkLo, ?_⟩
  change walshK A ≤ toR (min B.kHi (min (2 * (min (mulHi aHi bHi1) (mulHi (SCALE - aLo2) (SCALE - bLo2)) +
      min (mulHi aHi cHi1) (mulHi (SCALE - aLo2) (SCALE - cLo2)) +
      min (mulHi bHi1 cHi1) (mulHi (SCALE - bLo2) (SCALE - cLo2))))
    (min (uMaxHi (aHi + bHi1 + cHi1) - (mulLo aLo2 aLo2 + mulLo bLo2 bLo2 + mulLo cLo2 cLo2))
      (2 * (mulHi aHi bHi1 + mulHi aHi cHi1 + mulHi bHi1 cHi1)))))
  rw [min_def]; split_ifs
  · exact hIn.2.2.2.2.2.2.2
  · rw [min_def]; split_ifs
    · exact hK_U
    · rw [min_def]; split_ifs <;> [exact hK_um; exact hK_e2]

lemma boxEmpty_false_of_realInBox {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hs : 1 / 5 < walshS A) {B : Box4} (hIn : realInBox A B) :
    boxEmpty B = false := by
  by_contra h
  simp only [boxEmpty, Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq] at h
  have hS : walshS A = walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := walshS_eq_trace_Z A
  have hS0 : toR S0_LO ≤ 1 / 5 := by unfold toR S0_LO SCALE; norm_num
  rcases h with (((ha | hb) | hc) | hk) | hs_hi
  · have hlt := toR_mono (Int.lt_iff_add_one_le.mp ha)
    rw [toR_add] at hlt
    have h1p : (0 : ℝ) < toR 1 := by unfold toR; exact div_pos (by norm_num) scale_pos_R
    linarith [hIn.1, hIn.2.1, hlt, h1p]
  · have hlt := toR_mono (Int.lt_iff_add_one_le.mp hb)
    rw [toR_add] at hlt
    have h1p : (0 : ℝ) < toR 1 := by unfold toR; exact div_pos (by norm_num) scale_pos_R
    linarith [hIn.2.2.1, hIn.2.2.2.1, hlt, h1p]
  · have hlt := toR_mono (Int.lt_iff_add_one_le.mp hc)
    rw [toR_add] at hlt
    have h1p : (0 : ℝ) < toR 1 := by unfold toR; exact div_pos (by norm_num) scale_pos_R
    linarith [hIn.2.2.2.2.1, hIn.2.2.2.2.2.1, hlt, h1p]
  · have hlt := toR_mono (Int.lt_iff_add_one_le.mp hk)
    rw [toR_add] at hlt
    have h1p : (0 : ℝ) < toR 1 := by unfold toR; exact div_pos (by norm_num) scale_pos_R
    linarith [hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2, hlt, h1p]
  · have : toR (B.aHi + B.bHi + B.cHi) < toR S0_LO := by
      unfold toR
      exact div_lt_div_of_pos_right (by exact_mod_cast hs_hi) scale_pos_R
    rw [toR_add, toR_add] at this
    linarith [hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1]

lemma tighten4_sound {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hs : 1 / 5 < walshS A) :
    ∀ n B B', realInBox A B → tightenN n B = some B' → realInBox A B' := by
  intro n
  induction n with
  | zero =>
      intro B B' hIn ht
      unfold tightenN at ht
      split_ifs at ht with he
      cases ht; exact hIn
  | succ n ih =>
      intro B B' hIn ht
      unfold tightenN at ht
      dsimp only at ht
      split_ifs at ht with he
      exact ih _ B' (tightenStep_sound hA h21 h10 hs hIn) ht

lemma tighten4_none_absurd {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hs : 1 / 5 < walshS A) :
    ∀ n B, realInBox A B → tightenN n B = none → False := by
  intro n
  induction n with
  | zero =>
      intro B hIn ht
      unfold tightenN at ht
      split_ifs at ht with he
      exact absurd (boxEmpty_false_of_realInBox hs hIn) (by simp [he])
  | succ n ih =>
      intro B hIn ht
      unfold tightenN at ht
      dsimp only at ht
      have hIn' := tightenStep_sound hA h21 h10 hs hIn
      split_ifs at ht with he
      · exact absurd (boxEmpty_false_of_realInBox hs hIn') (by simp [he])
      · exact ih _ hIn' ht

/-! ## 2. Analytic Helper Lemmas for Witnesses (`qStar`, `psi`, `f38`, `phiPlus`, `g3`, `Phi1`, `L_cs`, `qrow_minority`, `S4`) -/

lemma qStar_mono_left {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    qStar x ≤ qStar y := by
  by_cases hy13 : y ≤ 1 / 3
  · have hx13 : x ≤ 1 / 3 := hxy.trans hy13
    unfold qStar
    rw [if_pos hx13, if_pos hy13]
    nlinarith
  · push Not at hy13
    by_cases hx13 : x ≤ 1 / 3
    · have hx_q : qStar x ≤ 1 / 27 := by
        unfold qStar; rw [if_pos hx13]; nlinarith
      have hy_q : 1 / 27 ≤ qStar y := by
        unfold qStar; rw [if_neg (not_le.mpr hy13), if_pos hy]
        have ht_nn : 0 ≤ Real.sqrt (6 * y - 2) := Real.sqrt_nonneg _
        have hnum : (16 : ℝ) ≤ 16 + 8 * Real.sqrt (6 * y - 2) ^ 3 + 3 * Real.sqrt (6 * y - 2) ^ 4 := by
          have : 0 ≤ 8 * Real.sqrt (6 * y - 2) ^ 3 + 3 * Real.sqrt (6 * y - 2) ^ 4 := by positivity
          linarith
        linarith
      exact hx_q.trans hy_q
    · push Not at hx13
      unfold qStar
      rw [if_neg (not_le.mpr hx13), if_pos (hxy.trans hy), if_neg (not_le.mpr hy13), if_pos hy]
      have hsq : Real.sqrt (6 * x - 2) ≤ Real.sqrt (6 * y - 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have ht_nn : 0 ≤ Real.sqrt (6 * x - 2) := Real.sqrt_nonneg _
      nlinarith [pow_le_pow_left₀ ht_nn hsq 3, pow_le_pow_left₀ ht_nn hsq 4]

lemma qStar_anti_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    qStar y ≤ qStar x := by
  unfold qStar
  by_cases hx12 : x = 1 / 2
  · subst hx12
    by_cases hy12 : y = 1 / 2
    · subst hy12; rfl
    · have hgt : 1 / 2 < y := lt_of_le_of_ne hxy (Ne.symm hy12)
      have hgt13 : 1 / 3 < y := lt_trans (by norm_num : (1 / 3 : ℝ) < 1 / 2) hgt
      have hq12 : qStar (1 / 2) = 1 / 16 := by
        unfold qStar; rw [if_neg (by norm_num), if_pos (le_refl _)]
        have : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
        rw [this]; norm_num
      change qStar y ≤ qStar (1 / 2)
      rw [hq12]
      unfold qStar; rw [if_neg (not_le.mpr hgt13), if_neg (not_le.mpr hgt)]
      nlinarith
  · have hgt : 1 / 2 < x := lt_of_le_of_ne hx (Ne.symm hx12)
    have hx13 : 1 / 3 < x := lt_trans (by norm_num : (1 / 3 : ℝ) < 1 / 2) hgt
    have hy13 : 1 / 3 < y := lt_of_lt_of_le hx13 hxy
    have hy12 : 1 / 2 < y := lt_of_lt_of_le hgt hxy
    rw [if_neg (not_le.mpr hx13), if_neg (not_le.mpr hgt), if_neg (not_le.mpr hy13), if_neg (not_le.mpr hy12)]
    nlinarith

def qStarIvValid (l r q t : Int) : Bool :=
  0 ≤ l && l ≤ r && r ≤ SCALE &&
  if 3 * r ≤ SCALE then 144 * r * r ≤ q
  else if 2 * r ≤ SCALE then
    0 ≤ t && t ≤ SCALE && (6 * r - 2 * SCALE) * SCALE ≤ t * t &&
    16 * SCALE ^ 4 + 8 * SCALE * t ^ 3 + 3 * t ^ 4 ≤ q * SCALE ^ 2
  else if 2 * l ≥ SCALE then 108 * (SCALE - l) * (SCALE - l) ≤ q
  else 27 * SCALE * SCALE ≤ q

lemma qStar_le_of_t_hi {r : ℝ} {t : ℝ} (hr13 : 1 / 3 ≤ r) (hr12 : r ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht2 : 6 * r - 2 ≤ t ^ 2) :
    qStar r ≤ (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432 := by
  by_cases h13 : r = 1 / 3
  · subst h13
    have hq : qStar (1 / 3) = 1 / 27 := by unfold qStar; rw [if_pos (le_refl _)]; norm_num
    rw [hq]
    have hnn : 0 ≤ 8 * t ^ 3 + 3 * t ^ 4 := by positivity
    linarith
  · unfold qStar
    rw [if_neg (by linarith [lt_of_le_of_ne hr13 (Ne.symm h13)]), if_pos hr12]
    have hsq : Real.sqrt (6 * r - 2) ≤ t := (Real.sqrt_le_iff).mpr ⟨ht0, ht2⟩
    have hnn : 0 ≤ Real.sqrt (6 * r - 2) := Real.sqrt_nonneg _
    have hp3 := pow_le_pow_left₀ hnn hsq 3
    have hp4 := pow_le_pow_left₀ hnn hsq 4
    linarith

lemma qStarIvValid_sound {l r q t : Int} (hv : qStarIvValid l r q t = true)
    {x : ℝ} (hx0 : toR l ≤ x) (hx1 : x ≤ toR r) :
    432 * (SCALE : ℝ) ^ 2 * qStar x ≤ (q : ℝ) := by
  unfold qStarIvValid at hv
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hl0, hlr⟩, hrS⟩, hbranch⟩
  have hl_nn : 0 ≤ toR l := toR_mono hl0 |>.trans_eq' (by simp [toR])
  have hx_nn : 0 ≤ x := hl_nn.trans hx0
  have hr_le1 : toR r ≤ 1 := by
    calc toR r ≤ toR SCALE := toR_mono hrS
      _ = 1 := by unfold toR; field_simp [hS.ne']
  have hx_le1 : x ≤ 1 := hx1.trans hr_le1
  split_ifs at hbranch with h3 h2 hl2
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
  · have hr13 : toR r ≤ 1 / 3 := by
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)]
      have h3R : 3 * (r : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h3
      linarith
    have hx13 : x ≤ 1 / 3 := hx1.trans hr13
    have hq : qStar x = x ^ 2 / 3 := by unfold qStar; rw [if_pos hx13]
    rw [hq]
    have hxr : x ^ 2 ≤ (toR r) ^ 2 := by nlinarith
    have hq_int : (144 * (r : ℝ) ^ 2) ≤ (q : ℝ) := by
      have : (144 * r * r : Int) ≤ q := hbranch
      have hR : 144 * (r : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
      linarith
    have hid : 432 * (SCALE : ℝ) ^ 2 * ((toR r) ^ 2 / 3) = 144 * (r : ℝ) ^ 2 := by
      unfold toR; field_simp [hS.ne']; try ring
    linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxr (by norm_num : (0 : ℝ) ≤ 3))
      (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)]
  · rcases hbranch with ⟨⟨⟨ht0, _⟩, ht2⟩, hqpoly⟩
    have hr12 : toR r ≤ 1 / 2 := by
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)]
      have h2R : 2 * (r : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h2
      linarith
    have hq_mono : qStar x ≤ qStar (toR r) := qStar_mono_left hx_nn hx1 hr12
    have hr13 : 1 / 3 ≤ toR r := by
      have hlt : SCALE < 3 * r := Int.not_le.mp h3
      unfold toR; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS]
      have hR : (SCALE : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hlt.le
      linarith
    have ht_nn : 0 ≤ toR t := toR_mono ht0 |>.trans_eq' (by simp [toR])
    have ht2R : 6 * toR r - 2 ≤ (toR t) ^ 2 := by
      have hcast : ((6 * r - 2 * SCALE) * SCALE : ℝ) ≤ (t : ℝ) ^ 2 := by
        have hR : (6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (t : ℝ) * (t : ℝ) := by exact_mod_cast ht2
        linarith
      unfold toR
      rw [show 6 * ((r : ℝ) / (SCALE : ℝ)) - 2 = ((6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
        field_simp [hS.ne']; try ring]
      rw [div_pow]
      exact div_le_div_of_nonneg_right hcast (by positivity)
    have hqr := qStar_le_of_t_hi hr13 hr12 ht_nn ht2R
    have hpolyR : 16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (t : ℝ) ^ 3 + 3 * (t : ℝ) ^ 4 ≤
        (q : ℝ) * (SCALE : ℝ) ^ 2 := by
      exact_mod_cast hqpoly
    have hid : 432 * (SCALE : ℝ) ^ 2 * ((16 + 8 * (toR t) ^ 3 + 3 * (toR t) ^ 4) / 432) =
        (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (t : ℝ) ^ 3 + 3 * (t : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 := by
      unfold toR; field_simp [hS.ne']
    have hq_bd : (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (t : ℝ) ^ 3 + 3 * (t : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 ≤ (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact hpolyR
    have h1 := mul_le_mul_of_nonneg_left (hq_mono.trans hqr) (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    linarith
  · have hl12 : 1 / 2 ≤ toR l := by
      unfold toR; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS]
      have hl2R : (SCALE : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hl2
      linarith
    have hq_anti : qStar x ≤ qStar (toR l) := qStar_anti_right hl12 hx0 hx_le1
    have hql : qStar (toR l) = (1 - toR l) ^ 2 / 4 := by
      by_cases hl_eq : toR l = 1 / 2
      · rw [hl_eq]; unfold qStar
        rw [if_neg (by norm_num), if_pos (le_refl _)]
        have : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
        rw [this]; norm_num
      · have hgt : 1 / 2 < toR l := lt_of_le_of_ne hl12 (Ne.symm hl_eq)
        unfold qStar; rw [if_neg (by linarith), if_neg (by linarith)]
    have hq_int : 108 * ((SCALE : ℝ) - (l : ℝ)) ^ 2 ≤ (q : ℝ) := by
      have hR : 108 * ((SCALE : ℝ) - (l : ℝ)) * ((SCALE : ℝ) - (l : ℝ)) ≤ (q : ℝ) := by exact_mod_cast hbranch
      linarith
    have hid : 432 * (SCALE : ℝ) ^ 2 * ((1 - toR l) ^ 2 / 4) = 108 * ((SCALE : ℝ) - (l : ℝ)) ^ 2 := by
      unfold toR; field_simp [hS.ne']; try ring
    have h1 := mul_le_mul_of_nonneg_left hq_anti (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    rw [hql, hid] at h1
    linarith
  · have hq_tent : qStar x ≤ 1 / 16 := by
      have h := qStar_le_tent hx_nn hx_le1
      have ha : 0 ≤ |x - 1 / 2| := abs_nonneg _
      linarith
    have hid27 : 432 * (SCALE : ℝ) ^ 2 * (1 / 16 : ℝ) = 27 * (SCALE : ℝ) ^ 2 := by ring
    have hq_int : 27 * (SCALE : ℝ) ^ 2 ≤ (q : ℝ) := by
      have hR : 27 * (SCALE : ℝ) * (SCALE : ℝ) ≤ (q : ℝ) := by exact_mod_cast hbranch
      linarith
    have h1 := mul_le_mul_of_nonneg_left hq_tent (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    linarith

lemma psiH3_concave_mid {u v α : ℝ} (hu1 : 1 / 3 ≤ u) (hv2 : v ≤ 1 / 2) (huv : u ≤ v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * psiH3 u + α * psiH3 v ≤ psiH3 ((1 - α) * u + α * v) := by
  have hf := f38_concave_mid hu1 hv2 huv hα0 hα1
  have hsq : ((1 - α) * u + α * v) ^ 2 ≤ (1 - α) * u ^ 2 + α * v ^ 2 := by
    have h : (1 - α) * u ^ 2 + α * v ^ 2 - ((1 - α) * u + α * v) ^ 2 = α * (1 - α) * (u - v) ^ 2 := by ring
    have hnn : 0 ≤ α * (1 - α) * (u - v) ^ 2 := mul_nonneg (mul_nonneg hα0 (by linarith)) (sq_nonneg _)
    linarith
  have hpsi : ∀ x : ℝ, psiH3 x = f38 x - x ^ 2 / 8 := fun x => by
    unfold psiH3 f38; ring
  rw [hpsi, hpsi, hpsi]
  linarith

lemma psiH3_iv_mid_ge {a b x : ℝ} (ha1 : 1 / 3 ≤ a) (hb2 : b ≤ 1 / 2) (hax : a ≤ x) (hxb : x ≤ b) :
    min (psiH3 a) (psiH3 b) ≤ psiH3 x := by
  by_cases hab : a = b
  · subst hab; have : x = a := le_antisymm hxb hax; subst this; exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (hax.trans hxb) hab
    set α := (x - a) / (b - a)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hwx : (1 - α) * a + α * b = x := by dsimp only [α]; field_simp [(by linarith : b - a ≠ 0)]; ring
    have hc := psiH3_concave_mid ha1 hb2 hlt.le hα0 hα1
    rw [hwx] at hc
    have hm1 : (1 - α) * min (psiH3 a) (psiH3 b) ≤ (1 - α) * psiH3 a :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have hm2 : α * min (psiH3 a) (psiH3 b) ≤ α * psiH3 b :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hα0
    linarith

lemma psiH3_eq_small {x : ℝ} (hx : x ≤ 1 / 3) : psiH3 x = -(x ^ 2 / 4) := by
  unfold psiH3 qStar; rw [if_pos hx]; ring

lemma psiH3_eq_large {x : ℝ} (hx1 : 1 / 2 ≤ x) (_hx2 : x ≤ 1) :
    psiH3 x = (-x ^ 2 + 6 * x - 3) / 8 := by
  unfold psiH3 qStar
  by_cases h12 : x = 1 / 2
  · subst h12
    rw [if_neg (by norm_num), if_pos (le_refl _)]
    have : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
    rw [this]; norm_num
  · have hgt : 1 / 2 < x := lt_of_le_of_ne hx1 (Ne.symm h12)
    rw [if_neg (by linarith), if_neg (by linarith)]
    ring

def psiIvValid (lo hi p qMidLo qMidHi tMidLo tMidHi : Int) : Bool :=
  0 ≤ lo && lo ≤ hi && hi ≤ SCALE &&
  (if 3 * lo < SCALE then
    let b3 := min (3 * hi) SCALE
    p ≤ -12 * b3 * b3
  else true) &&
  (if SCALE ≤ 3 * hi && 2 * lo ≤ SCALE then
    let a3 := max (3 * lo) SCALE
    let b2 := min (2 * hi) SCALE
    0 ≤ tMidLo && tMidLo ≤ SCALE && (2 * a3 - 2 * SCALE) * SCALE ≤ tMidLo * tMidLo &&
    16 * SCALE ^ 4 + 8 * SCALE * tMidLo ^ 3 + 3 * tMidLo ^ 4 ≤ qMidLo * SCALE ^ 2 &&
    2 * p ≤ 24 * a3 * a3 - 3 * qMidLo &&
    0 ≤ tMidHi && tMidHi ≤ SCALE && (3 * b2 - 2 * SCALE) * SCALE ≤ tMidHi * tMidHi &&
    16 * SCALE ^ 4 + 8 * SCALE * tMidHi ^ 3 + 3 * tMidHi ^ 4 ≤ qMidHi * SCALE ^ 2 &&
    2 * p ≤ 54 * b2 * b2 - 3 * qMidHi
  else true) &&
  (if SCALE < 2 * hi then
    let a2 := max (2 * lo) SCALE
    2 * p ≤ 27 * (-a2 * a2 + 12 * a2 * SCALE - 12 * SCALE * SCALE)
  else true)

lemma psiIvValid_sound {lo hi p qML qMH tML tMH : Int}
    (hv : psiIvValid lo hi p qML qMH tML tMH = true)
    {x : ℝ} (hx0 : toR lo ≤ x) (hx1 : x ≤ toR hi) :
    (p : ℝ) ≤ 432 * (SCALE : ℝ) ^ 2 * psiH3 x := by
  unfold psiIvValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hl0, hlh⟩, hhS⟩, hp1⟩, hp2⟩, hp3⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hx_nn : 0 ≤ x := (toR_mono hl0 |>.trans_eq' (by simp [toR])).trans hx0
  have hx_le1 : x ≤ 1 := hx1.trans ((toR_mono hhS).trans_eq (by unfold toR; field_simp [hS.ne']))
  rcases lt_or_ge x (1 / 3) with hx13 | hx13
  · have h3l : 3 * lo < SCALE := by
      have hlt : toR lo < 1 / 3 := hx0.trans_lt hx13
      unfold toR at hlt
      rw [div_lt_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)] at hlt
      have hltZ : lo * 3 < 1 * SCALE := by exact_mod_cast hlt
      linarith
    rw [if_pos h3l] at hp1
    simp only [decide_eq_true_eq] at hp1
    set b3 : Int := min (3 * hi) SCALE
    have hxb : x ≤ (b3 : ℝ) / (3 * (SCALE : ℝ)) := by
      dsimp only [b3]; rw [Int.cast_min]; push_cast
      rcases min_cases (3 * (hi : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; have : x ≤ (hi : ℝ) / (SCALE : ℝ) := hx1; linarith [show (3 * (hi : ℝ)) / (3 * (SCALE : ℝ)) = (hi : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
      · rw [hm]; linarith [show (SCALE : ℝ) / (3 * (SCALE : ℝ)) = 1 / 3 by field_simp [hS.ne']]
    have hpsi : psiH3 x = -(x ^ 2 / 4) := psiH3_eq_small hx13.le
    rw [hpsi]
    have hsq : x ^ 2 ≤ ((b3 : ℝ) / (3 * (SCALE : ℝ))) ^ 2 := by nlinarith [hx_nn, hxb]
    have hpR : (p : ℝ) ≤ -12 * (b3 : ℝ) ^ 2 := by
      have hR : (p : ℝ) ≤ -12 * (b3 : ℝ) * (b3 : ℝ) := by exact_mod_cast hp1
      linarith
    have hid : 432 * (SCALE : ℝ) ^ 2 * -(((b3 : ℝ) / (3 * (SCALE : ℝ))) ^ 2 / 4) = -12 * (b3 : ℝ) ^ 2 := by
      field_simp [hS.ne']; ring
    linarith [mul_le_mul_of_nonneg_left (neg_le_neg (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 4)))
      (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)]
  · rcases le_or_gt x (1 / 2) with hx12 | hx12
    · have hcond : SCALE ≤ 3 * hi ∧ 2 * lo ≤ SCALE := by
        have h1 : 1 / 3 ≤ toR hi := hx13.trans hx1
        have h2 : toR lo ≤ 1 / 2 := hx0.trans hx12
        unfold toR at h1 h2
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS] at h1
        rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)] at h2
        have h1Z : 1 * SCALE ≤ hi * 3 := by exact_mod_cast h1
        have h2Z : lo * 2 ≤ 1 * SCALE := by exact_mod_cast h2
        exact ⟨by linarith, by linarith⟩
      rw [if_pos hcond] at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      rcases hp2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨htl0, _⟩, htl2⟩, hql⟩, hpl⟩, hth0⟩, _⟩, hth2⟩, hqh⟩, hph⟩
      set a3 : Int := max (3 * lo) SCALE
      set b2 : Int := min (2 * hi) SCALE
      let aR : ℝ := (a3 : ℝ) / (3 * (SCALE : ℝ))
      let bR : ℝ := (b2 : ℝ) / (2 * (SCALE : ℝ))
      have ha_13 : 1 / 3 ≤ aR := by
        dsimp only [aR, a3]; rw [le_div_iff₀ (by positivity)]
        have : (SCALE : ℝ) ≤ ((max (3 * lo) SCALE : Int) : ℝ) := by exact_mod_cast le_max_right (3 * lo) SCALE
        linarith
      have hb_12 : bR ≤ 1 / 2 := by
        dsimp only [bR, b2]; rw [div_le_iff₀ (by positivity)]
        have : ((min (2 * hi) SCALE : Int) : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast min_le_right (2 * hi) SCALE
        linarith
      have ha_x : aR ≤ x := by
        dsimp only [aR, a3]
        rw [Int.cast_max]; push_cast; rcases max_cases (3 * (lo : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : (lo : ℝ) / (SCALE : ℝ) ≤ x := hx0; linarith [show (3 * (lo : ℝ)) / (3 * (SCALE : ℝ)) = (lo : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
        · rw [hm]; linarith [show (SCALE : ℝ) / (3 * (SCALE : ℝ)) = 1 / 3 by field_simp [hS.ne']]
      have hx_b : x ≤ bR := by
        dsimp only [bR, b2]
        rw [Int.cast_min]; push_cast; rcases min_cases (2 * (hi : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : x ≤ (hi : ℝ) / (SCALE : ℝ) := hx1; linarith [show (2 * (hi : ℝ)) / (2 * (SCALE : ℝ)) = (hi : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
        · rw [hm]; linarith [show (SCALE : ℝ) / (2 * (SCALE : ℝ)) = 1 / 2 by field_simp [hS.ne']]
      have ha_12 : aR ≤ 1 / 2 := ha_x.trans hx12
      have hb_13 : 1 / 3 ≤ bR := hx13.trans hx_b
      have hmid := psiH3_iv_mid_ge ha_13 hb_12 ha_x hx_b
      have hq_a : 432 * (SCALE : ℝ) ^ 2 * qStar aR ≤ (qML : ℝ) := by
        have ht_nn : 0 ≤ toR tML := toR_mono htl0 |>.trans_eq' (by simp [toR])
        have ht2R : 6 * aR - 2 ≤ (toR tML) ^ 2 := by
          have hc : (2 * (a3 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tML : ℝ) ^ 2 := by
            have hR : (2 * (a3 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tML : ℝ) * (tML : ℝ) := by exact_mod_cast htl2
            linarith
          dsimp only [aR]; unfold toR
          rw [show 6 * ((a3 : ℝ) / (3 * (SCALE : ℝ))) - 2 = ((2 * (a3 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
            field_simp [hS.ne']; try ring, div_pow]
          exact div_le_div_of_nonneg_right hc (by positivity)
        have hqr := qStar_le_of_t_hi ha_13 ha_12 ht_nn ht2R
        have hpoly : 16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tML : ℝ) ^ 3 + 3 * (tML : ℝ) ^ 4 ≤
            (qML : ℝ) * (SCALE : ℝ) ^ 2 := by exact_mod_cast hql
        have hid : 432 * (SCALE : ℝ) ^ 2 * ((16 + 8 * (toR tML) ^ 3 + 3 * (toR tML) ^ 4) / 432) =
            (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tML : ℝ) ^ 3 + 3 * (tML : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 := by
          unfold toR; field_simp [hS.ne']
        have h1 := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
        have h2 : (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tML : ℝ) ^ 3 + 3 * (tML : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 ≤ (qML : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr hpoly
        linarith
      have hq_b : 432 * (SCALE : ℝ) ^ 2 * qStar bR ≤ (qMH : ℝ) := by
        have ht_nn : 0 ≤ toR tMH := toR_mono hth0 |>.trans_eq' (by simp [toR])
        have ht2R : 6 * bR - 2 ≤ (toR tMH) ^ 2 := by
          have hc : (3 * (b2 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tMH : ℝ) ^ 2 := by
            have hR : (3 * (b2 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tMH : ℝ) * (tMH : ℝ) := by exact_mod_cast hth2
            linarith
          dsimp only [bR]; unfold toR
          rw [show 6 * ((b2 : ℝ) / (2 * (SCALE : ℝ))) - 2 = ((3 * (b2 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
            field_simp [hS.ne']; try ring, div_pow]
          exact div_le_div_of_nonneg_right hc (by positivity)
        have hqr := qStar_le_of_t_hi hb_13 hb_12 ht_nn ht2R
        have hpoly : 16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tMH : ℝ) ^ 3 + 3 * (tMH : ℝ) ^ 4 ≤
            (qMH : ℝ) * (SCALE : ℝ) ^ 2 := by exact_mod_cast hqh
        have hid : 432 * (SCALE : ℝ) ^ 2 * ((16 + 8 * (toR tMH) ^ 3 + 3 * (toR tMH) ^ 4) / 432) =
            (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tMH : ℝ) ^ 3 + 3 * (tMH : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 := by
          unfold toR; field_simp [hS.ne']
        have h1 := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
        have h2 : (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tMH : ℝ) ^ 3 + 3 * (tMH : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 ≤ (qMH : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr hpoly
        linarith
      have hpa : (p : ℝ) ≤ 432 * (SCALE : ℝ) ^ 2 * psiH3 aR := by
        have hplR : 2 * (p : ℝ) ≤ 24 * (a3 : ℝ) ^ 2 - 3 * (qML : ℝ) := by
          have hR : 2 * (p : ℝ) ≤ 24 * (a3 : ℝ) * (a3 : ℝ) - 3 * (qML : ℝ) := by exact_mod_cast hpl
          linarith
        have hid : 432 * (SCALE : ℝ) ^ 2 * (aR ^ 2 / 4) = 12 * (a3 : ℝ) ^ 2 := by
          dsimp only [aR]; field_simp [hS.ne']; try ring
        have hdef : 432 * (SCALE : ℝ) ^ 2 * psiH3 aR =
            432 * (SCALE : ℝ) ^ 2 * (aR ^ 2 / 4) - 3 / 2 * (432 * (SCALE : ℝ) ^ 2 * qStar aR) := by
          unfold psiH3; ring
        linarith
      have hpb : (p : ℝ) ≤ 432 * (SCALE : ℝ) ^ 2 * psiH3 bR := by
        have hphR : 2 * (p : ℝ) ≤ 54 * (b2 : ℝ) ^ 2 - 3 * (qMH : ℝ) := by
          have hR : 2 * (p : ℝ) ≤ 54 * (b2 : ℝ) * (b2 : ℝ) - 3 * (qMH : ℝ) := by exact_mod_cast hph
          linarith
        have hid : 432 * (SCALE : ℝ) ^ 2 * (bR ^ 2 / 4) = 27 * (b2 : ℝ) ^ 2 := by
          dsimp only [bR]; field_simp [hS.ne']; try ring
        have hdef : 432 * (SCALE : ℝ) ^ 2 * psiH3 bR =
            432 * (SCALE : ℝ) ^ 2 * (bR ^ 2 / 4) - 3 / 2 * (432 * (SCALE : ℝ) ^ 2 * qStar bR) := by
          unfold psiH3; ring
        linarith
      have hmin : (p : ℝ) ≤ 432 * (SCALE : ℝ) ^ 2 * min (psiH3 aR) (psiH3 bR) := by
        rw [min_def]; split_ifs <;> assumption
      linarith [mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)]
    · have h2h : SCALE < 2 * hi := by
        have hlt : 1 / 2 < toR hi := hx12.trans_le hx1
        unfold toR at hlt; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS] at hlt
        have hltZ : 1 * SCALE < hi * 2 := by exact_mod_cast hlt
        linarith
      rw [if_pos h2h] at hp3
      simp only [decide_eq_true_eq] at hp3
      set a2 : Int := max (2 * lo) SCALE
      let aR : ℝ := (a2 : ℝ) / (2 * (SCALE : ℝ))
      have ha12 : 1 / 2 ≤ aR := by
        dsimp only [aR, a2]; rw [le_div_iff₀ (by positivity)]
        have : (SCALE : ℝ) ≤ ((max (2 * lo) SCALE : Int) : ℝ) := by exact_mod_cast le_max_right (2 * lo) SCALE
        linarith
      have ha_x : aR ≤ x := by
        dsimp only [aR, a2]
        rw [Int.cast_max]; push_cast; rcases max_cases (2 * (lo : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : (lo : ℝ) / (SCALE : ℝ) ≤ x := hx0; linarith [show (2 * (lo : ℝ)) / (2 * (SCALE : ℝ)) = (lo : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
        · rw [hm]; linarith [show (SCALE : ℝ) / (2 * (SCALE : ℝ)) = 1 / 2 by field_simp [hS.ne']]
      have hpsi_a : psiH3 aR = (-aR ^ 2 + 6 * aR - 3) / 8 := psiH3_eq_large ha12 (ha_x.trans hx_le1)
      have hpsi_x : psiH3 x = (-x ^ 2 + 6 * x - 3) / 8 := psiH3_eq_large hx12.le hx_le1
      have hmono : psiH3 aR ≤ psiH3 x := by
        rw [hpsi_a, hpsi_x]
        have hdiff : (-x ^ 2 + 6 * x - 3) / 8 - (-aR ^ 2 + 6 * aR - 3) / 8 =
            (x - aR) * (6 - (aR + x)) / 8 := by ring
        have hnn : 0 ≤ (x - aR) * (6 - (aR + x)) / 8 := by
          have : 0 ≤ x - aR := by linarith
          have : 0 ≤ 6 - (aR + x) := by linarith [ha_x.trans hx_le1]
          positivity
        linarith
      have hpR : 2 * (p : ℝ) ≤ 27 * (-(a2 : ℝ) ^ 2 + 12 * (a2 : ℝ) * (SCALE : ℝ) - 12 * (SCALE : ℝ) ^ 2) := by
        have hR : 2 * (p : ℝ) ≤ 27 * (-(a2 : ℝ) * (a2 : ℝ) + 12 * (a2 : ℝ) * (SCALE : ℝ) - 12 * (SCALE : ℝ) * (SCALE : ℝ)) := by exact_mod_cast hp3
        linarith
      have hid : 2 * (432 * (SCALE : ℝ) ^ 2 * ((-aR ^ 2 + 6 * aR - 3) / 8)) =
          27 * (-(a2 : ℝ) ^ 2 + 12 * (a2 : ℝ) * (SCALE : ℝ) - 12 * (SCALE : ℝ) ^ 2) := by
        dsimp only [aR]; field_simp [hS.ne']; try ring
      rw [hpsi_a] at hmono
      have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
      linarith

def f38IvValid (lo hi f2 qMidLo qMidHi tMidLo tMidHi : Int) : Bool :=
  -- f2 in units of 1 / (864 * SCALE^2) so 1/8 = 108/864, 3/8 = 324/864, 1/2 = 432/864
  0 ≤ lo && lo ≤ hi && hi ≤ SCALE &&
  (if 3 * lo < SCALE then
    let b3 := min (3 * hi) SCALE
    f2 ≤ -12 * b3 * b3
  else true) &&
  (if SCALE ≤ 3 * hi && 2 * lo ≤ SCALE then
    let a3 := max (3 * lo) SCALE
    let b2 := min (2 * hi) SCALE
    0 ≤ tMidLo && tMidLo ≤ SCALE && (2 * a3 - 2 * SCALE) * SCALE ≤ tMidLo * tMidLo &&
    16 * SCALE ^ 4 + 8 * SCALE * tMidLo ^ 3 + 3 * tMidLo ^ 4 ≤ qMidLo * SCALE ^ 2 &&
    f2 ≤ 36 * a3 * a3 - 3 * qMidLo &&
    0 ≤ tMidHi && tMidHi ≤ SCALE && (3 * b2 - 2 * SCALE) * SCALE ≤ tMidHi * tMidHi &&
    16 * SCALE ^ 4 + 8 * SCALE * tMidHi ^ 3 + 3 * tMidHi ^ 4 ≤ qMidHi * SCALE ^ 2 &&
    f2 ≤ 81 * b2 * b2 - 3 * qMidHi
  else true) &&
  (if SCALE < 2 * hi then
    let a2 := max (2 * lo) SCALE
    f2 ≤ 324 * (a2 * SCALE - SCALE * SCALE)
  else true)

lemma f38IvValid_sound {lo hi f2 qML qMH tML tMH : Int}
    (hv : f38IvValid lo hi f2 qML qMH tML tMH = true)
    {x : ℝ} (hx0 : toR lo ≤ x) (hx1 : x ≤ toR hi) :
    (f2 : ℝ) ≤ 864 * (SCALE : ℝ) ^ 2 * f38 x := by
  unfold f38IvValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hl0, _⟩, hhS⟩, hf1⟩, hf2⟩, hf3⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hx_nn : 0 ≤ x := (toR_mono hl0 |>.trans_eq' (by simp [toR])).trans hx0
  have hx_le1 : x ≤ 1 := hx1.trans ((toR_mono hhS).trans_eq (by unfold toR; field_simp [hS.ne']))
  rcases lt_or_ge x (1 / 3) with hx13 | hx13
  · have h3l : 3 * lo < SCALE := by
      have hlt : toR lo < 1 / 3 := hx0.trans_lt hx13
      unfold toR at hlt; rw [div_lt_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)] at hlt
      have hltZ : lo * 3 < 1 * SCALE := by exact_mod_cast hlt
      linarith
    rw [if_pos h3l] at hf1
    simp only [decide_eq_true_eq] at hf1
    set b3 : Int := min (3 * hi) SCALE
    have hxb : x ≤ (b3 : ℝ) / (3 * (SCALE : ℝ)) := by
      dsimp only [b3]; rw [Int.cast_min]; push_cast
      rcases min_cases (3 * (hi : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; have : x ≤ (hi : ℝ) / (SCALE : ℝ) := hx1; linarith [show (3 * (hi : ℝ)) / (3 * (SCALE : ℝ)) = (hi : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
      · rw [hm]; linarith [show (SCALE : ℝ) / (3 * (SCALE : ℝ)) = 1 / 3 by field_simp [hS.ne']]
    rw [f38_eq_small hx13.le]
    have hsq : x ^ 2 ≤ ((b3 : ℝ) / (3 * (SCALE : ℝ))) ^ 2 := by nlinarith
    have hfR : (f2 : ℝ) ≤ -12 * (b3 : ℝ) ^ 2 := by
      have hR : (f2 : ℝ) ≤ -12 * (b3 : ℝ) * (b3 : ℝ) := by exact_mod_cast hf1
      linarith
    have hid : 864 * (SCALE : ℝ) ^ 2 * -(((b3 : ℝ) / (3 * (SCALE : ℝ))) ^ 2 / 8) = -12 * (b3 : ℝ) ^ 2 := by
      field_simp [hS.ne']; ring
    linarith [mul_le_mul_of_nonneg_left (neg_le_neg (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 8)))
      (by positivity : 0 ≤ 864 * (SCALE : ℝ) ^ 2)]
  · rcases le_or_gt x (1 / 2) with hx12 | hx12
    · have hcond : SCALE ≤ 3 * hi ∧ 2 * lo ≤ SCALE := by
        have h1 : 1 / 3 ≤ toR hi := hx13.trans hx1
        have h2 : toR lo ≤ 1 / 2 := hx0.trans hx12
        unfold toR at h1 h2
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS] at h1
        rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)] at h2
        have h1Z : 1 * SCALE ≤ hi * 3 := by exact_mod_cast h1
        have h2Z : lo * 2 ≤ 1 * SCALE := by exact_mod_cast h2
        exact ⟨by linarith, by linarith⟩
      rw [if_pos hcond] at hf2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf2
      rcases hf2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨htl0, _⟩, htl2⟩, hql⟩, hpl⟩, hth0⟩, _⟩, hth2⟩, hqh⟩, hph⟩
      set a3 : Int := max (3 * lo) SCALE
      set b2 : Int := min (2 * hi) SCALE
      let aR : ℝ := (a3 : ℝ) / (3 * (SCALE : ℝ))
      let bR : ℝ := (b2 : ℝ) / (2 * (SCALE : ℝ))
      have ha_13 : 1 / 3 ≤ aR := by
        dsimp only [aR, a3]; rw [le_div_iff₀ (by positivity)]
        have : (SCALE : ℝ) ≤ ((max (3 * lo) SCALE : Int) : ℝ) := by exact_mod_cast le_max_right (3 * lo) SCALE
        linarith
      have hb_12 : bR ≤ 1 / 2 := by
        dsimp only [bR, b2]; rw [div_le_iff₀ (by positivity)]
        have : ((min (2 * hi) SCALE : Int) : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast min_le_right (2 * hi) SCALE
        linarith
      have ha_x : aR ≤ x := by
        dsimp only [aR, a3]; rw [Int.cast_max]; push_cast
        rcases max_cases (3 * (lo : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : (lo : ℝ) / (SCALE : ℝ) ≤ x := hx0; linarith [show (3 * (lo : ℝ)) / (3 * (SCALE : ℝ)) = (lo : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
        · rw [hm]; linarith [show (SCALE : ℝ) / (3 * (SCALE : ℝ)) = 1 / 3 by field_simp [hS.ne']]
      have hx_b : x ≤ bR := by
        dsimp only [bR, b2]; rw [Int.cast_min]; push_cast
        rcases min_cases (2 * (hi : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : x ≤ (hi : ℝ) / (SCALE : ℝ) := hx1; linarith [show (2 * (hi : ℝ)) / (2 * (SCALE : ℝ)) = (hi : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
        · rw [hm]; linarith [show (SCALE : ℝ) / (2 * (SCALE : ℝ)) = 1 / 2 by field_simp [hS.ne']]
      have ha_12 : aR ≤ 1 / 2 := ha_x.trans hx12
      have hb_13 : 1 / 3 ≤ bR := hx13.trans hx_b
      have hmid := f38_iv_mid_ge ha_13 hb_12 ha_x hx_b
      have hq_a : 432 * (SCALE : ℝ) ^ 2 * qStar aR ≤ (qML : ℝ) := by
        have ht_nn : 0 ≤ toR tML := toR_mono htl0 |>.trans_eq' (by simp [toR])
        have ht2R : 6 * aR - 2 ≤ (toR tML) ^ 2 := by
          have hc : (2 * (a3 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tML : ℝ) ^ 2 := by
            have hR : (2 * (a3 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tML : ℝ) * (tML : ℝ) := by exact_mod_cast htl2
            linarith
          dsimp only [aR]; unfold toR
          rw [show 6 * ((a3 : ℝ) / (3 * (SCALE : ℝ))) - 2 = ((2 * (a3 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
            field_simp [hS.ne']; try ring, div_pow]
          exact div_le_div_of_nonneg_right hc (by positivity)
        have hqr := qStar_le_of_t_hi ha_13 ha_12 ht_nn ht2R
        have hpoly : 16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tML : ℝ) ^ 3 + 3 * (tML : ℝ) ^ 4 ≤
            (qML : ℝ) * (SCALE : ℝ) ^ 2 := by exact_mod_cast hql
        have hid : 432 * (SCALE : ℝ) ^ 2 * ((16 + 8 * (toR tML) ^ 3 + 3 * (toR tML) ^ 4) / 432) =
            (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tML : ℝ) ^ 3 + 3 * (tML : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 := by
          unfold toR; field_simp [hS.ne']
        have h1 := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
        have h2 : (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tML : ℝ) ^ 3 + 3 * (tML : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 ≤ (qML : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr hpoly
        linarith
      have hq_b : 432 * (SCALE : ℝ) ^ 2 * qStar bR ≤ (qMH : ℝ) := by
        have ht_nn : 0 ≤ toR tMH := toR_mono hth0 |>.trans_eq' (by simp [toR])
        have ht2R : 6 * bR - 2 ≤ (toR tMH) ^ 2 := by
          have hc : (3 * (b2 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tMH : ℝ) ^ 2 := by
            have hR : (3 * (b2 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (tMH : ℝ) * (tMH : ℝ) := by exact_mod_cast hth2
            linarith
          dsimp only [bR]; unfold toR
          rw [show 6 * ((b2 : ℝ) / (2 * (SCALE : ℝ))) - 2 = ((3 * (b2 : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
            field_simp [hS.ne']; try ring, div_pow]
          exact div_le_div_of_nonneg_right hc (by positivity)
        have hqr := qStar_le_of_t_hi hb_13 hb_12 ht_nn ht2R
        have hpoly : 16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tMH : ℝ) ^ 3 + 3 * (tMH : ℝ) ^ 4 ≤
            (qMH : ℝ) * (SCALE : ℝ) ^ 2 := by exact_mod_cast hqh
        have hid : 432 * (SCALE : ℝ) ^ 2 * ((16 + 8 * (toR tMH) ^ 3 + 3 * (toR tMH) ^ 4) / 432) =
            (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tMH : ℝ) ^ 3 + 3 * (tMH : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 := by
          unfold toR; field_simp [hS.ne']
        have h1 := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
        have h2 : (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (tMH : ℝ) ^ 3 + 3 * (tMH : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 ≤ (qMH : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr hpoly
        linarith
      have hfa : (f2 : ℝ) ≤ 864 * (SCALE : ℝ) ^ 2 * f38 aR := by
        have hplR : (f2 : ℝ) ≤ 36 * (a3 : ℝ) ^ 2 - 3 * (qML : ℝ) := by
          have hR : (f2 : ℝ) ≤ 36 * (a3 : ℝ) * (a3 : ℝ) - 3 * (qML : ℝ) := by exact_mod_cast hpl
          linarith
        have hid : 864 * (SCALE : ℝ) ^ 2 * (3 / 8 * aR ^ 2) = 36 * (a3 : ℝ) ^ 2 := by
          dsimp only [aR]; field_simp [hS.ne']; try ring
        have hdef : 864 * (SCALE : ℝ) ^ 2 * f38 aR =
            864 * (SCALE : ℝ) ^ 2 * (3 / 8 * aR ^ 2) - 3 * (432 * (SCALE : ℝ) ^ 2 * qStar aR) := by
          unfold f38; ring
        linarith
      have hfb : (f2 : ℝ) ≤ 864 * (SCALE : ℝ) ^ 2 * f38 bR := by
        have hphR : (f2 : ℝ) ≤ 81 * (b2 : ℝ) ^ 2 - 3 * (qMH : ℝ) := by
          have hR : (f2 : ℝ) ≤ 81 * (b2 : ℝ) * (b2 : ℝ) - 3 * (qMH : ℝ) := by exact_mod_cast hph
          linarith
        have hid : 864 * (SCALE : ℝ) ^ 2 * (3 / 8 * bR ^ 2) = 81 * (b2 : ℝ) ^ 2 := by
          dsimp only [bR]; field_simp [hS.ne']; try ring
        have hdef : 864 * (SCALE : ℝ) ^ 2 * f38 bR =
            864 * (SCALE : ℝ) ^ 2 * (3 / 8 * bR ^ 2) - 3 * (432 * (SCALE : ℝ) ^ 2 * qStar bR) := by
          unfold f38; ring
        linarith
      have hmin : (f2 : ℝ) ≤ 864 * (SCALE : ℝ) ^ 2 * min (f38 aR) (f38 bR) := by
        rw [min_def]; split_ifs <;> assumption
      linarith [mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 864 * (SCALE : ℝ) ^ 2)]
    · have h2h : SCALE < 2 * hi := by
        have hlt : 1 / 2 < toR hi := hx12.trans_le hx1
        unfold toR at hlt; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS] at hlt
        have hltZ : 1 * SCALE < hi * 2 := by exact_mod_cast hlt
        linarith
      rw [if_pos h2h] at hf3
      simp only [decide_eq_true_eq] at hf3
      set a2 : Int := max (2 * lo) SCALE
      let aR : ℝ := (a2 : ℝ) / (2 * (SCALE : ℝ))
      have ha12 : 1 / 2 ≤ aR := by
        dsimp only [aR, a2]; rw [le_div_iff₀ (by positivity)]
        have : (SCALE : ℝ) ≤ ((max (2 * lo) SCALE : Int) : ℝ) := by exact_mod_cast le_max_right (2 * lo) SCALE
        linarith
      have ha_x : aR ≤ x := by
        dsimp only [aR, a2]; rw [Int.cast_max]; push_cast
        rcases max_cases (2 * (lo : ℝ)) (SCALE : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : (lo : ℝ) / (SCALE : ℝ) ≤ x := hx0; linarith [show (2 * (lo : ℝ)) / (2 * (SCALE : ℝ)) = (lo : ℝ) / (SCALE : ℝ) by field_simp [hS.ne']]
        · rw [hm]; linarith [show (SCALE : ℝ) / (2 * (SCALE : ℝ)) = 1 / 2 by field_simp [hS.ne']]
      rw [f38_eq_large hx12.le hx_le1]
      have hmono : 3 / 8 * (2 * aR - 1) ≤ 3 / 8 * (2 * x - 1) := by linarith
      have hfR : (f2 : ℝ) ≤ 324 * ((a2 : ℝ) * (SCALE : ℝ) - (SCALE : ℝ) ^ 2) := by
        have hR : (f2 : ℝ) ≤ 324 * ((a2 : ℝ) * (SCALE : ℝ) - (SCALE : ℝ) * (SCALE : ℝ)) := by exact_mod_cast hf3
        linarith
      have hid : 864 * (SCALE : ℝ) ^ 2 * (3 / 8 * (2 * aR - 1)) =
          324 * ((a2 : ℝ) * (SCALE : ℝ) - (SCALE : ℝ) ^ 2) := by
        dsimp only [aR]; field_simp [hS.ne']; try ring
      linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 864 * (SCALE : ℝ) ^ 2)]


/-! ### `phiPlus`, `sMinSq`, and `L_cs` / `L_x` Helpers -/

def phiPlus (x : ℝ) : ℝ := x ^ 2 / 2 - 3 / 2 * qStar x

lemma phiPlus_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    phiPlus x ≤ phiPlus y := by
  have h13 : ∀ u : ℝ, u ≤ 1 / 3 → phiPlus u = 0 := fun u hu => by
    unfold phiPlus qStar; rw [if_pos hu]; ring
  have hmid : ∀ u : ℝ, 1 / 3 ≤ u → u ≤ 1 / 2 →
      phiPlus u = (Real.sqrt (6 * u - 2)) ^ 2 * (4 - Real.sqrt (6 * u - 2)) ^ 2 / 288 := by
    intro u hu1 hu2
    by_cases he : u = 1 / 3
    · subst he; unfold phiPlus qStar; rw [if_pos (le_refl _)]; norm_num
    · unfold phiPlus qStar
      rw [if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm he)]), if_pos hu2]
      set t := Real.sqrt (6 * u - 2)
      have ht2 : t ^ 2 = 6 * u - 2 := Real.sq_sqrt (by linarith)
      have hu : u = (t ^ 2 + 2) / 6 := by linarith
      rw [hu]; ring
  have hlg : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 → phiPlus u = (u ^ 2 + 6 * u - 3) / 8 := fun u hu1 _ => by
    by_cases he : u = 1 / 2
    · subst he; unfold phiPlus qStar
      rw [if_neg (by norm_num), if_pos (le_refl _)]
      have : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
      rw [this]; norm_num
    · unfold phiPlus qStar
      rw [if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm he)]),
          if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm he)])]
      ring
  have hmid_nn : ∀ u : ℝ, 1 / 3 ≤ u → u ≤ 1 / 2 → 0 ≤ phiPlus u := fun u hu1 hu2 => by
    rw [hmid u hu1 hu2]; positivity
  have hlg_ge : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 → phiPlus (1 / 2) ≤ phiPlus u := fun u hu1 hu2 => by
    rw [hlg (1 / 2) (le_refl _) (by norm_num), hlg u hu1 hu2]
    have : (u ^ 2 + 6 * u - 3) / 8 - ((1 / 2) ^ 2 + 6 * (1 / 2) - 3) / 8 =
        (u - 1 / 2) * (u + 13 / 2) / 8 := by ring
    have : 0 ≤ (u - 1 / 2) * (u + 13 / 2) / 8 := by nlinarith
    linarith
  rcases le_or_gt y (1 / 3) with hy13 | hy13
  · rw [h13 x (hxy.trans hy13), h13 y hy13]
  · rcases le_or_gt x (1 / 3) with hx13 | hx13
    · rw [h13 x hx13]
      rcases le_or_gt y (1 / 2) with hy12 | hy12
      · exact hmid_nn y hy13.le hy12
      · exact (hmid_nn (1 / 2) (by norm_num) (le_refl _)).trans (hlg_ge y hy12.le hy1)
    · rcases le_or_gt y (1 / 2) with hy12 | hy12
      · rw [hmid x hx13.le (hxy.trans hy12), hmid y hy13.le hy12]
        set tx := Real.sqrt (6 * x - 2)
        set ty := Real.sqrt (6 * y - 2)
        have htx0 : 0 ≤ tx := Real.sqrt_nonneg _
        have hty0 : 0 ≤ ty := Real.sqrt_nonneg _
        have htxy : tx ≤ ty := Real.sqrt_le_sqrt (by linarith)
        have hty2 : ty ^ 2 = 6 * y - 2 := Real.sq_sqrt (by linarith)
        have hty1 : ty ≤ 1 := by nlinarith
        have hfac : tx * (4 - tx) ≤ ty * (4 - ty) := by
          have : ty * (4 - ty) - tx * (4 - tx) = (ty - tx) * (4 - tx - ty) := by ring
          nlinarith
        have hnn : 0 ≤ tx * (4 - tx) := by nlinarith
        have hsq := mul_self_le_mul_self hnn hfac
        linarith
      · rcases le_or_gt x (1 / 2) with hx12 | hx12
        · have hx_le_half : phiPlus x ≤ phiPlus (1 / 2) := by
            rw [hmid x hx13.le hx12, hmid (1 / 2) (by norm_num) (le_refl _)]
            set tx := Real.sqrt (6 * x - 2)
            have htx0 : 0 ≤ tx := Real.sqrt_nonneg _
            have htx2 : tx ^ 2 = 6 * x - 2 := Real.sq_sqrt (by linarith)
            have htx1 : tx ≤ 1 := by nlinarith
            have : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
            rw [this]
            have hfac : tx * (4 - tx) ≤ 1 * (4 - 1) := by nlinarith
            have hsq := mul_self_le_mul_self (by nlinarith) hfac
            linarith
          exact hx_le_half.trans (hlg_ge y hy12.le hy1)
        · rw [hlg x hx12.le (hxy.trans hy1), hlg y hy12.le hy1]
          have : (y ^ 2 + 6 * y - 3) / 8 - (x ^ 2 + 6 * x - 3) / 8 =
              (y - x) * (y + x + 6) / 8 := by ring
          nlinarith

def phiPlusPtValid (lo p q t : Int) : Bool :=
  0 ≤ lo && lo ≤ SCALE &&
  if 3 * lo ≤ SCALE then p ≤ 0
  else if 2 * lo ≤ SCALE then
    0 ≤ t && t ≤ SCALE && (6 * lo - 2 * SCALE) * SCALE ≤ t * t &&
    16 * SCALE ^ 4 + 8 * SCALE * t ^ 3 + 3 * t ^ 4 ≤ q * SCALE ^ 2 &&
    2 * p ≤ 432 * lo * lo - 3 * q
  else p ≤ 54 * (lo * lo + 6 * lo * SCALE - 3 * SCALE * SCALE)

lemma phiPlusPtValid_sound {lo p q t : Int} (hv : phiPlusPtValid lo p q t = true)
    {x : ℝ} (hx0 : toR lo ≤ x) (hx1 : x ≤ 1) :
    (p : ℝ) ≤ 432 * (SCALE : ℝ) ^ 2 * phiPlus x := by
  unfold phiPlusPtValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨hl0, hlS⟩, hbr⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hlo0 : 0 ≤ toR lo := toR_mono hl0 |>.trans_eq' (by simp [toR])
  have hlo1 : toR lo ≤ 1 := (toR_mono hlS).trans_eq (by unfold toR; field_simp [hS.ne'])
  have hmono := phiPlus_mono hlo0 hx0 hx1
  suffices h : (p : ℝ) ≤ 432 * (SCALE : ℝ) ^ 2 * phiPlus (toR lo) by
    linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)]
  split_ifs at hbr with h3 h2
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
  · have hl13 : toR lo ≤ 1 / 3 := by
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)]
      have hR : 3 * (lo : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h3
      linarith
    have hp0 : (p : ℝ) ≤ 0 := by exact_mod_cast hbr
    have hphi : phiPlus (toR lo) = 0 := by unfold phiPlus qStar; rw [if_pos hl13]; ring
    rw [hphi]; linarith
  · rcases hbr with ⟨⟨⟨⟨ht0, _⟩, ht2⟩, hqp⟩, hpp⟩
    have hl12 : toR lo ≤ 1 / 2 := by
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)]
      have hR : 2 * (lo : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h2
      linarith
    have hl13 : 1 / 3 ≤ toR lo := by
      have hlt : SCALE < 3 * lo := Int.not_le.mp h3
      unfold toR; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS]
      have hR : (SCALE : ℝ) ≤ 3 * (lo : ℝ) := by exact_mod_cast hlt.le
      linarith
    have ht0R : 0 ≤ toR t := toR_mono ht0 |>.trans_eq' (by simp [toR])
    have ht2R : 6 * toR lo - 2 ≤ (toR t) ^ 2 := by
      have hc : ((6 * lo - 2 * SCALE) * SCALE : ℝ) ≤ (t : ℝ) ^ 2 := by
        have hR : (6 * (lo : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (t : ℝ) * (t : ℝ) := by exact_mod_cast ht2
        linarith
      unfold toR
      rw [show 6 * ((lo : ℝ) / (SCALE : ℝ)) - 2 = ((6 * (lo : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
        field_simp [hS.ne']; try ring, div_pow]
      exact div_le_div_of_nonneg_right hc (by positivity)
    have hqr := qStar_le_of_t_hi hl13 hl12 ht0R ht2R
    have hpoly : 16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (t : ℝ) ^ 3 + 3 * (t : ℝ) ^ 4 ≤
        (q : ℝ) * (SCALE : ℝ) ^ 2 := by exact_mod_cast hqp
    have hid : 432 * (SCALE : ℝ) ^ 2 * ((16 + 8 * (toR t) ^ 3 + 3 * (toR t) ^ 4) / 432) =
        (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (t : ℝ) ^ 3 + 3 * (t : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 := by
      unfold toR; field_simp [hS.ne']
    have hq_bd : 432 * (SCALE : ℝ) ^ 2 * qStar (toR lo) ≤ (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
      have h2 : (16 * (SCALE : ℝ) ^ 4 + 8 * (SCALE : ℝ) * (t : ℝ) ^ 3 + 3 * (t : ℝ) ^ 4) / (SCALE : ℝ) ^ 2 ≤ (q : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hpoly
      linarith
    have hpR : 2 * (p : ℝ) ≤ 432 * (lo : ℝ) ^ 2 - 3 * (q : ℝ) := by
      have hR : 2 * (p : ℝ) ≤ 432 * (lo : ℝ) * (lo : ℝ) - 3 * (q : ℝ) := by exact_mod_cast hpp
      linarith
    have hphi_eq : 432 * (SCALE : ℝ) ^ 2 * phiPlus (toR lo) =
        216 * (lo : ℝ) ^ 2 - 3 / 2 * (432 * (SCALE : ℝ) ^ 2 * qStar (toR lo)) := by
      unfold phiPlus toR; field_simp [hS.ne']; try ring
    linarith
  · have hl12 : 1 / 2 < toR lo := by
      have hlt : SCALE < 2 * lo := Int.not_le.mp h2
      unfold toR; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS]
      have hR : (SCALE : ℝ) < 2 * (lo : ℝ) := by exact_mod_cast hlt
      linarith
    have hphi : phiPlus (toR lo) = ((toR lo) ^ 2 + 6 * toR lo - 3) / 8 := by
      unfold phiPlus qStar; rw [if_neg (by linarith), if_neg (by linarith)]; ring
    have hpR : (p : ℝ) ≤ 54 * ((lo : ℝ) ^ 2 + 6 * (lo : ℝ) * (SCALE : ℝ) - 3 * (SCALE : ℝ) ^ 2) := by
      have hR : (p : ℝ) ≤ 54 * ((lo : ℝ) * (lo : ℝ) + 6 * (lo : ℝ) * (SCALE : ℝ) - 3 * (SCALE : ℝ) * (SCALE : ℝ)) := by exact_mod_cast hbr
      linarith
    have hid : 432 * (SCALE : ℝ) ^ 2 * (((toR lo) ^ 2 + 6 * toR lo - 3) / 8) =
        54 * ((lo : ℝ) ^ 2 + 6 * (lo : ℝ) * (SCALE : ℝ) - 3 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; ring
    rw [hphi, hid]; exact hpR

def sMinSq (x : ℝ) : ℝ := x ^ 2 - 2 * qStar x

lemma sMinSq_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    sMinSq x ≤ sMinSq y := by
  have hs : ∀ u : ℝ, u ≤ 1 / 3 → sMinSq u = u ^ 2 / 3 := fun u hu => by
    unfold sMinSq qStar; rw [if_pos hu]; ring
  have hmid : ∀ u : ℝ, 1 / 3 ≤ u → u ≤ 1 / 2 →
      let t := Real.sqrt (6 * u - 2)
      sMinSq u = (3 * t ^ 4 - 8 * t ^ 3 + 24 * t ^ 2 + 8) / 216 := by
    intro u hu1 hu2
    by_cases he : u = 1 / 3
    · subst he; unfold sMinSq qStar; rw [if_pos (le_refl _)]; norm_num
    · unfold sMinSq qStar
      rw [if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm he)]), if_pos hu2]
      set t := Real.sqrt (6 * u - 2)
      have ht2 : t ^ 2 = 6 * u - 2 := Real.sq_sqrt (by linarith)
      have hu : u = (t ^ 2 + 2) / 6 := by linarith
      rw [hu]; ring
  have hlg : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 → sMinSq u = (u ^ 2 + 2 * u - 1) / 2 := fun u hu1 _ => by
    by_cases he : u = 1 / 2
    · subst he; unfold sMinSq qStar
      rw [if_neg (by norm_num), if_pos (le_refl _)]
      have : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
      rw [this]; norm_num
    · unfold sMinSq qStar
      rw [if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm he)]),
          if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm he)])]
      ring
  have hmid_mono : ∀ u v : ℝ, 1 / 3 ≤ u → u ≤ v → v ≤ 1 / 2 → sMinSq u ≤ sMinSq v := by
    intro u v hu1 huv hv2
    rw [hmid u hu1 (huv.trans hv2), hmid v (hu1.trans huv) hv2]
    set t1 := Real.sqrt (6 * u - 2)
    set t2 := Real.sqrt (6 * v - 2)
    have ht10 : 0 ≤ t1 := Real.sqrt_nonneg _
    have ht20 : 0 ≤ t2 := Real.sqrt_nonneg _
    have ht12 : t1 ≤ t2 := Real.sqrt_le_sqrt (by linarith)
    have ht2_sq : t2 ^ 2 = 6 * v - 2 := Real.sq_sqrt (by linarith)
    have ht2_le1 : t2 ≤ 1 := by nlinarith
    have ht1_le1 : t1 ≤ 1 := ht12.trans ht2_le1
    have hdiff : (3 * t2 ^ 4 - 8 * t2 ^ 3 + 24 * t2 ^ 2 + 8) -
        (3 * t1 ^ 4 - 8 * t1 ^ 3 + 24 * t1 ^ 2 + 8) =
        (t2 - t1) * (3 * (t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3) +
          8 * (3 * t2 - t2 ^ 2 + 3 * t1 - t1 ^ 2 - t2 * t1)) := by ring
    have h01 : 0 ≤ t2 - t1 := by linarith
    have h02 : 0 ≤ 3 * t2 - t2 ^ 2 + 3 * t1 - t1 ^ 2 - t2 * t1 := by nlinarith
    have h03 : 0 ≤ t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3 := by positivity
    linarith [mul_nonneg h01 (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h03) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h02))]
  have hlg_mono : ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → v ≤ 1 → sMinSq u ≤ sMinSq v := by
    intro u v hu1 huv hv1
    rw [hlg u hu1 (huv.trans hv1), hlg v (hu1.trans huv) hv1]
    have : (v ^ 2 + 2 * v - 1) / 2 - (u ^ 2 + 2 * u - 1) / 2 = (v - u) * (v + u + 2) / 2 := by ring
    nlinarith
  rcases le_or_gt y (1 / 3) with hy13 | hy13
  · rw [hs x (hxy.trans hy13), hs y hy13]; nlinarith
  · rcases le_or_gt x (1 / 3) with hx13 | hx13
    · have hx_le : sMinSq x ≤ sMinSq (1 / 3) := by
        rw [hs x hx13, hs (1 / 3) (le_refl _)]; nlinarith
      rcases le_or_gt y (1 / 2) with hy12 | hy12
      · exact hx_le.trans (hmid_mono (1 / 3) y (le_refl _) hy13.le hy12)
      · exact hx_le.trans ((hmid_mono (1 / 3) (1 / 2) (le_refl _) (by norm_num) (le_refl _)).trans
          (hlg_mono (1 / 2) y (le_refl _) hy12.le hy1))
    · rcases le_or_gt y (1 / 2) with hy12 | hy12
      · exact hmid_mono x y hx13.le hxy hy12
      · rcases le_or_gt x (1 / 2) with hx12 | hx12
        · exact (hmid_mono x (1 / 2) hx13.le hx12 (le_refl _)).trans
            (hlg_mono (1 / 2) y (le_refl _) hy12.le hy1)
        · exact hlg_mono x y hx12.le hxy hy1

def sMinLoValid (rLo xLo q t : Int) : Bool :=
  0 ≤ rLo && rLo ≤ SCALE && 0 ≤ xLo &&
  qStarIvValid rLo rLo q t &&
  432 * xLo * xLo ≤ 432 * rLo * rLo - 2 * q

lemma sMinLoValid_sound {rLo xLo q t : Int} (hv : sMinLoValid rLo xLo q t = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (i : Fin 3)
    (hr : toR rLo ≤ walshZ A i i) :
    toR xLo ≤ rowSqNorm4 (walshY A) i := by
  unfold sMinLoValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hl0, hlS⟩, hx0⟩, hq⟩, hsq⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hr0 : 0 ≤ toR rLo := toR_mono hl0 |>.trans_eq' (by simp [toR])
  have hZ1 : walshZ A i i ≤ 1 := by
    have := walshZ_quad_bounds hA (fun k => if k = i then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.2
  have hm := sMinSq_mono hr0 hr hZ1
  have hqR := qStarIvValid_sound hq (le_refl (toR rLo)) (le_refl (toR rLo))
  have hrow := rowSqNorm4_ge_s_min hA i
  have hsqR : 432 * (xLo : ℝ) ^ 2 ≤ 432 * (rLo : ℝ) ^ 2 - 2 * (q : ℝ) := by
    have hR : 432 * (xLo : ℝ) * (xLo : ℝ) ≤ 432 * (rLo : ℝ) * (rLo : ℝ) - 2 * (q : ℝ) := by exact_mod_cast hsq
    linarith
  have hx_sq : (toR xLo) ^ 2 ≤ sMinSq (toR rLo) := by
    unfold sMinSq
    have hqR' : 432 * (SCALE : ℝ) ^ 2 * qStar (toR rLo) ≤ (q : ℝ) := hqR
    have hid1 : 432 * (SCALE : ℝ) ^ 2 * (toR xLo) ^ 2 = 432 * (xLo : ℝ) ^ 2 := by
      unfold toR; field_simp [hS.ne']
    have hid2 : 432 * (SCALE : ℝ) ^ 2 * ((toR rLo) ^ 2 - 2 * qStar (toR rLo)) =
        432 * (rLo : ℝ) ^ 2 - 2 * (432 * (SCALE : ℝ) ^ 2 * qStar (toR rLo)) := by
      unfold toR; field_simp [hS.ne']; try ring
    have hc : (0 : ℝ) < 432 * (SCALE : ℝ) ^ 2 := by positivity
    exact (mul_le_mul_iff_of_pos_left hc).mp (by linarith [hid1, hid2, hqR', hsqR])
  have hrow' : sMinSq (walshZ A i i) ≤ rowSqNorm4 (walshY A) i ^ 2 := hrow
  have hnn : 0 ≤ toR xLo := toR_mono hx0 |>.trans_eq' (by simp [toR])
  have hr_nn : 0 ≤ rowSqNorm4 (walshY A) i := rowSqNorm4_nonneg _ _
  have hx_le : toR xLo ^ 2 ≤ rowSqNorm4 (walshY A) i ^ 2 := hx_sq.trans (hm.trans hrow')
  nlinarith [hx_le]

/-! ### `g3` Concavity & `GQuadWit` Minorant Soundness -/

private lemma rpow32_convex {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Real.sqrt (((1 - l) * a ^ 2 + l * b ^ 2) ^ 3) ≤ (1 - l) * a ^ 3 + l * b ^ 3 := by
  have hid : ((1 - l) * a ^ 3 + l * b ^ 3) ^ 2 - ((1 - l) * a ^ 2 + l * b ^ 2) ^ 3 =
      l * (1 - l) * (a - b) ^ 2 * ((1 - l) * a ^ 3 * (a + 2 * b) + l * b ^ 3 * (b + 2 * a)) := by
    ring
  have hnn_rhs : 0 ≤ l * (1 - l) * (a - b) ^ 2 *
      ((1 - l) * a ^ 3 * (a + 2 * b) + l * b ^ 3 * (b + 2 * a)) := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  have hle : ((1 - l) * a ^ 2 + l * b ^ 2) ^ 3 ≤ ((1 - l) * a ^ 3 + l * b ^ 3) ^ 2 := by linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hle⟩

lemma g3_concave_small {u v α : ℝ} (hu1 : 1 / 4 ≤ u) (hv2 : v ≤ 1 / 3) (huv : u ≤ v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * g3 u + α * g3 v ≤ g3 ((1 - α) * u + α * v) := by
  set w := (1 - α) * u + α * v
  have hw1 : 1 / 4 ≤ w := by nlinarith
  have hw2 : w ≤ 1 / 3 := by nlinarith
  have hg : ∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 3 →
      g3 r = (3 * (12 * r - 3) - 2 * Real.sqrt (12 * r - 3) ^ 3 - (12 * r - 3) ^ 2) / 144 := by
    intro r hr1 hr2
    by_cases h14 : r = 1 / 4
    · subst h14; unfold g3; rw [if_pos (le_refl _)]; norm_num
    · unfold g3
      rw [if_neg (by linarith [lt_of_le_of_ne hr1 (Ne.symm h14)]), if_pos hr2]
      set t := Real.sqrt (12 * r - 3)
      dsimp only
      have ht2 : t ^ 2 = 12 * r - 3 := Real.sq_sqrt (by linarith)
      have hid : t ^ 2 * (1 - t) * (3 + t) = 3 * t ^ 2 - 2 * t ^ 3 - (t ^ 2) ^ 2 := by ring
      rw [hid, ht2]
  rw [hg u hu1 (huv.trans hv2), hg v (hu1.trans huv) hv2, hg w hw1 hw2]
  have ha0 : 0 ≤ Real.sqrt (12 * u - 3) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (12 * v - 3) := Real.sqrt_nonneg _
  have ha2 : (Real.sqrt (12 * u - 3)) ^ 2 = 12 * u - 3 := Real.sq_sqrt (by linarith)
  have hb2 : (Real.sqrt (12 * v - 3)) ^ 2 = 12 * v - 3 := Real.sq_sqrt (by linarith)
  have hrp := rpow32_convex ha0 hb0 hα0 hα1
  rw [ha2, hb2] at hrp
  have h12 : (1 - α) * (12 * u - 3) + α * (12 * v - 3) = 12 * w - 3 := by dsimp only [w]; ring
  rw [h12] at hrp
  have hquad : (12 * w - 3) ^ 2 ≤ (1 - α) * (12 * u - 3) ^ 2 + α * (12 * v - 3) ^ 2 := by
    have : (1 - α) * (12 * u - 3) ^ 2 + α * (12 * v - 3) ^ 2 -
        ((1 - α) * (12 * u - 3) + α * (12 * v - 3)) ^ 2 = α * (1 - α) * (12 * u - 12 * v) ^ 2 := by ring
    have hnn : 0 ≤ α * (1 - α) * (12 * u - 12 * v) ^ 2 := by
      have h1a : 0 ≤ 1 - α := by linarith
      positivity
    rw [← h12]; linarith
  have hw2' : Real.sqrt (12 * w - 3) ^ 2 = 12 * w - 3 := Real.sq_sqrt (by linarith)
  have hsq_w : Real.sqrt ((12 * w - 3) ^ 3) = (Real.sqrt (12 * w - 3)) ^ 3 := by
    rw [show (12 * w - 3) ^ 3 = (12 * w - 3) ^ 2 * (12 * w - 3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    calc (12 * w - 3) * Real.sqrt (12 * w - 3)
      _ = Real.sqrt (12 * w - 3) ^ 2 * Real.sqrt (12 * w - 3) := by rw [hw2']
      _ = Real.sqrt (12 * w - 3) ^ 3 := by ring
  rw [hsq_w] at hrp
  linarith [hrp, hquad]

lemma g3_concave_mid {u v α : ℝ} (hu1 : 1 / 3 ≤ u) (hv2 : v ≤ 1 / 2) (huv : u ≤ v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * g3 u + α * g3 v ≤ g3 ((1 - α) * u + α * v) := by
  set w := (1 - α) * u + α * v
  have hw1 : 1 / 3 ≤ w := by nlinarith
  have hw2 : w ≤ 1 / 2 := by nlinarith
  have hg : ∀ r : ℝ, 1 / 3 ≤ r → r ≤ 1 / 2 →
      g3 r = (2 * (6 * r - 2) - Real.sqrt (6 * r - 2) ^ 3 - (6 * r - 2) ^ 2) / 36 := by
    intro r hr1 hr2
    by_cases h13 : r = 1 / 3
    · subst h13; unfold g3; rw [if_neg (by norm_num), if_pos (le_refl _)]; norm_num
    · unfold g3
      rw [if_neg (by linarith), if_neg (by linarith [lt_of_le_of_ne hr1 (Ne.symm h13)]), if_pos hr2]
      set t := Real.sqrt (6 * r - 2)
      dsimp only
      have ht2 : t ^ 2 = 6 * r - 2 := Real.sq_sqrt (by linarith)
      have hid : t ^ 2 * (1 - t) * (2 + t) = 2 * t ^ 2 - t ^ 3 - (t ^ 2) ^ 2 := by ring
      rw [hid, ht2]
  rw [hg u hu1 (huv.trans hv2), hg v (hu1.trans huv) hv2, hg w hw1 hw2]
  have ha0 : 0 ≤ Real.sqrt (6 * u - 2) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (6 * v - 2) := Real.sqrt_nonneg _
  have ha2 : (Real.sqrt (6 * u - 2)) ^ 2 = 6 * u - 2 := Real.sq_sqrt (by linarith)
  have hb2 : (Real.sqrt (6 * v - 2)) ^ 2 = 6 * v - 2 := Real.sq_sqrt (by linarith)
  have hrp := rpow32_convex ha0 hb0 hα0 hα1
  rw [ha2, hb2] at hrp
  have h6 : (1 - α) * (6 * u - 2) + α * (6 * v - 2) = 6 * w - 2 := by dsimp only [w]; ring
  rw [h6] at hrp
  have hquad : (6 * w - 2) ^ 2 ≤ (1 - α) * (6 * u - 2) ^ 2 + α * (6 * v - 2) ^ 2 := by
    have : (1 - α) * (6 * u - 2) ^ 2 + α * (6 * v - 2) ^ 2 -
        ((1 - α) * (6 * u - 2) + α * (6 * v - 2)) ^ 2 = α * (1 - α) * (6 * u - 6 * v) ^ 2 := by ring
    have hnn : 0 ≤ α * (1 - α) * (6 * u - 6 * v) ^ 2 := by
      have h1a : 0 ≤ 1 - α := by linarith
      positivity
    rw [← h6]; linarith
  have hw2' : Real.sqrt (6 * w - 2) ^ 2 = 6 * w - 2 := Real.sq_sqrt (by linarith)
  have hsq_w : Real.sqrt ((6 * w - 2) ^ 3) = (Real.sqrt (6 * w - 2)) ^ 3 := by
    rw [show (6 * w - 2) ^ 3 = (6 * w - 2) ^ 2 * (6 * w - 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    calc (6 * w - 2) * Real.sqrt (6 * w - 2)
      _ = Real.sqrt (6 * w - 2) ^ 2 * Real.sqrt (6 * w - 2) := by rw [hw2']
      _ = Real.sqrt (6 * w - 2) ^ 3 := by ring
  rw [hsq_w] at hrp
  linarith [hrp, hquad]

lemma g3_concave_large {u v α : ℝ} (hu1 : 1 / 2 ≤ u) (hv2 : v ≤ 1) (huv : u ≤ v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * g3 u + α * g3 v ≤ g3 ((1 - α) * u + α * v) := by
  set w := (1 - α) * u + α * v
  rw [g3_eq_B3 hu1 (huv.trans hv2), g3_eq_B3 (hu1.trans huv) hv2,
    g3_eq_B3 (by nlinarith) (by nlinarith)]
  have hid : ((1 - α) * u + α * v - 1 / 2) * (1 - ((1 - α) * u + α * v)) -
      ((1 - α) * ((u - 1 / 2) * (1 - u)) + α * ((v - 1 / 2) * (1 - v))) =
      α * (1 - α) * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ α * (1 - α) * (u - v) ^ 2 := mul_nonneg (mul_nonneg hα0 (by linarith)) (sq_nonneg _)
  linarith

lemma g3_sub_quad_ge_of_endpoints {a b x : ℝ} (h14 : 1 / 4 ≤ a) (hb1 : b ≤ 1) (hab : a ≤ b)
    (hax : a ≤ x) (hxb : x ≤ b)
    (hpiece : (b ≤ 1 / 3) ∨ (1 / 3 ≤ a ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a))
    {α β m : ℝ} (hβ : 0 ≤ β)
    (ha : α * a + β * a ^ 2 + m ≤ g3 a) (hb : α * b + β * b ^ 2 + m ≤ g3 b) :
    α * x + β * x ^ 2 + m ≤ g3 x := by
  by_cases he : a = b
  · subst he; have : x = a := le_antisymm hxb hax; subst this; exact ha
  · set lam := (x - a) / (b - a)
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith [lt_of_le_of_ne hab he])
    have hl1 : lam ≤ 1 := (div_le_one (by linarith [lt_of_le_of_ne hab he])).mpr (by linarith)
    have hwx : (1 - lam) * a + lam * b = x := by
      dsimp only [lam]; field_simp [(by linarith [lt_of_le_of_ne hab he] : b - a ≠ 0)]; ring
    have hg : (1 - lam) * g3 a + lam * g3 b ≤ g3 x := by
      rw [← hwx]
      rcases hpiece with h1 | ⟨h2a, h2b⟩ | h3
      · exact g3_concave_small h14 h1 hab hl0 hl1
      · exact g3_concave_mid h2a h2b hab hl0 hl1
      · exact g3_concave_large h3 hb1 hab hl0 hl1
    have hq : x ^ 2 ≤ (1 - lam) * a ^ 2 + lam * b ^ 2 := by
      rw [← hwx]
      have : (1 - lam) * a ^ 2 + lam * b ^ 2 - ((1 - lam) * a + lam * b) ^ 2 =
          lam * (1 - lam) * (a - b) ^ 2 := by ring
      nlinarith
    have hlin : (1 - lam) * (α * a + β * a ^ 2 + m) + lam * (α * b + β * b ^ 2 + m) ≤
        (1 - lam) * g3 a + lam * g3 b := by
      have h1 := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - lam)
      have h2 := mul_le_mul_of_nonneg_left hb hl0
      linarith
    have hcomb : α * x + β * x ^ 2 + m ≤ (1 - lam) * (α * a + β * a ^ 2 + m) + lam * (α * b + β * b ^ 2 + m) := by
      rw [← hwx]
      have hbn : β * (((1 - lam) * a ^ 2 + lam * b ^ 2) - ((1 - lam) * a + lam * b) ^ 2) ≥ 0 := by
        rw [← hwx] at hq
        exact mul_nonneg hβ (by linarith)
      have : (1 - lam) * (α * a + β * a ^ 2 + m) + lam * (α * b + β * b ^ 2 + m) -
          (α * ((1 - lam) * a + lam * b) + β * ((1 - lam) * a + lam * b) ^ 2 + m) =
          β * (((1 - lam) * a ^ 2 + lam * b ^ 2) - ((1 - lam) * a + lam * b) ^ 2) := by ring
      linarith
    exact hcomb.trans (hlin.trans hg)

structure GQuadWit where
  rLo : Int
  rHi : Int
  radK : Int
  alpha : Int
  bn : Int
  m : Int
  tLo : Int
  tHi : Int
  deriving Repr, DecidableEq

def gPtValid (r t alpha bn m : Int) : Bool :=
  if 4 * r == SCALE || r == SCALE then
    4 * alpha * r + bn * r * r + 4 * m * SCALE ≤ 0
  else if 3 * r ≤ SCALE then
    0 ≤ t && t ≤ SCALE && (12 * r - 3 * SCALE) * SCALE ≤ t * t &&
    6 * SCALE - 12 * r - 2 * t ≥ 0 &&
    144 * alpha * r + 36 * bn * r * r + 144 * m * SCALE ≤ (12 * r - 3 * SCALE) * (6 * SCALE - 12 * r - 2 * t)
  else if 2 * r ≤ SCALE then
    0 ≤ t && t ≤ SCALE && (6 * r - 2 * SCALE) * SCALE ≤ t * t &&
    4 * SCALE - 6 * r - t ≥ 0 &&
    36 * alpha * r + 9 * bn * r * r + 36 * m * SCALE ≤ (6 * r - 2 * SCALE) * (4 * SCALE - 6 * r - t)
  else
    4 * alpha * r + bn * r * r + 4 * m * SCALE ≤ 2 * (2 * r - SCALE) * (SCALE - r)

lemma gPtValid_sound {r t alpha bn m : Int} (hr1 : SCALE ≤ 4 * r) (hr2 : r ≤ SCALE)
    (hv : gPtValid r t alpha bn m = true) :
    toR alpha * toR r + (bn : ℝ) / 4 * (toR r) ^ 2 + toR m ≤ g3 (toR r) := by
  unfold gPtValid at hv
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hr_ge14 : 1 / 4 ≤ toR r := by
    unfold toR; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hS]
    have hR : (SCALE : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hr_le1 : toR r ≤ 1 := by
    calc toR r ≤ toR SCALE := toR_mono hr2
      _ = 1 := by unfold toR; field_simp [hS.ne']
  split_ifs at hv with h14 h13 h12
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  · have hqR : 4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) ^ 2 + 4 * (m : ℝ) * (SCALE : ℝ) ≤ 0 := by
      have hR : 4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) * (r : ℝ) + 4 * (m : ℝ) * (SCALE : ℝ) ≤ 0 := by exact_mod_cast hv
      linarith
    have hid : toR alpha * toR r + (bn : ℝ) / 4 * (toR r) ^ 2 + toR m =
        (4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) ^ 2 + 4 * (m : ℝ) * (SCALE : ℝ)) / (4 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']
    rw [hid]
    have hle0 : (4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) ^ 2 + 4 * (m : ℝ) * (SCALE : ℝ)) / (4 * (SCALE : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hqR (by positivity)
    exact hle0.trans (g3_nonneg _)
  · rcases hv with ⟨⟨⟨⟨ht0, _⟩, ht2⟩, hfac⟩, hineq⟩
    have hr13 : toR r ≤ 1 / 3 := by
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)]
      have hR : 3 * (r : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h13
      linarith
    have hgt14 : 1 / 4 < toR r := by
      have : ¬ (4 * r = SCALE) := by intro he; apply h14; simp [he]
      have hlt : SCALE < 4 * r := lt_of_le_of_ne hr1 (Ne.symm this)
      unfold toR; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hS]
      have hR : (SCALE : ℝ) < 4 * (r : ℝ) := by exact_mod_cast hlt
      linarith
    have hg_eq : g3 (toR r) =
        (12 * toR r - 3) * (6 - 12 * toR r - 2 * Real.sqrt (12 * toR r - 3)) / 144 := by
      unfold g3; rw [if_neg (not_le.mpr hgt14), if_pos hr13]
      set ts := Real.sqrt (12 * toR r - 3)
      dsimp only
      have hts2 : ts ^ 2 = 12 * toR r - 3 := Real.sq_sqrt (by linarith)
      have hid1 : ts ^ 2 * (1 - ts) * (3 + ts) = ts ^ 2 * (3 - 2 * ts - ts ^ 2) := by ring
      rw [hid1, hts2]; ring
    have ht_nn : 0 ≤ toR t := toR_mono ht0 |>.trans_eq' (by simp [toR])
    have hsq_le : Real.sqrt (12 * toR r - 3) ≤ toR t := by
      refine (Real.sqrt_le_iff).mpr ⟨ht_nn, ?_⟩
      have hc : ((12 * r - 3 * SCALE) * SCALE : ℝ) ≤ (t : ℝ) ^ 2 := by
        have hR : (12 * (r : ℝ) - 3 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (t : ℝ) * (t : ℝ) := by exact_mod_cast ht2
        linarith
      unfold toR
      rw [show 12 * ((r : ℝ) / (SCALE : ℝ)) - 3 = ((12 * (r : ℝ) - 3 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
        field_simp [hS.ne']; try ring, div_pow]
      exact div_le_div_of_nonneg_right hc (by positivity)
    have hr_12_nn : 0 ≤ 12 * toR r - 3 := by linarith
    have hg_lb : (12 * toR r - 3) * (6 - 12 * toR r - 2 * toR t) / 144 ≤ g3 (toR r) := by
      rw [hg_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr_12_nn) (by norm_num)
    have hineqR : 144 * (alpha : ℝ) * (r : ℝ) + 36 * (bn : ℝ) * (r : ℝ) ^ 2 + 144 * (m : ℝ) * (SCALE : ℝ) ≤
        (12 * (r : ℝ) - 3 * (SCALE : ℝ)) * (6 * (SCALE : ℝ) - 12 * (r : ℝ) - 2 * (t : ℝ)) := by
      have hR : 144 * (alpha : ℝ) * (r : ℝ) + 36 * (bn : ℝ) * (r : ℝ) * (r : ℝ) + 144 * (m : ℝ) * (SCALE : ℝ) ≤
          (12 * (r : ℝ) - 3 * (SCALE : ℝ)) * (6 * (SCALE : ℝ) - 12 * (r : ℝ) - 2 * (t : ℝ)) := by exact_mod_cast hineq
      linarith
    have hidL : toR alpha * toR r + (bn : ℝ) / 4 * (toR r) ^ 2 + toR m =
        (144 * (alpha : ℝ) * (r : ℝ) + 36 * (bn : ℝ) * (r : ℝ) ^ 2 + 144 * (m : ℝ) * (SCALE : ℝ)) /
          (144 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; ring
    have hidR : (12 * toR r - 3) * (6 - 12 * toR r - 2 * toR t) / 144 =
        ((12 * (r : ℝ) - 3 * (SCALE : ℝ)) * (6 * (SCALE : ℝ) - 12 * (r : ℝ) - 2 * (t : ℝ))) /
          (144 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; try ring
    rw [hidL]; exact (div_le_div_of_nonneg_right hineqR (by positivity)).trans (hidR ▸ hg_lb)
  · rcases hv with ⟨⟨⟨⟨ht0, _⟩, ht2⟩, hfac⟩, hineq⟩
    have hr12 : toR r ≤ 1 / 2 := by
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)]
      have hR : 2 * (r : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h12
      linarith
    have hgt13 : 1 / 3 < toR r := by
      have hlt : SCALE < 3 * r := Int.not_le.mp h13
      unfold toR; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS]
      have hR : (SCALE : ℝ) < 3 * (r : ℝ) := by exact_mod_cast hlt
      linarith
    have hg_eq : g3 (toR r) =
        (6 * toR r - 2) * (4 - 6 * toR r - Real.sqrt (6 * toR r - 2)) / 36 := by
      unfold g3; rw [if_neg (by linarith), if_neg (not_le.mpr hgt13), if_pos hr12]
      set ts := Real.sqrt (6 * toR r - 2)
      dsimp only
      have hts2 : ts ^ 2 = 6 * toR r - 2 := Real.sq_sqrt (by linarith)
      have hid1 : ts ^ 2 * (1 - ts) * (2 + ts) = ts ^ 2 * (2 - ts - ts ^ 2) := by ring
      rw [hid1, hts2]; ring
    have ht_nn : 0 ≤ toR t := toR_mono ht0 |>.trans_eq' (by simp [toR])
    have hsq_le : Real.sqrt (6 * toR r - 2) ≤ toR t := by
      refine (Real.sqrt_le_iff).mpr ⟨ht_nn, ?_⟩
      have hc : ((6 * r - 2 * SCALE) * SCALE : ℝ) ≤ (t : ℝ) ^ 2 := by
        have hR : (6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ) ≤ (t : ℝ) * (t : ℝ) := by exact_mod_cast ht2
        linarith
      unfold toR
      rw [show 6 * ((r : ℝ) / (SCALE : ℝ)) - 2 = ((6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 by
        field_simp [hS.ne']; try ring, div_pow]
      exact div_le_div_of_nonneg_right hc (by positivity)
    have hr_6_nn : 0 ≤ 6 * toR r - 2 := by linarith
    have hg_lb : (6 * toR r - 2) * (4 - 6 * toR r - toR t) / 36 ≤ g3 (toR r) := by
      rw [hg_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr_6_nn) (by norm_num)
    have hineqR : 36 * (alpha : ℝ) * (r : ℝ) + 9 * (bn : ℝ) * (r : ℝ) ^ 2 + 36 * (m : ℝ) * (SCALE : ℝ) ≤
        (6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (4 * (SCALE : ℝ) - 6 * (r : ℝ) - (t : ℝ)) := by
      have hR : 36 * (alpha : ℝ) * (r : ℝ) + 9 * (bn : ℝ) * (r : ℝ) * (r : ℝ) + 36 * (m : ℝ) * (SCALE : ℝ) ≤
          (6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (4 * (SCALE : ℝ) - 6 * (r : ℝ) - (t : ℝ)) := by exact_mod_cast hineq
      linarith
    have hidL : toR alpha * toR r + (bn : ℝ) / 4 * (toR r) ^ 2 + toR m =
        (36 * (alpha : ℝ) * (r : ℝ) + 9 * (bn : ℝ) * (r : ℝ) ^ 2 + 36 * (m : ℝ) * (SCALE : ℝ)) /
          (36 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; ring
    have hidR : (6 * toR r - 2) * (4 - 6 * toR r - toR t) / 36 =
        ((6 * (r : ℝ) - 2 * (SCALE : ℝ)) * (4 * (SCALE : ℝ) - 6 * (r : ℝ) - (t : ℝ))) /
          (36 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; try ring
    rw [hidL]; exact (div_le_div_of_nonneg_right hineqR (by positivity)).trans (hidR ▸ hg_lb)
  · have hgt12 : 1 / 2 < toR r := by
      have hlt : SCALE < 2 * r := Int.not_le.mp h12
      unfold toR; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS]
      have hR : (SCALE : ℝ) < 2 * (r : ℝ) := by exact_mod_cast hlt
      linarith
    rw [g3_eq_B3 hgt12.le hr_le1]
    have hineqR : 4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) ^ 2 + 4 * (m : ℝ) * (SCALE : ℝ) ≤
        2 * (2 * (r : ℝ) - (SCALE : ℝ)) * ((SCALE : ℝ) - (r : ℝ)) := by
      have hR : 4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) * (r : ℝ) + 4 * (m : ℝ) * (SCALE : ℝ) ≤
          2 * (2 * (r : ℝ) - (SCALE : ℝ)) * ((SCALE : ℝ) - (r : ℝ)) := by exact_mod_cast hv
      linarith
    have hidL : toR alpha * toR r + (bn : ℝ) / 4 * (toR r) ^ 2 + toR m =
        (4 * (alpha : ℝ) * (r : ℝ) + (bn : ℝ) * (r : ℝ) ^ 2 + 4 * (m : ℝ) * (SCALE : ℝ)) /
          (4 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']
    have hidR : (toR r - 1 / 2) * (1 - toR r) =
        2 * (2 * (r : ℝ) - (SCALE : ℝ)) * ((SCALE : ℝ) - (r : ℝ)) / (4 * (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; ring
    rw [hidL, hidR]; exact div_le_div_of_nonneg_right hineqR (by positivity)

def gQuadValid (sLo sHi kHi : Int) (g : GQuadWit) : Bool :=
  0 ≤ g.bn && 0 ≤ g.radK && 8 * g.radK * g.radK ≥ 3 * kHi * SCALE &&
  SCALE ≤ 4 * g.rLo && g.rLo ≤ g.rHi && g.rHi ≤ SCALE &&
  (4 * g.rLo == SCALE || 4 * g.rLo ≤ SCALE + sLo - 4 * g.radK) &&
  (g.rHi == SCALE || 4 * g.rHi ≥ SCALE + sHi + 4 * g.radK) &&
  gPtValid g.rLo g.tLo g.alpha g.bn g.m &&
  gPtValid g.rHi g.tHi g.alpha g.bn g.m &&
  (if 3 * g.rLo ≤ SCALE && SCALE ≤ 3 * g.rHi then 12 * g.alpha + g.bn * SCALE + 36 * g.m ≤ 0 else true) &&
  (if 2 * g.rLo ≤ SCALE && SCALE ≤ 2 * g.rHi then 8 * g.alpha + g.bn * SCALE + 16 * g.m ≤ 0 else true)

lemma gQuadValid_sound {sLo sHi kHi : Int} {g : GQuadWit} (hv : gQuadValid sLo sHi kHi g = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) (hk1 : walshK A ≤ toR kHi) :
    toR g.alpha * (1 + walshS A) +
      (g.bn : ℝ) / 4 * ((1 + walshS A) ^ 2 / 4 + walshK A / 2) + 4 * toR g.m ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, (A i j) ^ 2) := by
  unfold gQuadValid at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbn, hrad⟩, hrad2⟩, hr14⟩, hrlh⟩, hrS⟩, hrLo_bd⟩, hrHi_bd⟩, hpLo⟩, hpHi⟩, hp3⟩, hp2⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hbn_nn : (0 : ℝ) ≤ (g.bn : ℝ) := by exact_mod_cast hbn
  have hβ : 0 ≤ (g.bn : ℝ) / 4 := by positivity
  have hrLo_14 : 1 / 4 ≤ toR g.rLo := by
    unfold toR; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hS]
    have hR : (SCALE : ℝ) ≤ 4 * (g.rLo : ℝ) := by exact_mod_cast hr14
    linarith
  have hrHi_1 : toR g.rHi ≤ 1 := by
    calc toR g.rHi ≤ toR SCALE := toR_mono hrS
      _ = 1 := by unfold toR; field_simp [hS.ne']
  have hrlhR : toR g.rLo ≤ toR g.rHi := toR_mono hrlh
  have hpt_lo := gPtValid_sound hr14 (hrlh.trans hrS) hpLo
  have hpt_hi := gPtValid_sound (hr14.trans (by linarith)) hrS hpHi
  have hsum_r : ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2 = 1 + walshS A := by
    have hE : ∀ i j : Fin 4, (A i j) ^ 2 = 1 / 16 + 1 / 2 * (A - J_mat 4) i j + ((A - J_mat 4) i j) ^ 2 := by
      intro i j; have : A i j = 1 / 4 + (A - J_mat 4) i j := by simp [J_mat_apply]
      rw [this]; ring
    simp_rw [hE, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hsumE : ∑ i : Fin 4, ∑ j : Fin 4, (A - J_mat 4) i j = 0 := by
      simp_rw [hA.sub_J_mat_row_sum (by norm_num)]; simp
    have hE2 : ∑ i : Fin 4, ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 2 = walshS A :=
      (walshS_eq_frobNormSq_sub A hA).symm
    rw [hsumE, hE2]; ring
  have hsum_sq : ∑ i : Fin 4, (∑ j : Fin 4, (A i j) ^ 2) ^ 2 = (1 + walshS A) ^ 2 / 4 + walshK A / 2 :=
    row_sq_sum_eq hA
  have hpt_13 : toR g.rLo ≤ 1 / 3 → 1 / 3 ≤ toR g.rHi →
      toR g.alpha * (1 / 3) + (g.bn : ℝ) / 4 * (1 / 3) ^ 2 + toR g.m ≤ g3 (1 / 3) := by
    intro h3a h3b
    have hcond : 3 * g.rLo ≤ SCALE ∧ SCALE ≤ 3 * g.rHi := by
      unfold toR at h3a h3b
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)] at h3a
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS] at h3b
      have h1Z : g.rLo * 3 ≤ 1 * SCALE := by exact_mod_cast h3a
      have h2Z : 1 * SCALE ≤ g.rHi * 3 := by exact_mod_cast h3b
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hcond] at hp3
    simp only [decide_eq_true_eq] at hp3
    have hp3R : 12 * (g.alpha : ℝ) + (g.bn : ℝ) * (SCALE : ℝ) + 36 * (g.m : ℝ) ≤ 0 := by
      exact_mod_cast hp3
    have hid : toR g.alpha * (1 / 3) + (g.bn : ℝ) / 4 * (1 / 3) ^ 2 + toR g.m =
        (12 * (g.alpha : ℝ) + (g.bn : ℝ) * (SCALE : ℝ) + 36 * (g.m : ℝ)) / (36 * (SCALE : ℝ)) := by
      unfold toR; field_simp [hS.ne']; try ring
    rw [hid]
    exact (div_nonpos_of_nonpos_of_nonneg hp3R (by positivity)).trans (g3_nonneg _)
  have hpt_12 : toR g.rLo ≤ 1 / 2 → 1 / 2 ≤ toR g.rHi →
      toR g.alpha * (1 / 2) + (g.bn : ℝ) / 4 * (1 / 2) ^ 2 + toR g.m ≤ g3 (1 / 2) := by
    intro h2a h2b
    have hcond : 2 * g.rLo ≤ SCALE ∧ SCALE ≤ 2 * g.rHi := by
      unfold toR at h2a h2b
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)] at h2a
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS] at h2b
      have h1Z : g.rLo * 2 ≤ 1 * SCALE := by exact_mod_cast h2a
      have h2Z : 1 * SCALE ≤ g.rHi * 2 := by exact_mod_cast h2b
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hcond] at hp2
    simp only [decide_eq_true_eq] at hp2
    have hp2R : 8 * (g.alpha : ℝ) + (g.bn : ℝ) * (SCALE : ℝ) + 16 * (g.m : ℝ) ≤ 0 := by
      exact_mod_cast hp2
    have hid : toR g.alpha * (1 / 2) + (g.bn : ℝ) / 4 * (1 / 2) ^ 2 + toR g.m =
        (8 * (g.alpha : ℝ) + (g.bn : ℝ) * (SCALE : ℝ) + 16 * (g.m : ℝ)) / (16 * (SCALE : ℝ)) := by
      unfold toR; field_simp [hS.ne']; try ring
    rw [hid]
    exact (div_nonpos_of_nonpos_of_nonneg hp2R (by positivity)).trans (g3_nonneg _)
  have hrad_bd : 3 * walshK A / 8 ≤ (toR g.radK) ^ 2 := by
    have hradR : 3 * (kHi : ℝ) * (SCALE : ℝ) ≤ 8 * (g.radK : ℝ) ^ 2 := by
      have hR : 3 * (kHi : ℝ) * (SCALE : ℝ) ≤ 8 * (g.radK : ℝ) * (g.radK : ℝ) := by exact_mod_cast hrad2
      linarith
    have hrad_toR : 3 * toR kHi / 8 ≤ (toR g.radK) ^ 2 := by
      unfold toR; rw [div_pow, show 3 * ((kHi : ℝ) / (SCALE : ℝ)) / 8 = (3 * (kHi : ℝ)) / (8 * (SCALE : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hradR hS.le]
    have hk1' : walshK A ≤ toR kHi := hk1
    linarith
  have hr_in : ∀ i : Fin 4, toR g.rLo ≤ ∑ j : Fin 4, (A i j) ^ 2 ∧ ∑ j : Fin 4, (A i j) ^ 2 ≤ toR g.rHi := by
    intro i
    set r : Fin 4 → ℝ := fun k => ∑ j : Fin 4, (A k j) ^ 2
    have hri_14_1 := (sum_cube_ge_m3 (fun j => hA.nonneg i j) (hA.row_sum i))
    have hdiff_sq : (r i - (1 + walshS A) / 4) ^ 2 ≤ 3 * walshK A / 8 := by
      have hvar : ∑ k : Fin 4, (r k - (1 + walshS A) / 4) ^ 2 = walshK A / 2 := by
        have h1 : ∑ k : Fin 4, (r k - (1 + walshS A) / 4) ^ 2 =
            ∑ k : Fin 4, r k ^ 2 - (1 + walshS A) ^ 2 / 4 := by
          have : ∀ k : Fin 4, (r k - (1 + walshS A) / 4) ^ 2 =
              r k ^ 2 - (1 + walshS A) / 2 * r k + (1 + walshS A) ^ 2 / 16 := fun k => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_r]
          ring
        rw [h1, hsum_sq]; ring
      have hsum0 : ∑ k : Fin 4, (r k - (1 + walshS A) / 4) = 0 := by
        simp only [Finset.sum_sub_distrib, hsum_r, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      set d : Fin 4 → ℝ := fun k => r k - (1 + walshS A) / 4
      have hother : 4 * (d i) ^ 2 ≤ 3 * ∑ k : Fin 4, (d k) ^ 2 := by
        have hsum_erase : d i = - ∑ k ∈ Finset.univ.erase i, d k := by
          have hadd := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
          linarith
        have hcs3 : (∑ k ∈ Finset.univ.erase i, d k) ^ 2 ≤
            3 * ∑ k ∈ Finset.univ.erase i, (d k) ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ => (1 : ℝ)) d
          have hcard : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          simpa [hcard] using this
        have hsq_sum : (d i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (d k) ^ 2 = ∑ k : Fin 4, (d k) ^ 2 :=
          Finset.add_sum_erase Finset.univ (fun k => (d k) ^ 2) (Finset.mem_univ i)
        have hdi2 : (d i) ^ 2 = (∑ k ∈ Finset.univ.erase i, d k) ^ 2 := by rw [hsum_erase]; ring
        nlinarith
      dsimp only [d] at hother
      linarith
    have hrad_nn : 0 ≤ toR g.radK := toR_mono hrad |>.trans_eq' (by simp [toR])
    have habs : |r i - (1 + walshS A) / 4| ≤ toR g.radK := by
      rw [abs_le]
      have : (r i - (1 + walshS A) / 4) ^ 2 ≤ (toR g.radK) ^ 2 := hdiff_sq.trans hrad_bd
      constructor <;> nlinarith
    have habs' := abs_le.mp habs
    constructor
    · rcases hrLo_bd with he4 | hle4
      · have : toR g.rLo = 1 / 4 := by
          unfold toR; rw [div_eq_iff hS.ne']
          have : (4 * g.rLo : ℝ) = (SCALE : ℝ) := by exact_mod_cast he4
          linarith
        rw [this]; exact hri_14_1.1
      · have : 4 * toR g.rLo ≤ 1 + toR sLo - 4 * toR g.radK := by
          have hR : 4 * (g.rLo : ℝ) ≤ (SCALE : ℝ) + (sLo : ℝ) - 4 * (g.radK : ℝ) := by exact_mod_cast hle4
          unfold toR
          have hid1 : (1 : ℝ) = (SCALE : ℝ) / (SCALE : ℝ) := (div_self hS.ne').symm
          rw [hid1]
          have hdiv := div_le_div_of_nonneg_right hR hS.le
          linarith [show 4 * ((g.rLo : ℝ) / (SCALE : ℝ)) = 4 * (g.rLo : ℝ) / (SCALE : ℝ) by ring,
            show (SCALE : ℝ) / (SCALE : ℝ) + (sLo : ℝ) / (SCALE : ℝ) - 4 * ((g.radK : ℝ) / (SCALE : ℝ)) =
              ((SCALE : ℝ) + (sLo : ℝ) - 4 * (g.radK : ℝ)) / (SCALE : ℝ) by ring]
        linarith
    · rcases hrHi_bd with he1 | hge1
      · have : toR g.rHi = 1 := by
          unfold toR; rw [show (g.rHi : ℝ) = (SCALE : ℝ) by exact_mod_cast he1, div_self hS.ne']
        rw [this]; exact hri_14_1.2.1
      · have : 1 + toR sHi + 4 * toR g.radK ≤ 4 * toR g.rHi := by
          have hR : (SCALE : ℝ) + (sHi : ℝ) + 4 * (g.radK : ℝ) ≤ 4 * (g.rHi : ℝ) := by exact_mod_cast hge1
          unfold toR
          have hid1 : (1 : ℝ) = (SCALE : ℝ) / (SCALE : ℝ) := (div_self hS.ne').symm
          rw [hid1]
          have hdiv := div_le_div_of_nonneg_right hR hS.le
          linarith [show 4 * ((g.rHi : ℝ) / (SCALE : ℝ)) = 4 * (g.rHi : ℝ) / (SCALE : ℝ) by ring,
            show (SCALE : ℝ) / (SCALE : ℝ) + (sHi : ℝ) / (SCALE : ℝ) + 4 * ((g.radK : ℝ) / (SCALE : ℝ)) =
              ((SCALE : ℝ) + (sHi : ℝ) + 4 * (g.radK : ℝ)) / (SCALE : ℝ) by ring]
        linarith
  have hpoint : ∀ i : Fin 4,
      toR g.alpha * (∑ j : Fin 4, (A i j) ^ 2) + (g.bn : ℝ) / 4 * (∑ j : Fin 4, (A i j) ^ 2) ^ 2 + toR g.m ≤
        g3 (∑ j : Fin 4, (A i j) ^ 2) := by
    intro i
    set x := ∑ j : Fin 4, (A i j) ^ 2
    have hxi := hr_in i
    rcases le_or_gt x (1 / 3) with hx13 | hx13
    · by_cases hb13 : toR g.rHi ≤ 1 / 3
      · exact g3_sub_quad_ge_of_endpoints hrLo_14 hrHi_1 hrlhR hxi.1 hxi.2 (Or.inl hb13) hβ hpt_lo hpt_hi
      · push Not at hb13
        exact g3_sub_quad_ge_of_endpoints hrLo_14 (by norm_num) (hxi.1.trans hx13) hxi.1 hx13
          (Or.inl (le_refl _)) hβ hpt_lo (hpt_13 (hxi.1.trans hx13) hb13.le)
    · rcases le_or_gt x (1 / 2) with hx12 | hx12
      · set u := max (toR g.rLo) (1 / 3)
        set v := min (toR g.rHi) (1 / 2)
        have hu : toR g.alpha * u + (g.bn : ℝ) / 4 * u ^ 2 + toR g.m ≤ g3 u := by
          dsimp only [u]; rcases max_cases (toR g.rLo) (1 / 3) with ⟨hm, _⟩ | ⟨hm, hlt⟩
          · rw [hm]; exact hpt_lo
          · rw [hm]; exact hpt_13 hlt.le (hx13.le.trans hxi.2)
        have hv : toR g.alpha * v + (g.bn : ℝ) / 4 * v ^ 2 + toR g.m ≤ g3 v := by
          dsimp only [v]; rcases min_cases (toR g.rHi) (1 / 2) with ⟨hm, _⟩ | ⟨hm, hlt⟩
          · rw [hm]; exact hpt_hi
          · rw [hm]; exact hpt_12 (hxi.1.trans hx12) hlt.le
        have hu13 : 1 / 3 ≤ u := le_max_right _ _
        have hv12 : v ≤ 1 / 2 := min_le_right _ _
        have hux : u ≤ x := max_le hxi.1 hx13.le
        have hxv : x ≤ v := le_min hxi.2 hx12
        exact g3_sub_quad_ge_of_endpoints (by linarith) (by linarith) (hux.trans hxv) hux hxv
          (Or.inr (Or.inl ⟨hu13, hv12⟩)) hβ hu hv
      · set u := max (toR g.rLo) (1 / 2)
        have hu : toR g.alpha * u + (g.bn : ℝ) / 4 * u ^ 2 + toR g.m ≤ g3 u := by
          dsimp only [u]; rcases max_cases (toR g.rLo) (1 / 2) with ⟨hm, _⟩ | ⟨hm, hlt⟩
          · rw [hm]; exact hpt_lo
          · rw [hm]; exact hpt_12 hlt.le (hx12.le.trans hxi.2)
        have hu12 : 1 / 2 ≤ u := le_max_right _ _
        have hux : u ≤ x := max_le hxi.1 hx12.le
        exact g3_sub_quad_ge_of_endpoints (by linarith) hrHi_1 (hux.trans hxi.2) hux hxi.2
          (Or.inr (Or.inr hu12)) hβ hu hpt_hi
  have hsum_ineq : ∑ i : Fin 4, (toR g.alpha * (∑ j : Fin 4, (A i j) ^ 2) +
      (g.bn : ℝ) / 4 * (∑ j : Fin 4, (A i j) ^ 2) ^ 2 + toR g.m) ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, (A i j) ^ 2) :=
    Finset.sum_le_sum fun i _ => hpoint i
  have hsum_lhs : ∑ i : Fin 4, (toR g.alpha * (∑ j : Fin 4, (A i j) ^ 2) +
      (g.bn : ℝ) / 4 * (∑ j : Fin 4, (A i j) ^ 2) ^ 2 + toR g.m) =
      toR g.alpha * (1 + walshS A) +
      (g.bn : ℝ) / 4 * ((1 + walshS A) ^ 2 / 4 + walshK A / 2) + 4 * toR g.m := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hsum_r, hsum_sq]
  linarith [hsum_ineq, hsum_lhs]

/-! ### `qrow_with_minority` & `L_cs` / `L_cs2` Helpers -/

private lemma row_abs_sum_ge_c_tau {y0 y1 y2 R τ : ℝ} (hR : 0 < R)
    (hsq : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = R)
    (h4 : (y0 ^ 4 + y1 ^ 4 + y2 ^ 4) ≤ τ * R ^ 2) :
    (3 - 3 * τ) / 2 * Real.sqrt (3 * R) ≤ |y0| + |y1| + |y2| := by
  have hpoly : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 / 3 - t ^ 2 + 2 / 3 * t := fun t ht => by
    have hid : t ^ 4 / 3 - t ^ 2 + 2 / 3 * t = (t - 1) ^ 2 * t * (t + 2) / 3 := by ring
    rw [hid]; positivity
  set sR := Real.sqrt (3 * R)
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr (by linarith)
  have hsR2 : sR ^ 2 = 3 * R := Real.sq_sqrt (by linarith)
  let t0 := |y0| * 3 / sR
  let t1 := |y1| * 3 / sR
  let t2 := |y2| * 3 / sR
  have h0 := hpoly t0 (by positivity)
  have h1 := hpoly t1 (by positivity)
  have h2 := hpoly t2 (by positivity)
  have hsum_t2 : t0 ^ 2 + t1 ^ 2 + t2 ^ 2 = 3 := by
    dsimp only [t0, t1, t2]
    have : (|y0| * 3 / sR) ^ 2 + (|y1| * 3 / sR) ^ 2 + (|y2| * 3 / sR) ^ 2 =
        9 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) / sR ^ 2 := by
      have h0 : |y0| ^ 2 = y0 ^ 2 := sq_abs y0
      have h1 : |y1| ^ 2 = y1 ^ 2 := sq_abs y1
      have h2 : |y2| ^ 2 = y2 ^ 2 := sq_abs y2
      calc (|y0| * 3 / sR) ^ 2 + (|y1| * 3 / sR) ^ 2 + (|y2| * 3 / sR) ^ 2
        _ = 9 * (|y0| ^ 2 + |y1| ^ 2 + |y2| ^ 2) / sR ^ 2 := by ring
        _ = 9 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) / sR ^ 2 := by rw [h0, h1, h2]
    rw [this, hsq, hsR2]; field_simp [hR.ne']; try ring
  have hsum_t4 : t0 ^ 4 + t1 ^ 4 + t2 ^ 4 ≤ 9 * τ := by
    dsimp only [t0, t1, t2]
    have h4abs : |y0| ^ 4 + |y1| ^ 4 + |y2| ^ 4 = y0 ^ 4 + y1 ^ 4 + y2 ^ 4 := by
      have h0 : |y0| ^ 4 = y0 ^ 4 := by
        calc |y0| ^ 4 = (|y0| ^ 2) ^ 2 := by ring
          _ = (y0 ^ 2) ^ 2 := by rw [sq_abs]
          _ = y0 ^ 4 := by ring
      have h1 : |y1| ^ 4 = y1 ^ 4 := by
        calc |y1| ^ 4 = (|y1| ^ 2) ^ 2 := by ring
          _ = (y1 ^ 2) ^ 2 := by rw [sq_abs]
          _ = y1 ^ 4 := by ring
      have h2 : |y2| ^ 4 = y2 ^ 4 := by
        calc |y2| ^ 4 = (|y2| ^ 2) ^ 2 := by ring
          _ = (y2 ^ 2) ^ 2 := by rw [sq_abs]
          _ = y2 ^ 4 := by ring
      linarith
    have hid : (|y0| * 3 / sR) ^ 4 + (|y1| * 3 / sR) ^ 4 + (|y2| * 3 / sR) ^ 4 =
        81 * (y0 ^ 4 + y1 ^ 4 + y2 ^ 4) / (sR ^ 2) ^ 2 := by
      rw [← h4abs]; ring
    rw [hid, hsR2]
    have hdiv : 81 * (y0 ^ 4 + y1 ^ 4 + y2 ^ 4) / (3 * R) ^ 2 ≤ 81 * (τ * R ^ 2) / (3 * R) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hid2 : 81 * (τ * R ^ 2) / (3 * R) ^ 2 = 9 * τ := by field_simp [hR.ne']; ring
    linarith
  have hcomb : 0 ≤ (t0 ^ 4 + t1 ^ 4 + t2 ^ 4) / 3 - (t0 ^ 2 + t1 ^ 2 + t2 ^ 2) + 2 / 3 * (t0 + t1 + t2) := by
    linarith
  have hlin : (3 - 3 * τ) / 2 ≤ (t0 + t1 + t2) / 3 := by linarith
  have htid : (t0 + t1 + t2) / 3 = (|y0| + |y1| + |y2|) / sR := by
    dsimp only [t0, t1, t2]; field_simp [hsR_pos.ne']; try ring
  rw [htid, le_div_iff₀ hsR_pos] at hlin
  exact hlin

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private lemma unit_sphere_dot_ge {a0 a1 a2 b0 b1 b2 c alpha beta : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ha_sq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hb_sq : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1)
    (halpha : alpha = (a0 + a1 + a2) / Real.sqrt 3)
    (hbeta : beta = (b0 + b1 + b2) / Real.sqrt 3)
    (ha_ge : c ≤ alpha) (ha1 : alpha ≤ 1) (hb_ge : c ≤ beta) (hb1 : beta ≤ 1) :
    2 * c ^ 2 - 1 ≤ a0 * b0 + a1 * b1 + a2 * b2 := by
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set p0 := a0 - alpha / Real.sqrt 3; set p1 := a1 - alpha / Real.sqrt 3; set p2 := a2 - alpha / Real.sqrt 3
  set q0 := b0 - beta / Real.sqrt 3; set q1 := b1 - beta / Real.sqrt 3; set q2 := b2 - beta / Real.sqrt 3
  have hsumA : a0 + a1 + a2 = alpha * Real.sqrt 3 := by rw [halpha]; field_simp [hs3p.ne']
  have hsumB : b0 + b1 + b2 = beta * Real.sqrt 3 := by rw [hbeta]; field_simp [hs3p.ne']
  have hp_sq : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 = 1 - alpha ^ 2 := by
    dsimp only [p0, p1, p2]
    have hid : (a0 - alpha / Real.sqrt 3) ^ 2 + (a1 - alpha / Real.sqrt 3) ^ 2 + (a2 - alpha / Real.sqrt 3) ^ 2 =
        a0 ^ 2 + a1 ^ 2 + a2 ^ 2 - 2 * (a0 + a1 + a2) * (alpha / Real.sqrt 3) + 3 * alpha ^ 2 / (Real.sqrt 3) ^ 2 := by ring
    rw [hid, ha_sq, hs32, hsumA]; field_simp [hs3p.ne']; ring
  have hq_sq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 = 1 - beta ^ 2 := by
    dsimp only [q0, q1, q2]
    have hid : (b0 - beta / Real.sqrt 3) ^ 2 + (b1 - beta / Real.sqrt 3) ^ 2 + (b2 - beta / Real.sqrt 3) ^ 2 =
        b0 ^ 2 + b1 ^ 2 + b2 ^ 2 - 2 * (b0 + b1 + b2) * (beta / Real.sqrt 3) + 3 * beta ^ 2 / (Real.sqrt 3) ^ 2 := by ring
    rw [hid, hb_sq, hs32, hsumB]; field_simp [hs3p.ne']; ring
  have hdot_id : a0 * b0 + a1 * b1 + a2 * b2 = alpha * beta + (p0 * q0 + p1 * q1 + p2 * q2) := by
    dsimp only [p0, p1, p2, q0, q1, q2]
    calc a0 * b0 + a1 * b1 + a2 * b2
      _ = (p0 + alpha / Real.sqrt 3) * (q0 + beta / Real.sqrt 3) +
          (p1 + alpha / Real.sqrt 3) * (q1 + beta / Real.sqrt 3) +
          (p2 + alpha / Real.sqrt 3) * (q2 + beta / Real.sqrt 3) := by ring
      _ = p0 * q0 + p1 * q1 + p2 * q2 +
          alpha / Real.sqrt 3 * (b0 + b1 + b2) + beta / Real.sqrt 3 * (a0 + a1 + a2) -
          3 * alpha * beta / (Real.sqrt 3) ^ 2 := by ring
      _ = alpha * beta + (p0 * q0 + p1 * q1 + p2 * q2) := by
          rw [hsumA, hsumB, hs32]; field_simp [hs3p.ne']; ring
  have hcs_pq : (p0 * q0 + p1 * q1 + p2 * q2) ^ 2 ≤ (1 - alpha ^ 2) * (1 - beta ^ 2) := by
    have hcs3 : ∀ x0 x1 x2 y0 y1 y2 : ℝ, (x0 * y0 + x1 * y1 + x2 * y2) ^ 2 ≤
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := fun x0 x1 x2 y0 y1 y2 => by
      nlinarith only [sq_nonneg (x0 * y1 - x1 * y0), sq_nonneg (x0 * y2 - x2 * y0), sq_nonneg (x1 * y2 - x2 * y1)]
    rw [← hp_sq, ← hq_sq]; exact hcs3 p0 p1 p2 q0 q1 q2
  have hbound_pq : (1 - alpha ^ 2) * (1 - beta ^ 2) ≤ (1 - c ^ 2) ^ 2 := by
    have h1 : 1 - alpha ^ 2 ≤ 1 - c ^ 2 := by nlinarith only [hc0, ha_ge]
    have h2 : 1 - beta ^ 2 ≤ 1 - c ^ 2 := by nlinarith only [hc0, hb_ge]
    have h1_nn : 0 ≤ 1 - alpha ^ 2 := by nlinarith only [hc0, ha_ge, ha1]
    have h2_nn : 0 ≤ 1 - beta ^ 2 := by nlinarith only [hc0, hb_ge, hb1]
    nlinarith only [h1, h2, h1_nn, h2_nn]
  have hpq_ge : -(1 - c ^ 2) ≤ p0 * q0 + p1 * q1 + p2 * q2 := by
    have h1c_nn : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc0, hc1]
    nlinarith only [hcs_pq.trans hbound_pq, h1c_nn]
  have halbe : c ^ 2 ≤ alpha * beta := by nlinarith only [hc0, ha_ge, hb_ge]
  linarith only [hdot_id, hpq_ge, halbe]

private lemma minority_sum_abs_dot {u0 u1 u2 v0 v1 v2 R1 R2 τ : ℝ}
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hc_nn : 0 ≤ (3 - 3 * τ) / 2)
    (hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = R1) (hv_sq : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = R2)
    (hu4 : u0 ^ 4 + u1 ^ 4 + u2 ^ 4 ≤ τ * R1 ^ 2) (hv4 : v0 ^ 4 + v1 ^ 4 + v2 ^ 4 ≤ τ * R2 ^ 2) :
    (2 * ((3 - 3 * τ) / 2) ^ 2 - 1) * Real.sqrt (R1 * R2) ≤ |u0 * v0| + |u1 * v1| + |u2 * v2| := by
  set c := (3 - 3 * τ) / 2
  set s1 := Real.sqrt (3 * R1)
  set s2 := Real.sqrt (3 * R2)
  have hs1p : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  have hs2p : 0 < s2 := Real.sqrt_pos.mpr (by linarith)
  have hsu := row_abs_sum_ge_c_tau hR1 hu_sq hu4
  have hsv := row_abs_sum_ge_c_tau hR2 hv_sq hv4
  let a0 := |u0| / Real.sqrt R1; let a1 := |u1| / Real.sqrt R1; let a2 := |u2| / Real.sqrt R1
  let b0 := |v0| / Real.sqrt R2; let b1 := |v1| / Real.sqrt R2; let b2 := |v2| / Real.sqrt R2
  have hr1p : 0 < Real.sqrt R1 := Real.sqrt_pos.mpr hR1
  have hr2p : 0 < Real.sqrt R2 := Real.sqrt_pos.mpr hR2
  have ha_sq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1 := by
    dsimp only [a0, a1, a2]
    have hid1 : (|u0| / Real.sqrt R1) ^ 2 + (|u1| / Real.sqrt R1) ^ 2 + (|u2| / Real.sqrt R1) ^ 2 =
        (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) / (Real.sqrt R1) ^ 2 := by
      simp only [div_pow, sq_abs]; ring
    rw [hid1, hu_sq, Real.sq_sqrt hR1.le, div_self hR1.ne']
  have hb_sq : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 := by
    dsimp only [b0, b1, b2]
    have hid1 : (|v0| / Real.sqrt R2) ^ 2 + (|v1| / Real.sqrt R2) ^ 2 + (|v2| / Real.sqrt R2) ^ 2 =
        (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) / (Real.sqrt R2) ^ 2 := by
      simp only [div_pow, sq_abs]; ring
    rw [hid1, hv_sq, Real.sq_sqrt hR2.le, div_self hR2.ne']
  set alpha := (a0 + a1 + a2) / Real.sqrt 3
  set beta := (b0 + b1 + b2) / Real.sqrt 3
  have hs3 : Real.sqrt (3 * R1) = Real.sqrt 3 * Real.sqrt R1 := Real.sqrt_mul (by norm_num) R1
  have hs3' : Real.sqrt (3 * R2) = Real.sqrt 3 * Real.sqrt R2 := Real.sqrt_mul (by norm_num) R2
  have ha_ge : c ≤ alpha := by
    dsimp only [alpha, a0, a1, a2]
    rw [show (|u0| / Real.sqrt R1 + |u1| / Real.sqrt R1 + |u2| / Real.sqrt R1) / Real.sqrt 3 =
      (|u0| + |u1| + |u2|) / (Real.sqrt 3 * Real.sqrt R1) by field_simp [hr1p.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']]
    rw [← hs3, le_div_iff₀ hs1p]
    exact hsu
  have hb_ge : c ≤ beta := by
    dsimp only [beta, b0, b1, b2]
    rw [show (|v0| / Real.sqrt R2 + |v1| / Real.sqrt R2 + |v2| / Real.sqrt R2) / Real.sqrt 3 =
      (|v0| + |v1| + |v2|) / (Real.sqrt 3 * Real.sqrt R2) by field_simp [hr2p.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']]
    rw [← hs3', le_div_iff₀ hs2p]
    exact hsv
  have h3sum_cs : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hsq_le1 : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 1 → x ≤ 1 := fun x hx0 hx1 => by nlinarith
  have ha1 : alpha ≤ 1 := hsq_le1 alpha (by positivity) (by
    have hcs := h3sum_cs a0 a1 a2; rw [ha_sq, mul_one] at hcs
    dsimp only [alpha]; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hb1 : beta ≤ 1 := hsq_le1 beta (by positivity) (by
    have hcs := h3sum_cs b0 b1 b2; rw [hb_sq, mul_one] at hcs
    dsimp only [beta]; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hab_ge : 2 * c ^ 2 - 1 ≤ a0 * b0 + a1 * b1 + a2 * b2 :=
    unit_sphere_dot_ge hc_nn (ha_ge.trans ha1) ha_sq hb_sq rfl rfl ha_ge ha1 hb_ge hb1
  have hsqrt : Real.sqrt (R1 * R2) = Real.sqrt R1 * Real.sqrt R2 := Real.sqrt_mul hR1.le R2
  have hprod : a0 * b0 + a1 * b1 + a2 * b2 = (|u0 * v0| + |u1 * v1| + |u2 * v2|) / Real.sqrt (R1 * R2) := by
    dsimp only [a0, a1, a2, b0, b1, b2]
    rw [hsqrt, abs_mul u0 v0, abs_mul u1 v1, abs_mul u2 v2]
    field_simp [hr1p.ne', hr2p.ne']; try ring
  rw [hprod, le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hR1 hR2))] at hab_ge
  exact hab_ge

private lemma minority_sign_3sum_sq {a b c S z : ℝ}
    (hS : |a| + |b| + |c| = S) (hz : |a + b + c| ≤ z) (h3z : 3 * z ≤ S) :
    (3 * S ^ 2 - 2 * S * z + 3 * z ^ 2) / 8 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hz_nn : 0 ≤ z := (abs_nonneg _).trans hz
  by_cases hS0 : S ≤ 0
  · have hSz : S = 0 := le_antisymm hS0 (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
    have hz0 : z = 0 := by linarith
    subst hSz; subst hz0; norm_num; positivity
  push Not at hS0
  have h_not_all : ¬ ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0)) := by
    rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc] at hS
      rw [abs_of_nonneg (by linarith)] at hz; linarith
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos hc] at hS
      rw [abs_of_nonpos (by linarith)] at hz; linarith
  have hpair : ∀ x y w : ℝ, (0 ≤ x ∧ 0 ≤ y ∧ w ≤ 0) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ 0 ≤ w) →
      |x| + |y| + |w| = S → |x + y + w| ≤ z →
      (3 * S ^ 2 - 2 * S * z + 3 * z ^ 2) / 8 ≤ x ^ 2 + y ^ 2 + w ^ 2 := by
    intro x y w hcase hS' hz'
    have hxy_w : ∃ σ : ℝ, |σ| ≤ z ∧ |x| + |y| = (S + σ) / 2 ∧ |w| = (S - σ) / 2 := by
      rcases hcase with ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩
      · refine ⟨x + y + w, hz', ?_, ?_⟩
        · simp only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hw] at hS' ⊢; linarith
        · simp only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hw] at hS' ⊢; linarith
      · refine ⟨-(x + y + w), by rwa [abs_neg], ?_, ?_⟩
        · simp only [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hw] at hS' ⊢; linarith
        · simp only [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hw] at hS' ⊢; linarith
    rcases hxy_w with ⟨σ, hσ, h1, h2⟩
    have hσ_abs := abs_le.mp hσ
    have hs_eq : (|x| + |y|) ^ 2 / 2 + |w| ^ 2 ≤ x ^ 2 + y ^ 2 + w ^ 2 := by
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
      nlinarith [sq_nonneg (|x| - |y|)]
    rw [h1, h2] at hs_eq
    have hid : ((S + σ) / 2) ^ 2 / 2 + ((S - σ) / 2) ^ 2 = (3 * S ^ 2 - 2 * S * σ + 3 * σ ^ 2) / 8 := by ring
    have hdiff : (3 * S ^ 2 - 2 * S * σ + 3 * σ ^ 2) / 8 - (3 * S ^ 2 - 2 * S * z + 3 * z ^ 2) / 8 =
        (z - σ) * (2 * S - 3 * (z + σ)) / 8 := by ring
    have hpos : 0 ≤ (z - σ) * (2 * S - 3 * (z + σ)) / 8 := by nlinarith
    linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
  · exact absurd (Or.inl ⟨ha, hb, hc⟩) h_not_all
  · exact hpair a b c (Or.inl ⟨ha, hb, hc⟩) hS hz
  · have := hpair a c b (Or.inl ⟨ha, hc, hb⟩) (by linarith) (by simpa [show a + c + b = a + b + c by ring] using hz)
    linarith
  · have := hpair b c a (Or.inr ⟨hb, hc, ha⟩) (by linarith) (by simpa [show b + c + a = a + b + c by ring] using hz)
    linarith
  · have := hpair b c a (Or.inl ⟨hb, hc, ha⟩) (by linarith) (by simpa [show b + c + a = a + b + c by ring] using hz)
    linarith
  · have := hpair a c b (Or.inr ⟨ha, hc, hb⟩) (by linarith) (by simpa [show a + c + b = a + b + c by ring] using hz)
    linarith
  · exact hpair a b c (Or.inr ⟨ha, hb, hc⟩) hS hz
  · exact absurd (Or.inr ⟨ha, hb, hc⟩) h_not_all


private lemma three_sum_sq_lb_of_Slo {a b c S S_lo z_hi : ℝ}
    (hS_eq : |a| + |b| + |c| = S) (hS_ge : S_lo ≤ S) (hSlo_pos : 0 < S_lo)
    (hz : |a + b + c| ≤ z_hi) (_hz_lt : z_hi < S_lo) :
    let zm := min z_hi (S_lo / 3)
    (3 * S_lo ^ 2 - 2 * S_lo * zm + 3 * zm ^ 2) / 8 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  intro zm
  set z := |a + b + c|
  rcases le_or_gt z (S_lo / 3) with hz1 | hz1
  · have h3z : 3 * z ≤ S := by linarith
    have hm := minority_sign_3sum_sq hS_eq (le_refl z) h3z
    have hzzm : z ≤ zm := le_min hz hz1
    have hzm13 : 3 * zm ≤ S_lo := by dsimp only [zm]; linarith [min_le_right z_hi (S_lo / 3)]
    have hzm_nn : 0 ≤ zm := le_min ((abs_nonneg _).trans hz) (by linarith)
    have h1 : (3 * S ^ 2 - 2 * S * zm + 3 * zm ^ 2) / 8 ≤ (3 * S ^ 2 - 2 * S * z + 3 * z ^ 2) / 8 := by
      have hid : (3 * S ^ 2 - 2 * S * z + 3 * z ^ 2) / 8 - (3 * S ^ 2 - 2 * S * zm + 3 * zm ^ 2) / 8 =
          (zm - z) * (2 * S - 3 * (zm + z)) / 8 := by ring
      have hnn : 0 ≤ (zm - z) * (2 * S - 3 * (zm + z)) / 8 := by nlinarith
      linarith
    have h2 : (3 * S_lo ^ 2 - 2 * S_lo * zm + 3 * zm ^ 2) / 8 ≤ (3 * S ^ 2 - 2 * S * zm + 3 * zm ^ 2) / 8 := by
      have hid : (3 * S ^ 2 - 2 * S * zm + 3 * zm ^ 2) / 8 - (3 * S_lo ^ 2 - 2 * S_lo * zm + 3 * zm ^ 2) / 8 =
          (S - S_lo) * (3 * (S + S_lo) - 2 * zm) / 8 := by ring
      have hnn : 0 ≤ (S - S_lo) * (3 * (S + S_lo) - 2 * zm) / 8 := by nlinarith
      linarith
    exact h2.trans (h1.trans hm)
  · have hzm_eq : zm = S_lo / 3 := by
      dsimp only [zm]
      exact min_eq_right (le_trans hz1.le hz)
    rw [hzm_eq]
    have hid : (3 * S_lo ^ 2 - 2 * S_lo * (S_lo / 3) + 3 * (S_lo / 3) ^ 2) / 8 = S_lo ^ 2 / 3 := by ring
    rw [hid]
    have hcs : S ^ 2 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      have hx2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hy2 : |b| ^ 2 = b ^ 2 := sq_abs b
      have hw2 : |c| ^ 2 = c ^ 2 := sq_abs c
      nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|b| - |c|)]
    have hS2 : S_lo ^ 2 / 3 ≤ S ^ 2 / 3 := by nlinarith
    exact hS2.trans hcs

structure QrowMinWit where
  useMin : Bool
  tauNum : Int   -- tau = tauNum / 1000, e.g. 338, 340, 343 (334 <= tauNum < 1000)
  zHi : Int      -- 2 * zHi^2 >= kHi * SCALE
  s01 : Int  -- S_lo for pair (0,1)
  s02 : Int  -- S_lo for pair (0,2)
  s12 : Int  -- S_lo for pair (1,2)
  qrowHi : Int   -- in units of 1 / (432 * SCALE^2)
  qa : Int
  qb : Int
  qc : Int
  ta : Int
  tb : Int
  tc : Int
  deriving Repr, DecidableEq

private def qminPairOk (rpLo rqLo rpHi rqHi tauNum zHi S_lo : Int) : Bool :=
  let cTau2000 := 3000 - 3 * tauNum -- c_tau = cTau2000 / 2000
  let sHat4000000 := 2 * cTau2000 * cTau2000 - 4000000 -- s_hat = sHat4000000 / 4000000
  0 ≤ cTau2000 && 0 < sHat4000000 && 0 < S_lo && zHi < S_lo &&
  -- (S_lo / SCALE)^2 <= (s_hat)^2 * (rpLo * rqLo / SCALE^2), i.e. 4000000^2 * S_lo^2 <= sHat^2 * rpLo * rqLo
  16000000000000 * S_lo * S_lo ≤ sHat4000000 * sHat4000000 * rpLo * rqLo &&
  -- lb_W > tau * rpHi * rqHi
  -- zm_3 = min (3*zHi) S_lo (so zm = zm_3 / 3)
  -- lb_W = (27*S_lo^2 - 6*S_lo*zm_3 + 3*zm_3^2) / (72 * SCALE^2)
  -- > (tauNum / 1000) * rpHi * rqHi / SCALE^2
  let zm3 := min (3 * zHi) S_lo
  1000 * (27 * S_lo * S_lo - 6 * S_lo * zm3 + 3 * zm3 * zm3) > 72 * tauNum * rpHi * rqHi

def qrowMinValid (B : Box4) (w : QrowMinWit) : Bool :=
  if !w.useMin then
    qStarIvValid B.aLo B.aHi w.qa w.ta &&
    qStarIvValid B.bLo B.bHi w.qb w.tb &&
    qStarIvValid B.cLo B.cHi w.qc w.tc &&
    w.qa + w.qb + w.qc ≤ w.qrowHi
  else
    0 < B.aLo && 0 < B.bLo && 0 < B.cLo &&
    334 ≤ w.tauNum && w.tauNum ≤ 1000 && 0 ≤ w.zHi &&
    2 * w.zHi * w.zHi ≥ B.kHi * SCALE &&
    qminPairOk B.aLo B.bLo B.aHi B.bHi w.tauNum w.zHi w.s01 &&
    qminPairOk B.aLo B.cLo B.aHi B.cHi w.tauNum w.zHi w.s02 &&
    qminPairOk B.bLo B.cLo B.bHi B.cHi w.tauNum w.zHi w.s12 &&
    1000 * (216 * (B.aHi * B.aHi + B.bHi * B.bHi + B.cHi * B.cHi) - 72 * B.aLo * B.aLo) -
      216 * w.tauNum * (B.bLo * B.bLo + B.cLo * B.cLo) ≤ 1000 * w.qrowHi

private lemma qminPair_contradict {A : Matrix (Fin 4) (Fin 4) ℝ} (_hA : IsDoublyStochastic A)
    {p q : Fin 3} (hpq : p ≠ q)
    {rpLo rqLo rpHi rqHi tauNum zHi S_lo : Int}
    (hp_pos : 0 < rpLo) (hq_pos : 0 < rqLo)
    (htau0 : 334 ≤ tauNum) (htau1 : tauNum ≤ 1000) (hz0 : 0 ≤ zHi)
    (hp0 : toR rpLo ≤ walshZ A p p) (hp1 : walshZ A p p ≤ toR rpHi)
    (hq0 : toR rqLo ≤ walshZ A q q) (hq1 : walshZ A q q ≤ toR rqHi)
    (hzK : walshK A ≤ 2 * (toR zHi) ^ 2)
    (hv : qminPairOk rpLo rqLo rpHi rqHi tauNum zHi S_lo = true)
    (hp_small : rowSqNorm4 (walshY A) p ^ 2 ≤ ((tauNum : ℝ) / 1000) * walshZ A p p ^ 2)
    (hq_small : rowSqNorm4 (walshY A) q ^ 2 ≤ ((tauNum : ℝ) / 1000) * walshZ A q q ^ 2) :
    False := by
  unfold qminPairOk at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨_, hs_pos⟩, hSlo_pos⟩, hz_lt⟩, hS_bd⟩, hW_gt⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  set τ : ℝ := (tauNum : ℝ) / 1000
  have hc_nn : 0 ≤ (3 - 3 * τ) / 2 := by
    dsimp only [τ]
    have htauR : (tauNum : ℝ) ≤ 1000 := by exact_mod_cast htau1
    linarith
  have hRp : 0 < walshZ A p p := lt_of_lt_of_le (by unfold toR; exact div_pos (by exact_mod_cast hp_pos) hS) hp0
  have hRq : 0 < walshZ A q q := lt_of_lt_of_le (by unfold toR; exact div_pos (by exact_mod_cast hq_pos) hS) hq0
  have hYp_sq : walshY A p 0 ^ 2 + walshY A p 1 ^ 2 + walshY A p 2 ^ 2 = walshZ A p p := by
    simp [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hYq_sq : walshY A q 0 ^ 2 + walshY A q 1 ^ 2 + walshY A q 2 ^ 2 = walshZ A q q := by
    simp [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hp4 : walshY A p 0 ^ 4 + walshY A p 1 ^ 4 + walshY A p 2 ^ 4 ≤ τ * walshZ A p p ^ 2 := by
    have h4 : walshY A p 0 ^ 4 + walshY A p 1 ^ 4 + walshY A p 2 ^ 4 = rowSqNorm4 (walshY A) p ^ 2 := by
      rw [rowSqNorm4, Real.sq_sqrt (by positivity)]
    linarith
  have hq4 : walshY A q 0 ^ 4 + walshY A q 1 ^ 4 + walshY A q 2 ^ 4 ≤ τ * walshZ A q q ^ 2 := by
    have h4 : walshY A q 0 ^ 4 + walshY A q 1 ^ 4 + walshY A q 2 ^ 4 = rowSqNorm4 (walshY A) q ^ 2 := by
      rw [rowSqNorm4, Real.sq_sqrt (by positivity)]
    linarith
  have hminS := minority_sum_abs_dot hRp hRq hc_nn hYp_sq hYq_sq hp4 hq4
  have hshat_pos : 0 < 2 * ((3 - 3 * τ) / 2) ^ 2 - 1 := by
    dsimp only [τ]
    have h1 : (0 : ℝ) < (2 * (3000 - 3 * (tauNum : ℝ)) ^ 2 - 4000000 : ℝ) := by
      have hR : (0 : ℝ) < 2 * (3000 - 3 * (tauNum : ℝ)) * (3000 - 3 * (tauNum : ℝ)) - 4000000 := by exact_mod_cast hs_pos
      linarith
    have hid : 2 * ((3 - 3 * ((tauNum : ℝ) / 1000)) / 2) ^ 2 - 1 =
        (2 * (3000 - 3 * (tauNum : ℝ)) ^ 2 - 4000000) / 4000000 := by ring
    rw [hid]; positivity
  have hSlo_posR : 0 < toR S_lo := by unfold toR; exact div_pos (by exact_mod_cast hSlo_pos) hS
  have hSlo_le : toR S_lo ≤ (2 * ((3 - 3 * τ) / 2) ^ 2 - 1) * Real.sqrt (walshZ A p p * walshZ A q q) := by
    have hsq_R : (toR S_lo) ^ 2 ≤ ((2 * ((3 - 3 * τ) / 2) ^ 2 - 1) * Real.sqrt (toR rpLo * toR rqLo)) ^ 2 := by
      have hrlp : 0 ≤ toR rpLo * toR rqLo := mul_nonneg
        (by unfold toR; exact div_nonneg (by exact_mod_cast hp_pos.le) hS.le)
        (by unfold toR; exact div_nonneg (by exact_mod_cast hq_pos.le) hS.le)
      rw [mul_pow, Real.sq_sqrt hrlp]
      have hintR : (16000000000000 : ℝ) * (S_lo : ℝ) ^ 2 ≤
          ((2 * (3000 - 3 * (tauNum : ℝ)) ^ 2 - 4000000) : ℝ) ^ 2 * ((rpLo : ℝ) * (rqLo : ℝ)) := by
        have hR : (16000000000000 : ℝ) * (S_lo : ℝ) * (S_lo : ℝ) ≤
            (2 * (3000 - 3 * (tauNum : ℝ)) * (3000 - 3 * (tauNum : ℝ)) - 4000000) *
              (2 * (3000 - 3 * (tauNum : ℝ)) * (3000 - 3 * (tauNum : ℝ)) - 4000000) *
              (rpLo : ℝ) * (rqLo : ℝ) := by exact_mod_cast hS_bd
        linarith
      have hid1 : (toR S_lo) ^ 2 = (S_lo : ℝ) ^ 2 / (SCALE : ℝ) ^ 2 := by unfold toR; ring
      have hid2 : (2 * ((3 - 3 * τ) / 2) ^ 2 - 1) ^ 2 * (toR rpLo * toR rqLo) =
          (((2 * (3000 - 3 * (tauNum : ℝ)) ^ 2 - 4000000) : ℝ) ^ 2 * ((rpLo : ℝ) * (rqLo : ℝ))) /
            (16000000000000 * (SCALE : ℝ) ^ 2) := by
        dsimp only [τ]; unfold toR; field_simp [hS.ne']; try ring
      rw [hid1, hid2, le_div_iff₀ (by positivity)]
      have hdiv_eq : (S_lo : ℝ) ^ 2 / (SCALE : ℝ) ^ 2 * (16000000000000 * (SCALE : ℝ) ^ 2) = 16000000000000 * (S_lo : ℝ) ^ 2 := by field_simp [hS.ne']
      linarith
    have hsqrt_mono : Real.sqrt (toR rpLo * toR rqLo) ≤ Real.sqrt (walshZ A p p * walshZ A q q) := by
      refine Real.sqrt_le_sqrt (mul_le_mul hp0 hq0 (by unfold toR; exact div_nonneg (by exact_mod_cast hq_pos.le) hS.le) hRp.le)
    have hsub : toR S_lo ≤ (2 * ((3 - 3 * τ) / 2) ^ 2 - 1) * Real.sqrt (toR rpLo * toR rqLo) := by
      have hr_nn : 0 ≤ (2 * ((3 - 3 * τ) / 2) ^ 2 - 1) * Real.sqrt (toR rpLo * toR rqLo) :=
        mul_nonneg hshat_pos.le (Real.sqrt_nonneg _)
      nlinarith
    exact hsub.trans (mul_le_mul_of_nonneg_left hsqrt_mono hshat_pos.le)
  set a := walshY A p 0 * walshY A q 0
  set b := walshY A p 1 * walshY A q 1
  set c := walshY A p 2 * walshY A q 2
  set S_true := |a| + |b| + |c|
  have hS_ge : toR S_lo ≤ S_true := hSlo_le.trans hminS
  have hzpq : (a + b + c) ^ 2 ≤ walshK A / 2 := by
    have hZpq : walshZ A p q = a + b + c := by
      simp [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, a, b, c]
    have hK_off : ∀ i j : Fin 3, i ≠ j → walshZ A i j ^ 2 ≤ walshK A / 2 := by
      have hKdef : walshK A = 2 * (walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2) := rfl
      have hsym : ∀ u v : Fin 3, walshZ A u v = walshZ A v u := walshZ_symm A
      have h01 := sq_nonneg (walshZ A 0 1)
      have h02 := sq_nonneg (walshZ A 0 2)
      have h12 := sq_nonneg (walshZ A 1 2)
      rw [hKdef]
      refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
      · intro h; exact absurd rfl h
      · intro _; linarith only [h02, h12]
      · intro _; linarith only [h01, h12]
      · intro _; rw [hsym 1 0]; linarith only [h02, h12]
      · intro h; exact absurd rfl h
      · intro _; linarith only [h01, h02]
      · intro _; rw [hsym 2 0]; linarith only [h01, h12]
      · intro _; rw [hsym 2 1]; linarith only [h01, h02]
      · intro h; exact absurd rfl h
    rw [← hZpq]; exact hK_off p q hpq
  have hz_le : |a + b + c| ≤ toR zHi := by
    have hz_nn : 0 ≤ toR zHi := toR_mono hz0 |>.trans_eq' (by simp [toR])
    have hsqz : (a + b + c) ^ 2 ≤ (toR zHi) ^ 2 := by linarith only [hzpq, hzK]
    rw [abs_le]; constructor <;> nlinarith only [hsqz, hz_nn]
  have hz_ltR : toR zHi < toR S_lo := by
    unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast hz_lt) hS
  have hlbW := three_sum_sq_lb_of_Slo (rfl : |a| + |b| + |c| = S_true) hS_ge hSlo_posR hz_le hz_ltR
  have hubW : a ^ 2 + b ^ 2 + c ^ 2 ≤ τ * toR rpHi * toR rqHi := by
    have hcs_w : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤
        (walshY A p 0 ^ 4 + walshY A p 1 ^ 4 + walshY A p 2 ^ 4) *
        (walshY A q 0 ^ 4 + walshY A q 1 ^ 4 + walshY A q 2 ^ 4) := by
      dsimp only [a, b, c]
      nlinarith only [sq_nonneg (walshY A p 0 ^ 2 * walshY A q 1 ^ 2 - walshY A p 1 ^ 2 * walshY A q 0 ^ 2),
        sq_nonneg (walshY A p 0 ^ 2 * walshY A q 2 ^ 2 - walshY A p 2 ^ 2 * walshY A q 0 ^ 2),
        sq_nonneg (walshY A p 1 ^ 2 * walshY A q 2 ^ 2 - walshY A p 2 ^ 2 * walshY A q 1 ^ 2)]
    have hmul : (walshY A p 0 ^ 4 + walshY A p 1 ^ 4 + walshY A p 2 ^ 4) *
        (walshY A q 0 ^ 4 + walshY A q 1 ^ 4 + walshY A q 2 ^ 4) ≤ (τ * walshZ A p p * walshZ A q q) ^ 2 := by
      have h1 : (τ * walshZ A p p ^ 2) * (τ * walshZ A q q ^ 2) = (τ * walshZ A p p * walshZ A q q) ^ 2 := by ring
      have hp4_nn : 0 ≤ walshY A p 0 ^ 4 + walshY A p 1 ^ 4 + walshY A p 2 ^ 4 := by positivity
      have hq4_nn : 0 ≤ walshY A q 0 ^ 4 + walshY A q 1 ^ 4 + walshY A q 2 ^ 4 := by positivity
      calc _ ≤ (τ * walshZ A p p ^ 2) * (τ * walshZ A q q ^ 2) :=
            mul_le_mul hp4 hq4 hq4_nn (by positivity)
        _ = _ := h1
    have hw_nn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
    have hw_le : a ^ 2 + b ^ 2 + c ^ 2 ≤ τ * walshZ A p p * walshZ A q q := by
      have htr_nn : 0 ≤ τ * walshZ A p p * walshZ A q q := by positivity
      nlinarith only [hcs_w.trans hmul, hw_nn, htr_nn]
    have hτ_nn : 0 ≤ τ := by
      dsimp only [τ]
      have : (334 : ℝ) ≤ (tauNum : ℝ) := by exact_mod_cast htau0
      linarith
    exact hw_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp1 hτ_nn) hq1 hRq.le (mul_nonneg hτ_nn (hRp.le.trans hp1)))
  -- Contradicts hW_gt!
  set zm3 := min (3 * zHi) S_lo
  have hzm_eq : min (toR zHi) (toR S_lo / 3) = (zm3 : ℝ) / (3 * (SCALE : ℝ)) := by
    dsimp only [zm3]; unfold toR
    rw [Int.cast_min]; push_cast
    rcases min_cases (3 * (zHi : ℝ)) (S_lo : ℝ) with ⟨hm, hle⟩ | ⟨hm, hlt⟩
    · have hmin : (zHi : ℝ) / (SCALE : ℝ) ≤ (S_lo : ℝ) / (SCALE : ℝ) / 3 := by
        rw [show (S_lo : ℝ) / (SCALE : ℝ) / 3 = (S_lo : ℝ) / (3 * (SCALE : ℝ)) by ring,
          div_le_div_iff₀ hS (by positivity)]
        nlinarith only [hle, hS]
      rw [hm, min_eq_left hmin]; field_simp [hS.ne']; try ring
    · have hmin : (S_lo : ℝ) / (SCALE : ℝ) / 3 ≤ (zHi : ℝ) / (SCALE : ℝ) := by
        rw [show (S_lo : ℝ) / (SCALE : ℝ) / 3 = (S_lo : ℝ) / (3 * (SCALE : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) hS]
        nlinarith only [hlt, hS]
      rw [hm, min_eq_right hmin]; field_simp [hS.ne']; try ring
  have hgtR : 72 * (tauNum : ℝ) * (rpHi : ℝ) * (rqHi : ℝ) <
      1000 * (27 * (S_lo : ℝ) ^ 2 - 6 * (S_lo : ℝ) * (zm3 : ℝ) + 3 * (zm3 : ℝ) ^ 2) := by
    have hR : 72 * (tauNum : ℝ) * (rpHi : ℝ) * (rqHi : ℝ) <
        1000 * (27 * (S_lo : ℝ) * (S_lo : ℝ) - 6 * (S_lo : ℝ) * (zm3 : ℝ) + 3 * (zm3 : ℝ) * (zm3 : ℝ)) := by
      exact_mod_cast hW_gt
    linarith
  have hidL : (3 * (toR S_lo) ^ 2 - 2 * toR S_lo * ((zm3 : ℝ) / (3 * (SCALE : ℝ))) +
      3 * ((zm3 : ℝ) / (3 * (SCALE : ℝ))) ^ 2) / 8 =
      (27 * (S_lo : ℝ) ^ 2 - 6 * (S_lo : ℝ) * (zm3 : ℝ) + 3 * (zm3 : ℝ) ^ 2) / (72 * (SCALE : ℝ) ^ 2) := by
    unfold toR; field_simp [hS.ne']; try ring
  have hidR : τ * toR rpHi * toR rqHi =
      72 * (tauNum : ℝ) * (rpHi : ℝ) * (rqHi : ℝ) / (72000 * (SCALE : ℝ) ^ 2) := by
    dsimp only [τ]; unfold toR; field_simp [hS.ne']; try ring
  dsimp only at hlbW
  rw [hzm_eq, hidL] at hlbW
  rw [hidR] at hubW
  have hcomb : 72 * (tauNum : ℝ) * (rpHi : ℝ) * (rqHi : ℝ) / (72000 * (SCALE : ℝ) ^ 2) ≥
      (27 * (S_lo : ℝ) ^ 2 - 6 * (S_lo : ℝ) * (zm3 : ℝ) + 3 * (zm3 : ℝ) ^ 2) / (72 * (SCALE : ℝ) ^ 2) :=
    hlbW.trans hubW
  have hcomb2 : 1000 * (27 * (S_lo : ℝ) ^ 2 - 6 * (S_lo : ℝ) * (zm3 : ℝ) + 3 * (zm3 : ℝ) ^ 2) ≤
      72 * (tauNum : ℝ) * (rpHi : ℝ) * (rqHi : ℝ) := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)] at hcomb
    have hmulS : (1000 * (27 * (S_lo : ℝ) ^ 2 - 6 * (S_lo : ℝ) * (zm3 : ℝ) + 3 * (zm3 : ℝ) ^ 2)) * (72 * (SCALE : ℝ) ^ 2) ≤
        (72 * (tauNum : ℝ) * (rpHi : ℝ) * (rqHi : ℝ)) * (72 * (SCALE : ℝ) ^ 2) := by
      linarith only [hcomb]
    exact le_of_mul_le_mul_right hmulS (by positivity)
  linarith only [hgtR, hcomb2]

lemma qrowMinValid_sound {B : Box4} {w : QrowMinWit} (hv : qrowMinValid B w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) :
    432 * (SCALE : ℝ) ^ 2 * Qrow (walshY A) ≤ (w.qrowHi : ℝ) := by
  unfold qrowMinValid at hv
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  split_ifs at hv with hnm
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hqa, hqb⟩, hqc⟩, hsum⟩
    have ha := qStarIvValid_sound hqa hIn.1 hIn.2.1
    have hb := qStarIvValid_sound hqb hIn.2.2.1 hIn.2.2.2.1
    have hc := qStarIvValid_sound hqc hIn.2.2.2.2.1 hIn.2.2.2.2.2.1
    have hQr := Qrow_le_sum_qStar hA
    rw [Fin.sum_univ_three] at hQr
    have hsumR : (w.qa : ℝ) + (w.qb : ℝ) + (w.qc : ℝ) ≤ (w.qrowHi : ℝ) := by
      exact_mod_cast hsum
    have h1 := mul_le_mul_of_nonneg_left hQr (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, hb0⟩, hc0⟩, htau0⟩, htau1⟩, hz0⟩, hz2⟩, hp01⟩, hp02⟩, hp12⟩, hbd⟩
    set τ : ℝ := (w.tauNum : ℝ) / 1000
    have hK_le : walshK A ≤ 2 * (toR w.zHi) ^ 2 := by
      have hz2R : (B.kHi : ℝ) * (SCALE : ℝ) ≤ 2 * (w.zHi : ℝ) ^ 2 := by
        have hR : (B.kHi : ℝ) * (SCALE : ℝ) ≤ 2 * (w.zHi : ℝ) * (w.zHi : ℝ) := by exact_mod_cast hz2
        linarith
      have hk1 : toR B.kHi ≤ 2 * (toR w.zHi) ^ 2 := by
        rw [show 2 * (toR w.zHi) ^ 2 = 2 * (w.zHi : ℝ) ^ 2 / (SCALE : ℝ) ^ 2 by unfold toR; ring]
        unfold toR; rw [div_le_div_iff₀ hS (by positivity)]
        nlinarith only [hz2R, hS]
      exact hIn.2.2.2.2.2.2.2.trans hk1
    have hnot01 : ¬ (rowSqNorm4 (walshY A) 0 ^ 2 ≤ τ * walshZ A 0 0 ^ 2 ∧
        rowSqNorm4 (walshY A) 1 ^ 2 ≤ τ * walshZ A 1 1 ^ 2) := fun ⟨hs0, hs1⟩ =>
      qminPair_contradict hA (by decide : (0 : Fin 3) ≠ 1) ha0 hb0 htau0 htau1 hz0
        hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2.1 hK_le hp01 hs0 hs1
    have hnot02 : ¬ (rowSqNorm4 (walshY A) 0 ^ 2 ≤ τ * walshZ A 0 0 ^ 2 ∧
        rowSqNorm4 (walshY A) 2 ^ 2 ≤ τ * walshZ A 2 2 ^ 2) := fun ⟨hs0, hs2⟩ =>
      qminPair_contradict hA (by decide : (0 : Fin 3) ≠ 2) ha0 hc0 htau0 htau1 hz0
        hIn.1 hIn.2.1 hIn.2.2.2.2.1 hIn.2.2.2.2.2.1 hK_le hp02 hs0 hs2
    have hnot12 : ¬ (rowSqNorm4 (walshY A) 1 ^ 2 ≤ τ * walshZ A 1 1 ^ 2 ∧
        rowSqNorm4 (walshY A) 2 ^ 2 ≤ τ * walshZ A 2 2 ^ 2) := fun ⟨hs1, hs2⟩ =>
      qminPair_contradict hA (by decide : (1 : Fin 3) ≠ 2) hb0 hc0 htau0 htau1 hz0
        hIn.2.2.1 hIn.2.2.2.1 hIn.2.2.2.2.1 hIn.2.2.2.2.2.1 hK_le hp12 hs1 hs2
    have hthird : ∀ i : Fin 3, walshZ A i i ^ 2 / 3 ≤ rowSqNorm4 (walshY A) i ^ 2 := fun i => by
      have hs := rowSqNorm4_sq A i
      have hZi : walshY A i 0 ^ 2 + walshY A i 1 ^ 2 + walshY A i 2 ^ 2 = walshZ A i i := by
        simp [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
      rw [hs, ← hZi]
      nlinarith only [sq_nonneg (walshY A i 0 ^ 2 - walshY A i 1 ^ 2),
        sq_nonneg (walshY A i 0 ^ 2 - walshY A i 2 ^ 2),
        sq_nonneg (walshY A i 1 ^ 2 - walshY A i 2 ^ 2)]
    have haLo_nn : 0 ≤ toR B.aLo := toR_mono ha0.le |>.trans_eq' (by simp [toR])
    have hbLo_nn : 0 ≤ toR B.bLo := toR_mono hb0.le |>.trans_eq' (by simp [toR])
    have hcLo_nn : 0 ≤ toR B.cLo := toR_mono hc0.le |>.trans_eq' (by simp [toR])
    have ha_nn : 0 ≤ walshZ A 0 0 := haLo_nn.trans hIn.1
    have hb_nn : 0 ≤ walshZ A 1 1 := hbLo_nn.trans hIn.2.2.1
    have hc_nn : 0 ≤ walshZ A 2 2 := hcLo_nn.trans hIn.2.2.2.2.1
    have hτ13 : 1 / 3 ≤ τ := by
      dsimp only [τ]
      have htauR : (334 : ℝ) ≤ (w.tauNum : ℝ) := by exact_mod_cast htau0
      linarith
    have hsum_4 : (toR B.aLo) ^ 2 / 3 + τ * ((toR B.bLo) ^ 2 + (toR B.cLo) ^ 2) ≤
        rowSqNorm4 (walshY A) 0 ^ 2 + rowSqNorm4 (walshY A) 1 ^ 2 + rowSqNorm4 (walshY A) 2 ^ 2 := by
      have ha_ge : toR B.aLo ^ 2 ≤ walshZ A 0 0 ^ 2 := by nlinarith [hIn.1]
      have hb_ge : toR B.bLo ^ 2 ≤ walshZ A 1 1 ^ 2 := by nlinarith [hIn.2.2.1]
      have hc_ge : toR B.cLo ^ 2 ≤ walshZ A 2 2 ^ 2 := by nlinarith [hIn.2.2.2.2.1]
      have hab_sq : walshZ A 1 1 ^ 2 ≤ walshZ A 0 0 ^ 2 := by nlinarith
      have hac_sq : walshZ A 2 2 ^ 2 ≤ walshZ A 0 0 ^ 2 := by nlinarith
      have hτ_nn : 0 ≤ τ := by linarith
      have hsub1 : walshZ A 0 0 ^ 2 / 3 + τ * (walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2) ≤
          τ * walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 / 3 + τ * walshZ A 2 2 ^ 2 := by
        have : (τ - 1 / 3) * (walshZ A 0 0 ^ 2 - walshZ A 1 1 ^ 2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        linarith
      have hsub2 : walshZ A 0 0 ^ 2 / 3 + τ * (walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2) ≤
          τ * walshZ A 0 0 ^ 2 + τ * walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 / 3 := by
        have : (τ - 1 / 3) * (walshZ A 0 0 ^ 2 - walshZ A 2 2 ^ 2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        linarith
      have hbase : (toR B.aLo) ^ 2 / 3 + τ * ((toR B.bLo) ^ 2 + (toR B.cLo) ^ 2) ≤
          walshZ A 0 0 ^ 2 / 3 + τ * (walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hb_ge hτ_nn, mul_le_mul_of_nonneg_left hc_ge hτ_nn]
      rcases le_or_gt (rowSqNorm4 (walshY A) 0 ^ 2) (τ * walshZ A 0 0 ^ 2) with h0 | h0
      · have h1 : τ * walshZ A 1 1 ^ 2 < rowSqNorm4 (walshY A) 1 ^ 2 := lt_of_not_ge fun h => hnot01 ⟨h0, h⟩
        have h2 : τ * walshZ A 2 2 ^ 2 < rowSqNorm4 (walshY A) 2 ^ 2 := lt_of_not_ge fun h => hnot02 ⟨h0, h⟩
        linarith [hthird 0]
      · rcases le_or_gt (rowSqNorm4 (walshY A) 1 ^ 2) (τ * walshZ A 1 1 ^ 2) with h1 | h1
        · have h2 : τ * walshZ A 2 2 ^ 2 < rowSqNorm4 (walshY A) 2 ^ 2 := lt_of_not_ge fun h => hnot12 ⟨h1, h⟩
          linarith [hthird 1]
        · linarith [hthird 2]
    have hQr_eq : 2 * Qrow (walshY A) = (walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2) -
        (rowSqNorm4 (walshY A) 0 ^ 2 + rowSqNorm4 (walshY A) 1 ^ 2 + rowSqNorm4 (walshY A) 2 ^ 2) := by
      have r0 := rowSqNorm4_sq A 0; have r1 := rowSqNorm4_sq A 1; have r2 := rowSqNorm4_sq A 2
      simp only [Qrow, Fin.sum_univ_three]; linarith
    have hD_le : walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 ≤
        toR B.aHi ^ 2 + toR B.bHi ^ 2 + toR B.cHi ^ 2 := by
      nlinarith [hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1]
    have hQr_le : Qrow (walshY A) ≤
        (toR B.aHi ^ 2 + toR B.bHi ^ 2 + toR B.cHi ^ 2 - (toR B.aLo ^ 2 / 3 + τ * (toR B.bLo ^ 2 + toR B.cLo ^ 2))) / 2 := by
      linarith
    have hbdR : (1000 : ℝ) * (216 * ((B.aHi : ℝ) ^ 2 + (B.bHi : ℝ) ^ 2 + (B.cHi : ℝ) ^ 2) - 72 * (B.aLo : ℝ) ^ 2) -
        216 * (w.tauNum : ℝ) * ((B.bLo : ℝ) ^ 2 + (B.cLo : ℝ) ^ 2) ≤ 1000 * (w.qrowHi : ℝ) := by
      have hR : (1000 : ℝ) * (216 * ((B.aHi : ℝ) * (B.aHi : ℝ) + (B.bHi : ℝ) * (B.bHi : ℝ) + (B.cHi : ℝ) * (B.cHi : ℝ)) -
          72 * (B.aLo : ℝ) * (B.aLo : ℝ)) - 216 * (w.tauNum : ℝ) * ((B.bLo : ℝ) * (B.bLo : ℝ) + (B.cLo : ℝ) * (B.cLo : ℝ)) ≤
          1000 * (w.qrowHi : ℝ) := by exact_mod_cast hbd
      linarith
    have hid : 432 * (SCALE : ℝ) ^ 2 *
        ((toR B.aHi ^ 2 + toR B.bHi ^ 2 + toR B.cHi ^ 2 -
          (toR B.aLo ^ 2 / 3 + τ * (toR B.bLo ^ 2 + toR B.cLo ^ 2))) / 2) =
        ((1000 : ℝ) * (216 * ((B.aHi : ℝ) ^ 2 + (B.bHi : ℝ) ^ 2 + (B.cHi : ℝ) ^ 2) - 72 * (B.aLo : ℝ) ^ 2) -
          216 * (w.tauNum : ℝ) * ((B.bLo : ℝ) ^ 2 + (B.cLo : ℝ) ^ 2)) / 1000 := by
      dsimp only [τ]; unfold toR; field_simp [hS.ne']; try ring
    have h1 := mul_le_mul_of_nonneg_left hQr_le (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    linarith



/-! ### `L_cs` / `L_cs2` Permanent Penalty, `pcol`, `chk2`, `Phi1`, and `Dcol` -/

def csPenValid (cHi mHi mqUb lam csPen : Int) : Bool :=
  0 ≤ cHi && 0 ≤ mHi && 0 ≤ mqUb && 0 < lam && 0 ≤ csPen &&
  let M4 := 432 * mHi
  let qCap := min (2 * mqUb) M4
  let Rrem := M4 - qCap
  let A := 432 * cHi * SCALE
  let X := 8 * csPen
  0 ≤ X - lam * qCap && 0 ≤ X &&
  if A == 0 then true
  else
    (9 * A ≤ lam * (X - lam * M4)) ||
    (9 * A ≤ lam * lam * Rrem && 36 * A * Rrem ≤ (X - lam * qCap) * (X - lam * qCap)) ||
    (lam * lam * M4 ≤ 9 * A && 36 * A * M4 ≤ X * X)

private lemma csPen_quad_aux {A_R M4 qCapR X_R lam y : ℝ}
    (hA_pos : 0 < A_R) (hlam_pos : 0 < lam) (hX_nn : 0 ≤ X_R)
    (hy_nn : 0 ≤ y) (hy_cap : y ≤ qCapR) (hq_le : qCapR ≤ M4)
    (hX1R : lam * qCapR ≤ X_R)
    (hbr : (9 * A_R ≤ lam * (X_R - lam * M4)) ∨
      (9 * A_R ≤ lam ^ 2 * (M4 - qCapR) ∧ 36 * A_R * (M4 - qCapR) ≤ (X_R - lam * qCapR) ^ 2) ∨
      (lam ^ 2 * M4 ≤ 9 * A_R ∧ 36 * A_R * M4 ≤ X_R ^ 2)) :
    6 * Real.sqrt (A_R * (M4 - y)) + lam * y ≤ X_R := by
  have hy_M4 : y ≤ M4 := hy_cap.trans hq_le
  have hMy_nn : 0 ≤ M4 - y := sub_nonneg.mpr hy_M4
  set t := Real.sqrt (A_R * (M4 - y))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = A_R * (M4 - y) := Real.sq_sqrt (mul_nonneg hA_pos.le hMy_nn)
  have hy_eq : A_R * y = A_R * M4 - t ^ 2 := by linarith only [ht2]
  have hid : A_R * (X_R - (6 * t + lam * y)) = lam * t ^ 2 - 6 * A_R * t + A_R * (X_R - lam * M4) := by
    calc A_R * (X_R - (6 * t + lam * y))
      _ = A_R * X_R - 6 * A_R * t - lam * (A_R * y) := by ring
      _ = A_R * X_R - 6 * A_R * t - lam * (A_R * M4 - t ^ 2) := by rw [hy_eq]
      _ = lam * t ^ 2 - 6 * A_R * t + A_R * (X_R - lam * M4) := by ring
  have htarget : 0 ≤ A_R * (X_R - (6 * t + lam * y)) := by
    rw [hid]
    set Rrem := M4 - qCapR
    have hRrem_nn : 0 ≤ Rrem := sub_nonneg.mpr hq_le
    have hM4_nn : 0 ≤ M4 := hy_nn.trans hy_M4
    have ht_lo : A_R * Rrem ≤ t ^ 2 := by
      rw [ht2]; exact mul_le_mul_of_nonneg_left (by dsimp only [Rrem]; linarith only [hy_cap]) hA_pos.le
    have ht_hi : t ^ 2 ≤ A_R * M4 := by
      rw [ht2]; exact mul_le_mul_of_nonneg_left (by linarith only [hy_nn]) hA_pos.le
    rcases hbr with hdisc | ⟨h1R, h2R⟩ | ⟨h1R, h2R⟩
    · have hlam_id : lam * (lam * t ^ 2 - 6 * A_R * t + A_R * (X_R - lam * M4)) =
          (lam * t - 3 * A_R) ^ 2 + A_R * (lam * (X_R - lam * M4) - 9 * A_R) := by ring
      have hpos : 0 ≤ (lam * t - 3 * A_R) ^ 2 + A_R * (lam * (X_R - lam * M4) - 9 * A_R) := by
        nlinarith only [sq_nonneg (lam * t - 3 * A_R), hdisc, hA_pos]
      rw [← hlam_id] at hpos
      exact nonneg_of_mul_nonneg_right hpos hlam_pos
    · set t0 := Real.sqrt (A_R * Rrem)
      have ht0_nn : 0 ≤ t0 := Real.sqrt_nonneg _
      have ht0_2 : t0 ^ 2 = A_R * Rrem := Real.sq_sqrt (mul_nonneg hA_pos.le hRrem_nn)
      have ht0_le : t0 ≤ t := Real.sqrt_le_sqrt (ht2.symm ▸ ht_lo)
      have h3A_t0 : 3 * A_R ≤ lam * t0 := by
        have hlt0_2 : (lam * t0) ^ 2 = A_R * (lam ^ 2 * Rrem) := by
          calc (lam * t0) ^ 2 = lam ^ 2 * t0 ^ 2 := by ring
            _ = lam ^ 2 * (A_R * Rrem) := by rw [ht0_2]
            _ = A_R * (lam ^ 2 * Rrem) := by ring
        have hsq3 : (3 * A_R) ^ 2 ≤ (lam * t0) ^ 2 := by
          calc (3 * A_R) ^ 2 = A_R * (9 * A_R) := by ring
            _ ≤ A_R * (lam ^ 2 * Rrem) := mul_le_mul_of_nonneg_left h1R hA_pos.le
            _ = (lam * t0) ^ 2 := hlt0_2.symm
        have hlt0_nn : 0 ≤ lam * t0 := mul_nonneg hlam_pos.le ht0_nn
        nlinarith only [hsq3, hA_pos, hlt0_nn]
      have h6t0 : 6 * t0 ≤ X_R - lam * qCapR := by
        have hXrem : 0 ≤ X_R - lam * qCapR := sub_nonneg.mpr hX1R
        have hsq6 : (6 * t0) ^ 2 ≤ (X_R - lam * qCapR) ^ 2 := by
          calc (6 * t0) ^ 2 = 36 * t0 ^ 2 := by ring
            _ = 36 * (A_R * Rrem) := by rw [ht0_2]
            _ = 36 * A_R * Rrem := by ring
            _ ≤ (X_R - lam * qCapR) ^ 2 := h2R
        nlinarith only [hsq6, ht0_nn, hXrem]
      have hg0 : 0 ≤ lam * t0 ^ 2 - 6 * A_R * t0 + A_R * (X_R - lam * M4) := by
        have hid0 : lam * t0 ^ 2 - 6 * A_R * t0 + A_R * (X_R - lam * M4) =
            A_R * (X_R - lam * qCapR - 6 * t0) := by rw [ht0_2]; dsimp only [Rrem]; ring
        rw [hid0]; exact mul_nonneg hA_pos.le (by linarith only [h6t0])
      have hdiff : (lam * t ^ 2 - 6 * A_R * t + A_R * (X_R - lam * M4)) -
          (lam * t0 ^ 2 - 6 * A_R * t0 + A_R * (X_R - lam * M4)) =
          (t - t0) * (lam * (t + t0) - 6 * A_R) := by ring
      have hpos : 0 ≤ (t - t0) * (lam * (t + t0) - 6 * A_R) := by
        have h2t : 2 * t0 ≤ t + t0 := by linarith only [ht0_le]
        have hmul : lam * (2 * t0) ≤ lam * (t + t0) := mul_le_mul_of_nonneg_left h2t hlam_pos.le
        exact mul_nonneg (sub_nonneg.mpr ht0_le) (by linarith only [h3A_t0, hmul])
      linarith only [hg0, hdiff, hpos]
    · set t1 := Real.sqrt (A_R * M4)
      have ht1_nn : 0 ≤ t1 := Real.sqrt_nonneg _
      have ht1_2 : t1 ^ 2 = A_R * M4 := Real.sq_sqrt (mul_nonneg hA_pos.le hM4_nn)
      have ht_le_t1 : t ≤ t1 := Real.sqrt_le_sqrt (ht2.symm ▸ ht_hi)
      have h3A_t1 : lam * t1 ≤ 3 * A_R := by
        have hlt1_2 : (lam * t1) ^ 2 = A_R * (lam ^ 2 * M4) := by
          calc (lam * t1) ^ 2 = lam ^ 2 * t1 ^ 2 := by ring
            _ = lam ^ 2 * (A_R * M4) := by rw [ht1_2]
            _ = A_R * (lam ^ 2 * M4) := by ring
        have hsq3 : (lam * t1) ^ 2 ≤ (3 * A_R) ^ 2 := by
          calc (lam * t1) ^ 2 = A_R * (lam ^ 2 * M4) := hlt1_2
            _ ≤ A_R * (9 * A_R) := mul_le_mul_of_nonneg_left h1R hA_pos.le
            _ = (3 * A_R) ^ 2 := by ring
        have hlt1_nn : 0 ≤ lam * t1 := mul_nonneg hlam_pos.le ht1_nn
        nlinarith only [hsq3, hA_pos, hlt1_nn]
      have h6t1 : 6 * t1 ≤ X_R := by
        have hsq6 : (6 * t1) ^ 2 ≤ X_R ^ 2 := by
          calc (6 * t1) ^ 2 = 36 * t1 ^ 2 := by ring
            _ = 36 * (A_R * M4) := by rw [ht1_2]
            _ = 36 * A_R * M4 := by ring
            _ ≤ X_R ^ 2 := h2R
        nlinarith only [hsq6, ht1_nn, hX_nn]
      have hg1 : 0 ≤ lam * t1 ^ 2 - 6 * A_R * t1 + A_R * (X_R - lam * M4) := by
        have hid1 : lam * t1 ^ 2 - 6 * A_R * t1 + A_R * (X_R - lam * M4) =
            A_R * (X_R - 6 * t1) := by rw [ht1_2]; ring
        rw [hid1]; exact mul_nonneg hA_pos.le (by linarith only [h6t1])
      have hdiff : (lam * t ^ 2 - 6 * A_R * t + A_R * (X_R - lam * M4)) -
          (lam * t1 ^ 2 - 6 * A_R * t1 + A_R * (X_R - lam * M4)) =
          (t1 - t) * (6 * A_R - lam * (t1 + t)) := by ring
      have hpos : 0 ≤ (t1 - t) * (6 * A_R - lam * (t1 + t)) := by
        have h2t : t1 + t ≤ 2 * t1 := by linarith only [ht_le_t1]
        have hmul : lam * (t1 + t) ≤ lam * (2 * t1) := mul_le_mul_of_nonneg_left h2t hlam_pos.le
        exact mul_nonneg (sub_nonneg.mpr ht_le_t1) (by linarith only [h3A_t1, hmul])
      linarith only [hg1, hdiff, hpos]
  have hres := nonneg_of_mul_nonneg_right htarget hA_pos
  linarith only [hres]

lemma csPenValid_sound {cHi mHi mqUb lam csPen : Int}
    (hv : csPenValid cHi mHi mqUb lam csPen = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hc_bd : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 ≤ toR cHi *
      (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2))
    (hm_bd : walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2 +
      walshK A / 2 ≤ (mHi : ℝ) / (SCALE : ℝ) ^ 2)
    (hq_bd : 432 * (SCALE : ℝ) ^ 2 * Qcol (walshY A) ≤ (mqUb : ℝ)) :
    3 / 4 * |(walshY A).permanent| + (lam : ℝ) / 4 * Qcol (walshY A) ≤
      (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
  unfold csPenValid at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hc0, hm0⟩, hmq0⟩, hlam⟩, hP0⟩, ⟨⟨hX1, hX0⟩, hbr⟩⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  set Y := walshY A
  set e2 := walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2
  set e3 := walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2
  have hQnn : 0 ≤ Qcol Y := by
    unfold Qcol; positivity
  have hQ_sos := Qcol_le_half_e2_add_quarter_K A
  have h2Q : 2 * Qcol Y ≤ e2 + walshK A / 2 := by linarith
  have he2m : e2_mul_perm_sq_le A = e2_mul_perm_sq_le A := rfl
  have hperm_cs := e2_mul_perm_sq_le A
  -- Derive |per Y|^2 <= (cHi / S) * (mHi / S^2 - 2 * Qcol Y)
  have hZ0_nn : 0 ≤ walshZ A 0 0 := by
    have := walshZ_quad_bounds hA (fun i => if i = 0 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.1
  have hZ1_nn : 0 ≤ walshZ A 1 1 := by
    have := walshZ_quad_bounds hA (fun i => if i = 1 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.1
  have hZ2_nn : 0 ≤ walshZ A 2 2 := by
    have := walshZ_quad_bounds hA (fun i => if i = 2 then 1 else 0)
    simpa [walshZ, walshY, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this.1
  have he2_nn : 0 ≤ e2 := by dsimp only [e2]; positivity
  have hperm_sq : Y.permanent ^ 2 ≤ toR cHi * ((mHi : ℝ) / (SCALE : ℝ) ^ 2 - 2 * Qcol Y) := by
    rcases eq_or_lt_of_le he2_nn with he2z | he2pos
    · have h01 : walshZ A 0 0 * walshZ A 1 1 = 0 := by dsimp only [e2] at he2z; nlinarith [mul_nonneg hZ0_nn hZ2_nn, mul_nonneg hZ1_nn hZ2_nn]
      have h02 : walshZ A 0 0 * walshZ A 2 2 = 0 := by dsimp only [e2] at he2z; nlinarith [mul_nonneg hZ0_nn hZ1_nn, mul_nonneg hZ1_nn hZ2_nn]
      have h12 : walshZ A 1 1 * walshZ A 2 2 = 0 := by dsimp only [e2] at he2z; nlinarith [mul_nonneg hZ0_nn hZ1_nn, mul_nonneg hZ0_nn hZ2_nn]
      -- At least two of Z 0 0, Z 1 1, Z 2 2 are 0 => at least two rows of Y are identically 0 => per Y = 0!
      have hrow0 : ∀ i : Fin 3, walshZ A i i = 0 → ∀ j : Fin 3, Y i j = 0 := by
        intro i hi
        have hZi : Y i 0 ^ 2 + Y i 1 ^ 2 + Y i 2 ^ 2 = walshZ A i i := by
          simp [walshZ, Y, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
        have h0 : Y i 0 = 0 := by nlinarith only [hZi, hi, sq_nonneg (Y i 1), sq_nonneg (Y i 2)]
        have h1 : Y i 1 = 0 := by nlinarith only [hZi, hi, sq_nonneg (Y i 0), sq_nonneg (Y i 2)]
        have h2 : Y i 2 = 0 := by nlinarith only [hZi, hi, sq_nonneg (Y i 0), sq_nonneg (Y i 1)]
        exact forall_fin3 h0 h1 h2
      have hper0 : Y.permanent = 0 := by
        simp only [permanent_fin3]
        rcases mul_eq_zero.mp h01 with hz0 | hz1
        · have := hrow0 0 hz0; simp [this]
        · have := hrow0 1 hz1; simp [this]
      rw [hper0, zero_pow (by norm_num)]
      have hc0R : 0 ≤ toR cHi := toR_mono hc0 |>.trans_eq' (by simp [toR])
      have hrem : 0 ≤ (mHi : ℝ) / (SCALE : ℝ) ^ 2 - 2 * Qcol Y := by linarith
      exact mul_nonneg hc0R hrem
    · have hrem_nn : 0 ≤ e2 + walshK A / 2 - 2 * Qcol Y := by linarith
      have h1 : e2 * Y.permanent ^ 2 ≤ (toR cHi * e2) * (e2 + walshK A / 2 - 2 * Qcol Y) :=
        hperm_cs.trans (mul_le_mul_of_nonneg_right hc_bd hrem_nn)
      have h2 : (toR cHi * e2) * (e2 + walshK A / 2 - 2 * Qcol Y) ≤
          (toR cHi * e2) * ((mHi : ℝ) / (SCALE : ℝ) ^ 2 - 2 * Qcol Y) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (toR_mono hc0 |>.trans_eq' (by simp [toR])) he2_nn)
      have h3 : e2 * Y.permanent ^ 2 ≤ e2 * (toR cHi * ((mHi : ℝ) / (SCALE : ℝ) ^ 2 - 2 * Qcol Y)) := by
        linarith
      exact le_of_mul_le_mul_left h3 he2pos
  set M4 := (432 * (mHi : ℝ))
  set y : ℝ := 2 * (432 * (SCALE : ℝ) ^ 2 * Qcol Y)
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hy_le1 : y ≤ 2 * (mqUb : ℝ) := by dsimp only [y]; linarith only [hq_bd]
  have hy_le2 : y ≤ M4 := by
    dsimp only [y, M4]
    have : 2 * Qcol Y ≤ (mHi : ℝ) / (SCALE : ℝ) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    have hid : 432 * (SCALE : ℝ) ^ 2 * ((mHi : ℝ) / (SCALE : ℝ) ^ 2) = 432 * (mHi : ℝ) := by
      field_simp [hS.ne']
    linarith
  have hy_cap : y ≤ ((min (2 * mqUb) (432 * mHi) : Int) : ℝ) := by
    rw [Int.cast_min]; push_cast; exact le_min hy_le1 hy_le2
  set qCapR : ℝ := ((min (2 * mqUb) (432 * mHi) : Int) : ℝ)
  set A_R : ℝ := (432 * (cHi : ℝ) * (SCALE : ℝ))
  set X_R : ℝ := 8 * (csPen : ℝ)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hX_nn : 0 ≤ X_R := by dsimp only [X_R]; exact_mod_cast (by linarith only [hP0] : 0 ≤ 8 * csPen)
  have hX1R : (lam : ℝ) * qCapR ≤ X_R := by
    dsimp only [qCapR, X_R]; exact_mod_cast (by linarith only [hX1] : lam * min (2 * mqUb) (432 * mHi) ≤ 8 * csPen)
  have hq_le : qCapR ≤ M4 := by
    dsimp only [qCapR, M4]; rw [Int.cast_min]; push_cast; exact min_le_right _ _
  have hperm_ub : 6 * (432 * (SCALE : ℝ) ^ 2 * |Y.permanent|) ≤ 6 * Real.sqrt (A_R * (M4 - y)) := by
    have hsq : (432 * (SCALE : ℝ) ^ 2 * |Y.permanent|) ^ 2 ≤ A_R * (M4 - y) := by
      have h1 : (432 * (SCALE : ℝ) ^ 2) ^ 2 * Y.permanent ^ 2 ≤
          (432 * (SCALE : ℝ) ^ 2) ^ 2 * (toR cHi * ((mHi : ℝ) / (SCALE : ℝ) ^ 2 - 2 * Qcol Y)) :=
        mul_le_mul_of_nonneg_left hperm_sq (by positivity)
      have hid1 : (432 * (SCALE : ℝ) ^ 2 * |Y.permanent|) ^ 2 = (432 * (SCALE : ℝ) ^ 2) ^ 2 * Y.permanent ^ 2 := by
        rw [mul_pow, sq_abs]
      have hid2 : (432 * (SCALE : ℝ) ^ 2) ^ 2 * (toR cHi * ((mHi : ℝ) / (SCALE : ℝ) ^ 2 - 2 * Qcol Y)) =
          A_R * (M4 - y) := by
        dsimp only [A_R, M4, y]; unfold toR; field_simp [hS.ne']; try ring
      linarith only [h1, hid1, hid2]
    have hrt := Real.le_sqrt_of_sq_le hsq
    linarith only [hrt]
  have hper_bd : 6 * Real.sqrt (A_R * (M4 - y)) + (lam : ℝ) * y ≤ X_R := by
    split_ifs at hbr with hAz
    · have hc0z : cHi = 0 := by
        have hmul : (432 * cHi) * SCALE = 0 := hAz
        have h432 : 432 * cHi = 0 := (mul_eq_zero.mp hmul).resolve_right scale_pos_int.ne'
        omega
      have hA0 : A_R = 0 := by dsimp only [A_R]; rw [hc0z]; simp
      rw [hA0, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_left hy_cap hlam_pos.le).trans hX1R
    · have hc_pos : 0 < cHi := lt_of_le_of_ne hc0 (fun h => hAz (by simp [← h]))
      have hA_pos : 0 < A_R := by dsimp only [A_R]; exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast hc_pos)) hS
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbr
      refine csPen_quad_aux hA_pos hlam_pos hX_nn hy_nn hy_cap hq_le hX1R ?_
      rcases hbr with (hdisc | ⟨hmin1, hmin2⟩) | ⟨hmax1, hmax2⟩
      · left; dsimp only [A_R, X_R, M4]; exact_mod_cast hdisc
      · right; left; constructor
        · dsimp only [A_R, qCapR, M4]
          have hR : 9 * (432 * (cHi : ℝ) * (SCALE : ℝ)) ≤ (lam : ℝ) * (lam : ℝ) * (432 * (mHi : ℝ) - ((min (2 * mqUb) (432 * mHi) : Int) : ℝ)) := by exact_mod_cast hmin1
          linarith only [hR]
        · dsimp only [A_R, qCapR, M4, X_R]
          have hR : 36 * (432 * (cHi : ℝ) * (SCALE : ℝ)) * (432 * (mHi : ℝ) - ((min (2 * mqUb) (432 * mHi) : Int) : ℝ)) ≤ (8 * (csPen : ℝ) - (lam : ℝ) * ((min (2 * mqUb) (432 * mHi) : Int) : ℝ)) * (8 * (csPen : ℝ) - (lam : ℝ) * ((min (2 * mqUb) (432 * mHi) : Int) : ℝ)) := by exact_mod_cast hmin2
          linarith only [hR]
      · right; right; constructor
        · dsimp only [A_R, M4]
          have hR : (lam : ℝ) * (lam : ℝ) * (432 * (mHi : ℝ)) ≤ 9 * (432 * (cHi : ℝ) * (SCALE : ℝ)) := by exact_mod_cast hmax1
          linarith only [hR]
        · dsimp only [A_R, M4, X_R]
          have hR : 36 * (432 * (cHi : ℝ) * (SCALE : ℝ)) * (432 * (mHi : ℝ)) ≤ (8 * (csPen : ℝ)) * (8 * (csPen : ℝ)) := by exact_mod_cast hmax2
          linarith only [hR]
  have hcomb : 6 * (432 * (SCALE : ℝ) ^ 2 * |Y.permanent|) + (lam : ℝ) * y ≤ X_R := by
    linarith only [hperm_ub, hper_bd]
  have hid_final : (6 * (432 * (SCALE : ℝ) ^ 2 * |Y.permanent|) + (lam : ℝ) * y) / (8 * 432 * (SCALE : ℝ) ^ 2) =
      3 / 4 * |Y.permanent| + (lam : ℝ) / 4 * Qcol Y := by
    dsimp only [y]; field_simp [hS.ne']; try ring
  have hid_rhs : X_R / (8 * 432 * (SCALE : ℝ) ^ 2) = (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
    dsimp only [X_R]; field_simp [hS.ne']; try ring
  calc 3 / 4 * |Y.permanent| + (lam : ℝ) / 4 * Qcol Y
      = (6 * (432 * (SCALE : ℝ) ^ 2 * |Y.permanent|) + (lam : ℝ) * y) / (8 * 432 * (SCALE : ℝ) ^ 2) := hid_final.symm
    _ ≤ X_R / (8 * 432 * (SCALE : ℝ) ^ 2) := div_le_div_of_nonneg_right hcomb (by positivity)
    _ = (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := hid_rhs


/-! ### `pcol` Upper Bound, 2-Variable `chk2`, `Phi1`, and 12-Vertex `Dcol_hi` -/

def pcolCapPt (C b c : ℝ) : ℝ :=
  if C ≤ 3 * c then C ^ 2 / 4
  else if C ≤ c + 2 * b then (6 * c * C - 9 * c ^ 2) / 4
  else (12 * b * c - 3 * (C - 2 * (b + c)) ^ 2) / 4

private lemma pcolCapPt_mono {C b c bHi cHi : ℝ} (_hcb : c ≤ b)
    (hb : b ≤ bHi) (hc : c ≤ cHi) (_hcbHi : cHi ≤ bHi) :
    pcolCapPt C b c ≤ pcolCapPt C bHi cHi := by
  have h1_ge_2 : ∀ u, (6 * u * C - 9 * u ^ 2) / 4 ≤ C ^ 2 / 4 := fun u => by
    have : C ^ 2 / 4 - (6 * u * C - 9 * u ^ 2) / 4 = (C - 3 * u) ^ 2 / 4 := by ring
    linarith [sq_nonneg (C - 3 * u)]
  have h2_ge_3 : ∀ u v, (12 * u * v - 3 * (C - 2 * (u + v)) ^ 2) / 4 ≤ (6 * v * C - 9 * v ^ 2) / 4 := fun u v => by
    have : (6 * v * C - 9 * v ^ 2) / 4 - (12 * u * v - 3 * (C - 2 * (u + v)) ^ 2) / 4 =
        3 * (C - v - 2 * u) ^ 2 / 4 := by ring
    linarith [sq_nonneg (C - v - 2 * u)]
  have h3_ge_1 : ∀ u v, (12 * u * v - 3 * (C - 2 * (u + v)) ^ 2) / 4 ≤ C ^ 2 / 4 := fun u v =>
    (h2_ge_3 u v).trans (h1_ge_2 v)
  have hrep1 : ∀ u v, C ≤ 3 * v → pcolCapPt C u v = C ^ 2 / 4 := fun u v h => by
    unfold pcolCapPt; rw [if_pos h]
  have hrep2 : ∀ u v, 3 * v < C → C ≤ v + 2 * u → pcolCapPt C u v = (6 * v * C - 9 * v ^ 2) / 4 := fun u v h1 h2 => by
    unfold pcolCapPt; rw [if_neg (not_le.mpr h1), if_pos h2]
  have hrep3 : ∀ u v, v + 2 * u < C → 3 * v < C →
      pcolCapPt C u v = (12 * u * v - 3 * (C - 2 * (u + v)) ^ 2) / 4 := fun u v h2 h1 => by
    unfold pcolCapPt; rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
  have hupper : ∀ u v, pcolCapPt C u v ≤ C ^ 2 / 4 ∧
      (3 * v < C → pcolCapPt C u v ≤ (6 * v * C - 9 * v ^ 2) / 4) := by
    intro u v
    rcases le_or_gt C (3 * v) with h1 | h1
    · rw [hrep1 u v h1]; exact ⟨le_refl _, fun hlt => absurd h1 (not_le.mpr hlt)⟩
    · rcases le_or_gt C (v + 2 * u) with h2 | h2
      · rw [hrep2 u v h1 h2]; exact ⟨h1_ge_2 v, fun _ => le_refl _⟩
      · rw [hrep3 u v h2 h1]; exact ⟨h3_ge_1 u v, fun _ => h2_ge_3 u v⟩
  rcases le_or_gt C (3 * cHi) with hR1 | hR1
  · rw [hrep1 bHi cHi hR1]; exact (hupper b c).1
  · rcases le_or_gt C (cHi + 2 * bHi) with hR2 | hR2
    · rw [hrep2 bHi cHi hR1 hR2]
      rcases le_or_gt C (3 * c) with hL1 | hL1
      · exfalso; linarith
      · have hle := (hupper b c).2 hL1
        have hdiff : (6 * cHi * C - 9 * cHi ^ 2) / 4 - (6 * c * C - 9 * c ^ 2) / 4 =
            3 * (cHi - c) * (2 * C - 3 * (c + cHi)) / 4 := by ring
        have hnn : 0 ≤ 3 * (cHi - c) * (2 * C - 3 * (c + cHi)) / 4 := by nlinarith
        linarith
    · have hL1 : 3 * c < C := by linarith
      have hL2 : c + 2 * b < C := by linarith
      rw [hrep3 b c hL2 hL1, hrep3 bHi cHi hR2 hR1]
      have h1 : (12 * bHi * c - 3 * (C - 2 * (bHi + c)) ^ 2) / 4 -
          (12 * b * c - 3 * (C - 2 * (b + c)) ^ 2) / 4 =
          3 * (bHi - b) * (C - (b + bHi) - c) := by ring
      have h2 : (12 * bHi * cHi - 3 * (C - 2 * (bHi + cHi)) ^ 2) / 4 -
          (12 * bHi * c - 3 * (C - 2 * (bHi + c)) ^ 2) / 4 =
          3 * (cHi - c) * (C - bHi - c - cHi) := by ring
      have hn1 : 0 ≤ 3 * (bHi - b) * (C - (b + bHi) - c) := by nlinarith
      have hn2 : 0 ≤ 3 * (cHi - c) * (C - bHi - c - cHi) := by nlinarith
      linarith

private lemma pcol_point_bound {x0 x1 x2 a b c : ℝ}
    (_hx0 : 0 ≤ x0) (_hx1 : 0 ≤ x1) (_hx2 : 0 ≤ x2)
    (_ha : x0 ≤ a) (hb : x1 ≤ b) (hc : x2 ≤ c) (_hcb : c ≤ b) :
    let C := x0 + x1 + x2
    3 * (x0 * x1 + x0 * x2 + x1 * x2) - 3 / 4 * C ^ 2 ≤ pcolCapPt C b c := by
  intro C
  have hid : 3 * (x0 * x1 + x0 * x2 + x1 * x2) - 3 / 4 * C ^ 2 =
      3 / 4 * C ^ 2 - 3 / 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
    dsimp only [C]; ring
  rw [hid]
  unfold pcolCapPt
  split_ifs with h1 h2
  · have hcs : C ^ 2 ≤ 3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
      dsimp only [C]; nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x1 - x2)]
    linarith
  · have hcs12 : (C - x2) ^ 2 ≤ 2 * (x0 ^ 2 + x1 ^ 2) := by
      have : x0 + x1 = C - x2 := by dsimp only [C]; ring
      nlinarith [sq_nonneg (x0 - x1)]
    have hlb : (3 * c ^ 2 - 2 * C * c + C ^ 2) / 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
      have h1' : (3 * x2 ^ 2 - 2 * C * x2 + C ^ 2) / 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by linarith
      have hdiff : (3 * x2 ^ 2 - 2 * C * x2 + C ^ 2) / 2 - (3 * c ^ 2 - 2 * C * c + C ^ 2) / 2 =
          (c - x2) * (2 * C - 3 * (c + x2)) / 2 := by ring
      have hnn : 0 ≤ (c - x2) * (2 * C - 3 * (c + x2)) / 2 := by nlinarith
      linarith
    linarith
  · set u := b - x1
    set v := c - x2
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hx0_eq : x0 = C - b - c + u + v := by dsimp only [C, u, v]; ring
    have hdiff : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - ((C - b - c) ^ 2 + b ^ 2 + c ^ 2) =
        2 * u * (C - 2 * b - c) + 2 * v * (C - b - 2 * c) + (u + v) ^ 2 + u ^ 2 + v ^ 2 := by
      rw [hx0_eq, show x1 = b - u by dsimp only [u]; ring, show x2 = c - v by dsimp only [v]; ring]
      ring
    have hC1 : 0 ≤ C - 2 * b - c := by linarith
    have hC2 : 0 ≤ C - b - 2 * c := by linarith
    have hnn : 0 ≤ 2 * u * (C - 2 * b - c) + 2 * v * (C - b - 2 * c) + (u + v) ^ 2 + u ^ 2 + v ^ 2 := by
      positivity
    have hlb : (C - b - c) ^ 2 + b ^ 2 + c ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by linarith
    have hid2 : 3 / 4 * C ^ 2 - 3 / 2 * ((C - b - c) ^ 2 + b ^ 2 + c ^ 2) =
        (12 * b * c - 3 * (C - 2 * (b + c)) ^ 2) / 4 := by ring
    linarith

def pcolIvValid (lo hi bHi cHi p q : Int) : Bool :=
  -- Upper bound `p / (432 * SCALE^2)` on `3 * P_j - 3/4 * C_j^2` given 0 <= lo <= C_j <= hi,
  -- `q` already satisfies `432 * SCALE^2 * qStar(C_j) <= q`!
  let pk := 2 * (bHi + cHi)
  let capOk :=
    if hi ≤ pk then
      if hi ≤ 3 * cHi then 108 * hi * hi ≤ p
      else if hi ≤ cHi + 2 * bHi then 108 * (6 * cHi * hi - 9 * cHi * cHi) ≤ p
      else 108 * (12 * bHi * cHi - 3 * (hi - 2 * (bHi + cHi)) * (hi - 2 * (bHi + cHi))) ≤ p
    else if pk ≤ lo then
      if lo ≤ 3 * cHi then 108 * lo * lo ≤ p
      else if lo ≤ cHi + 2 * bHi then 108 * (6 * cHi * lo - 9 * cHi * cHi) ≤ p
      else 108 * (12 * bHi * cHi - 3 * (lo - 2 * (bHi + cHi)) * (lo - 2 * (bHi + cHi))) ≤ p
    else 1296 * bHi * cHi ≤ p
  0 ≤ lo && 0 ≤ cHi && cHi ≤ bHi && (capOk || (3 * q - 324 * lo * lo ≤ p))

lemma pcolIvValid_sound {lo hi bHi cHi p q : Int}
    (hv : pcolIvValid lo hi bHi cHi p q = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (j : Fin 3)
    (hb_hi : walshZ A 1 1 ≤ toR bHi) (hc_hi : walshZ A 2 2 ≤ toR cHi)
    (hcb : walshZ A 2 2 ≤ walshZ A 1 1)
    (hCj_lo : toR lo ≤ ((walshY A)ᵀ * walshY A) j j)
    (hCj_hi : ((walshY A)ᵀ * walshY A) j j ≤ toR hi)
    (hq_bd : 432 * (SCALE : ℝ) ^ 2 * qStar (((walshY A)ᵀ * walshY A) j j) ≤ (q : ℝ)) :
    432 * (SCALE : ℝ) ^ 2 * (3 * (((walshY A 0 j) ^ 2 * (walshY A 1 j) ^ 2 +
      (walshY A 0 j) ^ 2 * (walshY A 2 j) ^ 2 + (walshY A 1 j) ^ 2 * (walshY A 2 j) ^ 2)) -
      3 / 4 * (((walshY A)ᵀ * walshY A) j j) ^ 2) ≤ (p : ℝ) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  set Y := walshY A
  set Cj := (Yᵀ * Y) j j
  set Pj := Y 0 j ^ 2 * Y 1 j ^ 2 + Y 0 j ^ 2 * Y 2 j ^ 2 + Y 1 j ^ 2 * Y 2 j ^ 2
  have hCj_eq : Y 0 j ^ 2 + Y 1 j ^ 2 + Y 2 j ^ 2 = Cj := by
    simp [Cj, Y, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hx0 : 0 ≤ Y 0 j ^ 2 := sq_nonneg _
  have hx1 : 0 ≤ Y 1 j ^ 2 := sq_nonneg _
  have hx2 : 0 ≤ Y 2 j ^ 2 := sq_nonneg _
  have hZk : ∀ i k : Fin 3, Y i k ^ 2 ≤ walshZ A i i := fun i => by
    have hZi : Y i 0 ^ 2 + Y i 1 ^ 2 + Y i 2 ^ 2 = walshZ A i i := by
      simp [walshZ, Y, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
    refine forall_fin3 ?_ ?_ ?_
    · linarith only [hZi, sq_nonneg (Y i 1), sq_nonneg (Y i 2)]
    · linarith only [hZi, sq_nonneg (Y i 0), sq_nonneg (Y i 2)]
    · linarith only [hZi, sq_nonneg (Y i 0), sq_nonneg (Y i 1)]
  have hZ0 : Y 0 j ^ 2 ≤ walshZ A 0 0 := hZk 0 j
  have hZ1 : Y 1 j ^ 2 ≤ walshZ A 1 1 := hZk 1 j
  have hZ2 : Y 2 j ^ 2 ≤ walshZ A 2 2 := hZk 2 j
  unfold pcolIvValid at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hl0, hcHi_0⟩, hcbHi_int⟩, hcap | hvq⟩
  · have hp_pt := pcol_point_bound hx0 hx1 hx2 hZ0 hZ1 hZ2 hcb
    rw [hCj_eq] at hp_pt
    have hC0 : 0 ≤ Cj := by linarith
    have hcHi0 : 0 ≤ toR cHi := toR_mono hcHi_0 |>.trans_eq' (by simp [toR])
    have hcbHi : toR cHi ≤ toR bHi := toR_mono hcbHi_int
    have hp_mono := @pcolCapPt_mono Cj _ _ _ _ hcb hb_hi hc_hi hcbHi
    have hcap_le : pcolCapPt Cj (toR bHi) (toR cHi) ≤ (p : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
      have hglob : ∀ x : ℝ, 0 ≤ x → pcolCapPt x (toR bHi) (toR cHi) ≤ 3 * toR bHi * toR cHi := fun x hx => by
        unfold pcolCapPt
        split_ifs with g1 g2
        · nlinarith [sq_nonneg (x - 3 * toR cHi)]
        · have hd : 3 * toR bHi * toR cHi - (6 * toR cHi * x - 9 * toR cHi ^ 2) / 4 =
              3 / 4 * (4 * toR bHi * toR cHi - 2 * toR cHi * x + 3 * toR cHi ^ 2) := by ring
          have hnn : 0 ≤ 4 * toR bHi * toR cHi - 2 * toR cHi * x + 3 * toR cHi ^ 2 := by nlinarith
          linarith
        · have hd : 3 * toR bHi * toR cHi - (12 * toR bHi * toR cHi - 3 * (x - 2 * (toR bHi + toR cHi)) ^ 2) / 4 =
              3 * (x - 2 * (toR bHi + toR cHi)) ^ 2 / 4 := by ring
          linarith [sq_nonneg (x - 2 * (toR bHi + toR cHi))]
      have hinc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2 * (toR bHi + toR cHi) →
          pcolCapPt x (toR bHi) (toR cHi) ≤ pcolCapPt y (toR bHi) (toR cHi) := by
        intro x y hx hxy hy
        set B := toR bHi; set C := toR cHi
        have hstep1 : ∀ u : ℝ, 0 ≤ u → u ≤ 3 * C →
            pcolCapPt u B C = u ^ 2 / 4 := fun u _ hu => by unfold pcolCapPt; rw [if_pos hu]
        have hstep2 : ∀ u : ℝ, 3 * C ≤ u → u ≤ C + 2 * B →
            pcolCapPt u B C = (6 * C * u - 9 * C ^ 2) / 4 := fun u hu1 hu2 => by
          by_cases h3 : u = 3 * C
          · subst h3; unfold pcolCapPt; rw [if_pos (le_refl _)]; ring
          · unfold pcolCapPt; rw [if_neg (by linarith [lt_of_le_of_ne hu1 (Ne.symm h3)]), if_pos hu2]
        have hstep3 : ∀ u : ℝ, C + 2 * B ≤ u →
            pcolCapPt u B C = (12 * B * C - 3 * (u - 2 * (B + C)) ^ 2) / 4 := fun u hu1 => by
          by_cases h3 : u = C + 2 * B
          · subst h3; by_cases hc0z : C = B
            · have h3C : C + 2 * B = 3 * C := by linarith
              rw [h3C]; unfold pcolCapPt; rw [if_pos (le_refl _), ← hc0z]; ring
            · have : 3 * C < C + 2 * B := by linarith [lt_of_le_of_ne hcbHi hc0z]
              unfold pcolCapPt; rw [if_neg (by linarith), if_pos (le_refl _)]; ring
          · have hlt : C + 2 * B < u := lt_of_le_of_ne hu1 (Ne.symm h3)
            unfold pcolCapPt; rw [if_neg (by linarith), if_neg (by linarith)]
        have hp1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 3 * C → pcolCapPt u B C ≤ pcolCapPt v B C := by
          intro u v hu huv hv; rw [hstep1 u hu (huv.trans hv), hstep1 v (hu.trans huv) hv]; nlinarith
        have hp2 : ∀ u v : ℝ, 3 * C ≤ u → u ≤ v → v ≤ C + 2 * B → pcolCapPt u B C ≤ pcolCapPt v B C := by
          intro u v hu huv hv; rw [hstep2 u hu (huv.trans hv), hstep2 v (hu.trans huv) hv]
          linarith [mul_le_mul_of_nonneg_left huv (by linarith : 0 ≤ 6 * C)]
        have hp3 : ∀ u v : ℝ, C + 2 * B ≤ u → u ≤ v → v ≤ 2 * (B + C) → pcolCapPt u B C ≤ pcolCapPt v B C := by
          intro u v hu huv hv; rw [hstep3 u hu, hstep3 v (hu.trans huv)]
          have hd : (u - 2 * (B + C)) ^ 2 - (v - 2 * (B + C)) ^ 2 = (v - u) * (4 * (B + C) - u - v) := by ring
          have hnn : 0 ≤ (v - u) * (4 * (B + C) - u - v) := mul_nonneg (by linarith) (by linarith)
          linarith
        rcases le_or_gt y (3 * C) with hy1 | hy1
        · exact hp1 x y hx hxy hy1
        · rcases le_or_gt y (C + 2 * B) with hy2 | hy2
          · rcases le_or_gt x (3 * C) with hx1 | hx1
            · exact (hp1 x (3 * C) hx hx1 (le_refl _)).trans (hp2 (3 * C) y (le_refl _) hy1.le hy2)
            · exact hp2 x y hx1.le hxy hy2
          · rcases le_or_gt x (3 * C) with hx1 | hx1
            · exact (hp1 x (3 * C) hx hx1 (le_refl _)).trans
                ((hp2 (3 * C) (C + 2 * B) (le_refl _) (by linarith) (le_refl _)).trans
                  (hp3 (C + 2 * B) y (le_refl _) hy2.le hy))
            · rcases le_or_gt x (C + 2 * B) with hx2 | hx2
              · exact (hp2 x (C + 2 * B) hx1.le hx2 (le_refl _)).trans (hp3 (C + 2 * B) y (le_refl _) hy2.le hy)
              · exact hp3 x y hx2.le hxy hy
      have hdec : ∀ x y : ℝ, 2 * (toR bHi + toR cHi) ≤ x → x ≤ y →
          pcolCapPt y (toR bHi) (toR cHi) ≤ pcolCapPt x (toR bHi) (toR cHi) := by
        intro x y hx hxy
        by_cases hpk0 : toR bHi + toR cHi = 0
        · have hb0 : toR bHi = 0 := by linarith
          have hc0' : toR cHi = 0 := by linarith
          have hx0' : 0 ≤ x := by linarith
          have hy0' : 0 ≤ y := by linarith
          have hle0 : ∀ u : ℝ, 0 ≤ u → pcolCapPt u (toR bHi) (toR cHi) ≤ 0 := fun u hu => by
            unfold pcolCapPt; rw [hb0, hc0']
            split_ifs with g1 g2
            · nlinarith only [hu, g1]
            · norm_num
            · nlinarith only [sq_nonneg u]
          by_cases hx_z : x = 0
          · subst hx_z
            have hp0 : pcolCapPt 0 (toR bHi) (toR cHi) = 0 := by
              unfold pcolCapPt; rw [hb0, hc0']; rw [if_pos (by norm_num)]; norm_num
            rw [hp0]; exact hle0 y hy0'
          · have hy_pos : 0 < y := lt_of_lt_of_le (lt_of_le_of_ne hx0' (Ne.symm hx_z)) hxy
            have hx_pos : 0 < x := lt_of_le_of_ne hx0' (Ne.symm hx_z)
            have h00 : ∀ u : ℝ, 0 < u → pcolCapPt u (toR bHi) (toR cHi) = -3 * u ^ 2 / 4 := fun u hu => by
              unfold pcolCapPt; rw [hb0, hc0', if_neg (by linarith), if_neg (by linarith)]; ring
            rw [h00 x hx_pos, h00 y hy_pos]
            have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith only [hx0', hy0', hxy]
            linarith
        · have hpk_pos : 0 < toR bHi + toR cHi := lt_of_le_of_ne (by linarith) (Ne.symm hpk0)
          have hrep_dec : ∀ u : ℝ, 2 * (toR bHi + toR cHi) ≤ u →
              pcolCapPt u (toR bHi) (toR cHi) =
                (12 * toR bHi * toR cHi - 3 * (u - 2 * (toR bHi + toR cHi)) ^ 2) / 4 := by
            intro u hu
            by_cases huc0 : toR cHi = 0
            · unfold pcolCapPt; rw [huc0]
              have h2b : 2 * toR bHi ≤ u := by linarith only [hu, huc0]
              have hb_nn : 0 ≤ toR bHi := by linarith only [hcHi0, hcbHi]
              split_ifs with g1 g2
              · nlinarith only [g1, h2b, hb_nn]
              · have hu2b : u = 2 * toR bHi := by linarith only [g2, h2b]
                rw [hu2b]; ring
              · ring
            · have hcpos : 0 < toR cHi := lt_of_le_of_ne hcHi0 (Ne.symm huc0)
              have hn1 : ¬ (u ≤ 3 * toR cHi) := by linarith
              have hn2 : ¬ (u ≤ toR cHi + 2 * toR bHi) := by linarith
              unfold pcolCapPt; rw [if_neg hn1, if_neg hn2]
          rw [hrep_dec x hx, hrep_dec y (hx.trans hxy)]
          have hdiff : (y - 2 * (toR bHi + toR cHi)) ^ 2 - (x - 2 * (toR bHi + toR cHi)) ^ 2 =
              (y - x) * (x + y - 4 * (toR bHi + toR cHi)) := by ring
          have hnn : 0 ≤ (y - x) * (x + y - 4 * (toR bHi + toR cHi)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith only [hdiff, hnn]
      -- Evaluate the three cases in `hcap`:
      have hcap_val : ∀ u : Int, (toR u = toR hi ∨ toR u = toR lo) →
          (if u ≤ 3 * cHi then 108 * u * u ≤ p
          else if u ≤ cHi + 2 * bHi then 108 * (6 * cHi * u - 9 * cHi * cHi) ≤ p
          else 108 * (12 * bHi * cHi - 3 * (u - 2 * (bHi + cHi)) * (u - 2 * (bHi + cHi))) ≤ p) →
          pcolCapPt (toR u) (toR bHi) (toR cHi) ≤ (p : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
        intro u _ hu
        unfold pcolCapPt
        split_ifs at hu with g1 g2
        · have hg1R : toR u ≤ 3 * toR cHi := by
            unfold toR
            rw [show 3 * ((cHi : ℝ) / (SCALE : ℝ)) = (3 * (cHi : ℝ)) / (SCALE : ℝ) by ring, div_le_div_iff₀ hS hS]
            have huR : (u : ℝ) ≤ 3 * (cHi : ℝ) := by exact_mod_cast g1
            exact mul_le_mul_of_nonneg_right huR hS.le
          rw [if_pos hg1R]
          have hpR : 108 * (u : ℝ) ^ 2 ≤ (p : ℝ) := by
            have hR : 108 * (u : ℝ) * (u : ℝ) ≤ (p : ℝ) := by exact_mod_cast hu
            linarith
          have hid : (toR u) ^ 2 / 4 = 108 * (u : ℝ) ^ 2 / (432 * (SCALE : ℝ) ^ 2) := by
            unfold toR; field_simp [hS.ne']; try ring
          rw [hid]; exact div_le_div_of_nonneg_right hpR (by positivity)
        · have hg1R : ¬ (toR u ≤ 3 * toR cHi) := by
            intro hle; apply g1; unfold toR at hle
            have hR : (u : ℝ) ≤ 3 * (cHi : ℝ) := by
              have h1 := hle
              rw [show 3 * ((cHi : ℝ) / (SCALE : ℝ)) = (3 * (cHi : ℝ)) / (SCALE : ℝ) by ring] at h1
              exact (div_le_div_iff_of_pos_right hS).mp h1
            exact_mod_cast hR
          have hg2R : toR u ≤ toR cHi + 2 * toR bHi := by
            calc toR u ≤ toR (cHi + 2 * bHi) := toR_mono g2
              _ = toR cHi + 2 * toR bHi := by unfold toR; push_cast; ring
          rw [if_neg hg1R, if_pos hg2R]
          have hpR : 108 * (6 * (cHi : ℝ) * (u : ℝ) - 9 * (cHi : ℝ) ^ 2) ≤ (p : ℝ) := by
            have hR : 108 * (6 * (cHi : ℝ) * (u : ℝ) - 9 * (cHi : ℝ) * (cHi : ℝ)) ≤ (p : ℝ) := by exact_mod_cast hu
            linarith
          have hid : (6 * toR cHi * toR u - 9 * toR cHi ^ 2) / 4 =
              108 * (6 * (cHi : ℝ) * (u : ℝ) - 9 * (cHi : ℝ) ^ 2) / (432 * (SCALE : ℝ) ^ 2) := by
            unfold toR; field_simp [hS.ne']; try ring
          rw [hid]; exact div_le_div_of_nonneg_right hpR (by positivity)
        · have hg1R : ¬ (toR u ≤ 3 * toR cHi) := by
            intro hle; apply g1; unfold toR at hle
            have hR : (u : ℝ) ≤ 3 * (cHi : ℝ) := by
              have h1 := hle
              rw [show 3 * ((cHi : ℝ) / (SCALE : ℝ)) = (3 * (cHi : ℝ)) / (SCALE : ℝ) by ring] at h1
              exact (div_le_div_iff_of_pos_right hS).mp h1
            exact_mod_cast hR
          have hg2R : ¬ (toR u ≤ toR cHi + 2 * toR bHi) := by
            intro hle; apply g2
            have : (u : ℝ) ≤ (cHi : ℝ) + 2 * (bHi : ℝ) := by
              unfold toR at hle
              rw [show (cHi : ℝ) / (SCALE : ℝ) + 2 * ((bHi : ℝ) / (SCALE : ℝ)) =
                ((cHi : ℝ) + 2 * (bHi : ℝ)) / (SCALE : ℝ) by ring] at hle
              exact (div_le_div_iff_of_pos_right hS).mp hle
            exact_mod_cast this
          rw [if_neg hg1R, if_neg hg2R]
          have hpR : 108 * (12 * (bHi : ℝ) * (cHi : ℝ) - 3 * ((u : ℝ) - 2 * ((bHi : ℝ) + (cHi : ℝ))) ^ 2) ≤ (p : ℝ) := by
            have hR : 108 * (12 * (bHi : ℝ) * (cHi : ℝ) - 3 * ((u : ℝ) - 2 * ((bHi : ℝ) + (cHi : ℝ))) * ((u : ℝ) - 2 * ((bHi : ℝ) + (cHi : ℝ)))) ≤ (p : ℝ) := by exact_mod_cast hu
            linarith
          have hid : (12 * toR bHi * toR cHi - 3 * (toR u - 2 * (toR bHi + toR cHi)) ^ 2) / 4 =
              108 * (12 * (bHi : ℝ) * (cHi : ℝ) - 3 * ((u : ℝ) - 2 * ((bHi : ℝ) + (cHi : ℝ))) ^ 2) /
                (432 * (SCALE : ℝ) ^ 2) := by
            unfold toR; field_simp [hS.ne']; try ring
          rw [hid]; exact div_le_div_of_nonneg_right hpR (by positivity)
      by_cases hpk1 : hi ≤ 2 * (bHi + cHi)
      · rw [if_pos hpk1] at hcap
        have hle_pk : toR hi ≤ 2 * (toR bHi + toR cHi) := by
          have hhiR : (hi : ℝ) ≤ 2 * ((bHi : ℝ) + (cHi : ℝ)) := by exact_mod_cast hpk1
          unfold toR
          rw [show 2 * ((bHi : ℝ) / (SCALE : ℝ) + (cHi : ℝ) / (SCALE : ℝ)) =
            (2 * ((bHi : ℝ) + (cHi : ℝ))) / (SCALE : ℝ) by ring]
          exact div_le_div_of_nonneg_right hhiR hS.le
        exact (hinc Cj (toR hi) hC0 hCj_hi hle_pk).trans (hcap_val hi (Or.inl rfl) hcap)
      · rw [if_neg hpk1] at hcap
        by_cases hpk2 : 2 * (bHi + cHi) ≤ lo
        · rw [if_pos hpk2] at hcap
          have hpk_le : 2 * (toR bHi + toR cHi) ≤ toR lo := by
            have hloR : 2 * ((bHi : ℝ) + (cHi : ℝ)) ≤ (lo : ℝ) := by exact_mod_cast hpk2
            unfold toR
            rw [show 2 * ((bHi : ℝ) / (SCALE : ℝ) + (cHi : ℝ) / (SCALE : ℝ)) =
              (2 * ((bHi : ℝ) + (cHi : ℝ))) / (SCALE : ℝ) by ring]
            exact div_le_div_of_nonneg_right hloR hS.le
          exact (hdec (toR lo) Cj hpk_le hCj_lo).trans (hcap_val lo (Or.inr rfl) hcap)
        · rw [if_neg hpk2] at hcap
          have hpR : 1296 * (bHi : ℝ) * (cHi : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcap
          have hid : 3 * toR bHi * toR cHi = 1296 * (bHi : ℝ) * (cHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
            unfold toR; field_simp [hS.ne']; try ring
          exact (hglob Cj hC0).trans (hid ▸ div_le_div_of_nonneg_right hpR (by positivity))
    dsimp only at hp_pt
    have hp_tot : 3 * Pj - 3 / 4 * Cj ^ 2 ≤ (p : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
      hp_pt.trans (hp_mono.trans hcap_le)
    have hmul := mul_le_mul_of_nonneg_left hp_tot (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    have hidP : 432 * (SCALE : ℝ) ^ 2 * ((p : ℝ) / (432 * (SCALE : ℝ) ^ 2)) = (p : ℝ) := by
      field_simp [hS.ne']
    linarith only [hmul, hidP]
  · have hPj_q : Pj ≤ qStar Cj := by
      dsimp only [Pj]; rw [← hCj_eq]
      have h1 : |Y 0 j| ^ 2 + |Y 1 j| ^ 2 + |Y 2 j| ^ 2 = Y 0 j ^ 2 + Y 1 j ^ 2 + Y 2 j ^ 2 := by
        simp only [sq_abs]
      have h2 : |Y 0 j| ^ 2 * |Y 1 j| ^ 2 + |Y 0 j| ^ 2 * |Y 2 j| ^ 2 + |Y 1 j| ^ 2 * |Y 2 j| ^ 2 =
          Y 0 j ^ 2 * Y 1 j ^ 2 + Y 0 j ^ 2 * Y 2 j ^ 2 + Y 1 j ^ 2 * Y 2 j ^ 2 := by
        simp only [sq_abs]
      rw [← h1, ← h2]
      exact quartic_3vec_le_qStar (abs_nonneg (Y 0 j)) (abs_nonneg (Y 1 j)) (abs_nonneg (Y 2 j))
        (walsh_l1_col hA j)
    have hlo_nn : 0 ≤ toR lo := toR_mono hl0 |>.trans_eq' (by simp [toR])
    have hlo_sq : toR lo ^ 2 ≤ Cj ^ 2 := by nlinarith only [hlo_nn, hCj_lo]
    have hq_sub : 3 * Pj - 3 / 4 * Cj ^ 2 ≤ 3 * qStar Cj - 3 / 4 * toR lo ^ 2 := by
      linarith only [hPj_q, hlo_sq]
    have hvqR : 3 * (q : ℝ) - 324 * (lo : ℝ) ^ 2 ≤ (p : ℝ) := by
      have hR : 3 * (q : ℝ) - 324 * (lo : ℝ) * (lo : ℝ) ≤ (p : ℝ) := by exact_mod_cast hvq
      linarith only [hR]
    have hid : 432 * (SCALE : ℝ) ^ 2 * (3 / 4 * toR lo ^ 2) = 324 * (lo : ℝ) ^ 2 := by
      unfold toR; field_simp [hS.ne']; try ring
    have hmul := mul_le_mul_of_nonneg_left hq_sub (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
    linarith only [hmul, hq_bd, hid, hvqR]

/-! ### 2-Variable `chk2` (`best23`), 3-Variable `Phi1`, and 12-Vertex `Dcol_hi` -/

private lemma convex_spread_2var {f : ℝ → ℝ} {a b x y t : ℝ}
    (hconv : ∀ u v α : ℝ, a ≤ u → u ≤ b → a ≤ v → v ≤ b → 0 ≤ α → α ≤ 1 →
      f ((1 - α) * u + α * v) ≤ (1 - α) * f u + α * f v)
    (hax : a ≤ x) (hxb : x ≤ b) (hay : a ≤ y) (hyb : y ≤ b)
    (hyx : y ≤ x) (ht0 : 0 ≤ t) (hxtb : x + t ≤ b) (hyt : a ≤ y - t) :
    f x + f y ≤ f (x + t) + f (y - t) := by
  by_cases hxt_eq : x + t = y - t
  · have ht_z : t = 0 := by linarith
    subst ht_z; simp
  · have hlt : y - t < x + t := lt_of_le_of_ne (by linarith) (Ne.symm hxt_eq)
    have hpos : 0 < (x + t) - (y - t) := sub_pos.mpr hlt
    set α := (x - (y - t)) / ((x + t) - (y - t))
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hpos.le
    have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hx_eq : x = (1 - α) * (y - t) + α * (x + t) := by
      dsimp only [α]; field_simp [hpos.ne']; ring
    have hy_eq : y = α * (y - t) + (1 - α) * (x + t) := by
      dsimp only [α]; field_simp [hpos.ne']; ring
    have h1 := hconv (y - t) (x + t) α hyt (by linarith) (by linarith) hxtb hα0 hα1
    have h2 := hconv (y - t) (x + t) (1 - α) hyt (by linarith) (by linarith) hxtb (by linarith) (by linarith)
    rw [← hx_eq] at h1
    rw [sub_sub_cancel] at h2
    rw [← hy_eq] at h2
    linarith

private lemma qStar_convex_on_small : ∀ u v α : ℝ,
    0 ≤ u → u ≤ 1 / 3 → 0 ≤ v → v ≤ 1 / 3 → 0 ≤ α → α ≤ 1 →
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v := by
  intro u v α hu0 hu1 hv0 hv1 hα0 hα1
  have hw0 : 0 ≤ (1 - α) * u + α * v := by nlinarith
  have hw1 : (1 - α) * u + α * v ≤ 1 / 3 := by nlinarith
  exact qStar_convex_small hu0 hu1 hv0 hv1 hα0 hα1

private lemma qStar_convex_on_mid : ∀ u v α : ℝ,
    1 / 3 ≤ u → u ≤ 1 / 2 → 1 / 3 ≤ v → v ≤ 1 / 2 → 0 ≤ α → α ≤ 1 →
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v :=
  fun _ _ _ hu1 hu2 hv1 hv2 hα0 hα1 => qStar_convex_mid hu1 hu2 hv1 hv2 hα0 hα1

private lemma qStar_convex_on_large : ∀ u v α : ℝ,
    1 / 2 ≤ u → u ≤ 1 → 1 / 2 ≤ v → v ≤ 1 → 0 ≤ α → α ≤ 1 →
    qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v :=
  fun _ _ _ hu1 hu2 hv1 hv2 hα0 hα1 => qStar_convex_large hu1 hu2 hv1 hv2 hα0 hα1

/-- Exact ordered 2-variable breakpoint theorem on `[l2, r2] × [l3, r3]` with `y ≤ x`:
there exist `x' ∈ [l2, r2]`, `y' ∈ [l3, r3]` with `y' ≤ x'`, `x' + y' = x + y`,
`qStar x + qStar y ≤ qStar x' + qStar y'`, and either `x' ∈ {l2, 1/3, 1/2, r2}` or `y' ∈ {l3, 1/3, 1/2, r3}`. -/
lemma qStar_ordered_2var_bp {l2 r2 l3 r3 x y : ℝ}
    (hl2 : 0 ≤ l2) (hr2 : r2 ≤ 1) (hl3 : 0 ≤ l3) (hr3 : r3 ≤ 1)
    (hx0 : l2 ≤ x) (hx1 : x ≤ r2) (hy0 : l3 ≤ y) (hy1 : y ≤ r3) (hyx : y ≤ x) :
    ∃ u v : ℝ, l2 ≤ u ∧ u ≤ r2 ∧ l3 ≤ v ∧ v ≤ r3 ∧ v ≤ u ∧ u + v = x + y ∧
      qStar x + qStar y ≤ qStar u + qStar v ∧
      ((u = l2 ∨ u = 1 / 3 ∨ u = 1 / 2 ∨ u = r2) ∨
       (v = l3 ∨ v = 1 / 3 ∨ v = 1 / 2 ∨ v = r3)) := by
  have slide_same : ∀ (a b : ℝ)
      (ha : a = 0 ∨ a = 1 / 3 ∨ a = 1 / 2) (hb : b = 1 / 3 ∨ b = 1 / 2 ∨ b = 1)
      (hconv : ∀ u v α : ℝ, a ≤ u → u ≤ b → a ≤ v → v ≤ b → 0 ≤ α → α ≤ 1 →
        qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v),
      a ≤ y → x ≤ b →
      ∃ u v : ℝ, l2 ≤ u ∧ u ≤ r2 ∧ l3 ≤ v ∧ v ≤ r3 ∧ v ≤ u ∧ u + v = x + y ∧
        qStar x + qStar y ≤ qStar u + qStar v ∧
        ((u = l2 ∨ u = 1 / 3 ∨ u = 1 / 2 ∨ u = r2) ∨
         (v = l3 ∨ v = 1 / 3 ∨ v = 1 / 2 ∨ v = r3)) := by
    intro a b ha hb hconv hay hxb
    set ux := min r2 b
    set vy := max l3 a
    set t := min (ux - x) (y - vy)
    have hux : x ≤ ux := le_min hx1 hxb
    have hvy : vy ≤ y := max_le hy0 hay
    have ht0 : 0 ≤ t := le_min (sub_nonneg.mpr hux) (sub_nonneg.mpr hvy)
    have hxtb : x + t ≤ b := by linarith [min_le_left (ux - x) (y - vy), min_le_right r2 b]
    have hxtr2 : x + t ≤ r2 := by linarith [min_le_left (ux - x) (y - vy), min_le_left r2 b]
    have hyt : a ≤ y - t := by linarith [min_le_right (ux - x) (y - vy), le_max_right l3 a]
    have hytl3 : l3 ≤ y - t := by linarith [min_le_right (ux - x) (y - vy), le_max_left l3 a]
    have hle := convex_spread_2var hconv (hay.trans hyx) hxb hay (hyx.trans hxb) hyx ht0 hxtb hyt
    refine ⟨x + t, y - t, by linarith, hxtr2, hytl3, by linarith, by linarith, by ring, hle, ?_⟩
    rcases min_cases (ux - x) (y - vy) with ⟨hm, _⟩ | ⟨hm, _⟩
    · left
      have hu : x + t = min r2 b := by dsimp only [ux] at hm; linarith
      rw [hu]
      rcases min_cases r2 b with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · right; right; right; exact hm2
      · rw [hm2]
        rcases hb with rfl | rfl | rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; linarith [hm2, min_le_left r2 1, hr2]
    · right
      have hv : y - t = max l3 a := by dsimp only [vy] at hm; linarith
      rw [hv]
      rcases max_cases l3 a with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · left; exact hm2
      · rw [hm2]
        rcases ha with rfl | rfl | rfl
        · left; linarith [hm2, le_max_left l3 0, hl3]
        · right; left; rfl
        · right; right; left; rfl
  have slide_diff : ∀ (ax bx ay by_ : ℝ)
      (hax_bp : ax = 0 ∨ ax = 1 / 3 ∨ ax = 1 / 2) (hbx_bp : bx = 1 / 3 ∨ bx = 1 / 2 ∨ bx = 1)
      (hay_bp : ay = 0 ∨ ay = 1 / 3 ∨ ay = 1 / 2) (hby_bp : by_ = 1 / 3 ∨ by_ = 1 / 2 ∨ by_ = 1)
      (hsep : by_ ≤ ax)
      (hcx : ∀ u v α : ℝ, ax ≤ u → u ≤ bx → ax ≤ v → v ≤ bx → 0 ≤ α → α ≤ 1 →
        qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v)
      (hcy : ∀ u v α : ℝ, ay ≤ u → u ≤ by_ → ay ≤ v → v ≤ by_ → 0 ≤ α → α ≤ 1 →
        qStar ((1 - α) * u + α * v) ≤ (1 - α) * qStar u + α * qStar v),
      ax ≤ x → x ≤ bx → ay ≤ y → y ≤ by_ →
      ∃ u v : ℝ, l2 ≤ u ∧ u ≤ r2 ∧ l3 ≤ v ∧ v ≤ r3 ∧ v ≤ u ∧ u + v = x + y ∧
        qStar x + qStar y ≤ qStar u + qStar v ∧
        ((u = l2 ∨ u = 1 / 3 ∨ u = 1 / 2 ∨ u = r2) ∨
         (v = l3 ∨ v = 1 / 3 ∨ v = 1 / 2 ∨ v = r3)) := by
    intro ax bx ay by_ hax_bp hbx_bp hay_bp hby_bp hsep hcx hcy hax hxb hay hyb
    set lx := max l2 ax; set ux := min r2 bx
    set ly := max l3 ay; set uy := min r3 by_
    set dp := min (ux - x) (y - ly)
    set dm := min (x - lx) (uy - y)
    have hdp0 : 0 ≤ dp := le_min (sub_nonneg.mpr (le_min hx1 hxb)) (sub_nonneg.mpr (max_le hy0 hay))
    have hdm0 : 0 ≤ dm := le_min (sub_nonneg.mpr (max_le hx0 hax)) (sub_nonneg.mpr (le_min hy1 hyb))
    have hle_max : qStar x + qStar y ≤ max (qStar (x + dp) + qStar (y - dp)) (qStar (x - dm) + qStar (y + dm)) := by
      by_cases hsum0 : dp + dm = 0
      · have hdpz : dp = 0 := by linarith
        rw [hdpz, add_zero, sub_zero]; exact le_max_left _ _
      · have hpos : 0 < dp + dm := lt_of_le_of_ne (add_nonneg hdp0 hdm0) (Ne.symm hsum0)
        set α := dm / (dp + dm)
        have hα0 : 0 ≤ α := div_nonneg hdm0 hpos.le
        have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hx_c : x = (1 - α) * (x - dm) + α * (x + dp) := by
          dsimp only [α]; field_simp [hpos.ne']; ring
        have hy_c : y = (1 - α) * (y + dm) + α * (y - dp) := by
          dsimp only [α]; field_simp [hpos.ne']; ring
        have hxm_ax : ax ≤ x - dm := by linarith [min_le_left (x - lx) (uy - y), le_max_right l2 ax]
        have hxp_bx : x + dp ≤ bx := by linarith [min_le_left (ux - x) (y - ly), min_le_right r2 bx]
        have hyp_by : y + dm ≤ by_ := by linarith [min_le_right (x - lx) (uy - y), min_le_right r3 by_]
        have hym_ay : ay ≤ y - dp := by linarith [min_le_right (ux - x) (y - ly), le_max_right l3 ay]
        have h1 := hcx (x - dm) (x + dp) α hxm_ax (by linarith) (by linarith) hxp_bx hα0 hα1
        have h2 := hcy (y + dm) (y - dp) α (by linarith) hyp_by hym_ay (by linarith) hα0 hα1
        rw [← hx_c] at h1; rw [← hy_c] at h2
        have hcomb : qStar x + qStar y ≤
            (1 - α) * (qStar (x - dm) + qStar (y + dm)) + α * (qStar (x + dp) + qStar (y - dp)) := by
          linarith
        rcases le_total (qStar (x - dm) + qStar (y + dm)) (qStar (x + dp) + qStar (y - dp)) with h | h
        · rw [max_eq_left h]; nlinarith
        · rw [max_eq_right h]; nlinarith
    rcases le_total (qStar (x - dm) + qStar (y + dm)) (qStar (x + dp) + qStar (y - dp)) with h | h
    · have hle : qStar x + qStar y ≤ qStar (x + dp) + qStar (y - dp) := hle_max.trans (by rw [max_eq_left h])
      have hxtr2 : x + dp ≤ r2 := by linarith [min_le_left (ux - x) (y - ly), min_le_left r2 bx]
      have hytl3 : l3 ≤ y - dp := by linarith [min_le_right (ux - x) (y - ly), le_max_left l3 ay]
      refine ⟨x + dp, y - dp, by linarith, hxtr2, hytl3, by linarith, by linarith, by ring, hle, ?_⟩
      rcases min_cases (ux - x) (y - ly) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; have hu : x + dp = min r2 bx := by dsimp only [ux] at hm; linarith
        rw [hu]; rcases min_cases r2 bx with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · right; right; right; exact hm2
        · rw [hm2]; rcases hbx_bp with rfl | rfl | rfl
          · right; left; rfl
          · right; right; left; rfl
          · right; right; right; linarith [hm2, min_le_left r2 1, hr2]
      · right; have hv : y - dp = max l3 ay := by dsimp only [ly] at hm; linarith
        rw [hv]; rcases max_cases l3 ay with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · left; exact hm2
        · rw [hm2]; rcases hay_bp with rfl | rfl | rfl
          · left; linarith [hm2, le_max_left l3 0, hl3]
          · right; left; rfl
          · right; right; left; rfl
    · have hle : qStar x + qStar y ≤ qStar (x - dm) + qStar (y + dm) := hle_max.trans (by rw [max_eq_right h])
      have hxl2 : l2 ≤ x - dm := by linarith [min_le_left (x - lx) (uy - y), le_max_left l2 ax]
      have hyr3 : y + dm ≤ r3 := by linarith [min_le_right (x - lx) (uy - y), min_le_left r3 by_]
      have hord : y + dm ≤ x - dm := by
        have hx_ax : ax ≤ x - dm := by linarith [min_le_left (x - lx) (uy - y), le_max_right l2 ax]
        have hy_by : y + dm ≤ by_ := by linarith [min_le_right (x - lx) (uy - y), min_le_right r3 by_]
        linarith
      refine ⟨x - dm, y + dm, hxl2, by linarith, by linarith, hyr3, hord, by ring, hle, ?_⟩
      rcases min_cases (x - lx) (uy - y) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; have hu : x - dm = max l2 ax := by dsimp only [lx] at hm; linarith
        rw [hu]; rcases max_cases l2 ax with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · left; exact hm2
        · rw [hm2]; rcases hax_bp with rfl | rfl | rfl
          · left; linarith [hm2, le_max_left l2 0, hl2]
          · right; left; rfl
          · right; right; left; rfl
      · right; have hv : y + dm = min r3 by_ := by dsimp only [uy] at hm; linarith
        rw [hv]; rcases min_cases r3 by_ with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · right; right; right; exact hm2
        · rw [hm2]; rcases hby_bp with rfl | rfl | rfl
          · right; left; rfl
          · right; right; left; rfl
          · right; right; right; linarith [hm2, min_le_left r3 1, hr3]
  have hx_nn : 0 ≤ x := hl2.trans hx0
  have hx_1 : x ≤ 1 := hx1.trans hr2
  have hy_nn : 0 ≤ y := hl3.trans hy0
  have hy_1 : y ≤ 1 := hy1.trans hr3
  rcases le_or_gt x (1 / 3) with hx13 | hx13
  · exact slide_same 0 (1 / 3) (Or.inl rfl) (Or.inl rfl) qStar_convex_on_small hy_nn hx13
  · rcases le_or_gt x (1 / 2) with hx12 | hx12
    · rcases le_or_gt y (1 / 3) with hy13 | hy13
      · exact slide_diff (1 / 3) (1 / 2) 0 (1 / 3) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
          (Or.inl rfl) (Or.inl rfl) (le_refl _) qStar_convex_on_mid qStar_convex_on_small
          hx13.le hx12 hy_nn hy13
      · exact slide_same (1 / 3) (1 / 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) qStar_convex_on_mid hy13.le hx12
    · rcases le_or_gt y (1 / 3) with hy13 | hy13
      · exact slide_diff (1 / 2) 1 0 (1 / 3) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
          (Or.inl rfl) (Or.inl rfl) (by norm_num) qStar_convex_on_large qStar_convex_on_small
          hx12.le hx_1 hy_nn hy13
      · rcases le_or_gt y (1 / 2) with hy12 | hy12
        · exact slide_diff (1 / 2) 1 (1 / 3) (1 / 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (le_refl _) qStar_convex_on_large qStar_convex_on_mid
            hx12.le hx_1 hy13.le hy12
        · exact slide_same (1 / 2) 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) qStar_convex_on_large hy12.le hx_1





/-! ### 2-Variable `chk2` (`best23`), 3-Variable `Phi1`, and 12-Vertex `Dcol_hi` -/
def chk2BranchOk (l1 r1 l2 r2 q1 q2 t1 t2 q23 : Int) : Bool :=
  if l2 > r2 then true
  else qStarIvValid l1 r1 q1 t1 && qStarIvValid l2 r2 q2 t2 && q1 + q2 ≤ q23

/-! Let's make `Chk2Pair` a tiny 4-Int tuple for the 8 cases of `best23`: -/
structure Chk2Case where
  qF : Int
  qC : Int
  tF : Int
  tC : Int
  deriving Repr, DecidableEq

def chk2FullValid (l2 r2 l3 r3 s2Lo s2Hi q23 : Int) (cs : List Chk2Case) : Bool :=
  0 ≤ l2 && l2 ≤ r2 && r2 ≤ SCALE && 0 ≤ l3 && l3 ≤ r3 && r3 ≤ SCALE &&
  match cs with
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
      let t3 := ratLo 1 3
      let t3hi := ratHi 1 3
      let h := SCALE / 2
      -- 1. C2 = l2
      chk2BranchOk l2 l2 (max l3 (s2Lo - l2)) (min (min r3 l2) (s2Hi - l2)) c0.qF c0.qC c0.tF c0.tC q23 &&
      -- 2. C2 = r2
      chk2BranchOk r2 r2 (max l3 (s2Lo - r2)) (min (min r3 r2) (s2Hi - r2)) c1.qF c1.qC c1.tF c1.tC q23 &&
      -- 3. C2 = 1/3 (if in [l2, r2])
      (if 3 * l2 ≤ SCALE && SCALE ≤ 3 * r2 then
        chk2BranchOk t3 t3hi (max l3 (s2Lo - t3hi)) (min (min r3 t3hi) (s2Hi - t3)) c2.qF c2.qC c2.tF c2.tC q23
       else true) &&
      -- 4. C2 = 1/2 (if in [l2, r2])
      (if 2 * l2 ≤ SCALE && SCALE ≤ 2 * r2 then
        chk2BranchOk h h (max l3 (s2Lo - h)) (min (min r3 h) (s2Hi - h)) c3.qF c3.qC c3.tF c3.tC q23
       else true) &&
      -- 5. C3 = l3
      chk2BranchOk (max l2 (max l3 (s2Lo - l3))) (min r2 (s2Hi - l3)) l3 l3 c4.qC c4.qF c4.tC c4.tF q23 &&
      -- 6. C3 = r3
      chk2BranchOk (max l2 (max r3 (s2Lo - r3))) (min r2 (s2Hi - r3)) r3 r3 c5.qC c5.qF c5.tC c5.tF q23 &&
      -- 7. C3 = 1/3 (if in [l3, r3])
      (if 3 * l3 ≤ SCALE && SCALE ≤ 3 * r3 then
        chk2BranchOk (max l2 (max t3 (s2Lo - t3hi))) (min r2 (s2Hi - t3)) t3 t3hi c6.qC c6.qF c6.tC c6.tF q23
       else true) &&
      -- 8. C3 = 1/2 (if in [l3, r3])
      (if 2 * l3 ≤ SCALE && SCALE ≤ 2 * r3 then
        chk2BranchOk (max l2 (max h (s2Lo - h))) (min r2 (s2Hi - h)) h h c7.qC c7.qF c7.tC c7.tF q23
       else true)
  | _ => false

lemma chk2BranchOk_sound {l1 r1 l2 r2 q1 q2 t1 t2 q23 : Int}
    (hv : chk2BranchOk l1 r1 l2 r2 q1 q2 t1 t2 q23 = true)
    {x y : ℝ} (hx0 : toR l1 ≤ x) (hx1 : x ≤ toR r1) (hy0 : toR l2 ≤ y) (hy1 : y ≤ toR r2) :
    432 * (SCALE : ℝ) ^ 2 * (qStar x + qStar y) ≤ (q23 : ℝ) := by
  unfold chk2BranchOk at hv
  split_ifs at hv with hemp
  · exfalso
    have hlt : toR r2 < toR l2 := by
      unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast hemp) scale_pos_R
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨h1, h2⟩, hs⟩
    have hq1 := qStarIvValid_sound h1 hx0 hx1
    have hq2 := qStarIvValid_sound h2 hy0 hy1
    have hsR : (q1 : ℝ) + (q2 : ℝ) ≤ (q23 : ℝ) := by exact_mod_cast hs
    linarith

private lemma toR_max (a b : Int) : toR (max a b) = max (toR a) (toR b) := by
  rw [max_def, max_def]; split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (toR_mono h1)
  · exfalso; apply h1; unfold toR at h2
    exact_mod_cast (div_le_div_iff_of_pos_right scale_pos_R).mp h2
  · rfl

private lemma toR_min (a b : Int) : toR (min a b) = min (toR a) (toR b) := by
  rw [min_def, min_def]; split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (toR_mono h1)
  · exfalso; apply h1; unfold toR at h2
    exact_mod_cast (div_le_div_iff_of_pos_right scale_pos_R).mp h2
  · rfl

lemma chk2FullValid_sound {l2 r2 l3 r3 s2Lo s2Hi q23 : Int} {cs : List Chk2Case}
    (hv : chk2FullValid l2 r2 l3 r3 s2Lo s2Hi q23 cs = true)
    {C2 C3 : ℝ} (hc20 : toR l2 ≤ C2) (hc21 : C2 ≤ toR r2)
    (hc30 : toR l3 ≤ C3) (hc31 : C3 ≤ toR r3) (h32 : C3 ≤ C2)
    (hs0 : toR s2Lo ≤ C2 + C3) (hs1 : C2 + C3 ≤ toR s2Hi) :
    432 * (SCALE : ℝ) ^ 2 * (qStar C2 + qStar C3) ≤ (q23 : ℝ) := by
  unfold chk2FullValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hl2, hl2r2⟩, hr2S⟩, hl3⟩, hl3r3⟩, hr3S⟩, hmatch⟩
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp only at hmatch; contradiction)
  dsimp only at hmatch
  simp only [Bool.and_eq_true] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hl2R : 0 ≤ toR l2 := toR_mono hl2 |>.trans_eq' (by simp [toR])
  have hr2R : toR r2 ≤ 1 := (toR_mono hr2S).trans_eq (by unfold toR; field_simp [hS.ne'])
  have hl3R : 0 ≤ toR l3 := toR_mono hl3 |>.trans_eq' (by simp [toR])
  have hr3R : toR r3 ≤ 1 := (toR_mono hr3S).trans_eq (by unfold toR; field_simp [hS.ne'])
  obtain ⟨u, v, hu0, hu1, hv0, hv1, hvu, huv_sum, hq_uv, hbp⟩ :=
    qStar_ordered_2var_bp hl2R hr2R hl3R hr3R hc20 hc21 hc30 hc31 h32
  have huv_s0 : toR s2Lo ≤ u + v := huv_sum ▸ hs0
  have huv_s1 : u + v ≤ toR s2Hi := huv_sum ▸ hs1
  suffices h : 432 * (SCALE : ℝ) ^ 2 * (qStar u + qStar v) ≤ (q23 : ℝ) by
    linarith [mul_le_mul_of_nonneg_left hq_uv (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)]
  have ht3_lo : toR (ratLo 1 3) ≤ 1 / 3 := by
    have h := toR_divFloor_le (show (0 : Int) < 3 by decide) (n := 1 * SCALE)
    have hid : toR (1 * SCALE) / 3 = 1 / 3 := by unfold toR; push_cast; field_simp [hS.ne']
    exact h.trans_eq hid
  have ht3_hi : 1 / 3 ≤ toR (ratHi 1 3) := by
    have h := le_toR_divCeil (show (0 : Int) < 3 by decide) (n := 1 * SCALE)
    have hid : toR (1 * SCALE) / 3 = 1 / 3 := by unfold toR; push_cast; field_simp [hS.ne']
    exact hid.symm.trans_le h
  have hh_eq : toR (SCALE / 2) = 1 / 2 := by
    unfold toR; rw [show (SCALE / 2 : Int) = 524288 by decide]; norm_num [show (SCALE : ℝ) = 1048576 by unfold SCALE; norm_num]
  rcases hbp with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact chk2BranchOk_sound hb0 (le_refl _) (le_refl _)
      (by rw [toR_max, toR_sub]; exact max_le hv0 (by linarith))
      (by rw [toR_min, toR_min, toR_sub]; exact le_min (le_min hv1 hvu) (by linarith))
  · have hc3 : 3 * l2 ≤ SCALE ∧ SCALE ≤ 3 * r2 := by
      unfold toR at hu0 hu1
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)] at hu0
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS] at hu1
      have h0Z : l2 * 3 ≤ 1 * SCALE := by exact_mod_cast hu0
      have h1Z : 1 * SCALE ≤ r2 * 3 := by exact_mod_cast hu1
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hc3] at hb2
    exact chk2BranchOk_sound hb2 ht3_lo ht3_hi
      (by rw [toR_max, toR_sub]; exact max_le hv0 (by linarith))
      (by rw [toR_min, toR_min, toR_sub]; exact le_min (le_min hv1 (hvu.trans ht3_hi)) (by linarith))
  · have hc2 : 2 * l2 ≤ SCALE ∧ SCALE ≤ 2 * r2 := by
      unfold toR at hu0 hu1
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)] at hu0
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS] at hu1
      have h0Z : l2 * 2 ≤ 1 * SCALE := by exact_mod_cast hu0
      have h1Z : 1 * SCALE ≤ r2 * 2 := by exact_mod_cast hu1
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hc2] at hb3
    exact chk2BranchOk_sound hb3 hh_eq.le hh_eq.ge
      (by rw [toR_max, toR_sub]; exact max_le hv0 (by linarith))
      (by rw [toR_min, toR_min, toR_sub]; exact le_min (le_min hv1 (hvu.trans hh_eq.ge)) (by linarith))
  · exact chk2BranchOk_sound hb1 (le_refl _) (le_refl _)
      (by rw [toR_max, toR_sub]; exact max_le hv0 (by linarith))
      (by rw [toR_min, toR_min, toR_sub]; exact le_min (le_min hv1 hvu) (by linarith))
  · exact chk2BranchOk_sound hb4
      (by rw [toR_max, toR_max, toR_sub]; exact max_le hu0 (max_le hvu (by linarith)))
      (by rw [toR_min, toR_sub]; exact le_min hu1 (by linarith)) (le_refl _) (le_refl _)
  · have hc3 : 3 * l3 ≤ SCALE ∧ SCALE ≤ 3 * r3 := by
      unfold toR at hv0 hv1
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)] at hv0
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS] at hv1
      have h0Z : l3 * 3 ≤ 1 * SCALE := by exact_mod_cast hv0
      have h1Z : 1 * SCALE ≤ r3 * 3 := by exact_mod_cast hv1
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hc3] at hb6
    exact chk2BranchOk_sound hb6
      (by rw [toR_max, toR_max, toR_sub]; exact max_le hu0 (max_le (ht3_lo.trans hvu) (by linarith)))
      (by rw [toR_min, toR_sub]; exact le_min hu1 (by linarith)) ht3_lo ht3_hi
  · have hc2 : 2 * l3 ≤ SCALE ∧ SCALE ≤ 2 * r3 := by
      unfold toR at hv0 hv1
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)] at hv0
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS] at hv1
      have h0Z : l3 * 2 ≤ 1 * SCALE := by exact_mod_cast hv0
      have h1Z : 1 * SCALE ≤ r3 * 2 := by exact_mod_cast hv1
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hc2] at hb7
    exact chk2BranchOk_sound hb7
      (by rw [toR_max, toR_max, toR_sub]; exact max_le hu0 (max_le (hh_eq.le.trans hvu) (by linarith)))
      (by rw [toR_min, toR_sub]; exact le_min hu1 (by linarith)) hh_eq.le hh_eq.ge
  · exact chk2BranchOk_sound hb5
      (by rw [toR_max, toR_max, toR_sub]; exact max_le hu0 (max_le hvu (by linarith)))
      (by rw [toR_min, toR_sub]; exact le_min hu1 (by linarith)) (le_refl _) (le_refl _)

/-! ### `Phi1` and `dcol12Hi` Soundness -/

structure Phi1Case where
  q1 : Int
  q2 : Int
  q3 : Int
  t1 : Int
  t2 : Int
  t3 : Int
  deriving Repr, DecidableEq

structure Phi1Wit where
  cMin : Int
  cMax : Int
  phi1 : Int
  cases : List Phi1Case
  deriving Repr, DecidableEq

private def phi1PairOk (sLo sHi cMin cMax a1 b1 a2 b2 phi1 : Int) (c : Phi1Case) : Bool :=
  let ilo := max cMin (sLo - b1 - b2)
  let ihi := min cMax (sHi - a1 - a2)
  if ilo > ihi then true
  else qStarIvValid a1 b1 c.q1 c.t1 && qStarIvValid a2 b2 c.q2 c.t2 &&
       qStarIvValid ilo ihi c.q3 c.t3 && c.q1 + c.q2 + c.q3 ≤ phi1

def phi1RangeValid (sLo sHi : Int) (w : Phi1Wit) : Bool :=
  0 ≤ w.cMin && w.cMin ≤ w.cMax && w.cMax ≤ SCALE &&
  let t3l := ratLo 1 3
  let t3h := ratHi 1 3
  let h := SCALE / 2
  let has3 := 3 * w.cMin ≤ SCALE && SCALE ≤ 3 * w.cMax
  let has2 := 2 * w.cMin ≤ SCALE && SCALE ≤ 2 * w.cMax
  match w.cases with
  | [c00, c01, c02, c03, c11, c12, c13, c22, c23, c33] =>
      phi1PairOk sLo sHi w.cMin w.cMax w.cMin w.cMin w.cMin w.cMin w.phi1 c00 &&
      (if has3 then phi1PairOk sLo sHi w.cMin w.cMax w.cMin w.cMin t3l t3h w.phi1 c01 else true) &&
      (if has2 then phi1PairOk sLo sHi w.cMin w.cMax w.cMin w.cMin h h w.phi1 c02 else true) &&
      phi1PairOk sLo sHi w.cMin w.cMax w.cMin w.cMin w.cMax w.cMax w.phi1 c03 &&
      (if has3 then phi1PairOk sLo sHi w.cMin w.cMax t3l t3h t3l t3h w.phi1 c11 else true) &&
      (if has3 && has2 then phi1PairOk sLo sHi w.cMin w.cMax t3l t3h h h w.phi1 c12 else true) &&
      (if has3 then phi1PairOk sLo sHi w.cMin w.cMax t3l t3h w.cMax w.cMax w.phi1 c13 else true) &&
      (if has2 then phi1PairOk sLo sHi w.cMin w.cMax h h h h w.phi1 c22 else true) &&
      (if has2 then phi1PairOk sLo sHi w.cMin w.cMax h h w.cMax w.cMax w.phi1 c23 else true) &&
      phi1PairOk sLo sHi w.cMin w.cMax w.cMax w.cMax w.cMax w.cMax w.phi1 c33
  | _ => false

private lemma phi1PairOk_sound {sLo sHi cMin cMax a1 b1 a2 b2 phi1 : Int} {c : Phi1Case}
    (hv : phi1PairOk sLo sHi cMin cMax a1 b1 a2 b2 phi1 c = true)
    {x y z : ℝ} (hs0 : toR sLo ≤ x + y + z) (hs1 : x + y + z ≤ toR sHi)
    (hc0 : toR cMin ≤ z) (hc1 : z ≤ toR cMax)
    (hx0 : toR a1 ≤ x) (hx1 : x ≤ toR b1) (hy0 : toR a2 ≤ y) (hy1 : y ≤ toR b2) :
    432 * (SCALE : ℝ) ^ 2 * (qStar x + qStar y + qStar z) ≤ (phi1 : ℝ) := by
  unfold phi1PairOk at hv; dsimp only at hv
  split_ifs at hv with hemp
  · exfalso
    have hz_lo : toR (max cMin (sLo - b1 - b2)) ≤ z := by
      rw [toR_max, toR_sub, toR_sub]; exact max_le hc0 (by linarith)
    have hz_hi : z ≤ toR (min cMax (sHi - a1 - a2)) := by
      rw [toR_min, toR_sub, toR_sub]; exact le_min hc1 (by linarith)
    have hlt : toR (min cMax (sHi - a1 - a2)) < toR (max cMin (sLo - b1 - b2)) := by
      unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast hemp) scale_pos_R
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨h1, h2⟩, h3⟩, hsum⟩
    have hz_lo : toR (max cMin (sLo - b1 - b2)) ≤ z := by
      rw [toR_max, toR_sub, toR_sub]; exact max_le hc0 (by linarith)
    have hz_hi : z ≤ toR (min cMax (sHi - a1 - a2)) := by
      rw [toR_min, toR_sub, toR_sub]; exact le_min hc1 (by linarith)
    have hq1 := qStarIvValid_sound h1 hx0 hx1
    have hq2 := qStarIvValid_sound h2 hy0 hy1
    have hq3 := qStarIvValid_sound h3 hz_lo hz_hi
    have hsR : (c.q1 : ℝ) + (c.q2 : ℝ) + (c.q3 : ℝ) ≤ (phi1 : ℝ) := by exact_mod_cast hsum
    linarith

lemma phi1RangeValid_sound {sLo sHi : Int} {w : Phi1Wit}
    (hv : phi1RangeValid sLo sHi w = true)
    {C : Fin 3 → ℝ} (hlo : ∀ j, toR w.cMin ≤ C j) (hhi : ∀ j, C j ≤ toR w.cMax)
    (hs0 : toR sLo ≤ C 0 + C 1 + C 2) (hs1 : C 0 + C 1 + C 2 ≤ toR sHi) :
    432 * (SCALE : ℝ) ^ 2 * ∑ j : Fin 3, qStar (C j) ≤ (w.phi1 : ℝ) := by
  unfold phi1RangeValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hc0, _⟩, hcS⟩, hmatch⟩
  rcases hw : w.cases with _ | ⟨c00, _ | ⟨c01, _ | ⟨c02, _ | ⟨c03, _ | ⟨c11, _ | ⟨c12, _ | ⟨c13, _ | ⟨c22, _ | ⟨c23, _ | ⟨c33, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals rw [hw] at hmatch
  all_goals first
    | exact absurd hmatch Bool.false_ne_true
    | (dsimp only at hmatch; simp only [Bool.and_eq_true] at hmatch)
  rcases hmatch with ⟨⟨⟨⟨⟨⟨⟨⟨⟨p00, p01⟩, p02⟩, p03⟩, p11⟩, p12⟩, p13⟩, p22⟩, p23⟩, p33⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hcMin0 : 0 ≤ toR w.cMin := toR_mono hc0 |>.trans_eq' (by simp [toR])
  have hcMax1 : toR w.cMax ≤ 1 := (toR_mono hcS).trans_eq (by unfold toR; field_simp [hS.ne'])
  obtain ⟨x, y, z, hx0, hx1, hy0, hy1, hz0, hz1, hxyz, hbp_x, hbp_y, hq_le⟩ :=
    exists_two_breakpoints_qStar_ge (toR w.cMin) (toR w.cMax) (C 0 + C 1 + C 2) C hcMin0 hcMax1 hlo hhi rfl
  have hs0' : toR sLo ≤ x + y + z := hxyz.symm ▸ hs0
  have hs1' : x + y + z ≤ toR sHi := hxyz.symm ▸ hs1
  suffices h : 432 * (SCALE : ℝ) ^ 2 * (qStar x + qStar y + qStar z) ≤ (w.phi1 : ℝ) by
    linarith [mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)]
  have ht3_lo : toR (ratLo 1 3) ≤ 1 / 3 := by
    have h := toR_divFloor_le (show (0 : Int) < 3 by decide) (n := 1 * SCALE)
    have hid : toR (1 * SCALE) / 3 = 1 / 3 := by unfold toR; push_cast; field_simp [hS.ne']
    exact h.trans_eq hid
  have ht3_hi : 1 / 3 ≤ toR (ratHi 1 3) := by
    have h := le_toR_divCeil (show (0 : Int) < 3 by decide) (n := 1 * SCALE)
    have hid : toR (1 * SCALE) / 3 = 1 / 3 := by unfold toR; push_cast; field_simp [hS.ne']
    exact hid.symm.trans_le h
  have hh_eq : toR (SCALE / 2) = 1 / 2 := by
    unfold toR; rw [show (SCALE / 2 : Int) = 524288 by decide]; norm_num [show (SCALE : ℝ) = 1048576 by unfold SCALE; norm_num]
  have hhas3 : toR w.cMin ≤ 1 / 3 → 1 / 3 ≤ toR w.cMax → 3 * w.cMin ≤ SCALE ∧ SCALE ≤ 3 * w.cMax := by
    intro a b; unfold toR at a b
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 3)] at a
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hS] at b
    have h0Z : w.cMin * 3 ≤ 1 * SCALE := by exact_mod_cast a
    have h1Z : 1 * SCALE ≤ w.cMax * 3 := by exact_mod_cast b
    exact ⟨by linarith, by linarith⟩
  have hhas2 : toR w.cMin ≤ 1 / 2 → 1 / 2 ≤ toR w.cMax → 2 * w.cMin ≤ SCALE ∧ SCALE ≤ 2 * w.cMax := by
    intro a b; unfold toR at a b
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)] at a
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS] at b
    have h0Z : w.cMin * 2 ≤ 1 * SCALE := by exact_mod_cast a
    have h1Z : 1 * SCALE ≤ w.cMax * 2 := by exact_mod_cast b
    exact ⟨by linarith, by linarith⟩
  rcases hbp_x with rfl | rfl | rfl | rfl <;> rcases hbp_y with rfl | rfl | rfl | rfl
  · exact phi1PairOk_sound p00 hs0' hs1' hz0 hz1 (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  · rw [if_pos (hhas3 hy0 hy1)] at p01
    exact phi1PairOk_sound p01 hs0' hs1' hz0 hz1 (le_refl _) (le_refl _) ht3_lo ht3_hi
  · rw [if_pos (hhas2 hy0 hy1)] at p02
    exact phi1PairOk_sound p02 hs0' hs1' hz0 hz1 (le_refl _) (le_refl _) hh_eq.le hh_eq.ge
  · exact phi1PairOk_sound p03 hs0' hs1' hz0 hz1 (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  · rw [if_pos (hhas3 hx0 hx1)] at p01
    have h := phi1PairOk_sound p01 (by linarith) (by linarith)
      hz0 hz1 (le_refl _) (le_refl _) ht3_lo ht3_hi
    linarith
  · rw [if_pos (hhas3 hx0 hx1)] at p11
    exact phi1PairOk_sound p11 hs0' hs1' hz0 hz1 ht3_lo ht3_hi ht3_lo ht3_hi
  · rw [if_pos ⟨hhas3 hx0 hx1, hhas2 hy0 hy1⟩] at p12
    exact phi1PairOk_sound p12 hs0' hs1' hz0 hz1 ht3_lo ht3_hi hh_eq.le hh_eq.ge
  · rw [if_pos (hhas3 hx0 hx1)] at p13
    exact phi1PairOk_sound p13 hs0' hs1' hz0 hz1 ht3_lo ht3_hi (le_refl _) (le_refl _)
  · rw [if_pos (hhas2 hx0 hx1)] at p02
    have h := phi1PairOk_sound p02 (by linarith) (by linarith)
      hz0 hz1 (le_refl _) (le_refl _) hh_eq.le hh_eq.ge
    linarith
  · rw [if_pos ⟨hhas3 hy0 hy1, hhas2 hx0 hx1⟩] at p12
    have h := phi1PairOk_sound p12 (by linarith) (by linarith)
      hz0 hz1 ht3_lo ht3_hi hh_eq.le hh_eq.ge
    linarith
  · rw [if_pos (hhas2 hx0 hx1)] at p22
    exact phi1PairOk_sound p22 hs0' hs1' hz0 hz1 hh_eq.le hh_eq.ge hh_eq.le hh_eq.ge
  · rw [if_pos (hhas2 hx0 hx1)] at p23
    exact phi1PairOk_sound p23 hs0' hs1' hz0 hz1 hh_eq.le hh_eq.ge (le_refl _) (le_refl _)
  · have h := phi1PairOk_sound p03 (by linarith) (by linarith)
      hz0 hz1 (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    linarith
  · rw [if_pos (hhas3 hy0 hy1)] at p13
    have h := phi1PairOk_sound p13 (by linarith) (by linarith)
      hz0 hz1 ht3_lo ht3_hi (le_refl _) (le_refl _)
    linarith
  · rw [if_pos (hhas2 hy0 hy1)] at p23
    have h := phi1PairOk_sound p23 (by linarith) (by linarith)
      hz0 hz1 hh_eq.le hh_eq.ge (le_refl _) (le_refl _)
    linarith
  · exact phi1PairOk_sound p33 hs0' hs1' hz0 hz1 (le_refl _) (le_refl _) (le_refl _) (le_refl _)

def dcol12Hi (l1 r1 l2 r2 l3 r3 sHi : Int) : Int :=
  let cand (x1 x2 lk hk : Int) : Int :=
    let xk := min hk (sHi - x1 - x2)
    if xk ≥ lk then x1 * x1 + x2 * x2 + xk * xk else 0
  let v0 := max (max (cand l2 l3 l1 r1) (cand l2 r3 l1 r1)) (max (cand r2 l3 l1 r1) (cand r2 r3 l1 r1))
  let v1 := max (max (cand l1 l3 l2 r2) (cand l1 r3 l2 r2)) (max (cand r1 l3 l2 r2) (cand r1 r3 l2 r2))
  let v2 := max (max (cand l1 l2 l3 r3) (cand l1 r2 l3 r3)) (max (cand r1 l2 l3 r3) (cand r1 r2 l3 r3))
  max v0 (max v1 v2)

private lemma sq_push_1var {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  have : x ^ 2 ≤ a ^ 2 ∨ x ^ 2 ≤ b ^ 2 := by
    rcases le_total 0 x with hx | hx <;> [right; left] <;> nlinarith
  rcases this with h | h <;> [exact h.trans (le_max_left _ _); exact h.trans (le_max_right _ _)]

private lemma sq_push_2var_box {a1 b1 a2 b2 x y S : ℝ}
    (hx0 : a1 ≤ x) (hx1 : x ≤ b1) (hy0 : a2 ≤ y) (hy1 : y ≤ b2) (hsum : x + y = S) :
    ∃ u v : ℝ, a1 ≤ u ∧ u ≤ b1 ∧ a2 ≤ v ∧ v ≤ b2 ∧ u + v = S ∧
      x ^ 2 + y ^ 2 ≤ u ^ 2 + v ^ 2 ∧ (u = a1 ∨ u = b1 ∨ v = a2 ∨ v = b2) := by
  set dp := min (b1 - x) (y - a2)
  set dm := min (x - a1) (b2 - y)
  have hdp0 : 0 ≤ dp := le_min (by linarith) (by linarith)
  have hdm0 : 0 ≤ dm := le_min (by linarith) (by linarith)
  rcases le_total y x with hyx | hxy
  · have h1 : x ^ 2 + y ^ 2 ≤ (x + dp) ^ 2 + (y - dp) ^ 2 := by
      have : (x + dp) ^ 2 + (y - dp) ^ 2 - (x ^ 2 + y ^ 2) = 2 * dp * (x - y + dp) := by ring
      nlinarith [mul_nonneg hdp0 (by linarith : 0 ≤ x - y + dp)]
    rcases min_cases (b1 - x) (y - a2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · refine ⟨x + dp, y - dp, by linarith, by linarith, by linarith [min_le_right (b1 - x) (y - a2)],
        by linarith, by linarith, h1, Or.inr (Or.inl (by linarith))⟩
    · refine ⟨x + dp, y - dp, by linarith, by linarith [min_le_left (b1 - x) (y - a2)], by linarith,
        by linarith, by linarith, h1, Or.inr (Or.inr (Or.inl (by linarith)))⟩
  · have h2 : x ^ 2 + y ^ 2 ≤ (x - dm) ^ 2 + (y + dm) ^ 2 := by
      have : (x - dm) ^ 2 + (y + dm) ^ 2 - (x ^ 2 + y ^ 2) = 2 * dm * (y - x + dm) := by ring
      nlinarith [mul_nonneg hdm0 (by linarith : 0 ≤ y - x + dm)]
    rcases min_cases (x - a1) (b2 - y) with ⟨hm, _⟩ | ⟨hm, _⟩
    · refine ⟨x - dm, y + dm, by linarith, by linarith, by linarith, by linarith [min_le_right (x - a1) (b2 - y)],
        by linarith, h2, Or.inl (by linarith)⟩
    · refine ⟨x - dm, y + dm, by linarith [min_le_left (x - a1) (b2 - y)], by linarith, by linarith,
        by linarith, by linarith, h2, Or.inr (Or.inr (Or.inr (by linarith)))⟩

lemma dcol12Hi_sound {l1 r1 l2 r2 l3 r3 sHi : Int}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    {c0 c1 c2 : ℝ} (hc0a : toR l1 ≤ c0) (hc0b : c0 ≤ toR r1)
    (hc1a : toR l2 ≤ c1) (hc1b : c1 ≤ toR r2)
    (hc2a : toR l3 ≤ c2) (hc2b : c2 ≤ toR r3)
    (hsum : c0 + c1 + c2 ≤ toR sHi) :
    (SCALE : ℝ) ^ 2 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) ≤ (dcol12Hi l1 r1 l2 r2 l3 r3 sHi : ℝ) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  set M_R : ℝ := (dcol12Hi l1 r1 l2 r2 l3 r3 sHi : ℝ) / (SCALE : ℝ) ^ 2
  suffices h : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ≤ M_R by
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (SCALE : ℝ) ^ 2)
    dsimp only [M_R] at this; rwa [mul_div_cancel₀ _ (by positivity)] at this
  -- Prove each of the 12 vertices has norm^2 <= M_R
  have hcand : ∀ x1 x2 lk hk : Int, (0 ≤ lk) →
      (let xk := min hk (sHi - x1 - x2); if xk ≥ lk then x1 * x1 + x2 * x2 + xk * xk else 0) ≤ dcol12Hi l1 r1 l2 r2 l3 r3 sHi →
      ∀ (v : ℝ), toR lk ≤ v → v ≤ toR hk → toR x1 + toR x2 + v ≤ toR sHi →
      toR x1 ^ 2 + toR x2 ^ 2 + v ^ 2 ≤ M_R := by
    intro x1 x2 lk hk hlk0 hle v hvl hvh hvsum
    set xk := min hk (sHi - x1 - x2)
    have hxk_ge : lk ≤ xk := by
      have : toR lk ≤ toR xk := by
        dsimp only [xk]; rw [toR_min, toR_sub, toR_sub]; exact le_min (hvl.trans hvh) (by linarith)
      unfold toR at this; exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
    have hv_le : v ≤ toR xk := by
      dsimp only [xk]; rw [toR_min, toR_sub, toR_sub]; exact le_min hvh (by linarith)
    have hvl_nn : 0 ≤ v := (toR_mono hlk0 |>.trans_eq' (by simp [toR])).trans hvl
    have hv_sq : v ^ 2 ≤ toR xk ^ 2 := by nlinarith
    dsimp only at hle
    rw [if_pos hxk_ge] at hle
    have hR : (x1 : ℝ) ^ 2 + (x2 : ℝ) ^ 2 + (xk : ℝ) ^ 2 ≤ (dcol12Hi l1 r1 l2 r2 l3 r3 sHi : ℝ) := by
      have hR' : (x1 : ℝ) * (x1 : ℝ) + (x2 : ℝ) * (x2 : ℝ) + (xk : ℝ) * (xk : ℝ) ≤ (dcol12Hi l1 r1 l2 r2 l3 r3 sHi : ℝ) := by exact_mod_cast hle
      linarith
    have hid : toR x1 ^ 2 + toR x2 ^ 2 + toR xk ^ 2 =
        ((x1 : ℝ) ^ 2 + (x2 : ℝ) ^ 2 + (xk : ℝ) ^ 2) / (SCALE : ℝ) ^ 2 := by unfold toR; ring
    have h_ub : toR x1 ^ 2 + toR x2 ^ 2 + toR xk ^ 2 ≤ M_R := by
      dsimp only [M_R]; rw [hid]; exact div_le_div_of_nonneg_right hR (by positivity)
    linarith
  have hv0_le : ∀ x1 x2 lk hk : Int,
      ((if min hk (sHi - x1 - x2) ≥ lk then x1 * x1 + x2 * x2 + min hk (sHi - x1 - x2) * min hk (sHi - x1 - x2) else 0) ≤
        dcol12Hi l1 r1 l2 r2 l3 r3 sHi) → True := fun _ _ _ _ _ => trivial
  -- Use direct 12-vertex checks via `le_max_*`:
  have hk00 : ∀ v, toR l1 ≤ v → v ≤ toR r1 → toR l2 + toR l3 + v ≤ toR sHi → toR l2 ^ 2 + toR l3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand l2 l3 l1 r1 hl1 (by unfold dcol12Hi; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hk01 : ∀ v, toR l1 ≤ v → v ≤ toR r1 → toR l2 + toR r3 + v ≤ toR sHi → toR l2 ^ 2 + toR r3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand l2 r3 l1 r1 hl1 (by unfold dcol12Hi; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hk02 : ∀ v, toR l1 ≤ v → v ≤ toR r1 → toR r2 + toR l3 + v ≤ toR sHi → toR r2 ^ 2 + toR l3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand r2 l3 l1 r1 hl1 (by unfold dcol12Hi; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hk03 : ∀ v, toR l1 ≤ v → v ≤ toR r1 → toR r2 + toR r3 + v ≤ toR sHi → toR r2 ^ 2 + toR r3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand r2 r3 l1 r1 hl1 (by unfold dcol12Hi; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hk10 : ∀ v, toR l2 ≤ v → v ≤ toR r2 → toR l1 + toR l3 + v ≤ toR sHi → toR l1 ^ 2 + toR l3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand l1 l3 l2 r2 hl2 (by unfold dcol12Hi; exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hk11 : ∀ v, toR l2 ≤ v → v ≤ toR r2 → toR l1 + toR r3 + v ≤ toR sHi → toR l1 ^ 2 + toR r3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand l1 r3 l2 r2 hl2 (by unfold dcol12Hi; exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hk12 : ∀ v, toR l2 ≤ v → v ≤ toR r2 → toR r1 + toR l3 + v ≤ toR sHi → toR r1 ^ 2 + toR l3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand r1 l3 l2 r2 hl2 (by unfold dcol12Hi; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hk13 : ∀ v, toR l2 ≤ v → v ≤ toR r2 → toR r1 + toR r3 + v ≤ toR sHi → toR r1 ^ 2 + toR r3 ^ 2 + v ^ 2 ≤ M_R :=
    hcand r1 r3 l2 r2 hl2 (by unfold dcol12Hi; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hk20 : ∀ v, toR l3 ≤ v → v ≤ toR r3 → toR l1 + toR l2 + v ≤ toR sHi → toR l1 ^ 2 + toR l2 ^ 2 + v ^ 2 ≤ M_R :=
    hcand l1 l2 l3 r3 hl3 (by unfold dcol12Hi; exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hk21 : ∀ v, toR l3 ≤ v → v ≤ toR r3 → toR l1 + toR r2 + v ≤ toR sHi → toR l1 ^ 2 + toR r2 ^ 2 + v ^ 2 ≤ M_R :=
    hcand l1 r2 l3 r3 hl3 (by unfold dcol12Hi; exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hk22 : ∀ v, toR l3 ≤ v → v ≤ toR r3 → toR r1 + toR l2 + v ≤ toR sHi → toR r1 ^ 2 + toR l2 ^ 2 + v ^ 2 ≤ M_R :=
    hcand r1 l2 l3 r3 hl3 (by unfold dcol12Hi; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hk23 : ∀ v, toR l3 ≤ v → v ≤ toR r3 → toR r1 + toR r2 + v ≤ toR sHi → toR r1 ^ 2 + toR r2 ^ 2 + v ^ 2 ≤ M_R :=
    hcand r1 r2 l3 r3 hl3 (by unfold dcol12Hi; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hbp0 : ∀ a0 : Int, a0 = l1 ∨ a0 = r1 → ∀ y z : ℝ,
      toR l2 ≤ y → y ≤ toR r2 → toR l3 ≤ z → z ≤ toR r3 → toR a0 + y + z ≤ toR sHi →
      toR a0 ^ 2 + y ^ 2 + z ^ 2 ≤ M_R := by
    intro a0 ha0 y z hy0 hy1 hz0 hz1 hsyz
    set uy := min (toR r2) (toR sHi - toR a0 - z)
    have hyu : y ≤ uy := le_min hy1 (by linarith)
    rcases le_total (toR l2 ^ 2) (uy ^ 2) with h1 | h1
    · have hsq1 : y ^ 2 ≤ uy ^ 2 := (sq_push_1var hy0 hyu).trans (by rw [max_eq_right h1])
      rcases min_cases (toR r2) (toR sHi - toR a0 - z) with ⟨hm1, _⟩ | ⟨hm1, _⟩
      · have huy_eq : uy = toR r2 := hm1
        rw [huy_eq] at hsq1
        rcases ha0 with rfl | rfl
        · linarith [hk21 z hz0 hz1 (by linarith)]
        · linarith [hk23 z hz0 hz1 (by linarith)]
      · have huy_eq : uy = toR sHi - toR a0 - z := hm1
        obtain ⟨u, v, hu0, hu1, hv0, hv1, huv_s, huv_sq, hbp⟩ :=
          sq_push_2var_box (hy0.trans hyu) (show uy ≤ toR r2 from min_le_left _ _) hz0 hz1
            (show uy + z = toR sHi - toR a0 by rw [huy_eq]; ring)
        rcases hbp with rfl | rfl | rfl | rfl
        · rcases ha0 with rfl | rfl
          · linarith [hk20 v hv0 hv1 (by linarith)]
          · linarith [hk22 v hv0 hv1 (by linarith)]
        · rcases ha0 with rfl | rfl
          · linarith [hk21 v hv0 hv1 (by linarith)]
          · linarith [hk23 v hv0 hv1 (by linarith)]
        · rcases ha0 with rfl | rfl
          · linarith [hk10 u hu0 hu1 (by linarith)]
          · linarith [hk12 u hu0 hu1 (by linarith)]
        · rcases ha0 with rfl | rfl
          · linarith [hk11 u hu0 hu1 (by linarith)]
          · linarith [hk13 u hu0 hu1 (by linarith)]
    · have hsq1 : y ^ 2 ≤ toR l2 ^ 2 := (sq_push_1var hy0 hyu).trans (by rw [max_eq_left h1])
      rcases ha0 with rfl | rfl
      · linarith [hk20 z hz0 hz1 (by linarith)]
      · linarith [hk22 z hz0 hz1 (by linarith)]
  have hbp1 : ∀ a1 : Int, a1 = l2 ∨ a1 = r2 → ∀ x z : ℝ,
      toR l1 ≤ x → x ≤ toR r1 → toR l3 ≤ z → z ≤ toR r3 → x + toR a1 + z ≤ toR sHi →
      x ^ 2 + toR a1 ^ 2 + z ^ 2 ≤ M_R := by
    intro a1 ha1 x z hx0 hx1 hz0 hz1 hsxz
    set ux := min (toR r1) (toR sHi - toR a1 - z)
    have hxu : x ≤ ux := le_min hx1 (by linarith)
    rcases le_total (toR l1 ^ 2) (ux ^ 2) with h1 | h1
    · have hsq1 : x ^ 2 ≤ ux ^ 2 := (sq_push_1var hx0 hxu).trans (by rw [max_eq_right h1])
      rcases min_cases (toR r1) (toR sHi - toR a1 - z) with ⟨hm1, _⟩ | ⟨hm1, _⟩
      · have hux_eq : ux = toR r1 := hm1
        rw [hux_eq] at hsq1
        rcases ha1 with rfl | rfl
        · linarith [hk22 z hz0 hz1 (by linarith)]
        · linarith [hk23 z hz0 hz1 (by linarith)]
      · have hux_eq : ux = toR sHi - toR a1 - z := hm1
        obtain ⟨u, v, hu0, hu1, hv0, hv1, huv_s, huv_sq, hbp⟩ :=
          sq_push_2var_box (hx0.trans hxu) (show ux ≤ toR r1 from min_le_left _ _) hz0 hz1
            (show ux + z = toR sHi - toR a1 by rw [hux_eq]; ring)
        rcases hbp with rfl | rfl | rfl | rfl
        · rcases ha1 with rfl | rfl
          · linarith [hk20 v hv0 hv1 (by linarith)]
          · linarith [hk21 v hv0 hv1 (by linarith)]
        · rcases ha1 with rfl | rfl
          · linarith [hk22 v hv0 hv1 (by linarith)]
          · linarith [hk23 v hv0 hv1 (by linarith)]
        · rcases ha1 with rfl | rfl
          · linarith [hk00 u hu0 hu1 (by linarith)]
          · linarith [hk02 u hu0 hu1 (by linarith)]
        · rcases ha1 with rfl | rfl
          · linarith [hk01 u hu0 hu1 (by linarith)]
          · linarith [hk03 u hu0 hu1 (by linarith)]
    · have hsq1 : x ^ 2 ≤ toR l1 ^ 2 := (sq_push_1var hx0 hxu).trans (by rw [max_eq_left h1])
      rcases ha1 with rfl | rfl
      · linarith [hk20 z hz0 hz1 (by linarith)]
      · linarith [hk21 z hz0 hz1 (by linarith)]
  set u0 := min (toR r1) (toR sHi - c1 - c2)
  have hc0u : c0 ≤ u0 := le_min hc0b (by linarith)
  rcases le_total (toR l1 ^ 2) (u0 ^ 2) with h0 | h0
  · have hsq0 : c0 ^ 2 ≤ u0 ^ 2 := (sq_push_1var hc0a hc0u).trans (by rw [max_eq_right h0])
    rcases min_cases (toR r1) (toR sHi - c1 - c2) with ⟨hm0, _⟩ | ⟨hm0, _⟩
    · have hu0_eq : u0 = toR r1 := hm0
      rw [hu0_eq] at hsq0
      linarith [hbp0 r1 (Or.inr rfl) c1 c2 hc1a hc1b hc2a hc2b (by linarith)]
    · have hu0_eq : u0 = toR sHi - c1 - c2 := hm0
      obtain ⟨u, v, hu0, hu1, hv0, hv1, huv_s, huv_sq, hbp⟩ :=
        sq_push_2var_box (hc0a.trans hc0u) (show u0 ≤ toR r1 from min_le_left _ _) hc1a hc1b
          (show u0 + c1 = toR sHi - c2 by rw [hu0_eq]; ring)
      rcases hbp with rfl | rfl | rfl | rfl
      · linarith [hbp0 l1 (Or.inl rfl) v c2 hv0 hv1 hc2a hc2b (by linarith)]
      · linarith [hbp0 r1 (Or.inr rfl) v c2 hv0 hv1 hc2a hc2b (by linarith)]
      · linarith [hbp1 l2 (Or.inl rfl) u c2 hu0 hu1 hc2a hc2b (by linarith)]
      · linarith [hbp1 r2 (Or.inr rfl) u c2 hu0 hu1 hc2a hc2b (by linarith)]
  · have hsq0 : c0 ^ 2 ≤ toR l1 ^ 2 := (sq_push_1var hc0a hc0u).trans (by rw [max_eq_left h0])
    linarith [hbp0 l1 (Or.inl rfl) c1 c2 hc1a hc1b hc2a hc2b (by linarith)]

/-! ## Section 3: Algebraic Bridge Lemmas & `S_4` Dual Checkers -/

section OuterSection3

private lemma scale_sq_pos_R : (0 : ℝ) < (SCALE : ℝ) ^ 2 := by
  have := scale_pos_R; positivity

lemma toR_div_eq (x : Int) : (x : ℝ) = (SCALE : ℝ) * toR x := by
  unfold toR
  have hS : (SCALE : ℝ) ≠ 0 := scale_pos_R.ne'
  field_simp

lemma isDoublyStochastic_transpose {n : Nat} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) : IsDoublyStochastic Aᵀ :=
  ⟨fun i j => hA.nonneg j i, hA.col_sum, hA.row_sum⟩

lemma walshY_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshY Aᵀ = (walshY A)ᵀ := by
  unfold walshY
  exact GyiresConjecture20.Order4.walshBlock_transpose A

lemma walshS_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshS Aᵀ = walshS A := by
  unfold walshS frobNormSq
  rw [walshY_transpose]
  simp only [Matrix.transpose_apply, Fin.sum_univ_three]
  ring

lemma walshU_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshU Aᵀ = walshU A := by
  simp only [walshU, walshZ, walshY_transpose, frobNormSq, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three]
  ring

lemma Qmat_transpose (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qmat Yᵀ = Qmat Y := by
  simp only [Qmat, Qrow, Qcol, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

lemma bernA2_transpose {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    bernA2 Aᵀ = bernA2 A := by
  rw [bernA2_eq (isDoublyStochastic_transpose hA), bernA2_eq hA,
    walshS_transpose, walshY_transpose, Matrix.permanent_transpose,
    walshU_transpose, Qmat_transpose]

lemma walshK_col_eq {A : Matrix (Fin 4) (Fin 4) ℝ} :
    walshK Aᵀ = walshU A - walshDcol (walshY A) := by
  have hU := walshU_eq_D_add_K Aᵀ
  have hD : walshD Aᵀ = walshDcol (walshY A) := by
    simp only [walshD, walshZ, walshDcol, walshY_transpose, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three]
  rw [walshU_transpose] at hU
  linarith

lemma walshK_col_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) :
    0 ≤ walshU A - walshDcol (walshY A) := by
  rw [← walshK_col_eq]; exact walshK_nonneg Aᵀ

lemma walshS_eq_sum_col (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshS A = ∑ j : Fin 3, ((walshY A)ᵀ * walshY A) j j := by
  unfold walshS frobNormSq
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

lemma walshZ_diag_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 3) :
    0 ≤ walshZ A i i := by
  have hz : walshZ A i i = walshY A i 0 ^ 2 + walshY A i 1 ^ 2 + walshY A i 2 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  rw [hz]; positivity

lemma walshZ_diag_le_one {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (i : Fin 3) :
    walshZ A i i ≤ 1 := by
  have hz : walshZ A i i =
      |walshY A i 0| ^ 2 + |walshY A i 1| ^ 2 + |walshY A i 2| ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq_abs]
    ring
  have h1 : |walshY A i 0| + |walshY A i 1| + |walshY A i 2| ≤ 1 := by
    have h := walsh_l1_col (isDoublyStochastic_transpose hA) i
    have ht : ∀ j : Fin 3, walshY A i j = walshY Aᵀ j i := fun j => by
      rw [walshY_transpose]; rfl
    rw [ht 0, ht 1, ht 2]
    exact h
  rw [hz]
  nlinarith [abs_nonneg (walshY A i 0), abs_nonneg (walshY A i 1), abs_nonneg (walshY A i 2)]

lemma col_diag_bounds {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (j : Fin 3) :
    0 ≤ ((walshY A)ᵀ * walshY A) j j ∧ ((walshY A)ᵀ * walshY A) j j ≤ 1 := by
  have hCj : ((walshY A)ᵀ * walshY A) j j = walshZ Aᵀ j j := by
    simp only [walshZ, walshY_transpose, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
  rw [hCj]
  exact ⟨walshZ_diag_nonneg Aᵀ j, walshZ_diag_le_one (isDoublyStochastic_transpose hA) j⟩

lemma rowSqNorm4_bounds {A : Matrix (Fin 4) (Fin 4) ℝ} (_hA : IsDoublyStochastic A) (i : Fin 3) :
    0 ≤ rowSqNorm4 (walshY A) i ∧ rowSqNorm4 (walshY A) i ≤ walshZ A i i :=
  ⟨rowSqNorm4_nonneg _ _, rowSqNorm4_le_diag A i⟩

lemma g3_nonneg_of_mem {r : ℝ} (_h0 : 1 / 4 ≤ r) (h1 : r ≤ 1) : 0 ≤ g3 r := by
  unfold g3
  split_ifs with h14 h13 h12
  · exact le_rfl
  · have ht0 : 0 ≤ Real.sqrt (12 * r - 3) := Real.sqrt_nonneg _
    have ht1 : Real.sqrt (12 * r - 3) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) (by norm_num)
  · have ht0 : 0 ≤ Real.sqrt (6 * r - 2) := Real.sqrt_nonneg _
    have ht1 : Real.sqrt (6 * r - 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) (by norm_num)
  · exact mul_nonneg (by linarith) (by linarith)

lemma sum_g3_row_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    0 ≤ ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) :=
  Finset.sum_nonneg fun i _ =>
    let hb := sum_cube_ge_m3 (fun j => hA.nonneg i j) (hA.row_sum i)
    g3_nonneg_of_mem hb.1 hb.2.1

private lemma cs3_sq_local (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

lemma perm_sq_le_four_thirds (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    let Z := Y * Yᵀ
    3 * Y.permanent ^ 2 ≤ 4 * Z 0 0 * Z 1 1 * Z 2 2 := by
  intro Z
  have hz_eq : ∀ i : Fin 3, Z i i = Y i 0 ^ 2 + Y i 1 ^ 2 + Y i 2 ^ 2 := fun i => by
    simp only [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  have hp2 : Y 2 0 * (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) +
      Y 2 1 * (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) +
      Y 2 2 * (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) = Y.permanent := by
    simp only [permanent_fin3]; ring
  have hcs := cs3_sq_local (Y 2 0) (Y 2 1) (Y 2 2)
    (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1)
    (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0)
    (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0)
  rw [hp2, ← hz_eq 2] at hcs
  have hsos' :
      3 * ((Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) ^ 2 +
          (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) ^ 2 +
          (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) ^ 2) ≤
      4 * Z 0 0 * Z 1 1 := by
    have hnn : 0 ≤ (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) ^ 2 +
        (Y 0 0 * Y 1 2 - Y 0 2 * Y 1 0) ^ 2 +
        (Y 0 1 * Y 1 2 - Y 0 2 * Y 1 1) ^ 2 +
        2 * ((Y 0 0 * Y 1 0 - Y 0 1 * Y 1 1) ^ 2 +
          (Y 0 0 * Y 1 0 - Y 0 2 * Y 1 2) ^ 2 +
          (Y 0 1 * Y 1 1 - Y 0 2 * Y 1 2) ^ 2) := by positivity
    have hid : 4 * Z 0 0 * Z 1 1 -
        3 * ((Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) ^ 2 +
          (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) ^ 2 +
          (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) ^ 2) =
        (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) ^ 2 +
          (Y 0 0 * Y 1 2 - Y 0 2 * Y 1 0) ^ 2 +
          (Y 0 1 * Y 1 2 - Y 0 2 * Y 1 1) ^ 2 +
          2 * ((Y 0 0 * Y 1 0 - Y 0 1 * Y 1 1) ^ 2 +
            (Y 0 0 * Y 1 0 - Y 0 2 * Y 1 2) ^ 2 +
            (Y 0 1 * Y 1 1 - Y 0 2 * Y 1 2) ^ 2) := by
      rw [hz_eq 0, hz_eq 1]; ring
    linarith only [hnn, hid]
  have hz2_nn : 0 ≤ Z 2 2 := by rw [hz_eq 2]; positivity
  nlinarith only [hcs, hsos', hz2_nn]

/-- Base row lower bound quantity: `sPartRow A := bernA2 A - (walshU A / 4 - 3 / 2 * Qmat (walshY A))`. -/
noncomputable def sPartRow (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  bernA2 A - (walshU A / 4 - 3 / 2 * Qmat (walshY A))

lemma sPartRow_eq_sp1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    sPartRow A = walshS A / 8 + walshS A ^ 2 / 8 + 3 / 4 * (walshY A).permanent := by
  unfold sPartRow; linarith only [bernA2_eq hA]

lemma sPartRow_ge_m3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A ^ 2 / 4 + walshK A / 4 + 1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) ≤
      sPartRow A := by
  unfold sPartRow; linarith only [bernA2_ge_row_m3 hA]

lemma sPartRow_ge_m3_col {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A ^ 2 / 4 + walshK Aᵀ / 4 + 1 / 2 * ∑ j : Fin 4, g3 (∑ i : Fin 4, Aᵀ j i ^ 2) ≤
      sPartRow A := by
  have hm := bernA2_ge_row_m3 (isDoublyStochastic_transpose hA)
  rw [bernA2_transpose hA, walshS_transpose, walshU_transpose, walshY_transpose, Qmat_transpose] at hm
  unfold sPartRow
  linarith only [hm]

lemma sPartRow_ge_b1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A / 12 - walshK A / 4 ≤ sPartRow A := by
  unfold sPartRow; linarith only [bernA2_ge_two_B1 hA]

lemma sPartRow_ge_b2 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A ^ 2 + 4 * walshS A - 1) / 16 - walshK A / 8 ≤ sPartRow A := by
  unfold sPartRow; linarith only [bernA2_ge_B2_coupled hA]

lemma sPartRow_ge_b3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A ^ 2 + 4 * walshS A - 3) / 8 ≤ sPartRow A := by
  unfold sPartRow; linarith only [bernA2_ge_B3_coupled hA]

lemma orth_U_sub_Qmat_ge (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (walshU A - walshDcol (walshY A)) / 4 - walshS A ^ 2 / 6 - walshD A / 4 ≤
      walshU A / 4 - 3 / 2 * Qmat (walshY A) := by
  have hQ := Qmat_le_orth (walshY A)
  have hDr : walshDrow (walshY A) = walshD A := by
    simp only [walshDrow, walshD, walshZ, Fin.sum_univ_three]
  have hfrob : frobNormSq (walshY A) = walshS A := by
    simp only [frobNormSq, walshS, Fin.sum_univ_three]
  rw [hDr, hfrob] at hQ
  linarith only [hQ]

lemma orth_diag_diff_identity (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshS A ^ 2 / 4 - walshS A ^ 2 / 6 - walshD A / 4 =
      -(((walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
        (walshZ A 1 1 - walshZ A 2 2) ^ 2) / 12) := by
  have hS := walshS_eq_trace_Z A
  have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
  rw [hS, hD]; ring

lemma Qmat_le_two_thirds_U (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Qmat (walshY A) ≤ 2 / 3 * walshU A := by
  have hQ := Qmat_le_orth (walshY A)
  have hDr : walshDrow (walshY A) = walshD A := by
    simp only [walshDrow, walshD, walshZ, Fin.sum_univ_three]
  have hfrob : frobNormSq (walshY A) = walshS A := by
    simp only [frobNormSq, walshS, Fin.sum_univ_three]
  have hDc : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
  have hDU : walshD A ≤ walshU A := by linarith only [walshU_eq_D_add_K A, walshK_nonneg A]
  have hSD : walshS A ^ 2 ≤ 3 * walshD A := by
    have hS := walshS_eq_trace_Z A
    have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
    rw [hS, hD]
    nlinarith [sq_nonneg (walshZ A 0 0 - walshZ A 1 1),
      sq_nonneg (walshZ A 0 0 - walshZ A 2 2), sq_nonneg (walshZ A 1 1 - walshZ A 2 2)]
  rw [hDr, hfrob] at hQ
  linarith only [hQ, hDc, hDU, hSD]

lemma bernA2_ge_sPartRow_sub_3qU {A : Matrix (Fin 4) (Fin 4) ℝ} :
    sPartRow A - 3 / 4 * walshU A ≤ bernA2 A := by
  unfold sPartRow; linarith only [Qmat_le_two_thirds_U A]

lemma bernA2_ge_sPartRow_H3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    sPartRow A + walshK A / 4 +
        psiH3 (walshZ A 0 0) + psiH3 (walshZ A 1 1) + psiH3 (walshZ A 2 2) -
        3 / 2 * Qcol (walshY A) ≤ bernA2 A := by
  have hQr := Qrow_le_sum_qStar hA
  simp only [Fin.sum_univ_three] at hQr
  have hQ : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
  have hU := walshU_eq_D_add_K A
  have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
  unfold sPartRow psiH3
  linarith only [hQr, hQ, hU, hD]

lemma bernA2_ge_sPartRow_sub_Qrow_U {A : Matrix (Fin 4) (Fin 4) ℝ} :
    sPartRow A - 3 / 2 * Qrow (walshY A) - walshU A / 4 ≤ bernA2 A := by
  have hQ : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
  have hQc : 3 * Qcol (walshY A) ≤ walshDcol (walshY A) := by
    have hdiff : walshDcol (walshY A) - 3 * Qcol (walshY A) =
        ∑ j : Fin 3, (1 / 2 : ℝ) *
          ((walshY A 0 j ^ 2 - walshY A 1 j ^ 2) ^ 2 +
            (walshY A 0 j ^ 2 - walshY A 2 j ^ 2) ^ 2 +
            (walshY A 1 j ^ 2 - walshY A 2 j ^ 2) ^ 2) := by
      simp only [walshDcol, Qcol, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    have hnn : 0 ≤ walshDcol (walshY A) - 3 * Qcol (walshY A) := by
      rw [hdiff]; exact Finset.sum_nonneg fun _ _ => by positivity
    linarith only [hnn]
  have hDu : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
  unfold sPartRow
  linarith only [hQ, hQc, hDu]

lemma three_half_Qmat_eq_D_pcol (A : Matrix (Fin 4) (Fin 4) ℝ) :
    3 / 2 * Qmat (walshY A) =
      3 / 4 * walshD A +
        ∑ j : Fin 3, (3 * (walshY A 0 j ^ 2 * walshY A 1 j ^ 2 +
          walshY A 0 j ^ 2 * walshY A 2 j ^ 2 + walshY A 1 j ^ 2 * walshY A 2 j ^ 2) -
          3 / 4 * ((walshY A)ᵀ * walshY A) j j ^ 2) := by
  simp only [Qmat, Qrow, Qcol, walshD, walshZ, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three]
  ring

lemma three_half_Qmat_eq_D_pcol_perm (A : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 3)) :
    3 / 2 * Qmat (walshY A) =
      3 / 4 * walshD A +
        ∑ k : Fin 3, (3 * (walshY A 0 (σ k) ^ 2 * walshY A 1 (σ k) ^ 2 +
          walshY A 0 (σ k) ^ 2 * walshY A 2 (σ k) ^ 2 +
          walshY A 1 (σ k) ^ 2 * walshY A 2 (σ k) ^ 2) -
          3 / 4 * ((walshY A)ᵀ * walshY A) (σ k) (σ k) ^ 2) := by
  let g : Fin 3 → ℝ := fun j =>
    3 * (walshY A 0 j ^ 2 * walshY A 1 j ^ 2 +
      walshY A 0 j ^ 2 * walshY A 2 j ^ 2 +
      walshY A 1 j ^ 2 * walshY A 2 j ^ 2) -
      3 / 4 * ((walshY A)ᵀ * walshY A) j j ^ 2
  have hcomp : ∑ k : Fin 3, g (σ k) = ∑ j : Fin 3, g j := Equiv.sum_comp σ g
  change _ = 3 / 4 * walshD A + ∑ k : Fin 3, g (σ k)
  rw [hcomp]
  exact three_half_Qmat_eq_D_pcol A

lemma three_half_walshS4_ge_rayleigh_dual_perm (A : Matrix (Fin 4) (Fin 4) ℝ)
    (σ : Equiv.Perm (Fin 3)) (α β γ Rhi : Fin 3 → ℝ)
    (hγ : ∀ j : Fin 3, 0 ≤ γ j) (hRhi : ∀ i : Fin 3, walshZ A i i ≤ Rhi i) :
    let Y := walshY A
    let Z := walshZ A
    let C := fun j : Fin 3 => (Y.transpose * Y) (σ j) (σ j)
    3 * (∑ i : Fin 3, α i * Z i i) +
      3 * (∑ j : Fin 3, (β j - γ j * Real.sqrt (2 * walshK A / 3)) * C j) +
      3 * (∑ j : Fin 3, γ j * C j ^ 2) -
      3 / 2 * (∑ i : Fin 3, ∑ j : Fin 3, (max 0 (α i + β j + γ j * Rhi i)) ^ 2) ≤
      3 / 2 * walshS4 Y := by
  intro Y Z C
  have h := three_half_walshS4_ge_rayleigh_dual A α (fun j => β (σ.symm j)) (fun j => γ (σ.symm j))
    Rhi (fun j => hγ (σ.symm j)) hRhi
  dsimp only at h
  have h1 : ∑ j : Fin 3, (β (σ.symm j) - γ (σ.symm j) * Real.sqrt (2 * walshK A / 3)) *
      (Y.transpose * Y) j j =
      ∑ k : Fin 3, (β k - γ k * Real.sqrt (2 * walshK A / 3)) * C k := by
    rw [← Equiv.sum_comp σ]; simp [C]
  have h2 : ∑ j : Fin 3, γ (σ.symm j) * (Y.transpose * Y) j j ^ 2 =
      ∑ k : Fin 3, γ k * C k ^ 2 := by
    rw [← Equiv.sum_comp σ]; simp [C]
  have h3 : ∑ i : Fin 3, ∑ j : Fin 3, (max 0 (α i + β (σ.symm j) + γ (σ.symm j) * Rhi i)) ^ 2 =
      ∑ i : Fin 3, ∑ k : Fin 3, (max 0 (α i + β k + γ k * Rhi i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]; simp
  rw [h1, h2, h3] at h
  exact h

lemma exists_perm_fin3_antitone (f : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 2) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 0) := by
  by_cases h01 : f 0 ≤ f 1 <;> by_cases h12 : f 1 ≤ f 2 <;> by_cases h02 : f 0 ≤ f 2
  · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
    · rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]; exact h01
    · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide]; exact h12
  · exfalso; linarith
  · refine ⟨Equiv.swap 0 2 * Equiv.swap 0 1, ?_, ?_⟩
    · rw [show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 2 = 0 by decide,
        show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 1 = 2 by decide]
      exact h02
    · rw [show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 1 = 2 by decide,
        show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 = 1 by decide]
      linarith
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]; linarith
    · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide]; exact h01
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2, ?_, ?_⟩
    · rw [show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) : Equiv.Perm (Fin 3)) 2 = 1 by decide,
        show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) : Equiv.Perm (Fin 3)) 1 = 0 by decide]
      linarith
    · rw [show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) : Equiv.Perm (Fin 3)) 1 = 0 by decide,
        show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) : Equiv.Perm (Fin 3)) 0 = 2 by decide]
      exact h02
  · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide,
        show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; exact h12
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
        show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; linarith
  · exfalso; linarith
  · exact ⟨Equiv.refl _, by simp; linarith, by simp; linarith⟩

lemma concave_1d_min {A B M l r x : ℝ} (hA : A ≤ 0) (hlx : l ≤ x) (hxr : x ≤ r)
    (hL : M ≤ A * l ^ 2 + B * l) (hR : M ≤ A * r ^ 2 + B * r) :
    M ≤ A * x ^ 2 + B * x := by
  by_cases hlr : l = r
  · have : x = l := le_antisymm (hlr ▸ hxr) hlx; subst this; exact hL
  · have hpos : 0 < r - l := sub_pos.mpr (lt_of_le_of_ne (hlx.trans hxr) hlr)
    have hid : (r - l) * (A * x ^ 2 + B * x) -
        ((r - x) * (A * l ^ 2 + B * l) + (x - l) * (A * r ^ 2 + B * r)) =
        (-A) * (r - x) * (x - l) * (r - l) := by ring
    have hnn : 0 ≤ (-A) * (r - x) * (x - l) * (r - l) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hpos.le
    nlinarith only [hid, hnn, hL, hR, hlx, hxr, hpos]

lemma concave_3d_box_min {c0 c1 c2 d01 d02 d12 l0 l1 l2 M : ℝ}
    (hc0 : c0 ≤ 0) (hc1 : c1 ≤ 0) (hc2 : c2 ≤ 0)
    {a0 a1 b0 b1 e0 e1 a b c : ℝ}
    (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1) (hc : e0 ≤ c ∧ c ≤ e1)
    (hcorners : ∀ av ∈ [a0, a1], ∀ bv ∈ [b0, b1], ∀ cv ∈ [e0, e1],
      M ≤ c0 * av ^ 2 + c1 * bv ^ 2 + c2 * cv ^ 2 +
        d01 * av * bv + d02 * av * cv + d12 * bv * cv + l0 * av + l1 * bv + l2 * cv) :
    M ≤ c0 * a ^ 2 + c1 * b ^ 2 + c2 * c ^ 2 +
      d01 * a * b + d02 * a * c + d12 * b * c + l0 * a + l1 * b + l2 * c := by
  have h1 : ∀ av ∈ [a0, a1], ∀ bv ∈ [b0, b1],
      M ≤ c0 * av ^ 2 + c1 * bv ^ 2 + c2 * c ^ 2 +
        d01 * av * bv + d02 * av * c + d12 * bv * c + l0 * av + l1 * bv + l2 * c := by
    intro av hav bv hbv
    have hL := hcorners av hav bv hbv e0 (by simp)
    have hR := hcorners av hav bv hbv e1 (by simp)
    have hm := concave_1d_min hc2 hc.1 hc.2 (A := c2) (B := d02 * av + d12 * bv + l2)
      (M := M - (c0 * av ^ 2 + c1 * bv ^ 2 + d01 * av * bv + l0 * av + l1 * bv))
      (by linarith) (by linarith)
    linarith only [hm]
  have h2 : ∀ av ∈ [a0, a1],
      M ≤ c0 * av ^ 2 + c1 * b ^ 2 + c2 * c ^ 2 +
        d01 * av * b + d02 * av * c + d12 * b * c + l0 * av + l1 * b + l2 * c := by
    intro av hav
    have hL := h1 av hav b0 (by simp)
    have hR := h1 av hav b1 (by simp)
    have hm := concave_1d_min hc1 hb.1 hb.2 (A := c1) (B := d01 * av + d12 * c + l1)
      (M := M - (c0 * av ^ 2 + c2 * c ^ 2 + d02 * av * c + l0 * av + l2 * c))
      (by linarith) (by linarith)
    linarith only [hm]
  have hL := h2 a0 (by simp)
  have hR := h2 a1 (by simp)
  have hm := concave_1d_min hc0 ha.1 ha.2 (A := c0) (B := d01 * b + d02 * c + l0)
    (M := M - (c1 * b ^ 2 + c2 * c ^ 2 + d12 * b * c + l1 * b + l2 * c))
    (by linarith) (by linarith)
  linarith only [hm]

lemma quad_1d_min_ge {A B M lo hi x : ℝ} (hA : 0 ≤ A) (hlx : lo ≤ x) (hxh : x ≤ hi)
    (hchk : if A = 0 then M ≤ B * lo ∧ M ≤ B * hi
      else if -B ≤ 2 * A * lo then M ≤ A * lo ^ 2 + B * lo
      else if 2 * A * hi ≤ -B then M ≤ A * hi ^ 2 + B * hi
      else 4 * A * M + B ^ 2 ≤ 0) :
    M ≤ A * x ^ 2 + B * x := by
  by_cases hA0 : A = 0
  · rw [if_pos hA0] at hchk
    subst hA0
    by_cases hB : 0 ≤ B <;> nlinarith only [hchk.1, hchk.2, hlx, hxh, hB]
  · rw [if_neg hA0] at hchk
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    by_cases hL : -B ≤ 2 * A * lo
    · rw [if_pos hL] at hchk
      have hd : A * x ^ 2 + B * x - (A * lo ^ 2 + B * lo) =
          (x - lo) * (A * (x - lo) + (2 * A * lo + B)) := by ring
      have hn : 0 ≤ (x - lo) * (A * (x - lo) + (2 * A * lo + B)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith only [hchk, hd, hn]
    · rw [if_neg hL] at hchk
      by_cases hR : 2 * A * hi ≤ -B
      · rw [if_pos hR] at hchk
        have hd : A * x ^ 2 + B * x - (A * hi ^ 2 + B * hi) =
            (hi - x) * (A * (hi - x) - (2 * A * hi + B)) := by ring
        have hn : 0 ≤ (hi - x) * (A * (hi - x) - (2 * A * hi + B)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith only [hchk, hd, hn]
      · rw [if_neg hR] at hchk
        have hid : 4 * A * (A * x ^ 2 + B * x - M) = (2 * A * x + B) ^ 2 - (4 * A * M + B ^ 2) := by ring
        have hnn : 0 ≤ 4 * A * (A * x ^ 2 + B * x - M) := by
          rw [hid]; nlinarith [sq_nonneg (2 * A * x + B), hchk]
        nlinarith only [hnn, hApos]

/-! ### `SpExtraWit`: GQuad-based bound on `(kCoeff / 4) * K + 1/2 * ∑ g3` -/

def spExtraValid (sLo sHi kLo kHi kCoeff spEx : Int) (gq : GQuadWit) : Bool :=
  0 ≤ sLo && sLo ≤ sHi && 0 ≤ kLo && kLo ≤ kHi &&
  (kCoeff == 0 || kCoeff == 1) &&
  gQuadValid sLo sHi kHi gq &&
  let S := SCALE
  let kRem16 := 4 * kCoeff + gq.bn
  let R := 32 * S * spEx - 2 * kRem16 * S * kLo - 64 * gq.m * S
  let s1Lo := S + sLo
  let s1Hi := S + sHi
  if gq.bn == 0 then
    R ≤ 16 * gq.alpha * s1Lo && R ≤ 16 * gq.alpha * s1Hi
  else if -8 * gq.alpha ≤ gq.bn * s1Lo then
    R ≤ gq.bn * s1Lo * s1Lo + 16 * gq.alpha * s1Lo
  else if gq.bn * s1Hi ≤ -8 * gq.alpha then
    R ≤ gq.bn * s1Hi * s1Hi + 16 * gq.alpha * s1Hi
  else
    gq.bn * R + 64 * gq.alpha * gq.alpha ≤ 0

lemma spExtraValid_sound_aux {sLo sHi kLo kHi kCoeff spEx : Int} {gq : GQuadWit}
    (hv : spExtraValid sLo sHi kLo kHi kCoeff spEx gq = true)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsDoublyStochastic M)
    (hs0 : toR sLo ≤ walshS M) (hs1 : walshS M ≤ toR sHi)
    (hk0 : toR kLo ≤ walshK M) (hk1 : walshK M ≤ toR kHi) :
    toR spEx ≤ (kCoeff : ℝ) / 4 * walshK M +
      1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, M i j ^ 2) := by
  unfold spExtraValid at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hsLo0, hsLh⟩, hkLo0⟩, hkLh⟩, hkc⟩, hgq⟩, hquad⟩
  have hg := gQuadValid_sound hgq hM hs0 hs1 hk1
  have hbn0 : 0 ≤ gq.bn := by
    unfold gQuadValid at hgq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgq
    exact hgq.1.1.1.1.1.1.1.1.1.1.1
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := scale_sq_pos_R
  set s := walshS M
  set K := walshK M
  set S1 : ℝ := (SCALE : ℝ) * (1 + s)
  have hS1_lo : ((SCALE + sLo : Int) : ℝ) ≤ S1 := by
    have : toR sLo ≤ s := hs0
    unfold toR at this
    dsimp only [S1]; push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ (SCALE : ℝ)),
      (div_le_iff₀ hS).mp this]
  have hS1_hi : S1 ≤ ((SCALE + sHi : Int) : ℝ) := by
    have : s ≤ toR sHi := hs1
    unfold toR at this
    dsimp only [S1]; push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ (SCALE : ℝ)),
      (le_div_iff₀ hS).mp this]
  have hbnR : (0 : ℝ) ≤ (gq.bn : ℝ) := by exact_mod_cast hbn0
  set R_R : ℝ := ((32 * SCALE * spEx - 2 * (4 * kCoeff + gq.bn) * SCALE * kLo - 64 * gq.m * SCALE : Int) : ℝ)
  have hmin : R_R ≤ (gq.bn : ℝ) * S1 ^ 2 + (16 * (gq.alpha : ℝ)) * S1 := by
    refine quad_1d_min_ge hbnR hS1_lo hS1_hi ?_
    by_cases hbnZ : gq.bn = 0
    · have hbnZR : (gq.bn : ℝ) = 0 := by exact_mod_cast hbnZ
      rw [if_pos hbnZR, if_pos hbnZ] at *
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hquad
      dsimp only [R_R]
      exact ⟨by exact_mod_cast hquad.1, by exact_mod_cast hquad.2⟩
    · have hbnZ' : (gq.bn : ℝ) ≠ 0 := by exact_mod_cast hbnZ
      rw [if_neg hbnZ] at hquad
      rw [if_neg hbnZ']
      by_cases hL : -8 * gq.alpha ≤ gq.bn * (SCALE + sLo)
      · have hLR : -(16 * (gq.alpha : ℝ)) ≤ 2 * (gq.bn : ℝ) * ((SCALE + sLo : Int) : ℝ) := by
          have : (-8 * gq.alpha : Int) ≤ gq.bn * (SCALE + sLo) := hL
          have h' : ((-8 * gq.alpha : Int) : ℝ) ≤ ((gq.bn * (SCALE + sLo) : Int) : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢; linarith
        rw [if_pos hL, decide_eq_true_eq] at hquad
        rw [if_pos hLR]
        have hq : R_R ≤ ((gq.bn * (SCALE + sLo) * (SCALE + sLo) + 16 * gq.alpha * (SCALE + sLo) : Int) : ℝ) := by
          dsimp only [R_R]; exact_mod_cast hquad
        push_cast at hq ⊢; linarith
      · have hLR : ¬(-(16 * (gq.alpha : ℝ)) ≤ 2 * (gq.bn : ℝ) * ((SCALE + sLo : Int) : ℝ)) := by
          intro hc; apply hL
          have : ((-8 * gq.alpha : Int) : ℝ) ≤ ((gq.bn * (SCALE + sLo) : Int) : ℝ) := by
            push_cast at hc ⊢; linarith
          exact_mod_cast this
        rw [if_neg hL] at hquad
        rw [if_neg hLR]
        by_cases hR : gq.bn * (SCALE + sHi) ≤ -8 * gq.alpha
        · have hRR : 2 * (gq.bn : ℝ) * ((SCALE + sHi : Int) : ℝ) ≤ -(16 * (gq.alpha : ℝ)) := by
            have h' : ((gq.bn * (SCALE + sHi) : Int) : ℝ) ≤ ((-8 * gq.alpha : Int) : ℝ) := by exact_mod_cast hR
            push_cast at h' ⊢; linarith
          rw [if_pos hR, decide_eq_true_eq] at hquad
          rw [if_pos hRR]
          have hq : R_R ≤ ((gq.bn * (SCALE + sHi) * (SCALE + sHi) + 16 * gq.alpha * (SCALE + sHi) : Int) : ℝ) := by
            dsimp only [R_R]; exact_mod_cast hquad
          push_cast at hq ⊢; linarith
        · have hRR : ¬(2 * (gq.bn : ℝ) * ((SCALE + sHi : Int) : ℝ) ≤ -(16 * (gq.alpha : ℝ))) := by
            intro hc; apply hR
            have : ((gq.bn * (SCALE + sHi) : Int) : ℝ) ≤ ((-8 * gq.alpha : Int) : ℝ) := by
              push_cast at hc ⊢; linarith
            exact_mod_cast this
          rw [if_neg hR, decide_eq_true_eq] at hquad
          rw [if_neg hRR]
          have hq : ((gq.bn * (32 * SCALE * spEx - 2 * (4 * kCoeff + gq.bn) * SCALE * kLo - 64 * gq.m * SCALE) +
              64 * gq.alpha * gq.alpha : Int) : ℝ) ≤ 0 := by exact_mod_cast hquad
          push_cast at hq
          dsimp only [R_R]; push_cast; linarith
  have hk_rem_nn : 0 ≤ (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) := by
    rcases hkc with rfl | rfl <;> [norm_num; norm_num] <;> linarith
  have hk_bd : (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * (toR kLo) ≤
      (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * K :=
    mul_le_mul_of_nonneg_left hk0 hk_rem_nn
  have hk_bd' : 2 * (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * (SCALE : ℝ) * (kLo : ℝ) ≤
      2 * (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * (SCALE : ℝ) ^ 2 * K := by
    calc 2 * (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * (SCALE : ℝ) * (kLo : ℝ)
        = 2 * (SCALE : ℝ) ^ 2 * ((4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * toR kLo) := by
          rw [toR_div_eq kLo]; ring
      _ ≤ 2 * (SCALE : ℝ) ^ 2 * ((4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * K) :=
          mul_le_mul_of_nonneg_left hk_bd (by positivity)
      _ = 2 * (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * (SCALE : ℝ) ^ 2 * K := by ring
  have hg_scaled :
      16 * (gq.alpha : ℝ) * S1 + (gq.bn : ℝ) * S1 ^ 2 +
        2 * (gq.bn : ℝ) * (SCALE : ℝ) ^ 2 * K + 64 * (gq.m : ℝ) * (SCALE : ℝ) ≤
      32 * (SCALE : ℝ) ^ 2 * (1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, M i j ^ 2)) := by
    have hg' := mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 16 * (SCALE : ℝ) ^ 2)
    have h_al : 16 * (SCALE : ℝ) ^ 2 * (toR gq.alpha * (1 + s)) = 16 * (gq.alpha : ℝ) * S1 := by
      unfold toR; dsimp only [S1]; field_simp [hS.ne']
    have h_bn : 16 * (SCALE : ℝ) ^ 2 * ((gq.bn : ℝ) / 4 * ((1 + s) ^ 2 / 4 + K / 2)) =
        (gq.bn : ℝ) * S1 ^ 2 + 2 * (gq.bn : ℝ) * (SCALE : ℝ) ^ 2 * K := by
      dsimp only [S1]; ring
    have h_m : 16 * (SCALE : ℝ) ^ 2 * (4 * toR gq.m) = 64 * (gq.m : ℝ) * (SCALE : ℝ) := by
      unfold toR; field_simp [hS.ne']; ring
    nlinarith only [hg', h_al, h_bn, h_m]
  have hR_def : R_R = 32 * (SCALE : ℝ) * (spEx : ℝ) -
      2 * (4 * (kCoeff : ℝ) + (gq.bn : ℝ)) * (SCALE : ℝ) * (kLo : ℝ) - 64 * (gq.m : ℝ) * (SCALE : ℝ) := by
    dsimp only [R_R]; push_cast; ring
  have hsp_eq : 32 * (SCALE : ℝ) ^ 2 * toR spEx = 32 * (SCALE : ℝ) * (spEx : ℝ) := by
    unfold toR; field_simp [hS.ne']
  nlinarith only [hmin, hk_bd', hg_scaled, hR_def, hsp_eq, hS2]

lemma spExtraValid_sound {sLo sHi kLo kHi kCoeff spEx : Int} {gq : GQuadWit}
    (hv : spExtraValid sLo sHi kLo kHi kCoeff spEx gq = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (fromCol : Bool)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hk0 : toR kLo ≤ (if fromCol then walshK Aᵀ else walshK A))
    (hk1 : (if fromCol then walshK Aᵀ else walshK A) ≤ toR kHi) :
    toR spEx ≤ (kCoeff : ℝ) / 4 * (if fromCol then walshK Aᵀ else walshK A) +
      1 / 2 * (if fromCol then ∑ j : Fin 4, g3 (∑ i : Fin 4, Aᵀ j i ^ 2)
        else ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2)) := by
  cases fromCol
  · exact spExtraValid_sound_aux hv hA hs0 hs1 hk0 hk1
  · simp only [↓reduceIte] at hk0 hk1 ⊢
    exact spExtraValid_sound_aux hv (isDoublyStochastic_transpose hA)
      (by simpa only [walshS_transpose] using hs0)
      (by simpa only [walshS_transpose] using hs1) hk0 hk1

/-! ### `S4LinWit` and `S4RayWit`: Division-free `S_4` Dual Certificates -/

structure S4LinWit where
  al0 : Int
  al1 : Int
  al2 : Int
  be0 : Int
  be1 : Int
  be2 : Int
  mu : Int
  m3Mode : Nat
  lamNum : Nat
  kSubst : Nat
  useGq : Bool
  fromCol : Bool
  gq : GQuadWit
  spEx : Int
  s0Lin : Int
  sMid : Int
  deriving Repr, DecidableEq

structure S4RayWit where
  base : S4LinWit
  g0 : Int
  g1 : Int
  g2 : Int
  lamEHi : Int
  bg0 : Int
  bg1 : Int
  bg2 : Int
  qc0 : Int
  qc1 : Int
  qc2 : Int
  deriving Repr, DecidableEq

def s4CornerVal (m3Mode lamNum kSubst : Nat) (k0l k1l k2l av bv cv : Int) : Int :=
  let S := SCALE
  let sv := av + bv + cv
  let Dv := av * av + bv * bv + cv * cv
  let qd :=
    if m3Mode == 2 then 2 * (sv * sv - 8 * Dv + 4 * sv * S)
    else if m3Mode == 3 then 4 * (sv * sv - (4 + 2 * Int.ofNat kSubst) * Dv + 4 * sv * S)
    else if lamNum == 1 && kSubst == 0 then -16 * Dv
    else 8 * (2 * (av * bv + av * cv + bv * cv) + (Int.ofNat lamNum - 2 - Int.ofNat kSubst) * Dv)
  qd + k0l * av + k1l * bv + k2l * cv

def s4RowMin (B : Box4) (m3Mode lamNum kSubst : Nat) (k0l k1l k2l : Int) : Int :=
  let c := s4CornerVal m3Mode lamNum kSubst k0l k1l k2l
  let m0 := min (c B.aLo B.bLo B.cLo) (c B.aLo B.bLo B.cHi)
  let m1 := min (c B.aLo B.bHi B.cLo) (c B.aLo B.bHi B.cHi)
  let m2 := min (c B.aHi B.bLo B.cLo) (c B.aHi B.bLo B.cHi)
  let m3 := min (c B.aHi B.bHi B.cLo) (c B.aHi B.bHi B.cHi)
  min (min m0 m1) (min m2 m3)

private lemma s4RowMin_le_corner {B : Box4} {m3Mode lamNum kSubst : Nat} {k0l k1l k2l : Int}
    {av bv cv : Int} (hav : av = B.aLo ∨ av = B.aHi)
    (hbv : bv = B.bLo ∨ bv = B.bHi) (hcv : cv = B.cLo ∨ cv = B.cHi) :
    s4RowMin B m3Mode lamNum kSubst k0l k1l k2l ≤
      s4CornerVal m3Mode lamNum kSubst k0l k1l k2l av bv cv := by
  dsimp only [s4RowMin]
  rcases hav with rfl | rfl <;> rcases hbv with rfl | rfl <;> rcases hcv with rfl | rfl <;> omega

def s4BaseOk (B : Box4) (sLo sHi kColLo kColHi dcolLo : Int) (w : S4LinWit) : Bool :=
  0 ≤ B.kLo && 0 ≤ dcolLo &&
  (w.m3Mode == 0 || w.m3Mode == 2 || w.m3Mode == 3) &&
  (if w.m3Mode == 2 then w.lamNum == 1 && w.kSubst == 0 && !w.useGq && !w.fromCol
   else if w.m3Mode == 3 then w.lamNum == 1 && w.kSubst ≤ 1 && !w.useGq && !w.fromCol
   else if w.useGq then
     w.lamNum ≤ 1 && w.kSubst ≤ 2 && !w.fromCol &&
     0 ≤ 4 + 4 * Int.ofNat w.lamNum + w.gq.bn - 4 * Int.ofNat w.kSubst &&
     gQuadValid sLo sHi B.kHi w.gq
   else
     w.lamNum ≤ 1 && w.kSubst ≤ w.lamNum &&
     (if w.fromCol then spExtraValid sLo sHi kColLo kColHi 1 w.spEx w.gq
      else spExtraValid sLo sHi B.kLo B.kHi 1 w.spEx w.gq))

def s4Lhs0 (B : Box4) (dcolLo : Int) (w : S4LinWit) : Int :=
  let S := SCALE
  let baseLhs :=
    if w.m3Mode == 2 then 4 * S * B.kLo - 2 * S * S
    else if w.m3Mode == 3 then
      8 * (1 - Int.ofNat w.kSubst) * S * B.kLo + 8 * Int.ofNat w.kSubst * S * dcolLo - 12 * S * S
    else if w.useGq then
      let krem := 4 + 4 * Int.ofNat w.lamNum + w.gq.bn - 4 * Int.ofNat w.kSubst
      2 * krem * S * B.kLo + 8 * Int.ofNat w.kSubst * S * dcolLo +
        16 * w.gq.alpha * S + w.gq.bn * (2 * S * w.sMid - w.sMid * w.sMid) + 64 * w.gq.m * S
    else
      32 * w.spEx * S + 8 * (Int.ofNat w.lamNum - Int.ofNat w.kSubst) * S * B.kLo +
        8 * Int.ofNat w.kSubst * S * dcolLo
  if w.m3Mode == 0 && w.lamNum == 1 && w.kSubst == 0 then
    baseLhs - 8 * w.s0Lin * w.s0Lin
  else baseLhs

def s4Gl32 (w : S4LinWit) : Int :=
  (if w.useGq then 16 * w.gq.alpha + 2 * w.gq.bn * w.sMid else 0) +
  (if w.m3Mode == 0 && w.lamNum == 1 && w.kSubst == 0 then 16 * w.s0Lin else 0)

def s4LinValid (B : Box4) (sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 : Int)
    (w : S4LinWit) : Bool :=
  s4BaseOk B sLo sHi kColLo kColHi dcolLo w &&
  let gl32 := s4Gl32 w
  let k0l := 32 * (3 * w.al0 + w.mu) + gl32
  let k1l := 32 * (3 * w.al1 + w.mu) + gl32
  let k2l := 32 * (3 * w.al2 + w.mu) + gl32
  let mr := s4RowMin B w.m3Mode w.lamNum w.kSubst k0l k1l k2l
  let Ac := -8 * (2 + Int.ofNat w.lamNum)
  let colMin (lo hi be : Int) : Int :=
    let B_c := 32 * (3 * be - w.mu)
    min (Ac * lo * lo + B_c * lo) (Ac * hi * hi + B_c * hi)
  let cq := colMin l1 r1 w.be0 + colMin l2 r2 w.be1 + colMin l3 r3 w.be2
  let posSq (a b : Int) : Int := let v := a + b; if v > 0 then v * v else 0
  let ps :=
    posSq w.al0 w.be0 + posSq w.al0 w.be1 + posSq w.al0 w.be2 +
    posSq w.al1 w.be0 + posSq w.al1 w.be1 + posSq w.al1 w.be2 +
    posSq w.al2 w.be0 + posSq w.al2 w.be1 + posSq w.al2 w.be2
  0 < s4Lhs0 B dcolLo w + mr + cq - 48 * ps

def rayColValid (lo hi g bg mu : Int) (lamNum : Nat) (qc : Int) : Bool :=
  let Ac := 192 * g - 512 * (2 + Int.ofNat lamNum)
  let Bc := 2048 * (3 * bg - mu)
  if Ac ≤ 0 then
    qc ≤ Ac * lo * lo + Bc * lo && qc ≤ Ac * hi * hi + Bc * hi
  else if -Bc ≤ 2 * Ac * lo then
    qc ≤ Ac * lo * lo + Bc * lo
  else if 2 * Ac * hi ≤ -Bc then
    qc ≤ Ac * hi * hi + Bc * hi
  else
    4 * Ac * qc + Bc * Bc ≤ 0

def s4RayValid (B : Box4) (sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 : Int)
    (w : S4RayWit) : Bool :=
  let b := w.base
  s4BaseOk B sLo sHi kColLo kColHi dcolLo b &&
  0 ≤ w.g0 && 0 ≤ w.g1 && 0 ≤ w.g2 &&
  0 ≤ w.lamEHi && 2 * B.kHi * SCALE ≤ 3 * w.lamEHi * w.lamEHi &&
  32 * w.bg0 ≤ 32 * b.be0 - w.g0 * w.lamEHi &&
  32 * w.bg1 ≤ 32 * b.be1 - w.g1 * w.lamEHi &&
  32 * w.bg2 ≤ 32 * b.be2 - w.g2 * w.lamEHi &&
  rayColValid l1 r1 w.g0 w.bg0 b.mu b.lamNum w.qc0 &&
  rayColValid l2 r2 w.g1 w.bg1 b.mu b.lamNum w.qc1 &&
  rayColValid l3 r3 w.g2 w.bg2 b.mu b.lamNum w.qc2 &&
  let gl32 := s4Gl32 b
  let k0l := 32 * (3 * b.al0 + b.mu) + gl32
  let k1l := 32 * (3 * b.al1 + b.mu) + gl32
  let k2l := 32 * (3 * b.al2 + b.mu) + gl32
  let mr := s4RowMin B b.m3Mode b.lamNum b.kSubst k0l k1l k2l
  let posSq (a be g rHi : Int) : Int :=
    let v := 32 * (a + be) + g * rHi
    if v > 0 then v * v else 0
  let ps :=
    posSq b.al0 b.be0 w.g0 B.aHi + posSq b.al0 b.be1 w.g1 B.aHi + posSq b.al0 b.be2 w.g2 B.aHi +
    posSq b.al1 b.be0 w.g0 B.bHi + posSq b.al1 b.be1 w.g1 B.bHi + posSq b.al1 b.be2 w.g2 B.bHi +
    posSq b.al2 b.be0 w.g0 B.cHi + posSq b.al2 b.be1 w.g1 B.cHi + posSq b.al2 b.be2 w.g2 B.cHi
  0 < 64 * (s4Lhs0 B dcolLo b + mr) + (w.qc0 + w.qc1 + w.qc2) - 3 * ps

private lemma s4RowMin_sound {B : Box4} {m3Mode lamNum kSubst : Nat} {k0l k1l k2l : Int}
    (hmode : m3Mode = 0 ∨ m3Mode = 2 ∨ m3Mode = 3)
    (hlam : m3Mode = 0 → lamNum ≤ 1)
    {a b c : ℝ} (ha : toR B.aLo ≤ a ∧ a ≤ toR B.aHi)
    (hb : toR B.bLo ≤ b ∧ b ≤ toR B.bHi) (hc : toR B.cLo ≤ c ∧ c ≤ toR B.cHi) :
    let S : ℝ := (SCALE : ℝ)
    let k0R : ℝ := (k0l : ℝ) / (32 * S)
    let k1R : ℝ := (k1l : ℝ) / (32 * S)
    let k2R : ℝ := (k2l : ℝ) / (32 * S)
    let s := a + b + c
    let D := a ^ 2 + b ^ 2 + c ^ 2
    let e2 := a * b + a * c + b * c
    let qdR :=
      if m3Mode = 2 then (s ^ 2 - 8 * D + 4 * s) / 16
      else if m3Mode = 3 then (s ^ 2 - (4 + 2 * (kSubst : ℝ)) * D + 4 * s) / 8
      else if lamNum = 1 ∧ kSubst = 0 then -(D / 2)
      else (2 * e2 + ((lamNum : ℝ) - 2 - (kSubst : ℝ)) * D) / 4
    ((s4RowMin B m3Mode lamNum kSubst k0l k1l k2l : Int) : ℝ) / (32 * S ^ 2) ≤
      qdR + k0R * a + k1R * b + k2R * c := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < 32 * (SCALE : ℝ) ^ 2 := by positivity
  set M : ℝ := ((s4RowMin B m3Mode lamNum kSubst k0l k1l k2l : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2)
  have hc_real : ∀ av ∈ [toR B.aLo, toR B.aHi], ∀ bv ∈ [toR B.bLo, toR B.bHi],
      ∀ cv ∈ [toR B.cLo, toR B.cHi],
      let sv := av + bv + cv
      let Dv := av ^ 2 + bv ^ 2 + cv ^ 2
      let e2v := av * bv + av * cv + bv * cv
      let qdv :=
        if m3Mode = 2 then (sv ^ 2 - 8 * Dv + 4 * sv) / 16
        else if m3Mode = 3 then (sv ^ 2 - (4 + 2 * (kSubst : ℝ)) * Dv + 4 * sv) / 8
        else if lamNum = 1 ∧ kSubst = 0 then -(Dv / 2)
        else (2 * e2v + ((lamNum : ℝ) - 2 - (kSubst : ℝ)) * Dv) / 4
      M ≤ qdv + ((k0l : ℝ) / (32 * (SCALE : ℝ))) * av +
          ((k1l : ℝ) / (32 * (SCALE : ℝ))) * bv +
          ((k2l : ℝ) / (32 * (SCALE : ℝ))) * cv := by
    intro av hav bv hbv cv hcv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hav hbv hcv
    obtain ⟨ai, hai_mem, rfl⟩ : ∃ ai : Int, (ai = B.aLo ∨ ai = B.aHi) ∧ toR ai = av := by
      rcases hav with rfl | rfl <;> [exact ⟨B.aLo, Or.inl rfl, rfl⟩; exact ⟨B.aHi, Or.inr rfl, rfl⟩]
    obtain ⟨bi, hbi_mem, rfl⟩ : ∃ bi : Int, (bi = B.bLo ∨ bi = B.bHi) ∧ toR bi = bv := by
      rcases hbv with rfl | rfl <;> [exact ⟨B.bLo, Or.inl rfl, rfl⟩; exact ⟨B.bHi, Or.inr rfl, rfl⟩]
    obtain ⟨ci, hci_mem, rfl⟩ : ∃ ci : Int, (ci = B.cLo ∨ ci = B.cHi) ∧ toR ci = cv := by
      rcases hcv with rfl | rfl <;> [exact ⟨B.cLo, Or.inl rfl, rfl⟩; exact ⟨B.cHi, Or.inr rfl, rfl⟩]
    have hle : ((s4RowMin B m3Mode lamNum kSubst k0l k1l k2l : Int) : ℝ) ≤
        ((s4CornerVal m3Mode lamNum kSubst k0l k1l k2l ai bi ci : Int) : ℝ) := by
      exact_mod_cast s4RowMin_le_corner hai_mem hbi_mem hci_mem
    have hdiv := div_le_div_of_nonneg_right hle hS2.le
    refine hdiv.trans_eq ?_
    unfold s4CornerVal toR
    simp only [beq_iff_eq, Bool.and_eq_true]
    rcases hmode with rfl | rfl | rfl
    · by_cases hl1 : lamNum = 1 ∧ kSubst = 0
      · rcases hl1 with ⟨rfl, rfl⟩
        simp; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg hl1]
        rw [if_neg (by omega), if_neg (by omega), if_neg hl1]
        simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hS.ne']; ring
    · rw [if_pos rfl]; norm_num; field_simp [hS.ne']; ring
    · rw [if_neg (by omega), if_pos rfl]
      simp only [Int.ofNat_eq_natCast]; norm_num; field_simp [hS.ne']; ring
  rcases hmode with rfl | rfl | rfl
  · by_cases hl1 : lamNum = 1 ∧ kSubst = 0
    · rcases hl1 with ⟨rfl, rfl⟩
      simp only [show ¬((0 : Nat) = 2) by decide, show ¬((0 : Nat) = 3) by decide,
        ↓reduceIte, and_self] at hc_real ⊢
      refine (concave_3d_box_min (c0 := -(1/2)) (c1 := -(1/2)) (c2 := -(1/2))
        (d01 := 0) (d02 := 0) (d12 := 0)
        (l0 := (k0l : ℝ) / (32 * (SCALE : ℝ)))
        (l1 := (k1l : ℝ) / (32 * (SCALE : ℝ)))
        (l2 := (k2l : ℝ) / (32 * (SCALE : ℝ)))
        (by norm_num) (by norm_num) (by norm_num) ha hb hc ?_).trans_eq (by ring)
      intro av hav bv hbv cv hcv
      have hr := hc_real av hav bv hbv cv hcv
      linarith only [hr]
    · have hc_val : ((lamNum : ℝ) - 2 - (kSubst : ℝ)) / 4 ≤ 0 := by
        have := hlam rfl
        have : (lamNum : ℝ) ≤ 1 := by exact_mod_cast this
        have : (0 : ℝ) ≤ (kSubst : ℝ) := Nat.cast_nonneg _
        linarith
      simp only [show ¬((0 : Nat) = 2) by decide, show ¬((0 : Nat) = 3) by decide,
        hl1, ↓reduceIte] at hc_real ⊢
      refine (concave_3d_box_min
        (c0 := ((lamNum : ℝ) - 2 - (kSubst : ℝ)) / 4)
        (c1 := ((lamNum : ℝ) - 2 - (kSubst : ℝ)) / 4)
        (c2 := ((lamNum : ℝ) - 2 - (kSubst : ℝ)) / 4)
        (d01 := 1 / 2) (d02 := 1 / 2) (d12 := 1 / 2)
        (l0 := (k0l : ℝ) / (32 * (SCALE : ℝ)))
        (l1 := (k1l : ℝ) / (32 * (SCALE : ℝ)))
        (l2 := (k2l : ℝ) / (32 * (SCALE : ℝ)))
        hc_val hc_val hc_val ha hb hc ?_).trans_eq (by ring)
      intro av hav bv hbv cv hcv
      have hr := hc_real av hav bv hbv cv hcv
      linarith only [hr]
  · simp only [↓reduceIte] at hc_real ⊢
    refine (concave_3d_box_min (c0 := -7 / 16) (c1 := -7 / 16) (c2 := -7 / 16)
      (d01 := 1 / 8) (d02 := 1 / 8) (d12 := 1 / 8)
      (l0 := 1 / 4 + (k0l : ℝ) / (32 * (SCALE : ℝ)))
      (l1 := 1 / 4 + (k1l : ℝ) / (32 * (SCALE : ℝ)))
      (l2 := 1 / 4 + (k2l : ℝ) / (32 * (SCALE : ℝ)))
      (by norm_num) (by norm_num) (by norm_num) ha hb hc ?_).trans_eq (by ring)
    intro av hav bv hbv cv hcv
    have hr := hc_real av hav bv hbv cv hcv
    linarith only [hr]
  · simp only [show ¬((3 : Nat) = 2) by decide, ↓reduceIte] at hc_real ⊢
    have hc_val : (-(3 + 2 * (kSubst : ℝ))) / 8 ≤ 0 := by
      have : (0 : ℝ) ≤ (kSubst : ℝ) := Nat.cast_nonneg _; linarith
    refine (concave_3d_box_min
      (c0 := (-(3 + 2 * (kSubst : ℝ))) / 8)
      (c1 := (-(3 + 2 * (kSubst : ℝ))) / 8)
      (c2 := (-(3 + 2 * (kSubst : ℝ))) / 8)
      (d01 := 1 / 4) (d02 := 1 / 4) (d12 := 1 / 4)
      (l0 := 1 / 2 + (k0l : ℝ) / (32 * (SCALE : ℝ)))
      (l1 := 1 / 2 + (k1l : ℝ) / (32 * (SCALE : ℝ)))
      (l2 := 1 / 2 + (k2l : ℝ) / (32 * (SCALE : ℝ)))
      hc_val hc_val hc_val ha hb hc ?_).trans_eq (by ring)
    intro av hav bv hbv cv hcv
    have hr := hc_real av hav bv hbv cv hcv
    linarith only [hr]

private lemma s4Base_ineq {B : Box4} {sLo sHi kColLo kColHi dcolLo : Int} {w : S4LinWit}
    (hb : s4BaseOk B sLo sHi kColLo kColHi dcolLo w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hkCol0 : toR kColLo ≤ walshK Aᵀ) (hkCol1 : walshK Aᵀ ≤ toR kColHi)
    (hdcol0 : toR dcolLo ≤ walshDcol (walshY A)) :
    let S : ℝ := (SCALE : ℝ)
    let s := walshS A
    let D := walshD A
    let e2 := walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2
    let gl : ℝ := (s4Gl32 w : ℝ) / (32 * S)
    let qdR :=
      if w.m3Mode = 2 then (s ^ 2 - 8 * D + 4 * s) / 16
      else if w.m3Mode = 3 then (s ^ 2 - (4 + 2 * (w.kSubst : ℝ)) * D + 4 * s) / 8
      else if w.lamNum = 1 ∧ w.kSubst = 0 then -(D / 2)
      else (2 * e2 + ((w.lamNum : ℝ) - 2 - (w.kSubst : ℝ)) * D) / 4
    ((s4Lhs0 B dcolLo w : Int) : ℝ) / (32 * S ^ 2) + qdR + gl * s -
        (2 + (w.lamNum : ℝ)) / 4 * walshDcol (walshY A) + 3 / 2 * walshS4 (walshY A) ≤
      bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := scale_sq_pos_R
  have hKcol_nn : 0 ≤ walshU A - walshDcol (walshY A) := walshK_col_nonneg A
  have hUDK : walshU A = walshD A + walshK A := walshU_eq_D_add_K A
  have hQmat : Qmat (walshY A) = (walshD A + walshDcol (walshY A)) / 2 - walshS4 (walshY A) := by
    have h := Qmat_eq_half_D_sub_S4 (walshY A)
    have hDr : walshDrow (walshY A) = walshD A := by
      simp only [walshDrow, walshD, walshZ, Fin.sum_univ_three]
    rwa [hDr] at h
  have he2 : walshS A ^ 2 = walshD A +
      2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) := by
    have hS := walshS_eq_trace_Z A
    have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
    rw [hS, hD]; ring
  have hkLo_le : toR B.kLo ≤ walshK A := hIn.2.2.2.2.2.2.1
  have hkHi_le : walshK A ≤ toR B.kHi := hIn.2.2.2.2.2.2.2
  unfold s4BaseOk at hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨hkB0, hdcolB0⟩, hmode⟩, hbr⟩
  unfold s4Lhs0 s4Gl32
  rcases hmode with (h0 | h2) | h3
  · rw [h0] at hbr ⊢
    simp only [beq_iff_eq, show ¬((0 : Nat) = 2) by omega, show ¬((0 : Nat) = 3) by omega,
      ↓reduceIte] at hbr ⊢
    by_cases hug : w.useGq = true
    · rw [hug] at hbr ⊢
      simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hbr ⊢
      rcases hbr with ⟨⟨⟨⟨hlam, hksub⟩, hfc⟩, hkrem_nn⟩, hgq⟩
      have hg := gQuadValid_sound hgq hA hs0 hs1 hkHi_le
      have hrm3 := bernA2_ge_row_m3 hA
      have hlam_bd : (w.lamNum : ℝ) ≤ 1 := by exact_mod_cast hlam
      have hK_col_1 : (1 - (w.lamNum : ℝ) + (w.kSubst : ℝ)) * (walshU A - walshDcol (walshY A)) ≥ 0 :=
        mul_nonneg (by have : (0 : ℝ) ≤ (w.kSubst : ℝ) := Nat.cast_nonneg _; linarith) hKcol_nn
      have hk_rem_bd : ((4 + 4 * (w.lamNum : Int) + w.gq.bn - 4 * (w.kSubst : Int) : Int) : ℝ) *
          toR B.kLo ≤
          ((4 + 4 * (w.lamNum : Int) + w.gq.bn - 4 * (w.kSubst : Int) : Int) : ℝ) * walshK A :=
        mul_le_mul_of_nonneg_left hkLo_le (by exact_mod_cast hkrem_nn)
      have hd_bd : (w.kSubst : ℝ) * toR dcolLo ≤ (w.kSubst : ℝ) * walshDcol (walshY A) :=
        mul_le_mul_of_nonneg_left hdcol0 (Nat.cast_nonneg _)
      have hbn0 : 0 ≤ (w.gq.bn : ℝ) := by
        unfold gQuadValid at hgq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgq
        exact_mod_cast hgq.1.1.1.1.1.1.1.1.1.1.1
      have htan : 2 * (w.sMid : ℝ) * ((SCALE : ℝ) * (1 + walshS A)) - (w.sMid : ℝ) ^ 2 ≤
          ((SCALE : ℝ) * (1 + walshS A)) ^ 2 := by
        nlinarith [sq_nonneg ((SCALE : ℝ) * (1 + walshS A) - (w.sMid : ℝ))]
      have hg_tan :
          toR w.gq.alpha / 2 * (1 + walshS A) +
            (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * (1 + walshS A) / (SCALE : ℝ) -
              (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) +
            2 * toR w.gq.m + (w.gq.bn : ℝ) / 16 * walshK A ≤
          1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) := by
        have hbn_t := mul_le_mul_of_nonneg_left htan hbn0
        have hbn_t' : (w.gq.bn : ℝ) / 32 *
            (2 * (w.sMid : ℝ) * (1 + walshS A) / (SCALE : ℝ) -
              (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) ≤
            (w.gq.bn : ℝ) / 32 * (1 + walshS A) ^ 2 := by
          have hmul : (0 : ℝ) < 32 * (SCALE : ℝ) ^ 2 := by positivity
          have hd : 32 * (SCALE : ℝ) ^ 2 * ((w.gq.bn : ℝ) / 32 * (1 + walshS A) ^ 2 -
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * (1 + walshS A) / (SCALE : ℝ) -
                (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2)) =
              (w.gq.bn : ℝ) * (((SCALE : ℝ) * (1 + walshS A)) ^ 2 -
                (2 * (w.sMid : ℝ) * ((SCALE : ℝ) * (1 + walshS A)) - (w.sMid : ℝ) ^ 2)) := by
            field_simp [hS.ne']
          nlinarith only [hbn_t, hd, hmul]
        linarith only [hg, hbn_t']
      have hk_rem_eq : ((4 + 4 * (w.lamNum : Int) + w.gq.bn - 4 * (w.kSubst : Int) : Int) : ℝ) =
          4 + 4 * (w.lamNum : ℝ) + (w.gq.bn : ℝ) - 4 * (w.kSubst : ℝ) := by push_cast; ring
      rw [hk_rem_eq] at hk_rem_bd
      by_cases hl1 : w.lamNum = 1 ∧ w.kSubst = 0
      · rcases hl1 with ⟨hlam1, hksub0⟩
        simp only [hlam1, hksub0, beq_iff_eq, and_self, ↓reduceIte,
          Nat.cast_one, Nat.cast_zero] at hk_rem_bd hd_bd hK_col_1 ⊢
        rw [show (Int.ofNat 1 : Int) = 1 from rfl, show (Int.ofNat 0 : Int) = 0 from rfl] at ⊢
        have hlhs_eq :
            ((2 * (4 + 4 * 1 + w.gq.bn - 4 * 0) * SCALE * B.kLo +
                8 * 0 * SCALE * dcolLo +
                16 * w.gq.alpha * SCALE + w.gq.bn * (2 * SCALE * w.sMid - w.sMid * w.sMid) +
                64 * w.gq.m * SCALE - 8 * w.s0Lin * w.s0Lin : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) =
            (8 + (w.gq.bn : ℝ)) / 16 * toR B.kLo +
              toR w.gq.alpha / 2 +
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) / (SCALE : ℝ) - (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) +
              2 * toR w.gq.m - toR w.s0Lin ^ 2 / 4 := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        have hgl_eq :
            (((16 * w.gq.alpha + 2 * w.gq.bn * w.sMid + 16 * w.s0Lin : Int) : ℝ)) /
              (32 * (SCALE : ℝ)) =
            toR w.gq.alpha / 2 + (w.gq.bn : ℝ) / 16 * (w.sMid : ℝ) / (SCALE : ℝ) +
              toR w.s0Lin / 2 := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        have hs0_sq : toR w.s0Lin / 2 * walshS A - toR w.s0Lin ^ 2 / 4 ≤ walshS A ^ 2 / 4 := by
          nlinarith only [sq_nonneg (walshS A - toR w.s0Lin)]
        have hk_rem_bd16 : (8 + (w.gq.bn : ℝ)) / 16 * toR B.kLo ≤
            walshK A / 2 + (w.gq.bn : ℝ) / 16 * walshK A := by
          have hk16 := div_le_div_of_nonneg_right hk_rem_bd (by norm_num : (0 : ℝ) ≤ 16)
          have hdk : (4 + 4 * 1 + (w.gq.bn : ℝ) - 4 * 0) * walshK A / 16 =
              walshK A / 2 + (w.gq.bn : ℝ) / 16 * walshK A := by ring
          have hdl : (4 + 4 * 1 + (w.gq.bn : ℝ) - 4 * 0) * toR B.kLo / 16 =
              (8 + (w.gq.bn : ℝ)) / 16 * toR B.kLo := by ring
          linarith only [hk16, hdk, hdl]
        rw [hlhs_eq, hgl_eq]
        have hgl_prod :
            (toR w.gq.alpha / 2 + (w.gq.bn : ℝ) / 16 * (w.sMid : ℝ) / (SCALE : ℝ) + toR w.s0Lin / 2) *
              walshS A =
            toR w.gq.alpha / 2 * walshS A +
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * walshS A / (SCALE : ℝ)) +
              toR w.s0Lin / 2 * walshS A := by ring
        have hal_dist : toR w.gq.alpha / 2 + toR w.gq.alpha / 2 * walshS A =
            toR w.gq.alpha / 2 * (1 + walshS A) := by ring
        have hbn_dist :
            (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) / (SCALE : ℝ) - (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) +
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * walshS A / (SCALE : ℝ)) =
            (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * (1 + walshS A) / (SCALE : ℝ) -
              (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) := by ring
        linarith only [hrm3, hg_tan, hk_rem_bd16, hUDK, hQmat, hgl_prod, hs0_sq, hal_dist, hbn_dist]
      · have hne : ¬(w.lamNum = 1 ∧ w.kSubst = 0) := hl1
        simp only [beq_iff_eq, true_and, hne, ↓reduceIte, Int.ofNat_eq_natCast,
          add_zero] at ⊢
        have hlhs_eq :
            ((2 * (4 + 4 * (w.lamNum : Int) + w.gq.bn - 4 * (w.kSubst : Int)) * SCALE * B.kLo +
                8 * (w.kSubst : Int) * SCALE * dcolLo +
                16 * w.gq.alpha * SCALE + w.gq.bn * (2 * SCALE * w.sMid - w.sMid * w.sMid) +
                64 * w.gq.m * SCALE : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) =
            (4 + 4 * (w.lamNum : ℝ) + (w.gq.bn : ℝ) - 4 * (w.kSubst : ℝ)) / 16 * toR B.kLo +
              (w.kSubst : ℝ) / 4 * toR dcolLo +
              toR w.gq.alpha / 2 +
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) / (SCALE : ℝ) - (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) +
              2 * toR w.gq.m := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        have hgl_eq :
            (((16 * w.gq.alpha + 2 * w.gq.bn * w.sMid : Int) : ℝ)) / (32 * (SCALE : ℝ)) =
            toR w.gq.alpha / 2 + (w.gq.bn : ℝ) / 16 * (w.sMid : ℝ) / (SCALE : ℝ) := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        rw [hlhs_eq, hgl_eq]
        have hgl_prod :
            (toR w.gq.alpha / 2 + (w.gq.bn : ℝ) / 16 * (w.sMid : ℝ) / (SCALE : ℝ)) * walshS A =
            toR w.gq.alpha / 2 * walshS A +
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * walshS A / (SCALE : ℝ)) := by ring
        have hk_rem_bd16 :
            (4 + 4 * (w.lamNum : ℝ) + (w.gq.bn : ℝ) - 4 * (w.kSubst : ℝ)) / 16 * toR B.kLo ≤
              (4 + 4 * (w.lamNum : ℝ) + (w.gq.bn : ℝ) - 4 * (w.kSubst : ℝ)) / 16 * walshK A := by
          linarith only [hk_rem_bd]
        have hd_bd4 : (w.kSubst : ℝ) / 4 * toR dcolLo ≤ (w.kSubst : ℝ) / 4 * walshDcol (walshY A) := by
          linarith only [hd_bd]
        have hK_col_1_4 :
            0 ≤ (1 - (w.lamNum : ℝ) + (w.kSubst : ℝ)) / 4 *
              (walshD A + walshK A - walshDcol (walshY A)) := by
          refine mul_nonneg (by have : (0 : ℝ) ≤ (w.kSubst : ℝ) := Nat.cast_nonneg _; linarith) ?_
          rw [← hUDK]; exact hKcol_nn
        have h_id :
            ((4 + 4 * (w.lamNum : ℝ) + (w.gq.bn : ℝ) - 4 * (w.kSubst : ℝ)) / 16 * walshK A +
              (w.kSubst : ℝ) / 4 * walshDcol (walshY A) +
              (2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
                  walshZ A 1 1 * walshZ A 2 2) +
                ((w.lamNum : ℝ) - 2 - (w.kSubst : ℝ)) * walshD A) / 4 -
              (2 + (w.lamNum : ℝ)) / 4 * walshDcol (walshY A) + 3 / 2 * walshS4 (walshY A)) +
            (1 - (w.lamNum : ℝ) + (w.kSubst : ℝ)) / 4 *
              (walshD A + walshK A - walshDcol (walshY A)) =
            (walshD A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
                walshZ A 1 1 * walshZ A 2 2)) / 4 +
              walshK A / 4 + (w.gq.bn : ℝ) / 16 * walshK A + (walshD A + walshK A) / 4 -
              3 / 2 * ((walshD A + walshDcol (walshY A)) / 2 - walshS4 (walshY A)) := by ring
        rw [← he2, ← hUDK, ← hQmat] at h_id
        rw [← hUDK] at hK_col_1_4
        have hal_dist : toR w.gq.alpha / 2 + toR w.gq.alpha / 2 * walshS A =
            toR w.gq.alpha / 2 * (1 + walshS A) := by ring
        have hbn_dist :
            (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) / (SCALE : ℝ) - (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) +
              (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * walshS A / (SCALE : ℝ)) =
            (w.gq.bn : ℝ) / 32 * (2 * (w.sMid : ℝ) * (1 + walshS A) / (SCALE : ℝ) -
              (w.sMid : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) := by ring
        linarith only [hrm3, hg_tan, hk_rem_bd16, hd_bd4, hK_col_1_4, hgl_prod, h_id, hal_dist, hbn_dist]
    · rw [if_neg hug] at hbr ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr ⊢
      rcases hbr with ⟨⟨hlam, hksub⟩, hsp⟩
      have hk_bd_if : toR (if w.fromCol then kColLo else B.kLo) ≤
          (if w.fromCol then walshK Aᵀ else walshK A) := by
        cases hfc : w.fromCol <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
      have hk_hi_if : (if w.fromCol then walshK Aᵀ else walshK A) ≤
          toR (if w.fromCol then kColHi else B.kHi) := by
        cases hfc : w.fromCol <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
      have hsp' : toR w.spEx ≤
          1 / 4 * (if w.fromCol then walshK Aᵀ else walshK A) +
            1 / 2 * (if w.fromCol then ∑ j : Fin 4, g3 (∑ i : Fin 4, Aᵀ j i ^ 2)
              else ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2)) := by
        have hv_if : spExtraValid sLo sHi
            (if w.fromCol then kColLo else B.kLo)
            (if w.fromCol then kColHi else B.kHi) 1 w.spEx w.gq = true := by
          cases hfc : w.fromCol <;> simpa [hfc] using hsp
        simpa using spExtraValid_sound hv_if hA w.fromCol hs0 hs1 hk_bd_if hk_hi_if
      have hbase_m3 : walshS A ^ 2 / 4 + toR w.spEx +
          walshU A / 4 - 3 / 2 * Qmat (walshY A) ≤ bernA2 A := by
        cases hfc : w.fromCol <;> simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hsp'
        · linarith only [bernA2_ge_row_m3 hA, hsp']
        · have hm := bernA2_ge_row_m3 (isDoublyStochastic_transpose hA)
          rw [bernA2_transpose hA, walshS_transpose, walshU_transpose, walshY_transpose,
            Qmat_transpose] at hm
          linarith only [hm, hsp']
      have hk_diff_nn : 0 ≤ (w.lamNum : ℝ) - (w.kSubst : ℝ) := by
        have : (w.kSubst : ℝ) ≤ (w.lamNum : ℝ) := by exact_mod_cast hksub
        linarith
      have hk_bd : ((w.lamNum : ℝ) - (w.kSubst : ℝ)) * toR B.kLo ≤
          ((w.lamNum : ℝ) - (w.kSubst : ℝ)) * walshK A :=
        mul_le_mul_of_nonneg_left hkLo_le hk_diff_nn
      have hd_bd : (w.kSubst : ℝ) * toR dcolLo ≤ (w.kSubst : ℝ) * walshDcol (walshY A) :=
        mul_le_mul_of_nonneg_left hdcol0 (Nat.cast_nonneg _)
      have hlam_bd : (w.lamNum : ℝ) ≤ 1 := by exact_mod_cast hlam
      have hK_col_1 : (1 - (w.lamNum : ℝ) + (w.kSubst : ℝ)) * (walshU A - walshDcol (walshY A)) ≥ 0 :=
        mul_nonneg (by have : (0 : ℝ) ≤ (w.kSubst : ℝ) := Nat.cast_nonneg _; linarith) hKcol_nn
      have hugF : w.useGq = false := eq_false_of_ne_true hug
      by_cases hl1 : w.lamNum = 1 ∧ w.kSubst = 0
      · rcases hl1 with ⟨hlam1, hksub0⟩
        simp only [hlam1, hksub0, hugF, Bool.false_eq_true, beq_iff_eq,
          and_self, ↓reduceIte, Nat.cast_one, Nat.cast_zero, zero_add] at hk_bd hd_bd hK_col_1 ⊢
        rw [show (Int.ofNat 1 : Int) = 1 from rfl, show (Int.ofNat 0 : Int) = 0 from rfl] at ⊢
        have hlhs_eq :
            ((32 * w.spEx * SCALE + 8 * (1 - 0) * SCALE * B.kLo + 8 * 0 * SCALE * dcolLo -
                8 * w.s0Lin * w.s0Lin : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) =
            toR w.spEx + 1 / 4 * toR B.kLo - toR w.s0Lin ^ 2 / 4 := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        have hgl_eq : (((16 * w.s0Lin : Int) : ℝ)) / (32 * (SCALE : ℝ)) = toR w.s0Lin / 2 := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        have hs0_sq : toR w.s0Lin / 2 * walshS A - toR w.s0Lin ^ 2 / 4 ≤ walshS A ^ 2 / 4 := by
          nlinarith only [sq_nonneg (walshS A - toR w.s0Lin)]
        have hk_bd4 : (1 / 4 : ℝ) * toR B.kLo ≤ (1 / 4 : ℝ) * walshK A := by
          linarith only [hk_bd]
        rw [hlhs_eq, hgl_eq]
        linarith only [hbase_m3, hk_bd4, hUDK, hQmat, hs0_sq]
      · have hne : ¬(w.lamNum = 1 ∧ w.kSubst = 0) := hl1
        simp only [hugF, Bool.false_eq_true, beq_iff_eq, true_and, hne,
          ↓reduceIte, Int.ofNat_eq_natCast, zero_add] at ⊢
        have hlhs_eq :
            ((32 * w.spEx * SCALE + 8 * ((w.lamNum : Int) - (w.kSubst : Int)) * SCALE * B.kLo +
                8 * (w.kSubst : Int) * SCALE * dcolLo : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) =
            toR w.spEx + ((w.lamNum : ℝ) - (w.kSubst : ℝ)) / 4 * toR B.kLo +
              (w.kSubst : ℝ) / 4 * toR dcolLo := by
          unfold toR; push_cast; field_simp [hS.ne']; ring
        have hgl_eq : ((0 : Int) : ℝ) / (32 * (SCALE : ℝ)) = 0 := by simp
        rw [hlhs_eq, hgl_eq]
        have hk_bd4 : ((w.lamNum : ℝ) - (w.kSubst : ℝ)) / 4 * toR B.kLo ≤
            ((w.lamNum : ℝ) - (w.kSubst : ℝ)) / 4 * walshK A := by
          linarith only [hk_bd]
        have hd_bd4 : (w.kSubst : ℝ) / 4 * toR dcolLo ≤ (w.kSubst : ℝ) / 4 * walshDcol (walshY A) := by
          linarith only [hd_bd]
        have hK_col_1_4 :
            0 ≤ (1 - (w.lamNum : ℝ) + (w.kSubst : ℝ)) / 4 *
              (walshD A + walshK A - walshDcol (walshY A)) := by
          refine mul_nonneg (by have : (0 : ℝ) ≤ (w.kSubst : ℝ) := Nat.cast_nonneg _; linarith) ?_
          rw [← hUDK]; exact hKcol_nn
        have h_id :
            (((w.lamNum : ℝ) - (w.kSubst : ℝ)) / 4 * walshK A +
              (w.kSubst : ℝ) / 4 * walshDcol (walshY A) +
              (2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
                  walshZ A 1 1 * walshZ A 2 2) +
                ((w.lamNum : ℝ) - 2 - (w.kSubst : ℝ)) * walshD A) / 4 -
              (2 + (w.lamNum : ℝ)) / 4 * walshDcol (walshY A) + 3 / 2 * walshS4 (walshY A)) +
            (1 - (w.lamNum : ℝ) + (w.kSubst : ℝ)) / 4 *
              (walshD A + walshK A - walshDcol (walshY A)) =
            (walshD A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
                walshZ A 1 1 * walshZ A 2 2)) / 4 +
              (walshD A + walshK A) / 4 -
              3 / 2 * ((walshD A + walshDcol (walshY A)) / 2 - walshS4 (walshY A)) := by ring
        rw [← he2, ← hUDK, ← hQmat] at h_id
        rw [← hUDK] at hK_col_1_4
        linarith only [hbase_m3, hk_bd4, hd_bd4, hK_col_1_4, h_id]
  · rw [h2] at hbr ⊢
    simp only [beq_iff_eq, show ¬((2 : Nat) = 0) by decide,
      ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', false_and] at hbr ⊢
    rcases hbr with ⟨⟨⟨hlam, hksub⟩, husf⟩, hfc⟩
    simp only [hlam, husf, Nat.cast_one,
      ↓reduceIte, Bool.false_eq_true, Int.cast_zero, add_zero, zero_div, zero_mul]
    have hm := bernA2_ge_B2_coupled hA
    have hk_bd : 4 * (SCALE : ℝ) * (B.kLo : ℝ) ≤ 4 * (SCALE : ℝ) ^ 2 * walshK A := by
      have := mul_le_mul_of_nonneg_left hkLo_le (by linarith : (0 : ℝ) ≤ 4 * (SCALE : ℝ) ^ 2)
      rwa [show 4 * (SCALE : ℝ) ^ 2 * toR B.kLo = 4 * (SCALE : ℝ) * (B.kLo : ℝ) by
        unfold toR; field_simp [hS.ne']] at this
    have hlhs_eq : ((4 * SCALE * B.kLo - 2 * SCALE * SCALE : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) =
        (4 * (SCALE : ℝ) * (B.kLo : ℝ)) / (32 * (SCALE : ℝ) ^ 2) - 1 / 16 := by
      push_cast; field_simp [hS.ne']; ring
    rw [hlhs_eq]
    have hK8 : (4 * (SCALE : ℝ) * (B.kLo : ℝ)) / (32 * (SCALE : ℝ) ^ 2) ≤ walshK A / 8 := by
      have : walshK A / 8 = (4 * (SCALE : ℝ) ^ 2 * walshK A) / (32 * (SCALE : ℝ) ^ 2) := by
        field_simp [hS.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_right hk_bd (by positivity)
    linarith only [hm, hK8, hUDK, hQmat]
  · rw [h3] at hbr ⊢
    simp only [beq_iff_eq, show ¬((3 : Nat) = 0) by decide, show ¬((3 : Nat) = 2) by decide,
      ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, false_and] at hbr ⊢
    rcases hbr with ⟨⟨⟨hlam, hksub⟩, husf⟩, hfc⟩
    rw [hlam, husf]
    simp only [Nat.cast_one, Int.ofNat_eq_natCast]
    have hm := bernA2_ge_B3_coupled hA
    have hk_coeff_nn : 0 ≤ 1 - (w.kSubst : ℝ) := by
      have : (w.kSubst : ℝ) ≤ 1 := by exact_mod_cast hksub
      linarith
    have hk_bd : (1 - (w.kSubst : ℝ)) * toR B.kLo ≤ (1 - (w.kSubst : ℝ)) * walshK A :=
      mul_le_mul_of_nonneg_left hkLo_le hk_coeff_nn
    have hd_bd : (w.kSubst : ℝ) * toR dcolLo ≤ (w.kSubst : ℝ) * walshDcol (walshY A) :=
      mul_le_mul_of_nonneg_left hdcol0 (Nat.cast_nonneg _)
    have hlhs_eq :
        ((8 * (1 - (w.kSubst : Int)) * SCALE * B.kLo + 8 * (w.kSubst : Int) * SCALE * dcolLo -
          12 * SCALE * SCALE : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) =
        (1 - (w.kSubst : ℝ)) / 4 * toR B.kLo + (w.kSubst : ℝ) / 4 * toR dcolLo - 3 / 8 := by
      unfold toR; push_cast; field_simp [hS.ne']; ring
    rw [hlhs_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, add_zero, zero_div, zero_mul]
    have hk_bd4 : (1 - (w.kSubst : ℝ)) / 4 * toR B.kLo ≤ (1 - (w.kSubst : ℝ)) / 4 * walshK A := by
      have h := div_le_div_of_nonneg_right hk_bd (by norm_num : (0 : ℝ) ≤ 4)
      rwa [mul_div_right_comm, mul_div_right_comm] at h
    have hd_bd4 : (w.kSubst : ℝ) / 4 * toR dcolLo ≤ (w.kSubst : ℝ) / 4 * walshDcol (walshY A) := by
      have h := div_le_div_of_nonneg_right hd_bd (by norm_num : (0 : ℝ) ≤ 4)
      rwa [mul_div_right_comm, mul_div_right_comm] at h
    have hK_col4 : 0 ≤ (w.kSubst : ℝ) / 4 * (walshD A + walshK A - walshDcol (walshY A)) := by
      refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
      rw [← hUDK]; exact hKcol_nn
    have h_id :
        ((1 - (w.kSubst : ℝ)) / 4 * walshK A + (w.kSubst : ℝ) / 4 * walshDcol (walshY A) - 3 / 8 +
          (walshS A ^ 2 - (4 + 2 * (w.kSubst : ℝ)) * walshD A + 4 * walshS A) / 8 -
          (2 + 1) / 4 * walshDcol (walshY A) + 3 / 2 * walshS4 (walshY A)) +
        (w.kSubst : ℝ) / 4 * (walshD A + walshK A - walshDcol (walshY A)) =
        (walshS A ^ 2 + 4 * walshS A - 3) / 8 + (walshD A + walshK A) / 4 -
          3 / 2 * ((walshD A + walshDcol (walshY A)) / 2 - walshS4 (walshY A)) := by ring
    rw [← hUDK, ← hQmat] at h_id
    rw [← hUDK] at hK_col4
    linarith only [hm, hk_bd4, hd_bd4, hK_col4, h_id]

lemma s4LinValid_sound {B : Box4} {sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 : Int}
    {w : S4LinWit} (hv : s4LinValid B sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hkCol0 : toR kColLo ≤ walshK Aᵀ) (hkCol1 : walshK Aᵀ ≤ toR kColHi)
    (hdcol0 : toR dcolLo ≤ walshDcol (walshY A))
    {σ : Equiv.Perm (Fin 3)}
    (hc0 : toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ∧
      ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1)
    (hc1 : toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
      ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2)
    (hc2 : toR l3 ≤ ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ∧
      ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ toR r3) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < 32 * (SCALE : ℝ) ^ 2 := by positivity
  unfold s4LinValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨hb, hpos⟩
  have hmode : w.m3Mode = 0 ∨ w.m3Mode = 2 ∨ w.m3Mode = 3 := by
    unfold s4BaseOk at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb.1.2 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hlam : w.m3Mode = 0 → w.lamNum ≤ 1 := by
    intro hm
    unfold s4BaseOk at hb
    rw [hm] at hb
    simp only [beq_iff_eq, show ¬((0 : Nat) = 2) by omega, show ¬((0 : Nat) = 3) by omega,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb
    have h2 := hb.2
    by_cases hug : w.useGq = true
    · rw [if_pos hug] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1.1.1
    · rw [if_neg hug] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1
  have hbase := s4Base_ineq hb hA hIn hs0 hs1 hkCol0 hkCol1 hdcol0
  dsimp only at hbase
  set gl32 := s4Gl32 w
  set k0l := 32 * (3 * w.al0 + w.mu) + gl32
  set k1l := 32 * (3 * w.al1 + w.mu) + gl32
  set k2l := 32 * (3 * w.al2 + w.mu) + gl32
  have hrow := s4RowMin_sound (B := B) (lamNum := w.lamNum) (kSubst := w.kSubst)
    hmode hlam (k0l := k0l) (k1l := k1l) (k2l := k2l)
    ⟨hIn.1, hIn.2.1⟩ ⟨hIn.2.2.1, hIn.2.2.2.1⟩ ⟨hIn.2.2.2.2.1, hIn.2.2.2.2.2.1⟩
  dsimp only at hrow
  set Ac : Int := -8 * (2 + Int.ofNat w.lamNum)
  let colMin (lo hi be : Int) : Int :=
    let B_c := 32 * (3 * be - w.mu)
    min (Ac * lo * lo + B_c * lo) (Ac * hi * hi + B_c * hi)
  have hcol_aux : ∀ (lo hi be : Int) {c : ℝ}, toR lo ≤ c → c ≤ toR hi →
      ((colMin lo hi be : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) ≤
        -((2 + (w.lamNum : ℝ)) / 4) * c ^ 2 + (3 * toR be - toR w.mu) * c := by
    intro lo hi be c hcl hch
    have hAc : -((2 + (w.lamNum : ℝ)) / 4) ≤ 0 := by
      have : (0 : ℝ) ≤ (w.lamNum : ℝ) := Nat.cast_nonneg _; linarith
    refine concave_1d_min hAc hcl hch ?_ ?_
    · have hm : ((colMin lo hi be : Int) : ℝ) ≤ ((Ac * lo * lo + 32 * (3 * be - w.mu) * lo : Int) : ℝ) := by
        exact_mod_cast min_le_left _ _
      refine (div_le_div_of_nonneg_right hm hS2.le).trans_eq ?_
      dsimp only [Ac]; unfold toR; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hS.ne']; try ring
    · have hm : ((colMin lo hi be : Int) : ℝ) ≤ ((Ac * hi * hi + 32 * (3 * be - w.mu) * hi : Int) : ℝ) := by
        exact_mod_cast min_le_right _ _
      refine (div_le_div_of_nonneg_right hm hS2.le).trans_eq ?_
      dsimp only [Ac]; unfold toR; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hS.ne']; try ring
  let C : Fin 3 → ℝ := fun j => ((walshY A)ᵀ * walshY A) (σ j) (σ j)
  have hc0' := hcol_aux l1 r1 w.be0 hc0.1 hc0.2
  have hc1' := hcol_aux l2 r2 w.be1 hc1.1 hc1.2
  have hc2' := hcol_aux l3 r3 w.be2 hc2.1 hc2.2
  let α : Fin 3 → ℝ := fun i => match i with | 0 => toR w.al0 | 1 => toR w.al1 | 2 => toR w.al2
  let β : Fin 3 → ℝ := fun j => match j with | 0 => toR w.be0 | 1 => toR w.be1 | 2 => toR w.be2
  have hs4 := three_half_walshS4_ge_rayleigh_dual_perm A σ α β (fun _ => 0)
    (fun i => match i with | 0 => walshZ A 0 0 | 1 => walshZ A 1 1 | 2 => walshZ A 2 2)
    (fun _ => le_rfl) (fun i => by fin_cases i <;> exact le_rfl)
  dsimp only at hs4
  have hsum_Z_eq : ∑ i : Fin 3, α i * walshZ A i i =
      toR w.al0 * walshZ A 0 0 + toR w.al1 * walshZ A 1 1 + toR w.al2 * walshZ A 2 2 := by
    simp [Fin.sum_univ_three, α]
  have hsum_C_eq : ∑ j : Fin 3, (β j - 0 * Real.sqrt (2 * walshK A / 3)) * C j =
      toR w.be0 * C 0 + toR w.be1 * C 1 + toR w.be2 * C 2 := by
    simp [Fin.sum_univ_three, β, C]
  have hsum_C0 : ∑ j : Fin 3, (0 : ℝ) * C j ^ 2 = 0 := by simp
  have hDcol_eq : walshDcol (walshY A) = C 0 ^ 2 + C 1 ^ 2 + C 2 ^ 2 := by
    unfold walshDcol; rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hS_C_eq : walshS A = C 0 + C 1 + C 2 := by
    rw [walshS_eq_sum_col, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hS_Z_eq : walshS A = walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := walshS_eq_trace_Z A
  let posSq (a b : Int) : Int := let v := a + b; if v > 0 then v * v else 0
  have hps_entry : ∀ a b : Int, (max 0 (toR a + toR b)) ^ 2 =
      ((posSq a b : Int) : ℝ) / (SCALE : ℝ) ^ 2 := by
    intro a b; dsimp only [posSq]
    by_cases hv0 : a + b > 0
    · have hvR : 0 < toR a + toR b := by
        unfold toR; have : (0 : ℝ) < ((a + b : Int) : ℝ) := by exact_mod_cast hv0
        push_cast at this; rw [← add_div]; exact div_pos this hS
      rw [if_pos hv0, max_eq_right hvR.le]
      unfold toR; push_cast; field_simp [hS.ne']; try ring
    · have hvR : toR a + toR b ≤ 0 := by
        unfold toR
        have : ((a + b : Int) : ℝ) ≤ 0 := by exact_mod_cast (by omega : a + b ≤ 0)
        push_cast at this; rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg this hS.le
      rw [if_neg hv0, max_eq_left hvR]
      simp
  have hps_sum :
      3 / 2 * (∑ i : Fin 3, ∑ j : Fin 3,
        (max 0 (α i + β j + 0 * (match i with | 0 => walshZ A 0 0 | 1 => walshZ A 1 1 | 2 => walshZ A 2 2))) ^ 2) =
      (48 * ((posSq w.al0 w.be0 + posSq w.al0 w.be1 + posSq w.al0 w.be2 +
        posSq w.al1 w.be0 + posSq w.al1 w.be1 + posSq w.al1 w.be2 +
        posSq w.al2 w.be0 + posSq w.al2 w.be1 + posSq w.al2 w.be2 : Int) : ℝ)) /
        (32 * (SCALE : ℝ) ^ 2) := by
    simp only [zero_mul, add_zero, Fin.sum_univ_three, α, β, hps_entry]
    push_cast; field_simp [hS.ne']; try ring
  have hk0_eq : (k0l : ℝ) / (32 * (SCALE : ℝ)) = 3 * toR w.al0 + toR w.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ)) := by
    dsimp only [k0l]; unfold toR; push_cast; field_simp [hS.ne']; try ring
  have hk1_eq : (k1l : ℝ) / (32 * (SCALE : ℝ)) = 3 * toR w.al1 + toR w.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ)) := by
    dsimp only [k1l]; unfold toR; push_cast; field_simp [hS.ne']; try ring
  have hk2_eq : (k2l : ℝ) / (32 * (SCALE : ℝ)) = 3 * toR w.al2 + toR w.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ)) := by
    dsimp only [k2l]; unfold toR; push_cast; field_simp [hS.ne']; try ring
  have hposR : (0 : ℝ) <
      ((s4Lhs0 B dcolLo w : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
      ((s4RowMin B w.m3Mode w.lamNum w.kSubst k0l k1l k2l : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
      (((colMin l1 r1 w.be0 : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
       ((colMin l2 r2 w.be1 : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
       ((colMin l3 r3 w.be2 : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2)) -
      (48 * ((posSq w.al0 w.be0 + posSq w.al0 w.be1 + posSq w.al0 w.be2 +
        posSq w.al1 w.be0 + posSq w.al1 w.be1 + posSq w.al1 w.be2 +
        posSq w.al2 w.be0 + posSq w.al2 w.be1 + posSq w.al2 w.be2 : Int) : ℝ)) /
        (32 * (SCALE : ℝ) ^ 2) := by
    have hposI : (0 : ℝ) <
        (((s4Lhs0 B dcolLo w + s4RowMin B w.m3Mode w.lamNum w.kSubst k0l k1l k2l +
          (colMin l1 r1 w.be0 + colMin l2 r2 w.be1 + colMin l3 r3 w.be2) -
          48 * (posSq w.al0 w.be0 + posSq w.al0 w.be1 + posSq w.al0 w.be2 +
            posSq w.al1 w.be0 + posSq w.al1 w.be1 + posSq w.al1 w.be2 +
            posSq w.al2 w.be0 + posSq w.al2 w.be1 + posSq w.al2 w.be2) : Int) : ℝ)) /
          (32 * (SCALE : ℝ) ^ 2) :=
      div_pos (by exact_mod_cast hpos) hS2
    have hsplit :
        (((s4Lhs0 B dcolLo w + s4RowMin B w.m3Mode w.lamNum w.kSubst k0l k1l k2l +
          (colMin l1 r1 w.be0 + colMin l2 r2 w.be1 + colMin l3 r3 w.be2) -
          48 * (posSq w.al0 w.be0 + posSq w.al0 w.be1 + posSq w.al0 w.be2 +
            posSq w.al1 w.be0 + posSq w.al1 w.be1 + posSq w.al1 w.be2 +
            posSq w.al2 w.be0 + posSq w.al2 w.be1 + posSq w.al2 w.be2) : Int) : ℝ)) /
          (32 * (SCALE : ℝ) ^ 2) =
        ((s4Lhs0 B dcolLo w : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
        ((s4RowMin B w.m3Mode w.lamNum w.kSubst k0l k1l k2l : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
        (((colMin l1 r1 w.be0 : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
         ((colMin l2 r2 w.be1 : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
         ((colMin l3 r3 w.be2 : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2)) -
        (48 * ((posSq w.al0 w.be0 + posSq w.al0 w.be1 + posSq w.al0 w.be2 +
          posSq w.al1 w.be0 + posSq w.al1 w.be1 + posSq w.al1 w.be2 +
          posSq w.al2 w.be0 + posSq w.al2 w.be1 + posSq w.al2 w.be2 : Int) : ℝ)) /
          (32 * (SCALE : ℝ) ^ 2) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul]
      push_cast; ring
    linarith only [hposI, hsplit]
  rw [hk0_eq, hk1_eq, hk2_eq] at hrow
  have hD_tr : walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 = walshD A := by
    simp [walshD]
  rw [← hS_Z_eq, hD_tr] at hrow
  rw [hsum_Z_eq, hsum_C_eq, hsum_C0, hps_sum] at hs4
  have hcol_dist :
      -((2 + (w.lamNum : ℝ)) / 4) * C 0 ^ 2 + (3 * toR w.be0 - toR w.mu) * C 0 +
      (-((2 + (w.lamNum : ℝ)) / 4) * C 1 ^ 2 + (3 * toR w.be1 - toR w.mu) * C 1) +
      (-((2 + (w.lamNum : ℝ)) / 4) * C 2 ^ 2 + (3 * toR w.be2 - toR w.mu) * C 2) +
      (3 * toR w.al0 + toR w.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ))) * walshZ A 0 0 +
      (3 * toR w.al1 + toR w.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ))) * walshZ A 1 1 +
      (3 * toR w.al2 + toR w.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ))) * walshZ A 2 2 =
      3 * (toR w.al0 * walshZ A 0 0 + toR w.al1 * walshZ A 1 1 + toR w.al2 * walshZ A 2 2) +
      3 * (toR w.be0 * C 0 + toR w.be1 * C 1 + toR w.be2 * C 2) +
      (gl32 : ℝ) / (32 * (SCALE : ℝ)) * (walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2) -
      (2 + (w.lamNum : ℝ)) / 4 * (C 0 ^ 2 + C 1 ^ 2 + C 2 ^ 2) +
      toR w.mu * ((walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2) - (C 0 + C 1 + C 2)) := by ring
  rw [← hS_Z_eq, ← hS_C_eq, ← hDcol_eq, sub_self, mul_zero, add_zero] at hcol_dist
  linarith only [hposR, hbase, hrow, hc0', hc1', hc2', hs4, hcol_dist]

lemma s4RayValid_sound {B : Box4} {sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 : Int}
    {w : S4RayWit} (hv : s4RayValid B sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hkCol0 : toR kColLo ≤ walshK Aᵀ) (hkCol1 : walshK Aᵀ ≤ toR kColHi)
    (hdcol0 : toR dcolLo ≤ walshDcol (walshY A))
    {σ : Equiv.Perm (Fin 3)}
    (hc0 : toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ∧
      ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1)
    (hc1 : toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
      ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2)
    (hc2 : toR l3 ≤ ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ∧
      ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ toR r3) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < 2048 * (SCALE : ℝ) ^ 2 := by positivity
  unfold s4RayValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hg0⟩, hg1⟩, hg2⟩, hlamE0⟩, hlamE_bd⟩, hbg0⟩, hbg1⟩, hbg2⟩,
    hqc0⟩, hqc1⟩, hqc2⟩, hpos⟩
  set b := w.base
  have hmode : b.m3Mode = 0 ∨ b.m3Mode = 2 ∨ b.m3Mode = 3 := by
    unfold s4BaseOk at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb.1.2 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hlam : b.m3Mode = 0 → b.lamNum ≤ 1 := by
    intro hm
    unfold s4BaseOk at hb
    rw [hm] at hb
    simp only [beq_iff_eq, show ¬((0 : Nat) = 2) by omega, show ¬((0 : Nat) = 3) by decide,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb
    have h2 := hb.2
    by_cases hug : b.useGq = true
    · rw [if_pos hug] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1.1.1
    · rw [if_neg hug] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1
  have hbase := s4Base_ineq hb hA hIn hs0 hs1 hkCol0 hkCol1 hdcol0
  dsimp only at hbase
  set gl32 := s4Gl32 b
  set k0l := 32 * (3 * b.al0 + b.mu) + gl32
  set k1l := 32 * (3 * b.al1 + b.mu) + gl32
  set k2l := 32 * (3 * b.al2 + b.mu) + gl32
  have hrow := s4RowMin_sound (B := B) (lamNum := b.lamNum) (kSubst := b.kSubst)
    hmode hlam (k0l := k0l) (k1l := k1l) (k2l := k2l)
    ⟨hIn.1, hIn.2.1⟩ ⟨hIn.2.2.1, hIn.2.2.2.1⟩ ⟨hIn.2.2.2.2.1, hIn.2.2.2.2.2.1⟩
  dsimp only at hrow
  have hsqrt_le : Real.sqrt (2 * walshK A / 3) ≤ toR w.lamEHi := by
    have hlamR : 0 ≤ toR w.lamEHi := div_nonneg (by exact_mod_cast hlamE0) hS.le
    rw [Real.sqrt_le_iff]
    refine ⟨hlamR, ?_⟩
    have hk : 2 * walshK A / 3 ≤ 2 * toR B.kHi / 3 := by linarith only [hIn.2.2.2.2.2.2.2]
    have hbd : ((2 * B.kHi * SCALE : Int) : ℝ) ≤ ((3 * w.lamEHi * w.lamEHi : Int) : ℝ) := by
      exact_mod_cast hlamE_bd
    push_cast at hbd
    have hbd2 : 2 * toR B.kHi / 3 ≤ toR w.lamEHi ^ 2 := by
      unfold toR; field_simp [hS.ne']; nlinarith only [hbd, hS]
    linarith only [hk, hbd2]
  have hray_col_aux : ∀ {lo hi g bg qc : Int} {c : ℝ},
      rayColValid lo hi g bg b.mu b.lamNum qc = true → toR lo ≤ c → c ≤ toR hi →
      ((qc : ℝ)) / (2048 * (SCALE : ℝ) ^ 2) ≤
        (3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * c ^ 2 + (3 * toR bg - toR b.mu) * c := by
    intro lo hi g bg qc c hrv hcl hch
    unfold rayColValid at hrv
    set Ac : Int := 192 * g - 512 * (2 + Int.ofNat b.lamNum)
    set Bc : Int := 2048 * (3 * bg - b.mu)
    have hAc_eq : (Ac : ℝ) / 2048 = 3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4 := by
      dsimp only [Ac]; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    have hBc_eq : (Bc : ℝ) / (2048 * (SCALE : ℝ)) = 3 * toR bg - toR b.mu := by
      dsimp only [Bc]; unfold toR; push_cast; field_simp [hS.ne']; try ring
    by_cases hAc0 : Ac ≤ 0
    · rw [if_pos hAc0] at hrv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrv
      have hAcR : 3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4 ≤ 0 := by
        rw [← hAc_eq]; have : (Ac : ℝ) ≤ 0 := by exact_mod_cast hAc0
        linarith
      refine concave_1d_min hAcR hcl hch ?_ ?_
      · have h1 : ((qc : ℝ)) ≤ ((Ac * lo * lo + Bc * lo : Int) : ℝ) := by exact_mod_cast hrv.1
        refine (div_le_div_of_nonneg_right h1 hS2.le).trans_eq ?_
        rw [← hAc_eq, ← hBc_eq]; unfold toR; push_cast; field_simp [hS.ne']; try ring
      · have h2 : ((qc : ℝ)) ≤ ((Ac * hi * hi + Bc * hi : Int) : ℝ) := by exact_mod_cast hrv.2
        refine (div_le_div_of_nonneg_right h2 hS2.le).trans_eq ?_
        rw [← hAc_eq, ← hBc_eq]; unfold toR; push_cast; field_simp [hS.ne']; try ring
    · rw [if_neg hAc0] at hrv
      have hAcpos : 0 < Ac := by omega
      have hAcR_nn : 0 ≤ 3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4 := by
        rw [← hAc_eq]; have : (0 : ℝ) < (Ac : ℝ) := by exact_mod_cast hAcpos
        positivity
      refine quad_1d_min_ge hAcR_nn hcl hch ?_
      have hAcR_ne : 3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4 ≠ 0 := by
        rw [← hAc_eq]; have : (0 : ℝ) < (Ac : ℝ) := by exact_mod_cast hAcpos
        linarith
      rw [if_neg hAcR_ne]
      by_cases hL : -Bc ≤ 2 * Ac * lo
      · have hLR : -(3 * toR bg - toR b.mu) ≤
            2 * (3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * toR lo := by
          rw [← hAc_eq, ← hBc_eq]; unfold toR
          have h' : ((-Bc : Int) : ℝ) ≤ ((2 * Ac * lo : Int) : ℝ) := by exact_mod_cast hL
          push_cast at h' ⊢; field_simp [hS.ne']; nlinarith only [h', hS]
        rw [if_pos hL, decide_eq_true_eq] at hrv; rw [if_pos hLR]
        have h1 : (qc : ℝ) ≤ ((Ac * lo * lo + Bc * lo : Int) : ℝ) := by exact_mod_cast hrv
        refine (div_le_div_of_nonneg_right h1 hS2.le).trans_eq ?_
        rw [← hAc_eq, ← hBc_eq]; unfold toR; push_cast; field_simp [hS.ne']; try ring
      · have hLR : ¬(-(3 * toR bg - toR b.mu) ≤
            2 * (3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * toR lo) := by
          intro hc; apply hL; rw [← hAc_eq, ← hBc_eq] at hc; unfold toR at hc
          have : ((-Bc : Int) : ℝ) ≤ ((2 * Ac * lo : Int) : ℝ) := by
            push_cast; field_simp [hS.ne'] at hc; nlinarith only [hc, hS]
          exact_mod_cast this
        rw [if_neg hL] at hrv; rw [if_neg hLR]
        by_cases hR : 2 * Ac * hi ≤ -Bc
        · have hRR : 2 * (3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * toR hi ≤
              -(3 * toR bg - toR b.mu) := by
            rw [← hAc_eq, ← hBc_eq]; unfold toR
            have h' : ((2 * Ac * hi : Int) : ℝ) ≤ ((-Bc : Int) : ℝ) := by exact_mod_cast hR
            push_cast at h' ⊢; field_simp [hS.ne']; nlinarith only [h', hS]
          rw [if_pos hR, decide_eq_true_eq] at hrv; rw [if_pos hRR]
          have h2 : (qc : ℝ) ≤ ((Ac * hi * hi + Bc * hi : Int) : ℝ) := by exact_mod_cast hrv
          refine (div_le_div_of_nonneg_right h2 hS2.le).trans_eq ?_
          rw [← hAc_eq, ← hBc_eq]; unfold toR; push_cast; field_simp [hS.ne']; try ring
        · have hRR : ¬(2 * (3 * (g : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * toR hi ≤
              -(3 * toR bg - toR b.mu)) := by
            intro hc; apply hR; rw [← hAc_eq, ← hBc_eq] at hc; unfold toR at hc
            have : ((2 * Ac * hi : Int) : ℝ) ≤ ((-Bc : Int) : ℝ) := by
              push_cast; field_simp [hS.ne'] at hc; nlinarith only [hc, hS]
            exact_mod_cast this
          rw [if_neg hR] at hrv; rw [if_neg hRR]
          have h3 : ((4 * Ac * qc + Bc * Bc : Int) : ℝ) ≤ 0 := by
            exact_mod_cast (by simpa using hrv : 4 * Ac * qc + Bc * Bc ≤ 0)
          rw [← hAc_eq, ← hBc_eq]
          push_cast at h3 ⊢; field_simp [hS.ne']
          have hscale : (2048 : ℝ) ^ 2 * (SCALE : ℝ) ^ 2 > 0 := by positivity
          nlinarith only [h3, hscale]
  let C : Fin 3 → ℝ := fun j => ((walshY A)ᵀ * walshY A) (σ j) (σ j)
  have hc0_nn : 0 ≤ C 0 := (col_diag_bounds hA (σ 0)).1
  have hc1_nn : 0 ≤ C 1 := (col_diag_bounds hA (σ 1)).1
  have hc2_nn : 0 ≤ C 2 := (col_diag_bounds hA (σ 2)).1
  have hqc0' := hray_col_aux hqc0 hc0.1 hc0.2
  have hqc1' := hray_col_aux hqc1 hc1.1 hc1.2
  have hqc2' := hray_col_aux hqc2 hc2.1 hc2.2
  have hbg_aux : ∀ {bg be g : Int}, 32 * bg ≤ 32 * be - g * w.lamEHi → 0 ≤ g →
      toR bg ≤ toR be - ((g : ℝ) / 32) * Real.sqrt (2 * walshK A / 3) := by
    intro bg be g hbd hg_nn
    have hg_nnR : 0 ≤ (g : ℝ) / 32 := div_nonneg (by exact_mod_cast hg_nn) (by norm_num)
    have h1 : (g : ℝ) / 32 * Real.sqrt (2 * walshK A / 3) ≤ (g : ℝ) / 32 * toR w.lamEHi :=
      mul_le_mul_of_nonneg_left hsqrt_le hg_nnR
    have h2 : ((32 * bg : Int) : ℝ) ≤ ((32 * be - g * w.lamEHi : Int) : ℝ) := by exact_mod_cast hbd
    push_cast at h2
    have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 32 * (SCALE : ℝ))
    have hL : (32 * (bg : ℝ)) / (32 * (SCALE : ℝ)) = toR bg := by
      unfold toR; field_simp [hS.ne']; try ring
    have hR : (32 * (be : ℝ) - (g : ℝ) * (w.lamEHi : ℝ)) / (32 * (SCALE : ℝ)) =
        toR be - ((g : ℝ) / 32) * toR w.lamEHi := by
      unfold toR; field_simp [hS.ne']; try ring
    linarith only [h1, hdiv, hL, hR]
  have hbg0' := mul_le_mul_of_nonneg_right (hbg_aux hbg0 hg0) hc0_nn
  have hbg1' := mul_le_mul_of_nonneg_right (hbg_aux hbg1 hg1) hc1_nn
  have hbg2' := mul_le_mul_of_nonneg_right (hbg_aux hbg2 hg2) hc2_nn
  let α : Fin 3 → ℝ := fun i => match i with | 0 => toR b.al0 | 1 => toR b.al1 | 2 => toR b.al2
  let β : Fin 3 → ℝ := fun j => match j with | 0 => toR b.be0 | 1 => toR b.be1 | 2 => toR b.be2
  let γ : Fin 3 → ℝ := fun j => match j with
    | 0 => (w.g0 : ℝ) / 32 | 1 => (w.g1 : ℝ) / 32 | 2 => (w.g2 : ℝ) / 32
  let Rhi : Fin 3 → ℝ := fun i => match i with | 0 => toR B.aHi | 1 => toR B.bHi | 2 => toR B.cHi
  have hs4 := three_half_walshS4_ge_rayleigh_dual_perm A σ α β γ Rhi
    (fun j => by fin_cases j <;> simp [γ] <;> positivity)
    (fun i => by fin_cases i <;> [exact hIn.2.1; exact hIn.2.2.2.1; exact hIn.2.2.2.2.2.1])
  dsimp only at hs4
  let posSq (a be g rHi : Int) : Int :=
    let v := 32 * (a + be) + g * rHi
    if v > 0 then v * v else 0
  have hps_entry : ∀ a be g rHi : Int,
      (max 0 (toR a + toR be + ((g : ℝ) / 32) * toR rHi)) ^ 2 =
      ((posSq a be g rHi : Int) : ℝ) / (1024 * (SCALE : ℝ) ^ 2) := by
    intro a be g rHi; dsimp only [posSq]
    set v : Int := 32 * (a + be) + g * rHi
    have hv_eq : toR a + toR be + ((g : ℝ) / 32) * toR rHi = (v : ℝ) / (32 * (SCALE : ℝ)) := by
      dsimp only [v]; unfold toR; push_cast; field_simp [hS.ne']; try ring
    rw [hv_eq]
    by_cases hv0 : v > 0
    · have hvR : 0 < (v : ℝ) / (32 * (SCALE : ℝ)) := by
        have : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv0
        positivity
      rw [if_pos hv0, max_eq_right hvR.le]; push_cast; ring
    · have hvR : (v : ℝ) / (32 * (SCALE : ℝ)) ≤ 0 := by
        have : (v : ℝ) ≤ 0 := by exact_mod_cast (by omega : v ≤ 0)
        exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
      rw [if_neg hv0, max_eq_left hvR]; simp
  have hps_sum :
      3 / 2 * (∑ i : Fin 3, ∑ j : Fin 3, (max 0 (α i + β j + γ j * Rhi i)) ^ 2) =
      (3 * ((posSq b.al0 b.be0 w.g0 B.aHi + posSq b.al0 b.be1 w.g1 B.aHi + posSq b.al0 b.be2 w.g2 B.aHi +
        posSq b.al1 b.be0 w.g0 B.bHi + posSq b.al1 b.be1 w.g1 B.bHi + posSq b.al1 b.be2 w.g2 B.bHi +
        posSq b.al2 b.be0 w.g0 B.cHi + posSq b.al2 b.be1 w.g1 B.cHi + posSq b.al2 b.be2 w.g2 B.cHi : Int) : ℝ)) /
        (2048 * (SCALE : ℝ) ^ 2) := by
    simp only [Fin.sum_univ_three, α, β, γ, Rhi, hps_entry]
    push_cast; field_simp [hS.ne']; ring
  have hsum_Z_eq : ∑ i : Fin 3, α i * walshZ A i i =
      toR b.al0 * walshZ A 0 0 + toR b.al1 * walshZ A 1 1 + toR b.al2 * walshZ A 2 2 := by
    simp [Fin.sum_univ_three, α]
  have hsum_C_eq : ∑ j : Fin 3, (β j - γ j * Real.sqrt (2 * walshK A / 3)) * C j =
      (toR b.be0 - (w.g0 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 0 +
      (toR b.be1 - (w.g1 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 1 +
      (toR b.be2 - (w.g2 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 2 := by
    simp [Fin.sum_univ_three, β, γ, C]
  have hsum_C2_eq : ∑ j : Fin 3, γ j * C j ^ 2 =
      ((w.g0 : ℝ) / 32) * C 0 ^ 2 + ((w.g1 : ℝ) / 32) * C 1 ^ 2 + ((w.g2 : ℝ) / 32) * C 2 ^ 2 := by
    simp [Fin.sum_univ_three, γ, C]
  have hDcol_eq : walshDcol (walshY A) = C 0 ^ 2 + C 1 ^ 2 + C 2 ^ 2 := by
    unfold walshDcol; rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hS_C_eq : walshS A = C 0 + C 1 + C 2 := by
    rw [walshS_eq_sum_col, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hS_Z_eq : walshS A = walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := walshS_eq_trace_Z A
  have hk0_eq : (k0l : ℝ) / (32 * (SCALE : ℝ)) = 3 * toR b.al0 + toR b.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ)) := by
    dsimp only [k0l]; unfold toR; push_cast; field_simp [hS.ne']; try ring
  have hk1_eq : (k1l : ℝ) / (32 * (SCALE : ℝ)) = 3 * toR b.al1 + toR b.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ)) := by
    dsimp only [k1l]; unfold toR; push_cast; field_simp [hS.ne']; try ring
  have hk2_eq : (k2l : ℝ) / (32 * (SCALE : ℝ)) = 3 * toR b.al2 + toR b.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ)) := by
    dsimp only [k2l]; unfold toR; push_cast; field_simp [hS.ne']; try ring
  have hposR' : (0 : ℝ) <
      ((s4Lhs0 B dcolLo b : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
      ((s4RowMin B b.m3Mode b.lamNum b.kSubst k0l k1l k2l : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
      ((w.qc0 : ℝ) / (2048 * (SCALE : ℝ) ^ 2) + (w.qc1 : ℝ) / (2048 * (SCALE : ℝ) ^ 2) +
        (w.qc2 : ℝ) / (2048 * (SCALE : ℝ) ^ 2)) -
      (3 * ((posSq b.al0 b.be0 w.g0 B.aHi + posSq b.al0 b.be1 w.g1 B.aHi + posSq b.al0 b.be2 w.g2 B.aHi +
        posSq b.al1 b.be0 w.g0 B.bHi + posSq b.al1 b.be1 w.g1 B.bHi + posSq b.al1 b.be2 w.g2 B.bHi +
        posSq b.al2 b.be0 w.g0 B.cHi + posSq b.al2 b.be1 w.g1 B.cHi + posSq b.al2 b.be2 w.g2 B.cHi : Int) : ℝ)) /
        (2048 * (SCALE : ℝ) ^ 2) := by
    have hposI : (0 : ℝ) <
        (((64 * (s4Lhs0 B dcolLo b + s4RowMin B b.m3Mode b.lamNum b.kSubst k0l k1l k2l) +
          (w.qc0 + w.qc1 + w.qc2) -
          3 * (posSq b.al0 b.be0 w.g0 B.aHi + posSq b.al0 b.be1 w.g1 B.aHi + posSq b.al0 b.be2 w.g2 B.aHi +
            posSq b.al1 b.be0 w.g0 B.bHi + posSq b.al1 b.be1 w.g1 B.bHi + posSq b.al1 b.be2 w.g2 B.bHi +
            posSq b.al2 b.be0 w.g0 B.cHi + posSq b.al2 b.be1 w.g1 B.cHi + posSq b.al2 b.be2 w.g2 B.cHi) : Int) : ℝ)) /
          (2048 * (SCALE : ℝ) ^ 2) :=
      div_pos (by exact_mod_cast hpos) hS2
    have hsplit :
        (((64 * (s4Lhs0 B dcolLo b + s4RowMin B b.m3Mode b.lamNum b.kSubst k0l k1l k2l) +
          (w.qc0 + w.qc1 + w.qc2) -
          3 * (posSq b.al0 b.be0 w.g0 B.aHi + posSq b.al0 b.be1 w.g1 B.aHi + posSq b.al0 b.be2 w.g2 B.aHi +
            posSq b.al1 b.be0 w.g0 B.bHi + posSq b.al1 b.be1 w.g1 B.bHi + posSq b.al1 b.be2 w.g2 B.bHi +
            posSq b.al2 b.be0 w.g0 B.cHi + posSq b.al2 b.be1 w.g1 B.cHi + posSq b.al2 b.be2 w.g2 B.cHi) : Int) : ℝ)) /
          (2048 * (SCALE : ℝ) ^ 2) =
        ((s4Lhs0 B dcolLo b : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
        ((s4RowMin B b.m3Mode b.lamNum b.kSubst k0l k1l k2l : Int) : ℝ) / (32 * (SCALE : ℝ) ^ 2) +
        ((w.qc0 : ℝ) / (2048 * (SCALE : ℝ) ^ 2) + (w.qc1 : ℝ) / (2048 * (SCALE : ℝ) ^ 2) +
          (w.qc2 : ℝ) / (2048 * (SCALE : ℝ) ^ 2)) -
        (3 * ((posSq b.al0 b.be0 w.g0 B.aHi + posSq b.al0 b.be1 w.g1 B.aHi + posSq b.al0 b.be2 w.g2 B.aHi +
          posSq b.al1 b.be0 w.g0 B.bHi + posSq b.al1 b.be1 w.g1 B.bHi + posSq b.al1 b.be2 w.g2 B.bHi +
          posSq b.al2 b.be0 w.g0 B.cHi + posSq b.al2 b.be1 w.g1 B.cHi + posSq b.al2 b.be2 w.g2 B.cHi : Int) : ℝ)) /
          (2048 * (SCALE : ℝ) ^ 2) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul]
      push_cast; ring
    linarith only [hposI, hsplit]
  rw [hk0_eq, hk1_eq, hk2_eq] at hrow
  have hD_tr : walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 = walshD A := by
    simp [walshD]
  rw [← hS_Z_eq, hD_tr] at hrow
  rw [hsum_Z_eq, hsum_C_eq, hsum_C2_eq, hps_sum] at hs4
  have hbg0'' := mul_le_mul_of_nonneg_left hbg0' (by norm_num : (0 : ℝ) ≤ 3)
  have hbg1'' := mul_le_mul_of_nonneg_left hbg1' (by norm_num : (0 : ℝ) ≤ 3)
  have hbg2'' := mul_le_mul_of_nonneg_left hbg2' (by norm_num : (0 : ℝ) ≤ 3)
  have hcol_dist :
      ((3 * (w.g0 : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * C 0 ^ 2 + (3 * toR w.bg0 - toR b.mu) * C 0 +
       ((3 * (w.g1 : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * C 1 ^ 2 + (3 * toR w.bg1 - toR b.mu) * C 1) +
       ((3 * (w.g2 : ℝ) / 32 - (2 + (b.lamNum : ℝ)) / 4) * C 2 ^ 2 + (3 * toR w.bg2 - toR b.mu) * C 2)) +
      (3 * ((toR b.be0 - (w.g0 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 0) - 3 * (toR w.bg0 * C 0)) +
      (3 * ((toR b.be1 - (w.g1 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 1) - 3 * (toR w.bg1 * C 1)) +
      (3 * ((toR b.be2 - (w.g2 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 2) - 3 * (toR w.bg2 * C 2)) +
      (3 * toR b.al0 + toR b.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ))) * walshZ A 0 0 +
      (3 * toR b.al1 + toR b.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ))) * walshZ A 1 1 +
      (3 * toR b.al2 + toR b.mu + (gl32 : ℝ) / (32 * (SCALE : ℝ))) * walshZ A 2 2 =
      3 * (toR b.al0 * walshZ A 0 0 + toR b.al1 * walshZ A 1 1 + toR b.al2 * walshZ A 2 2) +
      3 * ((toR b.be0 - (w.g0 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 0 +
        (toR b.be1 - (w.g1 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 1 +
        (toR b.be2 - (w.g2 : ℝ) / 32 * Real.sqrt (2 * walshK A / 3)) * C 2) +
      3 * (((w.g0 : ℝ) / 32) * C 0 ^ 2 + ((w.g1 : ℝ) / 32) * C 1 ^ 2 + ((w.g2 : ℝ) / 32) * C 2 ^ 2) +
      (gl32 : ℝ) / (32 * (SCALE : ℝ)) * (walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2) -
      (2 + (b.lamNum : ℝ)) / 4 * (C 0 ^ 2 + C 1 ^ 2 + C 2 ^ 2) +
      toR b.mu * ((walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2) - (C 0 + C 1 + C 2)) := by ring
  rw [← hS_Z_eq, ← hS_C_eq, ← hDcol_eq, sub_self, mul_zero, add_zero] at hcol_dist
  linarith only [hposR', hbase, hrow, hqc0', hqc1', hqc2', hbg0'', hbg1'', hbg2'', hs4, hcol_dist]

end OuterSection3




/-!
## Section 4: Outer Tree Certificates (`Tier1Wit`, `JColWit`, `SkSplitWit`, `CertTree`, `TopTree`)
-/

section OuterSection4

lemma toR_nonneg_of_int {x : Int} (hx : 0 ≤ x) : 0 ≤ toR x :=
  div_nonneg (by exact_mod_cast hx) scale_pos_R.le

private lemma divFloor_mul_le {n d : Int} (hd : 0 < d) : divFloor n d * d ≤ n := by
  have h := divFloor_le hd (n := n)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact_mod_cast (le_div_iff₀ hdR).mp h

private lemma le_divCeil_mul {n d : Int} (hd : 0 < d) : n ≤ divCeil n d * d := by
  have h := le_divCeil hd (n := n)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact_mod_cast (div_le_iff₀ hdR).mp h

lemma toR_SCALE_eq_one : toR SCALE = 1 := by
  unfold toR; field_simp [scale_pos_R.ne']

lemma walshS_mem_Icc {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    0 ≤ walshS A ∧ walshS A ≤ 3 := by
  have hS := walshS_eq_trace_Z A
  have hnn : ∀ i, 0 ≤ walshZ A i i := walshZ_diag_nonneg A
  have hle : ∀ i, walshZ A i i ≤ 1 := walshZ_diag_le_one hA
  constructor <;> linarith [hnn 0, hnn 1, hnn 2, hle 0, hle 1, hle 2]

lemma uMax_le_one_add_sq {s : ℝ} (_hs0 : 0 ≤ s) : uMax s ≤ 1 + (1 - s) ^ 2 := by
  unfold uMax
  split_ifs with h1 h2
  · nlinarith [sq_nonneg s, show 0 ≤ 1 - s by linarith]
  · nlinarith
  · nlinarith [show 2 ≤ s by linarith]

def boxSane (B : Box4) (sLo sHi : Int) : Bool :=
  0 ≤ B.aLo && B.aLo ≤ B.aHi &&
  0 ≤ B.bLo && B.bLo ≤ B.bHi &&
  0 ≤ B.cLo && B.cLo ≤ B.cHi &&
  0 ≤ B.kLo && B.kLo ≤ B.kHi &&
  0 ≤ sLo && sLo ≤ sHi

def boxDLo (B : Box4) : Int :=
  mulLo B.aLo B.aLo + mulLo B.bLo B.bLo + mulLo B.cLo B.cLo

def boxDHi (B : Box4) : Int :=
  mulHi B.aHi B.aHi + mulHi B.bHi B.bHi + mulHi B.cHi B.cHi

def boxULo (B : Box4) (sLo : Int) : Int :=
  max (boxDLo B + B.kLo) (divFloor (sLo * sLo) (3 * SCALE))

def boxUHi (B : Box4) (sHi : Int) : Int :=
  min (boxDHi B + B.kHi) (uMaxHi sHi)

def boxInfeasValid (B : Box4) (sLo sHi : Int) : Bool :=
  B.aHi < B.aLo || B.bHi < B.bLo || B.cHi < B.cLo || B.kHi < B.kLo || sHi < sLo ||
  B.aHi < 0 || B.bHi < 0 || B.cHi < 0 || B.kHi < 0 || sHi < 0 ||
  B.aHi + B.bHi + B.cHi < sLo ||
  sHi < B.aLo + B.bLo + B.cLo ||
  (boxSane B sLo sHi &&
    (boxULo B sLo > boxUHi B sHi ||
      (let sm1 : Int := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
       SCALE * SCALE + sm1 * sm1 < SCALE * boxULo B sLo)))

def forAllCorners (P : Int → Int → Int → Bool) (B : Box4) : Bool :=
  P B.aLo B.bLo B.cLo && P B.aLo B.bLo B.cHi &&
  P B.aLo B.bHi B.cLo && P B.aLo B.bHi B.cHi &&
  P B.aHi B.bLo B.cLo && P B.aHi B.bLo B.cHi &&
  P B.aHi B.bHi B.cLo && P B.aHi B.bHi B.cHi

lemma forAllCorners_sound {P : Int → Int → Int → Bool} {B : Box4}
    (hc : forAllCorners P B = true) :
    (P B.aLo B.bLo B.cLo = true ∧ P B.aLo B.bLo B.cHi = true) ∧
    (P B.aLo B.bHi B.cLo = true ∧ P B.aLo B.bHi B.cHi = true) ∧
    (P B.aHi B.bLo B.cLo = true ∧ P B.aHi B.bLo B.cHi = true) ∧
    (P B.aHi B.bHi B.cLo = true ∧ P B.aHi B.bHi B.cHi = true) := by
  unfold forAllCorners at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩

lemma boxDLo_le {A : Matrix (Fin 4) (Fin 4) ℝ} {B : Box4} {sLo sHi : Int}
    (hsane : boxSane B sLo sHi = true) (hIn : realInBox A B) :
    toR (boxDLo B) ≤ walshD A := by
  unfold boxSane at hsane
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane
  rcases hsane with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, _⟩, hb0⟩, _⟩, hc0⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
  unfold boxDLo
  have h1 := mulLo_le (a := B.aLo) (b := B.aLo)
  have h2 := mulLo_le (a := B.bLo) (b := B.bLo)
  have h3 := mulLo_le (a := B.cLo) (b := B.cLo)
  rw [toR_add, toR_add, hD]
  have ha0R := toR_nonneg_of_int ha0
  have hb0R := toR_nonneg_of_int hb0
  have hc0R := toR_nonneg_of_int hc0
  have haL : toR B.aLo ≤ walshZ A 0 0 := hIn.1
  have hbL : toR B.bLo ≤ walshZ A 1 1 := hIn.2.2.1
  have hcL : toR B.cLo ≤ walshZ A 2 2 := hIn.2.2.2.2.1
  nlinarith

lemma le_boxDHi {A : Matrix (Fin 4) (Fin 4) ℝ} {B : Box4}
    (_hA : IsDoublyStochastic A) (hIn : realInBox A B) :
    walshD A ≤ toR (boxDHi B) := by
  have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
  unfold boxDHi
  have h1 := le_mulHi (a := B.aHi) (b := B.aHi)
  have h2 := le_mulHi (a := B.bHi) (b := B.bHi)
  have h3 := le_mulHi (a := B.cHi) (b := B.cHi)
  rw [toR_add, toR_add, hD]
  have hnn0 := walshZ_diag_nonneg A 0
  have hnn1 := walshZ_diag_nonneg A 1
  have hnn2 := walshZ_diag_nonneg A 2
  nlinarith [hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1]

lemma boxULo_le {A : Matrix (Fin 4) (Fin 4) ℝ} {B : Box4} {sLo sHi : Int}
    (hsane : boxSane B sLo sHi = true) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) :
    toR (boxULo B sLo) ≤ walshU A := by
  have hsLo0 : 0 ≤ sLo := by
    unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane
    exact hsane.1.2
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hUDK := walshU_eq_D_add_K A
  have hD := boxDLo_le hsane hIn
  have h1 : toR (boxDLo B + B.kLo) ≤ walshU A := by
    rw [toR_add, hUDK]; linarith [hIn.2.2.2.2.2.2.1]
  have h2 : toR (divFloor (sLo * sLo) (3 * SCALE)) ≤ walshU A := by
    have hs_sq : toR sLo ^ 2 ≤ walshS A ^ 2 := by
      have := toR_nonneg_of_int hsLo0
      nlinarith
    have hSD : walshS A ^ 2 ≤ 3 * walshD A := by
      have hSe := walshS_eq_trace_Z A
      have hDe : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
      rw [hSe, hDe]
      nlinarith [sq_nonneg (walshZ A 0 0 - walshZ A 1 1),
        sq_nonneg (walshZ A 0 0 - walshZ A 2 2), sq_nonneg (walshZ A 1 1 - walshZ A 2 2)]
    have hDK : walshD A ≤ walshU A := by linarith [hUDK, walshK_nonneg A]
    have hfl : ((divFloor (sLo * sLo) (3 * SCALE) : Int) : ℝ) ≤ (sLo : ℝ) ^ 2 / (3 * (SCALE : ℝ)) := by
      have hp : (0 : Int) < 3 * SCALE := by have := scale_pos_int; omega
      have h0 := divFloor_le hp (n := sLo * sLo)
      push_cast at h0
      refine h0.trans_eq ?_; ring
    have hle : toR (divFloor (sLo * sLo) (3 * SCALE)) ≤ toR sLo ^ 2 / 3 := by
      unfold toR
      have hdiv := div_le_div_of_nonneg_right hfl hS.le
      refine hdiv.trans_eq ?_
      field_simp [hS.ne']
    linarith
  unfold boxULo
  rcases max_cases (boxDLo B + B.kLo) (divFloor (sLo * sLo) (3 * SCALE)) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]; exact h1
  · rw [hm]; exact h2

lemma le_boxUHi {A : Matrix (Fin 4) (Fin 4) ℝ} {B : Box4} {sHi : Int}
    (hA : IsDoublyStochastic A) (hIn : realInBox A B) (hs1 : walshS A ≤ toR sHi) :
    walshU A ≤ toR (boxUHi B sHi) := by
  have h1 : walshU A ≤ toR (boxDHi B + B.kHi) := by
    rw [toR_add, walshU_eq_D_add_K A]
    linarith [le_boxDHi hA hIn, hIn.2.2.2.2.2.2.2]
  have h2 : walshU A ≤ toR (uMaxHi sHi) :=
    (walshU_le_uMax hA).trans (uMax_le_uMaxHi (walshS_mem_Icc hA).1 hs1)
  unfold boxUHi
  rcases min_cases (boxDHi B + B.kHi) (uMaxHi sHi) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
  · exact h1
  · exact h2

lemma boxInfeasValid_absurd {B : Box4} {sLo sHi : Int}
    (hv : boxInfeasValid B sLo sHi = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) : False := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hSe := walshS_eq_trace_Z A
  have hto : ∀ {x y : Int}, toR x ≤ toR y → x ≤ y := fun {x y} h => by
    unfold toR at h; exact_mod_cast (div_le_div_iff_of_pos_right hS).mp h
  have haLH : B.aLo ≤ B.aHi := hto (hIn.1.trans hIn.2.1)
  have hbLH : B.bLo ≤ B.bHi := hto (hIn.2.2.1.trans hIn.2.2.2.1)
  have hcLH : B.cLo ≤ B.cHi := hto (hIn.2.2.2.2.1.trans hIn.2.2.2.2.2.1)
  have hkLH : B.kLo ≤ B.kHi := hto (hIn.2.2.2.2.2.2.1.trans hIn.2.2.2.2.2.2.2)
  have hsLH : sLo ≤ sHi := hto (hs0.trans hs1)
  have hnn : ∀ {x : Int}, (0 : ℝ) ≤ toR x → 0 ≤ x := fun {x} h => by
    unfold toR at h
    have hxR : (0 : ℝ) ≤ (x : ℝ) := (div_nonneg_iff.mp h).resolve_right (fun hc => by linarith [hc.2]) |>.1
    exact_mod_cast hxR
  have haH0 : 0 ≤ B.aHi := hnn ((walshZ_diag_nonneg A 0).trans hIn.2.1)
  have hbH0 : 0 ≤ B.bHi := hnn ((walshZ_diag_nonneg A 1).trans hIn.2.2.2.1)
  have hcH0 : 0 ≤ B.cHi := hnn ((walshZ_diag_nonneg A 2).trans hIn.2.2.2.2.2.1)
  have hkH0 : 0 ≤ B.kHi := hnn ((walshK_nonneg A).trans hIn.2.2.2.2.2.2.2)
  have hsH0 : 0 ≤ sHi := hnn ((walshS_mem_Icc hA).1.trans hs1)
  unfold boxInfeasValid at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | ⟨hsane, h⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have : toR (B.aHi + B.bHi + B.cHi) < toR sLo := by
      unfold toR; exact (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
    rw [toR_add, toR_add] at this
    linarith [hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1, hs0, hSe]
  · have : toR sHi < toR (B.aLo + B.bLo + B.cLo) := by
      unfold toR; exact (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
    rw [toR_add, toR_add] at this
    linarith [hIn.1, hIn.2.2.1, hIn.2.2.2.2.1, hs1, hSe]
  · rcases h with h | h
    · have h1 := boxULo_le hsane hIn hs0
      have h2 := le_boxUHi hA hIn hs1
      have : toR (boxUHi B sHi) < toR (boxULo B sLo) := by
        unfold toR; exact (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
      linarith
    · set sm1 : Int := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
      have hna : ∀ z : Int, ((Int.natAbs z : Int) : ℝ) = |(z : ℝ)| := fun z => by
        rcases Int.natAbs_eq z with hz | hz
        · have hzR : (z : ℝ) = ((Int.natAbs z : Int) : ℝ) := by exact_mod_cast hz
          rw [hzR, abs_of_nonneg (by positivity)]
        · have hzR : (z : ℝ) = -((Int.natAbs z : Int) : ℝ) := by exact_mod_cast hz
          rw [hzR, abs_neg, abs_of_nonneg (by positivity)]
      have hsm1 : |walshS A - 1| ≤ toR sm1 := by
        have h1 : toR sLo - 1 ≤ walshS A - 1 := by linarith
        have h2 : walshS A - 1 ≤ toR sHi - 1 := by linarith
        have ha : |walshS A - 1| ≤ max |toR sLo - 1| |toR sHi - 1| := by
          rcases abs_cases (walshS A - 1) with ⟨hp, _⟩ | ⟨hn, _⟩ <;>
            [exact (le_trans (by linarith) (le_abs_self _)).trans (le_max_right _ _);
             exact (le_trans (by linarith) (neg_le_abs _)).trans (le_max_left _ _)]
        have hL : |toR sLo - 1| = ((Int.natAbs (sLo - SCALE) : Int) : ℝ) / (SCALE : ℝ) := by
          have : toR sLo - 1 = ((sLo - SCALE : Int) : ℝ) / (SCALE : ℝ) := by
            unfold toR; push_cast; field_simp [hS.ne']
          rw [this, abs_div, abs_of_pos hS, hna]
        have hR : |toR sHi - 1| = ((Int.natAbs (sHi - SCALE) : Int) : ℝ) / (SCALE : ℝ) := by
          have : toR sHi - 1 = ((sHi - SCALE : Int) : ℝ) / (SCALE : ℝ) := by
            unfold toR; push_cast; field_simp [hS.ne']
          rw [this, abs_div, abs_of_pos hS, hna]
        have hmax : max |toR sLo - 1| |toR sHi - 1| ≤ toR sm1 := by
          rw [hL, hR]; unfold toR sm1
          have hlR : ((Int.natAbs (sLo - SCALE) : Int) : ℝ) / (SCALE : ℝ) ≤
              ((max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int) : Int) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (le_max_left (Int.natAbs (sLo - SCALE) : Int)
              (Int.natAbs (sHi - SCALE) : Int))) hS.le
          have hrR : ((Int.natAbs (sHi - SCALE) : Int) : ℝ) / (SCALE : ℝ) ≤
              ((max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int) : Int) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (le_max_right (Int.natAbs (sLo - SCALE) : Int)
              (Int.natAbs (sHi - SCALE) : Int))) hS.le
          exact max_le hlR hrR
        linarith
      have hsm1_sq : (1 - walshS A) ^ 2 ≤ toR sm1 ^ 2 := by
        have : (1 - walshS A) ^ 2 = |walshS A - 1| ^ 2 := by rw [sq_abs]; ring
        rw [this]
        exact sq_le_sq' (by linarith [abs_nonneg (walshS A - 1), hsm1]) hsm1
      have hu_bd : walshU A ≤ 1 + (1 - walshS A) ^ 2 :=
        (walshU_le_uMax hA).trans (uMax_le_one_add_sq (walshS_mem_Icc hA).1)
      have hu_lo := boxULo_le hsane hIn hs0
      have hlt : ((SCALE * SCALE + sm1 * sm1 : Int) : ℝ) < ((SCALE * boxULo B sLo : Int) : ℝ) := by
        exact_mod_cast h
      push_cast at hlt
      have hlt' : 1 + toR sm1 ^ 2 < toR (boxULo B sLo) := by
        have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS 2
        have hdiv := div_lt_div_of_pos_right hlt hS2
        have h1 : 1 + toR sm1 ^ 2 = ((SCALE : ℝ) * (SCALE : ℝ) + (sm1 : ℝ) * (sm1 : ℝ)) / (SCALE : ℝ) ^ 2 := by
          unfold toR; field_simp [hS.ne']
        have h2 : toR (boxULo B sLo) = ((SCALE : ℝ) * (boxULo B sLo : ℝ)) / (SCALE : ℝ) ^ 2 := by
          unfold toR; field_simp [hS.ne']
        linarith
      linarith

inductive G2pWit where
  | zero
  | gq (spEx : Int) (g : GQuadWit)
  deriving Repr, DecidableEq

def g2pValid (sLo sHi kLo kHi : Int) (_fromCol : Bool) : G2pWit → Int → Bool
  | .zero, v => decide (v ≤ 0)
  | .gq spEx g, v => decide (v ≤ spEx) && decide (0 ≤ sLo) && decide (0 ≤ kLo) &&
      spExtraValid sLo sHi kLo kHi 0 spEx g

lemma g2pValid_sound {sLo sHi kLo kHi v : Int} {w : G2pWit} {fromCol : Bool}
    (hv : g2pValid sLo sHi kLo kHi fromCol w v = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hk0 : toR kLo ≤ if fromCol then walshK Aᵀ else walshK A)
    (hk1 : (if fromCol then walshK Aᵀ else walshK A) ≤ toR kHi) :
    toR v ≤ 1 / 2 * (if fromCol then ∑ j : Fin 4, g3 (∑ i : Fin 4, Aᵀ j i ^ 2)
      else ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2)) := by
  cases w with
  | zero =>
      unfold g2pValid at hv; simp only [decide_eq_true_eq] at hv
      have hvR : toR v ≤ 0 := (toR_mono hv).trans (by simp [toR])
      have hnn : 0 ≤ (if fromCol then ∑ j : Fin 4, g3 (∑ i : Fin 4, Aᵀ j i ^ 2)
          else ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2)) := by
        cases fromCol <;> [exact sum_g3_row_nonneg hA; exact sum_g3_row_nonneg (isDoublyStochastic_transpose hA)]
      linarith
  | gq spEx g =>
      unfold g2pValid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hsp := spExtraValid_sound hv.2 hA fromCol hs0 hs1 hk0 hk1
      simp only [Int.cast_zero, zero_div, zero_mul, zero_add] at hsp
      exact (toR_mono hv.1.1.1).trans hsp

inductive SPartWit where
  | sp1 (perY2Hi cub1Lo : Int)
  | b1 (fromCol : Bool)
  | b2 (fromCol : Bool)
  | b3
  | m3 (fromCol : Bool) (spEx : Int) (g2p : G2pWit)
  deriving Repr, DecidableEq

def sPartValid (B : Box4) (sLo sHi kColLo kColHi sp : Int) : SPartWit → Bool
  | .sp1 perY2Hi cub1Lo =>
      let abcHi := mulHi (mulHi B.aHi B.bHi) B.cHi
      let e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
      0 ≤ perY2Hi && cub1Lo ≤ 0 && perY2Hi * SCALE ≤ 16 * cub1Lo * cub1Lo &&
      (4 * abcHi ≤ 3 * perY2Hi || (0 < e2Lo && abcHi * (2 * e2Lo + B.kHi) ≤ 2 * e2Lo * perY2Hi)) &&
      sp ≤ divFloor sLo 8 + divFloor (mulLo sLo sLo) 8 + 3 * cub1Lo
  | .b1 fromCol =>
      let kh := if fromCol then kColHi else B.kHi
      sp ≤ divFloor sLo 12 - divCeil kh 4
  | .b2 fromCol =>
      let kh := if fromCol then kColHi else B.kHi
      sp ≤ divFloor (sLo * sLo + 4 * sLo * SCALE - SCALE * SCALE) (16 * SCALE) - divCeil kh 8
  | .b3 =>
      sp ≤ divFloor (sLo * sLo + 4 * sLo * SCALE - 3 * SCALE * SCALE) (8 * SCALE)
  | .m3 fromCol spEx g2p =>
      let kl := if fromCol then kColLo else B.kLo
      let kh := if fromCol then kColHi else B.kHi
      g2pValid sLo sHi kl kh fromCol g2p spEx &&
      sp ≤ divFloor (mulLo sLo sLo) 4 + divFloor kl 4 + spEx

lemma perm_abs_le_of_sp1 {B : Box4} {perY2Hi cub1Lo : Int}
    (hsane : boxSane B 0 0 = true)
    (_hp0 : 0 ≤ perY2Hi) (hc0 : cub1Lo ≤ 0)
    (hsq : perY2Hi * SCALE ≤ 16 * cub1Lo * cub1Lo)
    (hbd : 4 * mulHi (mulHi B.aHi B.bHi) B.cHi ≤ 3 * perY2Hi ∨
      (0 < mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo ∧
       mulHi (mulHi B.aHi B.bHi) B.cHi * (2 * (mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo) + B.kHi) ≤
         2 * (mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo) * perY2Hi))
    {A : Matrix (Fin 4) (Fin 4) ℝ} (_hA : IsDoublyStochastic A) (hIn : realInBox A B) :
    3 * toR cub1Lo ≤ 3 / 4 * (walshY A).permanent := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  unfold boxSane at hsane
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane
  rcases hsane with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, _⟩, hb0⟩, _⟩, hc0'⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  set abcHi := mulHi (mulHi B.aHi B.bHi) B.cHi
  set e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
  have habc_bd : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 ≤ toR abcHi := by
    have hza := walshZ_diag_nonneg A 0
    have hzb := walshZ_diag_nonneg A 1
    have hzc := walshZ_diag_nonneg A 2
    have h12 : walshZ A 0 0 * walshZ A 1 1 ≤ toR (mulHi B.aHi B.bHi) :=
      (mul_le_mul hIn.2.1 hIn.2.2.2.1 hzb (hza.trans hIn.2.1)).trans le_mulHi
    have h123 : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 ≤ toR (mulHi B.aHi B.bHi) * toR B.cHi :=
      mul_le_mul h12 hIn.2.2.2.2.2.1 hzc (mul_nonneg hza hzb |>.trans h12)
    exact h123.trans le_mulHi
  have hper2 : (walshY A).permanent ^ 2 ≤ toR perY2Hi := by
    rcases hbd with h43 | ⟨he2pos, hkp⟩
    · have h43R : 4 * toR abcHi ≤ 3 * toR perY2Hi := by
        unfold toR; have h1 : ((4 * abcHi : Int) : ℝ) ≤ ((3 * perY2Hi : Int) : ℝ) := by exact_mod_cast h43
        push_cast at h1; rw [← mul_div_assoc, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hS.le
      have hpm : 3 * (walshY A).permanent ^ 2 ≤ 4 * walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 :=
        perm_sq_le_four_thirds (walshY A)
      have hza := walshZ_diag_nonneg A 0
      have hzb := walshZ_diag_nonneg A 1
      have hzc := walshZ_diag_nonneg A 2
      have hpm2 : 3 * (walshY A).permanent ^ 2 ≤ 4 * toR abcHi := by nlinarith [habc_bd]
      linarith
    · set E2 := walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2
      have haR := toR_nonneg_of_int ha0
      have hbR := toR_nonneg_of_int hb0
      have hcR := toR_nonneg_of_int hc0'
      have he2_lo : toR e2Lo ≤ E2 := by
        dsimp only [e2Lo]; rw [toR_add, toR_add]
        have hl1 := mulLo_le (a := B.aLo) (b := B.bLo)
        have hl2 := mulLo_le (a := B.aLo) (b := B.cLo)
        have hl3 := mulLo_le (a := B.bLo) (b := B.cLo)
        have haL : toR B.aLo ≤ walshZ A 0 0 := hIn.1
        have hbL : toR B.bLo ≤ walshZ A 1 1 := hIn.2.2.1
        have hcL : toR B.cLo ≤ walshZ A 2 2 := hIn.2.2.2.2.1
        nlinarith
      have he2posR : 0 < toR e2Lo := div_pos (by exact_mod_cast he2pos) hS
      have hE2pos : 0 < E2 := lt_of_lt_of_le he2posR he2_lo
      have hQnn : 0 ≤ Qcol (walshY A) := by unfold Qcol; positivity
      have he2m := e2_mul_perm_sq_le A
      dsimp only at he2m
      have he2m' : E2 * (walshY A).permanent ^ 2 ≤
          toR abcHi * (E2 + toR B.kHi / 2) := by
        have h30 : 0 ≤ walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 :=
          mul_nonneg (mul_nonneg (walshZ_diag_nonneg A 0) (walshZ_diag_nonneg A 1)) (walshZ_diag_nonneg A 2)
        have hKnn : 0 ≤ E2 + walshK A / 2 := by linarith [hE2pos, walshK_nonneg A]
        have h1 : E2 * (walshY A).permanent ^ 2 ≤
            walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 * (E2 + walshK A / 2) := by
          nlinarith [he2m, h30, hQnn]
        have h2 : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 * (E2 + walshK A / 2) ≤
            toR abcHi * (E2 + toR B.kHi / 2) :=
          mul_le_mul habc_bd (by linarith [hIn.2.2.2.2.2.2.2]) hKnn (h30.trans habc_bd)
        exact h1.trans h2
      have hkpR : toR abcHi * (2 * toR e2Lo + toR B.kHi) ≤ 2 * toR e2Lo * toR perY2Hi := by
        have h' : ((abcHi * (2 * e2Lo + B.kHi) : Int) : ℝ) ≤ ((2 * e2Lo * perY2Hi : Int) : ℝ) := by
          exact_mod_cast hkp
        push_cast at h'
        have hdiv := div_le_div_of_nonneg_right h' (pow_pos hS 2).le
        unfold toR
        nlinarith [show ((abcHi : ℝ) * (2 * (e2Lo : ℝ) + (B.kHi : ℝ))) / (SCALE : ℝ) ^ 2 =
            ((abcHi : ℝ) / (SCALE : ℝ)) * (2 * ((e2Lo : ℝ) / (SCALE : ℝ)) + (B.kHi : ℝ) / (SCALE : ℝ)) by ring,
          show (2 * (e2Lo : ℝ) * (perY2Hi : ℝ)) / (SCALE : ℝ) ^ 2 =
            2 * ((e2Lo : ℝ) / (SCALE : ℝ)) * ((perY2Hi : ℝ) / (SCALE : ℝ)) by ring]
      have habc_nn : 0 ≤ toR abcHi := (mul_nonneg (mul_nonneg (walshZ_diag_nonneg A 0)
        (walshZ_diag_nonneg A 1)) (walshZ_diag_nonneg A 2)).trans habc_bd
      have hK_nn : 0 ≤ toR B.kHi := (walshK_nonneg A).trans hIn.2.2.2.2.2.2.2
      have hbound : 2 * toR e2Lo * E2 * (walshY A).permanent ^ 2 ≤
          2 * toR e2Lo * E2 * toR perY2Hi := by
        nlinarith [mul_le_mul_of_nonneg_left he2m' (by linarith : 0 ≤ 2 * toR e2Lo),
          mul_le_mul_of_nonneg_left hkpR hE2pos.le,
          mul_nonneg (mul_nonneg habc_nn hK_nn) (by linarith : 0 ≤ E2 - toR e2Lo)]
      by_contra hgt
      push Not at hgt
      have : 0 < 2 * toR e2Lo * E2 := by positivity
      nlinarith
  have hcub_sq : toR perY2Hi ≤ (4 * (-toR cub1Lo)) ^ 2 := by
    have h' : ((perY2Hi * SCALE : Int) : ℝ) ≤ ((16 * cub1Lo * cub1Lo : Int) : ℝ) := by exact_mod_cast hsq
    push_cast at h'
    have hdiv := div_le_div_of_nonneg_right h' (pow_pos hS 2).le
    unfold toR
    nlinarith [show ((perY2Hi : ℝ) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 = (perY2Hi : ℝ) / (SCALE : ℝ) by
        field_simp [hS.ne'],
      show (16 * (cub1Lo : ℝ) * (cub1Lo : ℝ)) / (SCALE : ℝ) ^ 2 = (4 * -((cub1Lo : ℝ) / (SCALE : ℝ))) ^ 2 by ring]
  have hper_le : |(walshY A).permanent| ≤ 4 * (-toR cub1Lo) := by
    have hnn : 0 ≤ 4 * (-toR cub1Lo) := by
      have : toR cub1Lo ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc0) hS.le
      linarith
    have hsq2 : (walshY A).permanent ^ 2 ≤ (4 * (-toR cub1Lo)) ^ 2 := hper2.trans hcub_sq
    rw [← sq_abs] at hsq2
    nlinarith [abs_nonneg (walshY A).permanent]
  linarith [neg_abs_le (walshY A).permanent]

lemma sPartValid_sound {B : Box4} {sLo sHi kColLo kColHi sp : Int} {w : SPartWit}
    (hsane : boxSane B sLo sHi = true) (hv : sPartValid B sLo sHi kColLo kColHi sp w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hkCol0 : toR kColLo ≤ walshK Aᵀ) (hkCol1 : walshK Aᵀ ≤ toR kColHi) :
    toR sp ≤ sPartRow A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hsLo0 : 0 ≤ sLo := by
    unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane; exact hsane.1.2
  have hsLoR : 0 ≤ toR sLo := toR_nonneg_of_int hsLo0
  cases w with
  | sp1 perY2Hi cub1Lo =>
      unfold sPartValid at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨hp0, hc0⟩, hsq⟩, hbd⟩, hsp⟩
      have hsane0 : boxSane B 0 0 = true := by
        unfold boxSane at hsane ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane ⊢
        exact ⟨⟨hsane.1.1, le_rfl⟩, le_rfl⟩
      have hperm := perm_abs_le_of_sp1 hsane0 hp0 hc0 hsq hbd hA hIn
      have hs2_lo : toR (mulLo sLo sLo) ≤ walshS A ^ 2 := by
        have := mulLo_le (a := sLo) (b := sLo)
        nlinarith [hs0, hsLoR]
      have hs8 : toR (divFloor sLo 8) ≤ walshS A / 8 := by
        have := divFloor_mul_le (by norm_num : (0 : Int) < 8) (n := sLo)
        have h1 : ((divFloor sLo 8 * 8 : Int) : ℝ) ≤ (sLo : ℝ) := by exact_mod_cast this
        push_cast at h1
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * (SCALE : ℝ))
        have h2' : toR (divFloor sLo 8) ≤ toR sLo / 8 := by
          unfold toR
          linarith [show ((divFloor sLo 8 : ℝ) * 8) / (8 * (SCALE : ℝ)) = (divFloor sLo 8 : ℝ) / (SCALE : ℝ) by
              field_simp [hS.ne'],
            show (sLo : ℝ) / (8 * (SCALE : ℝ)) = ((sLo : ℝ) / (SCALE : ℝ)) / 8 by ring]
        linarith
      have hs28 : toR (divFloor (mulLo sLo sLo) 8) ≤ walshS A ^ 2 / 8 := by
        have := divFloor_mul_le (by norm_num : (0 : Int) < 8) (n := mulLo sLo sLo)
        have h1 : ((divFloor (mulLo sLo sLo) 8 * 8 : Int) : ℝ) ≤ (mulLo sLo sLo : ℝ) := by exact_mod_cast this
        push_cast at h1
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * (SCALE : ℝ))
        have h2' : toR (divFloor (mulLo sLo sLo) 8) ≤ toR (mulLo sLo sLo) / 8 := by
          unfold toR
          linarith [show ((divFloor (mulLo sLo sLo) 8 : ℝ) * 8) / (8 * (SCALE : ℝ)) =
              (divFloor (mulLo sLo sLo) 8 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
            show (mulLo sLo sLo : ℝ) / (8 * (SCALE : ℝ)) = ((mulLo sLo sLo : ℝ) / (SCALE : ℝ)) / 8 by ring]
        linarith
      have hspR : toR sp ≤ toR (divFloor sLo 8) + toR (divFloor (mulLo sLo sLo) 8) + 3 * toR cub1Lo := by
        have h' := toR_mono hsp
        rw [toR_add, toR_add] at h'
        have h3 : toR (3 * cub1Lo) = 3 * toR cub1Lo := by unfold toR; push_cast; ring
        linarith
      linarith [sPartRow_eq_sp1 hA, hperm, hs8, hs28, hspR]
  | b1 fromCol =>
      unfold sPartValid at hv; simp only [decide_eq_true_eq] at hv
      set kh := if fromCol then kColHi else B.kHi
      have hkh : (if fromCol then walshK Aᵀ else walshK A) ≤ toR kh := by
        cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true, kh] <;> [exact hIn.2.2.2.2.2.2.2; exact hkCol1]
      have hspR := (toR_mono hv).trans_eq (toR_sub _ _)
      have hs12 : toR (divFloor sLo 12) ≤ walshS A / 12 := by
        have h1 : ((divFloor sLo 12 * 12 : Int) : ℝ) ≤ (sLo : ℝ) := by
          exact_mod_cast divFloor_mul_le (by norm_num : (0 : Int) < 12) (n := sLo)
        push_cast at h1; unfold toR at hs0 ⊢
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 12 * (SCALE : ℝ))
        linarith [show ((divFloor sLo 12 : ℝ) * 12) / (12 * (SCALE : ℝ)) =
            (divFloor sLo 12 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
          show (sLo : ℝ) / (12 * (SCALE : ℝ)) = ((sLo : ℝ) / (SCALE : ℝ)) / 12 by ring]
      have hk4 : (if fromCol then walshK Aᵀ else walshK A) / 4 ≤ toR (divCeil kh 4) := by
        have h1 : (kh : ℝ) ≤ ((divCeil kh 4 * 4 : Int) : ℝ) := by
          exact_mod_cast le_divCeil_mul (by norm_num : (0 : Int) < 4) (n := kh)
        push_cast at h1; unfold toR at hkh ⊢
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (SCALE : ℝ))
        linarith [show ((divCeil kh 4 : ℝ) * 4) / (4 * (SCALE : ℝ)) =
            (divCeil kh 4 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
          show (kh : ℝ) / (4 * (SCALE : ℝ)) = ((kh : ℝ) / (SCALE : ℝ)) / 4 by ring]
      have hbm : (if fromCol then walshS A / 12 - walshK Aᵀ / 4 else walshS A / 12 - walshK A / 4) ≤ sPartRow A := by
        cases fromCol
        · simp only [↓reduceIte, Bool.false_eq_true]; exact sPartRow_ge_b1 hA
        · simp only [↓reduceIte]
          have ht := sPartRow_ge_b1 (isDoublyStochastic_transpose hA)
          have hsp_tr : sPartRow Aᵀ = sPartRow A := by
            unfold sPartRow; rw [bernA2_transpose hA, walshU_transpose, walshY_transpose, Qmat_transpose]
          rw [walshS_transpose, hsp_tr] at ht; exact ht
      cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true] at hk4 hbm <;> linarith
  | b2 fromCol =>
      unfold sPartValid at hv; simp only [decide_eq_true_eq] at hv
      set kh := if fromCol then kColHi else B.kHi
      have hkh : (if fromCol then walshK Aᵀ else walshK A) ≤ toR kh := by
        cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true, kh] <;> [exact hIn.2.2.2.2.2.2.2; exact hkCol1]
      have hspR := (toR_mono hv).trans_eq (toR_sub _ _)
      have hs_mono : (toR sLo ^ 2 + 4 * toR sLo - 1) / 16 ≤ (walshS A ^ 2 + 4 * walshS A - 1) / 16 := by
        nlinarith [hs0, hsLoR]
      have hfl : toR (divFloor (sLo * sLo + 4 * sLo * SCALE - SCALE * SCALE) (16 * SCALE)) ≤
          (toR sLo ^ 2 + 4 * toR sLo - 1) / 16 := by
        have h1 : ((divFloor (sLo * sLo + 4 * sLo * SCALE - SCALE * SCALE) (16 * SCALE) * (16 * SCALE) : Int) : ℝ) ≤
            ((sLo * sLo + 4 * sLo * SCALE - SCALE * SCALE : Int) : ℝ) := by
          exact_mod_cast divFloor_mul_le (by have := scale_pos_int; omega : 0 < 16 * SCALE)
        push_cast at h1; unfold toR
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 16 * (SCALE : ℝ) ^ 2)
        refine (h2.trans_eq' ?_).trans (le_of_eq (by
          have : ((sLo : ℝ) * (sLo : ℝ) + 4 * (sLo : ℝ) * (SCALE : ℝ) - (SCALE : ℝ) * (SCALE : ℝ)) /
              (16 * (SCALE : ℝ) ^ 2) = (((sLo : ℝ) / (SCALE : ℝ)) ^ 2 + 4 * ((sLo : ℝ) / (SCALE : ℝ)) - 1) / 16 := by
            field_simp [hS.ne']
          exact this))
        field_simp [hS.ne']
      have hk8 : (if fromCol then walshK Aᵀ else walshK A) / 8 ≤ toR (divCeil kh 8) := by
        have h1 : (kh : ℝ) ≤ ((divCeil kh 8 * 8 : Int) : ℝ) := by
          exact_mod_cast le_divCeil_mul (by norm_num : (0 : Int) < 8) (n := kh)
        push_cast at h1; unfold toR at hkh ⊢
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * (SCALE : ℝ))
        linarith [show ((divCeil kh 8 : ℝ) * 8) / (8 * (SCALE : ℝ)) =
            (divCeil kh 8 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
          show (kh : ℝ) / (8 * (SCALE : ℝ)) = ((kh : ℝ) / (SCALE : ℝ)) / 8 by ring]
      have hbm : (if fromCol then (walshS A ^ 2 + 4 * walshS A - 1) / 16 - walshK Aᵀ / 8
          else (walshS A ^ 2 + 4 * walshS A - 1) / 16 - walshK A / 8) ≤ sPartRow A := by
        cases fromCol
        · simp only [↓reduceIte, Bool.false_eq_true]; exact sPartRow_ge_b2 hA
        · simp only [↓reduceIte]
          have ht := sPartRow_ge_b2 (isDoublyStochastic_transpose hA)
          have hsp_tr : sPartRow Aᵀ = sPartRow A := by
            unfold sPartRow; rw [bernA2_transpose hA, walshU_transpose, walshY_transpose, Qmat_transpose]
          rw [walshS_transpose, hsp_tr] at ht; exact ht
      cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true] at hk8 hbm <;> linarith
  | b3 =>
      unfold sPartValid at hv; simp only [decide_eq_true_eq] at hv
      have hspR := toR_mono hv
      have hs_mono : (toR sLo ^ 2 + 4 * toR sLo - 3) / 8 ≤ (walshS A ^ 2 + 4 * walshS A - 3) / 8 := by
        nlinarith [hs0, hsLoR]
      have hfl : toR (divFloor (sLo * sLo + 4 * sLo * SCALE - 3 * SCALE * SCALE) (8 * SCALE)) ≤
          (toR sLo ^ 2 + 4 * toR sLo - 3) / 8 := by
        have h1 : ((divFloor (sLo * sLo + 4 * sLo * SCALE - 3 * SCALE * SCALE) (8 * SCALE) * (8 * SCALE) : Int) : ℝ) ≤
            ((sLo * sLo + 4 * sLo * SCALE - 3 * SCALE * SCALE : Int) : ℝ) := by
          exact_mod_cast divFloor_mul_le (by have := scale_pos_int; omega : 0 < 8 * SCALE)
        push_cast at h1; unfold toR
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * (SCALE : ℝ) ^ 2)
        refine (h2.trans_eq' ?_).trans (le_of_eq (by
          have : ((sLo : ℝ) * (sLo : ℝ) + 4 * (sLo : ℝ) * (SCALE : ℝ) - 3 * (SCALE : ℝ) * (SCALE : ℝ)) /
              (8 * (SCALE : ℝ) ^ 2) = (((sLo : ℝ) / (SCALE : ℝ)) ^ 2 + 4 * ((sLo : ℝ) / (SCALE : ℝ)) - 3) / 8 := by
            field_simp [hS.ne']
          exact this))
        field_simp [hS.ne']
      linarith [sPartRow_ge_b3 hA]
  | m3 fromCol spEx g2p =>
      unfold sPartValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      set kl := if fromCol then kColLo else B.kLo
      set kh := if fromCol then kColHi else B.kHi
      have hkl : toR kl ≤ (if fromCol then walshK Aᵀ else walshK A) := by
        cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true, kl] <;> [exact hIn.2.2.2.2.2.2.1; exact hkCol0]
      have hkh : (if fromCol then walshK Aᵀ else walshK A) ≤ toR kh := by
        cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true, kh] <;> [exact hIn.2.2.2.2.2.2.2; exact hkCol1]
      have hg2p := g2pValid_sound hv.1 hA hs0 hs1 hkl hkh
      have hspR := toR_mono hv.2
      rw [toR_add, toR_add] at hspR
      have hs24 : toR (divFloor (mulLo sLo sLo) 4) ≤ walshS A ^ 2 / 4 := by
        have hs2_lo : toR (mulLo sLo sLo) ≤ walshS A ^ 2 := by
          have := mulLo_le (a := sLo) (b := sLo); nlinarith [hs0, hsLoR]
        have h1 : ((divFloor (mulLo sLo sLo) 4 * 4 : Int) : ℝ) ≤ (mulLo sLo sLo : ℝ) := by
          exact_mod_cast divFloor_mul_le (by norm_num : (0 : Int) < 4)
        push_cast at h1; unfold toR at hs2_lo ⊢
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (SCALE : ℝ))
        nlinarith [show ((divFloor (mulLo sLo sLo) 4 : ℝ) * 4) / (4 * (SCALE : ℝ)) =
            (divFloor (mulLo sLo sLo) 4 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
          show (mulLo sLo sLo : ℝ) / (4 * (SCALE : ℝ)) = ((mulLo sLo sLo : ℝ) / (SCALE : ℝ)) / 4 by ring]
      have hk4 : toR (divFloor kl 4) ≤ (if fromCol then walshK Aᵀ else walshK A) / 4 := by
        have h1 : ((divFloor kl 4 * 4 : Int) : ℝ) ≤ (kl : ℝ) := by
          exact_mod_cast divFloor_mul_le (by norm_num : (0 : Int) < 4)
        push_cast at h1; unfold toR at hkl ⊢
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (SCALE : ℝ))
        linarith [show ((divFloor kl 4 : ℝ) * 4) / (4 * (SCALE : ℝ)) =
            (divFloor kl 4 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
          show (kl : ℝ) / (4 * (SCALE : ℝ)) = ((kl : ℝ) / (SCALE : ℝ)) / 4 by ring]
      have hm : (if fromCol then walshS A ^ 2 / 4 + walshK Aᵀ / 4 +
            1 / 2 * ∑ j : Fin 4, g3 (∑ i : Fin 4, Aᵀ j i ^ 2)
          else walshS A ^ 2 / 4 + walshK A / 4 +
            1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2)) ≤ sPartRow A := by
        cases fromCol
        · simp only [↓reduceIte, Bool.false_eq_true]; exact sPartRow_ge_m3 hA
        · simp only [↓reduceIte]; exact sPartRow_ge_m3_col hA
      cases fromCol <;> simp only [↓reduceIte, Bool.false_eq_true] at hk4 hg2p hm <;> linarith

structure ColBoundWit where
  cMin : Int
  cMax : Int
  radW : Int
  useDisc : Bool
  discFromU : Bool
  maxSp : Int
  sqrtDiscC : Int
  deriving Repr, DecidableEq

def maxSpValid (B : Box4) (maxSp : Int) : Bool :=
  0 ≤ maxSp &&
  forAllCorners (fun av bv cv =>
    decide ((av - bv) * (av - bv) + (av - cv) * (av - cv) + (bv - cv) * (bv - cv) ≤ maxSp)) B

lemma maxSpValid_sound {B : Box4} {maxSp : Int} (hv : maxSpValid B maxSp = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hIn : realInBox A B) :
    (walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
      (walshZ A 1 1 - walshZ A 2 2) ^ 2 ≤ (maxSp : ℝ) / (SCALE : ℝ) ^ 2 := by
  unfold maxSpValid at hv; simp only [Bool.and_eq_true] at hv
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hc := forAllCorners_sound hv.2
  have hbox : -(maxSp : ℝ) / (SCALE : ℝ) ^ 2 ≤
      (-2 : ℝ) * walshZ A 0 0 ^ 2 + (-2 : ℝ) * walshZ A 1 1 ^ 2 + (-2 : ℝ) * walshZ A 2 2 ^ 2 +
      2 * walshZ A 0 0 * walshZ A 1 1 + 2 * walshZ A 0 0 * walshZ A 2 2 + 2 * walshZ A 1 1 * walshZ A 2 2 +
      0 * walshZ A 0 0 + 0 * walshZ A 1 1 + 0 * walshZ A 2 2 := by
    refine concave_3d_box_min (by norm_num) (by norm_num) (by norm_num)
      ⟨hIn.1, hIn.2.1⟩ ⟨hIn.2.2.1, hIn.2.2.2.1⟩ ⟨hIn.2.2.2.2.1, hIn.2.2.2.2.2.1⟩ ?_
    intro av hav bv hbv cv hcv
    have hpt : ∀ {a0 b0 c0 : Int},
        decide ((a0 - b0) * (a0 - b0) + (a0 - c0) * (a0 - c0) + (b0 - c0) * (b0 - c0) ≤ maxSp) = true →
        -(maxSp : ℝ) / (SCALE : ℝ) ^ 2 ≤
          (-2 : ℝ) * (toR a0) ^ 2 + (-2 : ℝ) * (toR b0) ^ 2 + (-2 : ℝ) * (toR c0) ^ 2 +
          2 * toR a0 * toR b0 + 2 * toR a0 * toR c0 + 2 * toR b0 * toR c0 +
          0 * toR a0 + 0 * toR b0 + 0 * toR c0 := fun {a0 b0 c0} hdec => by
      have hI : (((a0 - b0) * (a0 - b0) + (a0 - c0) * (a0 - c0) + (b0 - c0) * (b0 - c0) : Int) : ℝ) ≤
          (maxSp : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hdec)
      push_cast at hI; unfold toR
      have hd := div_le_div_of_nonneg_right hI (pow_pos hS 2).le
      have heq : (((a0 : ℝ) - (b0 : ℝ)) * ((a0 : ℝ) - (b0 : ℝ)) +
          ((a0 : ℝ) - (c0 : ℝ)) * ((a0 : ℝ) - (c0 : ℝ)) +
          ((b0 : ℝ) - (c0 : ℝ)) * ((b0 : ℝ) - (c0 : ℝ))) / (SCALE : ℝ) ^ 2 =
        -((-2 : ℝ) * ((a0 : ℝ) / (SCALE : ℝ)) ^ 2 + (-2 : ℝ) * ((b0 : ℝ) / (SCALE : ℝ)) ^ 2 +
          (-2 : ℝ) * ((c0 : ℝ) / (SCALE : ℝ)) ^ 2 +
          2 * ((a0 : ℝ) / (SCALE : ℝ)) * ((b0 : ℝ) / (SCALE : ℝ)) +
          2 * ((a0 : ℝ) / (SCALE : ℝ)) * ((c0 : ℝ) / (SCALE : ℝ)) +
          2 * ((b0 : ℝ) / (SCALE : ℝ)) * ((c0 : ℝ) / (SCALE : ℝ)) +
          0 * ((a0 : ℝ) / (SCALE : ℝ)) + 0 * ((b0 : ℝ) / (SCALE : ℝ)) + 0 * ((c0 : ℝ) / (SCALE : ℝ))) := by
        field_simp [hS.ne']; ring
      linarith [neg_le_neg hd, heq, show -(maxSp : ℝ) / (SCALE : ℝ) ^ 2 = -((maxSp : ℝ) / (SCALE : ℝ) ^ 2) by ring]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hav hbv hcv
    rcases hav with rfl | rfl <;> rcases hbv with rfl | rfl <;> rcases hcv with rfl | rfl
    · exact hpt hc.1.1
    · exact hpt hc.1.2
    · exact hpt hc.2.1.1
    · exact hpt hc.2.1.2
    · exact hpt hc.2.2.1.1
    · exact hpt hc.2.2.1.2
    · exact hpt hc.2.2.2.1
    · exact hpt hc.2.2.2.2
  have hid : (walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
      (walshZ A 1 1 - walshZ A 2 2) ^ 2 =
      -((-2 : ℝ) * walshZ A 0 0 ^ 2 + (-2 : ℝ) * walshZ A 1 1 ^ 2 + (-2 : ℝ) * walshZ A 2 2 ^ 2 +
        2 * walshZ A 0 0 * walshZ A 1 1 + 2 * walshZ A 0 0 * walshZ A 2 2 + 2 * walshZ A 1 1 * walshZ A 2 2 +
        0 * walshZ A 0 0 + 0 * walshZ A 1 1 + 0 * walshZ A 2 2) := by ring
  linarith [hid, hbox, show -(maxSp : ℝ) / (SCALE : ℝ) ^ 2 = -((maxSp : ℝ) / (SCALE : ℝ) ^ 2) by ring]

def colBoundValid (B : Box4) (sLo sHi : Int) (w : ColBoundWit) : Bool :=
  boxSane B sLo sHi &&
  0 ≤ w.cMin && w.cMax ≤ SCALE && 0 ≤ w.radW &&
  2 * B.kHi * SCALE ≤ 3 * w.radW * w.radW &&
  (w.cMin = 0 || w.cMin ≤ B.cLo - w.radW) &&
  (w.cMax = SCALE || B.aHi + w.radW ≤ w.cMax ||
    (w.useDisc && 0 ≤ w.sqrtDiscC && sHi + w.sqrtDiscC ≤ 3 * w.cMax &&
      (if w.discFromU then
        6 * boxUHi B sHi * SCALE - 2 * sLo * sLo ≤ w.sqrtDiscC * w.sqrtDiscC
      else
        maxSpValid B w.maxSp && 2 * w.maxSp + 6 * B.kHi * SCALE ≤ w.sqrtDiscC * w.sqrtDiscC)))

lemma colBoundValid_sound {B : Box4} {sLo sHi : Int} {w : ColBoundWit}
    (hv : colBoundValid B sLo sHi w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) :
    ∀ j : Fin 3, toR w.cMin ≤ ((walshY A)ᵀ * walshY A) j j ∧
      ((walshY A)ᵀ * walshY A) j j ≤ toR w.cMax := by
  unfold colBoundValid at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hsane, hcMin0⟩, hcMaxS⟩, hrad0⟩, hrad_sq⟩, hcMin_ok⟩, hcMax_ok⟩
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hsqrt_weyl : Real.sqrt (2 * walshK A / 3) ≤ toR w.radW := by
    have hnn : 0 ≤ toR w.radW := toR_nonneg_of_int hrad0
    rw [Real.sqrt_le_iff]; refine ⟨hnn, ?_⟩
    have h1 : ((2 * B.kHi * SCALE : Int) : ℝ) ≤ ((3 * w.radW * w.radW : Int) : ℝ) := by
      exact_mod_cast hrad_sq
    push_cast at h1
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * (SCALE : ℝ) ^ 2)
    have hk : walshK A ≤ toR B.kHi := hIn.2.2.2.2.2.2.2
    unfold toR at hk ⊢
    linarith [show (2 * (B.kHi : ℝ) * (SCALE : ℝ)) / (3 * (SCALE : ℝ) ^ 2) =
        2 * ((B.kHi : ℝ) / (SCALE : ℝ)) / 3 by field_simp [hS.ne'],
      show (3 * (w.radW : ℝ) * (w.radW : ℝ)) / (3 * (SCALE : ℝ) ^ 2) =
        ((w.radW : ℝ) / (SCALE : ℝ)) ^ 2 by field_simp [hS.ne']]
  intro j
  have hcb := col_diag_bounds hA j
  have hweyl := weyl_col_bounds A h21 h10 j
  constructor
  · rcases hcMin_ok with hc0_eq | hlo
    · rw [hc0_eq]; simp [toR]; exact hcb.1
    · have : toR w.cMin ≤ toR B.cLo - toR w.radW := by
        rw [← toR_sub]; exact toR_mono hlo
      linarith [hIn.2.2.2.2.1, hweyl.1, hsqrt_weyl]
  · rcases hcMax_ok with (hcS_eq | hhi) | ⟨⟨⟨_, hsq0⟩, h3c⟩, hdisc⟩
    · rw [hcS_eq, toR_SCALE_eq_one]; exact hcb.2
    · have : toR B.aHi + toR w.radW ≤ toR w.cMax := by
        rw [← toR_add]; exact toR_mono hhi
      linarith [hIn.2.1, hweyl.2, hsqrt_weyl]
    · obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_fin3_antitone (fun k => ((walshY A)ᵀ * walshY A) k k)
      set C0 := ((walshY A)ᵀ * walshY A) (σ 0) (σ 0)
      set C1 := ((walshY A)ᵀ * walshY A) (σ 1) (σ 1)
      set C2 := ((walshY A)ᵀ * walshY A) (σ 2) (σ 2)
      have hSC : walshS A = C0 + C1 + C2 := by
        rw [walshS_eq_sum_col, ← Equiv.sum_comp σ, Fin.sum_univ_three]
      have hDc : walshDcol (walshY A) = C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
        unfold walshDcol; rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
      have hC_le_C0 : ((walshY A)ᵀ * walshY A) j j ≤ C0 := by
        obtain ⟨k, hk⟩ := σ.surjective j
        rw [← hk]
        fin_cases k
        · exact le_rfl
        · exact hσ2
        · exact hσ1.trans hσ2
      have hvar : (3 * C0 - walshS A) ^ 2 ≤ 6 * walshDcol (walshY A) - 2 * walshS A ^ 2 := by
        have hid : 6 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) - 2 * (C0 + C1 + C2) ^ 2 - (3 * C0 - (C0 + C1 + C2)) ^ 2 =
            3 * (C1 - C2) ^ 2 := by ring
        rw [hSC, hDc]; linarith [hid, sq_nonneg (C1 - C2)]
      have h3c_bd : 3 * C0 - walshS A ≤ toR w.sqrtDiscC := by
        have hnn_sd : 0 ≤ toR w.sqrtDiscC := toR_nonneg_of_int hsq0
        have hsq_bd : 6 * walshDcol (walshY A) - 2 * walshS A ^ 2 ≤ toR w.sqrtDiscC ^ 2 := by
          have hsLo0 : 0 ≤ sLo := by
            unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane; exact hsane.1.2
          have hs2 : toR sLo ^ 2 ≤ walshS A ^ 2 := by
            have := toR_nonneg_of_int hsLo0; nlinarith
          by_cases hdu : w.discFromU = true
          · rw [if_pos hdu] at hdisc
            have hDc : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
            have hu := hDc.trans (le_boxUHi hA hIn hs1)
            have h1 : ((6 * boxUHi B sHi * SCALE - 2 * sLo * sLo : Int) : ℝ) ≤
                ((w.sqrtDiscC * w.sqrtDiscC : Int) : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hdisc)
            push_cast at h1
            have hdiv := div_le_div_of_nonneg_right h1 (pow_pos hS 2).le
            have hdiv' : 6 * toR (boxUHi B sHi) - 2 * toR sLo ^ 2 ≤ toR w.sqrtDiscC ^ 2 := by
              unfold toR
              linarith [hdiv, show (6 * (boxUHi B sHi : ℝ) * (SCALE : ℝ) - 2 * (sLo : ℝ) * (sLo : ℝ)) / (SCALE : ℝ) ^ 2 =
                  6 * ((boxUHi B sHi : ℝ) / (SCALE : ℝ)) - 2 * ((sLo : ℝ) / (SCALE : ℝ)) ^ 2 by
                    field_simp [hS.ne'],
                show ((w.sqrtDiscC : ℝ) * (w.sqrtDiscC : ℝ)) / (SCALE : ℝ) ^ 2 =
                  ((w.sqrtDiscC : ℝ) / (SCALE : ℝ)) ^ 2 by ring]
            linarith
          · rw [if_neg hdu, Bool.and_eq_true] at hdisc
            have hm := maxSpValid_sound hdisc.1 hIn
            have hsp_id : 3 * walshU A - walshS A ^ 2 =
                ((walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
                  (walshZ A 1 1 - walshZ A 2 2) ^ 2) + 3 * walshK A := by
              rw [walshU_eq_D_add_K A, walshS_eq_trace_Z A]
              have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
              rw [hD]; ring
            have hDc : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
            have hdu_bd : 6 * walshDcol (walshY A) - 2 * walshS A ^ 2 ≤
                2 * (w.maxSp : ℝ) / (SCALE : ℝ) ^ 2 + 6 * walshK A := by
              have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
              have hma := mul_div_assoc (2 : ℝ) (w.maxSp : ℝ) ((SCALE : ℝ) ^ 2)
              linarith only [hm2, hma, hsp_id, hDc]
            have h1 : ((2 * w.maxSp + 6 * B.kHi * SCALE : Int) : ℝ) ≤
                ((w.sqrtDiscC * w.sqrtDiscC : Int) : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hdisc.2)
            push_cast at h1
            have hdiv := div_le_div_of_nonneg_right h1 (pow_pos hS 2).le
            have hk := hIn.2.2.2.2.2.2.2
            have hdiv' : 2 * (w.maxSp : ℝ) / (SCALE : ℝ) ^ 2 + 6 * toR B.kHi ≤ toR w.sqrtDiscC ^ 2 := by
              unfold toR
              linarith [hdiv, show (2 * (w.maxSp : ℝ) + 6 * (B.kHi : ℝ) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 =
                  2 * (w.maxSp : ℝ) / (SCALE : ℝ) ^ 2 + 6 * ((B.kHi : ℝ) / (SCALE : ℝ)) by
                    field_simp [hS.ne'],
                show ((w.sqrtDiscC : ℝ) * (w.sqrtDiscC : ℝ)) / (SCALE : ℝ) ^ 2 =
                  ((w.sqrtDiscC : ℝ) / (SCALE : ℝ)) ^ 2 by ring]
            linarith
        nlinarith [hvar.trans hsq_bd]
      have hmaxR : toR sHi + toR w.sqrtDiscC ≤ 3 * toR w.cMax := by
        have h' : ((sHi + w.sqrtDiscC : Int) : ℝ) ≤ ((3 * w.cMax : Int) : ℝ) := by exact_mod_cast h3c
        push_cast at h'
        have hdiv := div_le_div_of_nonneg_right h' hS.le
        unfold toR
        rw [← add_div, ← mul_div_assoc]; exact hdiv
      linarith

inductive QColBoxWit where
  | u3 (qcolUb : Int)
  | s8 (qcolUb : Int)
  | pair (qcolUb : Int)
  | phi1 (qcolUb : Int) (phi1W : Phi1Wit) (cb : ColBoundWit)
  deriving Repr, DecidableEq

def qcolBoxVal : QColBoxWit → Int
  | .u3 q => q
  | .s8 q => q
  | .pair q => q
  | .phi1 q _ _ => q

def qcolBoxValid (B : Box4) (sLo sHi : Int) : QColBoxWit → Bool
  | .u3 q => boxSane B sLo sHi && 144 * SCALE * boxUHi B sHi ≤ q
  | .s8 q => boxSane B sLo sHi && 54 * SCALE * sHi ≤ q
  | .pair q =>
      let abHi := mulHi B.aHi B.bHi + mulHi B.aHi B.cHi + mulHi B.bHi B.cHi
      boxSane B sLo sHi && 216 * SCALE * abHi + 108 * SCALE * B.kHi ≤ q
  | .phi1 q phi1W cb =>
      colBoundValid B sLo sHi cb &&
      phi1W.cMin = cb.cMin && phi1W.cMax = cb.cMax &&
      phi1RangeValid sLo sHi phi1W && phi1W.phi1 ≤ q

lemma qcolBoxValid_sound {B : Box4} {sLo sHi : Int} {w : QColBoxWit}
    (hv : qcolBoxValid B sLo sHi w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) :
    432 * (SCALE : ℝ) ^ 2 * Qcol (walshY A) ≤ (qcolBoxVal w : ℝ) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  cases w with
  | u3 q =>
      dsimp only [qcolBoxValid, qcolBoxVal] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hu := le_boxUHi hA hIn hs1
      have hQc : 3 * Qcol (walshY A) ≤ walshU A := by
        have hdiff : walshDcol (walshY A) - 3 * Qcol (walshY A) =
            ∑ j : Fin 3, (1 / 2 : ℝ) *
              ((walshY A 0 j ^ 2 - walshY A 1 j ^ 2) ^ 2 +
                (walshY A 0 j ^ 2 - walshY A 2 j ^ 2) ^ 2 +
                (walshY A 1 j ^ 2 - walshY A 2 j ^ 2) ^ 2) := by
          simp only [walshDcol, Qcol, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
        have hnn : 0 ≤ walshDcol (walshY A) - 3 * Qcol (walshY A) := by
          rw [hdiff]; exact Finset.sum_nonneg fun _ _ => by positivity
        have hDc : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
        linarith [hDc]
      have hq : ((144 * SCALE * boxUHi B sHi : Int) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hv.2
      push_cast at hq; unfold toR at hu
      have h1 : 432 * (SCALE : ℝ) ^ 2 * Qcol (walshY A) ≤ 144 * (SCALE : ℝ) * (boxUHi B sHi : ℝ) := by
        nlinarith [show 144 * (SCALE : ℝ) * (boxUHi B sHi : ℝ) =
            144 * (SCALE : ℝ) ^ 2 * ((boxUHi B sHi : ℝ) / (SCALE : ℝ)) by field_simp [hS.ne']]
      linarith
  | s8 q =>
      dsimp only [qcolBoxValid, qcolBoxVal] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hq : ((54 * SCALE * sHi : Int) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hv.2
      push_cast at hq; unfold toR at hs1
      have hQc := (Qcol_le_eighth_s hA).trans (by linarith : walshS A / 8 ≤ (sHi : ℝ) / (SCALE : ℝ) / 8)
      nlinarith [show 54 * (SCALE : ℝ) * (sHi : ℝ) =
          432 * (SCALE : ℝ) ^ 2 * ((sHi : ℝ) / (SCALE : ℝ) / 8) by field_simp [hS.ne']; ring]
  | pair q =>
      dsimp only [qcolBoxValid, qcolBoxVal] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      set abHi := mulHi B.aHi B.bHi + mulHi B.aHi B.cHi + mulHi B.bHi B.cHi
      have hab : walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2 ≤
          toR abHi := by
        unfold abHi; rw [toR_add, toR_add]
        have h1 := le_mulHi (a := B.aHi) (b := B.bHi)
        have h2 := le_mulHi (a := B.aHi) (b := B.cHi)
        have h3 := le_mulHi (a := B.bHi) (b := B.cHi)
        have ha0 := walshZ_diag_nonneg A 0
        have hb0 := walshZ_diag_nonneg A 1
        have hc0 := walshZ_diag_nonneg A 2
        nlinarith [hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1]
      have hQc := Qcol_le_half_e2_add_quarter_K A
      dsimp only at hQc
      have hbd : Qcol (walshY A) ≤ toR abHi / 2 + toR B.kHi / 4 := by
        linarith [hab, hIn.2.2.2.2.2.2.2]
      have hq : ((216 * SCALE * abHi + 108 * SCALE * B.kHi : Int) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hv.2
      push_cast at hq; unfold toR at hbd
      nlinarith [show 216 * (SCALE : ℝ) * (abHi : ℝ) + 108 * (SCALE : ℝ) * (B.kHi : ℝ) =
          432 * (SCALE : ℝ) ^ 2 * ((abHi : ℝ) / (SCALE : ℝ) / 2 + (B.kHi : ℝ) / (SCALE : ℝ) / 4) by
            field_simp [hS.ne']; ring]
  | phi1 q phi1W cb =>
      dsimp only [qcolBoxValid, qcolBoxVal] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨hcb, hcMin⟩, hcMax⟩, hphi⟩, hq⟩
      have hj := colBoundValid_sound hcb hA h21 h10 hIn hs0 hs1
      have hsC : walshS A = ((walshY A)ᵀ * walshY A) 0 0 + ((walshY A)ᵀ * walshY A) 1 1 +
          ((walshY A)ᵀ * walshY A) 2 2 := by
        rw [walshS_eq_sum_col, Fin.sum_univ_three]
      have hpr := phi1RangeValid_sound hphi
        (fun j => hcMin ▸ (hj j).1) (fun j => hcMax ▸ (hj j).2)
        (by linarith) (by linarith)
      have hQs := Qcol_le_sum_qStar hA
      rw [Fin.sum_univ_three] at hQs hpr
      have hqR : (phi1W.phi1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hqc432 : 432 * (SCALE : ℝ) ^ 2 * Qcol (walshY A) ≤
          432 * (SCALE : ℝ) ^ 2 * ∑ j : Fin 3, qStar (((walshY A)ᵀ * walshY A) j j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Fin.sum_univ_three]; exact hQs
      rw [Fin.sum_univ_three] at hqc432
      linarith

structure PsiIvWit where
  p : Int
  qML : Int
  qMH : Int
  tML : Int
  tMH : Int
  deriving Repr, DecidableEq

structure F38IvWit where
  f2 : Int
  qML : Int
  qMH : Int
  tML : Int
  tMH : Int
  deriving Repr, DecidableEq

structure PhiPlusPtWit where
  p : Int
  q : Int
  t : Int
  deriving Repr, DecidableEq

structure SMinLoWit where
  xLo : Int
  q : Int
  t : Int
  deriving Repr, DecidableEq

inductive Tier1Wit where
  | orthDiag (maxSp spEx : Int) (g2p : G2pWit)
  | orthS (mode : Nat) (perY2Hi cub1Lo min24 spEx sp : Int) (g2p : G2pWit) (spW : SPartWit)
  | h3Corner (sp : Int) (spW : SPartWit) (pa pb pc : PsiIvWit) (qw : QColBoxWit)
  | a2U (sp : Int) (spW : SPartWit)
  | bPair (sp : Int) (spW : SPartWit) (qrw : QrowMinWit) (qw : QColBoxWit)
  | b2U (sp : Int) (spW : SPartWit) (qrw : QrowMinWit)
  | lbpPhiT (pa pb pc : PhiPlusPtWit) (spEx : Int) (g2p : G2pWit)
  | xGap (isSp : Bool) (xa xb : SMinLoWit) (maxSp spEx sp : Int) (g2p : G2pWit)
      (spW : SPartWit) (qw : QColBoxWit)
  | cs1 (cHi mHi csPen : Int) (fa fb fc : F38IvWit) (qw : QColBoxWit)
  | cs2 (cHi mHi csPen rowMin8 : Int) (xa xb : SMinLoWit) (qw : QColBoxWit)
  deriving Repr, DecidableEq

def gapSqLo (B : Box4) (x1Lo x2Lo : Int) : Int :=
  let d12 := max 0 (x1Lo - B.bHi)
  let d13 := max 0 (x1Lo - B.cHi)
  let d23 := max 0 (x2Lo - B.cHi)
  d12 * d12 + d13 * d13 + d23 * d23

lemma gapSqLo_le {B : Box4} {x1Lo x2Lo : Int}
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hx0 : toR x1Lo ≤ rowSqNorm4 (walshY A) 0)
    (hx1 : toR x2Lo ≤ rowSqNorm4 (walshY A) 1) :
    (gapSqLo B x1Lo x2Lo : ℝ) / (SCALE : ℝ) ^ 2 ≤
      (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 1) ^ 2 +
      (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 2) ^ 2 +
      (rowSqNorm4 (walshY A) 1 - rowSqNorm4 (walshY A) 2) ^ 2 := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hb := (rowSqNorm4_bounds hA 1).2.trans hIn.2.2.2.1
  have hc := (rowSqNorm4_bounds hA 2).2.trans hIn.2.2.2.2.2.1
  have helper : ∀ (xl bh : Int) {u v : ℝ}, toR xl ≤ u → v ≤ toR bh →
      toR (max 0 (xl - bh)) ^ 2 ≤ (u - v) ^ 2 := by
    intro xl bh u v hu hv
    by_cases hpos : 0 ≤ xl - bh
    · rw [max_eq_right hpos]
      have h0 : 0 ≤ toR (xl - bh) := toR_nonneg_of_int hpos
      have h1 : toR (xl - bh) ≤ u - v := by rw [toR_sub]; linarith
      nlinarith
    · rw [max_eq_left (by omega)]
      simp [toR]; positivity
  have h12 := helper x1Lo B.bHi hx0 hb
  have h13 := helper x1Lo B.cHi hx0 hc
  have h23 := helper x2Lo B.cHi hx1 hc
  have hadd : (gapSqLo B x1Lo x2Lo : ℝ) / (SCALE : ℝ) ^ 2 =
      toR (max 0 (x1Lo - B.bHi)) ^ 2 + toR (max 0 (x1Lo - B.cHi)) ^ 2 +
      toR (max 0 (x2Lo - B.cHi)) ^ 2 := by
    unfold gapSqLo toR; push_cast; ring
  linarith

def csBoundsOk (B : Box4) (cHi mHi : Int) : Bool :=
  let e2Raw := B.aHi * B.bHi + B.aHi * B.cHi + B.bHi * B.cHi
  0 ≤ cHi && 0 ≤ mHi &&
  ((B.cHi = 0 && cHi = 0) || B.aHi * B.bHi * B.cHi ≤ cHi * e2Raw) &&
  2 * e2Raw + B.kHi * SCALE ≤ 2 * mHi

lemma csBoundsOk_sound {B : Box4} {sLo sHi cHi mHi : Int}
    (_hsane : boxSane B sLo sHi = true) (hv : csBoundsOk B cHi mHi = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (_hA : IsDoublyStochastic A) (hIn : realInBox A B) :
    walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 ≤ toR cHi *
      (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) ∧
    walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2 +
      walshK A / 2 ≤ (mHi : ℝ) / (SCALE : ℝ) ^ 2 := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  unfold csBoundsOk at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hc0, _⟩, hce⟩, hme⟩
  have hza := walshZ_diag_nonneg A 0
  have hzb := walshZ_diag_nonneg A 1
  have hzc := walshZ_diag_nonneg A 2
  constructor
  · rcases hce with hcHi0 | hce'
    · have hcR : walshZ A 2 2 = 0 := le_antisymm (by
        have h1 := hIn.2.2.2.2.2.1; rw [hcHi0.1] at h1; simp [toR] at h1; exact h1) hzc
      simp [hcHi0.2, hcR, toR]
    · have h' : ((B.aHi * B.bHi * B.cHi : Int) : ℝ) ≤
          ((cHi * (B.aHi * B.bHi + B.aHi * B.cHi + B.bHi * B.cHi) : Int) : ℝ) := by
        exact_mod_cast hce'
      push_cast at h'
      have hdiv := div_le_div_of_nonneg_right h' (pow_pos hS 3).le
      have hR : toR B.aHi * toR B.bHi * toR B.cHi ≤
          toR cHi * (toR B.aHi * toR B.bHi + toR B.aHi * toR B.cHi + toR B.bHi * toR B.cHi) := by
        unfold toR
        nlinarith [show ((B.aHi : ℝ) * (B.bHi : ℝ) * (B.cHi : ℝ)) / (SCALE : ℝ) ^ 3 =
            ((B.aHi : ℝ) / (SCALE : ℝ)) * ((B.bHi : ℝ) / (SCALE : ℝ)) * ((B.cHi : ℝ) / (SCALE : ℝ)) by ring,
          show ((cHi : ℝ) * ((B.aHi : ℝ) * (B.bHi : ℝ) + (B.aHi : ℝ) * (B.cHi : ℝ) +
              (B.bHi : ℝ) * (B.cHi : ℝ))) / (SCALE : ℝ) ^ 3 =
            ((cHi : ℝ) / (SCALE : ℝ)) * (((B.aHi : ℝ) / (SCALE : ℝ)) * ((B.bHi : ℝ) / (SCALE : ℝ)) +
              ((B.aHi : ℝ) / (SCALE : ℝ)) * ((B.cHi : ℝ) / (SCALE : ℝ)) +
              ((B.bHi : ℝ) / (SCALE : ℝ)) * ((B.cHi : ℝ) / (SCALE : ℝ))) by ring]
      have hmon : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 *
          (toR B.aHi * toR B.bHi + toR B.aHi * toR B.cHi + toR B.bHi * toR B.cHi) ≤
          toR B.aHi * toR B.bHi * toR B.cHi *
            (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) := by
        have ha1 := hIn.2.1
        have hb1 := hIn.2.2.2.1
        have hc1 := hIn.2.2.2.2.2.1
        have ha_nn : 0 ≤ toR B.aHi := hza.trans ha1
        have hb_nn : 0 ≤ toR B.bHi := hzb.trans hb1
        have hc_nn : 0 ≤ toR B.cHi := hzc.trans hc1
        nlinarith [mul_nonneg (mul_nonneg hza hzb) (mul_nonneg ha_nn hb_nn),
          mul_nonneg (mul_nonneg hza hzc) (mul_nonneg ha_nn hc_nn),
          mul_nonneg (mul_nonneg hzb hzc) (mul_nonneg hb_nn hc_nn)]
      have hE2 := walshZ_diag_nonneg A 0
      set e2Z := walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2
      set e2H := toR B.aHi * toR B.bHi + toR B.aHi * toR B.cHi + toR B.bHi * toR B.cHi
      by_cases he0 : e2H = 0
      · have he2_le0 : walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
            walshZ A 1 1 * walshZ A 2 2 = 0 := by
          have ha1 := hIn.2.1; have hb1 := hIn.2.2.2.1; have hc1 := hIn.2.2.2.2.2.1
          nlinarith [mul_nonneg hza hzb, mul_nonneg hza hzc, mul_nonneg hzb hzc]
        have h30 : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 = 0 := by
          nlinarith [mul_nonneg hza hzb, mul_nonneg hza hzc, mul_nonneg hzb hzc]
        linarith [h30, he2_le0, show walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 ≤ toR cHi *
          (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) from by
            rw [h30, he2_le0, mul_zero]]
      · have heH_pos : 0 < e2H := lt_of_le_of_ne (by
          have ha1 := hIn.2.1; have hb1 := hIn.2.2.2.1; have hc1 := hIn.2.2.2.2.2.1
          have := hza.trans ha1; have := hzb.trans hb1; have := hzc.trans hc1; positivity) (Ne.symm he0)
        have h1 : walshZ A 0 0 * walshZ A 1 1 * walshZ A 2 2 * e2H ≤ toR cHi * e2H * e2Z :=
          hmon.trans (mul_le_mul_of_nonneg_right hR (by positivity))
        by_contra hgt; push Not at hgt
        nlinarith
  · have h' : ((2 * (B.aHi * B.bHi + B.aHi * B.cHi + B.bHi * B.cHi) + B.kHi * SCALE : Int) : ℝ) ≤
        ((2 * mHi : Int) : ℝ) := by exact_mod_cast hme
    push_cast at h'
    have hdiv := div_le_div_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ 2 * (SCALE : ℝ) ^ 2)
    have hE : walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2 ≤
        toR B.aHi * toR B.bHi + toR B.aHi * toR B.cHi + toR B.bHi * toR B.cHi := by
      nlinarith [hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1]
    have hK := hIn.2.2.2.2.2.2.2
    unfold toR at hE hK
    have h1 : (2 * ((B.aHi : ℝ) * (B.bHi : ℝ) + (B.aHi : ℝ) * (B.cHi : ℝ) + (B.bHi : ℝ) * (B.cHi : ℝ)) +
          (B.kHi : ℝ) * (SCALE : ℝ)) / (2 * (SCALE : ℝ) ^ 2) =
        ((B.aHi : ℝ) / (SCALE : ℝ)) * ((B.bHi : ℝ) / (SCALE : ℝ)) +
          ((B.aHi : ℝ) / (SCALE : ℝ)) * ((B.cHi : ℝ) / (SCALE : ℝ)) +
          ((B.bHi : ℝ) / (SCALE : ℝ)) * ((B.cHi : ℝ) / (SCALE : ℝ)) +
          ((B.kHi : ℝ) / (SCALE : ℝ)) / 2 := by field_simp [hS.ne']
    have h2 : (2 * (mHi : ℝ)) / (2 * (SCALE : ℝ) ^ 2) = (mHi : ℝ) / (SCALE : ℝ) ^ 2 := by ring
    linarith [hE, hK, hdiv, h1, h2]

def tier1Valid (B : Box4) (sLo sHi : Int) : Tier1Wit → Bool
  | .orthDiag maxSp spEx g2p =>
      boxSane B sLo sHi && maxSpValid B maxSp && g2pValid sLo sHi B.kLo B.kHi false g2p spEx &&
      maxSp < 3 * SCALE * B.kLo + 12 * SCALE * spEx
  | .orthS mode perY2Hi cub1Lo min24 spEx sp g2p spW =>
      boxSane B sLo sHi &&
      if mode == 0 then
        let abcHi := mulHi (mulHi B.aHi B.bHi) B.cHi
        let e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
        0 ≤ perY2Hi && cub1Lo ≤ 0 && perY2Hi * SCALE ≤ 16 * cub1Lo * cub1Lo &&
        (4 * abcHi ≤ 3 * perY2Hi || (0 < e2Lo && abcHi * (2 * e2Lo + B.kHi) ≤ 2 * e2Lo * perY2Hi)) &&
        forAllCorners (fun av bv cv =>
          decide (min24 ≤ 3 * (av + bv + cv) * SCALE - (av + bv + cv) * (av + bv + cv) -
            6 * (av * av + bv * bv + cv * cv))) B &&
        0 < min24 + 72 * SCALE * cub1Lo
      else if mode == 1 then
        g2pValid sLo sHi B.kLo B.kHi false g2p spEx &&
        3 * SCALE * boxDHi B < sLo * sLo + 3 * SCALE * B.kLo + 12 * SCALE * spEx
      else if mode == 2 then
        6 * SCALE * boxDHi B < -sLo * sLo + 12 * sLo * SCALE - 9 * SCALE * SCALE
      else if mode == 3 then
        5 * sHi ≤ 6 * SCALE &&
        6 * SCALE * B.kHi + 12 * SCALE * boxDHi B < -5 * sLo * sLo + 12 * sLo * SCALE - 3 * SCALE * SCALE
      else if mode == 4 then
        let abcHi := mulHi (mulHi B.aHi B.bHi) B.cHi
        let e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
        2 * sHi ≤ 3 * SCALE &&
        0 ≤ perY2Hi && cub1Lo ≤ 0 && perY2Hi * SCALE ≤ 16 * cub1Lo * cub1Lo &&
        (4 * abcHi ≤ 3 * perY2Hi || (0 < e2Lo && abcHi * (2 * e2Lo + B.kHi) ≤ 2 * e2Lo * perY2Hi)) &&
        6 * SCALE * boxDHi B < 3 * sLo * SCALE - sLo * sLo + 72 * SCALE * cub1Lo
      else
        sPartValid B sLo sHi 0 (3 * SCALE) sp spW &&
        2 * sHi * sHi + 3 * SCALE * boxDHi B < 12 * SCALE * sp
  | .h3Corner sp spW pa pb pc qw =>
      boxSane B sLo sHi && sPartValid B sLo sHi 0 (3 * SCALE) sp spW &&
      psiIvValid B.aLo B.aHi pa.p pa.qML pa.qMH pa.tML pa.tMH &&
      psiIvValid B.bLo B.bHi pb.p pb.qML pb.qMH pb.tML pb.tMH &&
      psiIvValid B.cLo B.cHi pc.p pc.qML pc.qMH pc.tML pc.tMH &&
      qcolBoxValid B sLo sHi qw &&
      0 < 864 * SCALE * sp + 216 * SCALE * B.kLo + 2 * (pa.p + pb.p + pc.p) - 3 * qcolBoxVal qw
  | .a2U sp spW =>
      boxSane B sLo sHi && sPartValid B sLo sHi 0 (3 * SCALE) sp spW && 3 * boxUHi B sHi < 4 * sp
  | .bPair sp spW qrw qw =>
      boxSane B sLo sHi && sPartValid B sLo sHi 0 (3 * SCALE) sp spW &&
      qrowMinValid B qrw && qcolBoxValid B sLo sHi qw &&
      0 < 864 * SCALE * sp + 216 * SCALE * boxULo B sLo - 3 * (qrw.qrowHi + qcolBoxVal qw)
  | .b2U sp spW qrw =>
      boxSane B sLo sHi && sPartValid B sLo sHi 0 (3 * SCALE) sp spW && qrowMinValid B qrw &&
      0 < 864 * SCALE * sp - 3 * qrw.qrowHi - 216 * SCALE * boxUHi B sHi
  | .lbpPhiT pa pb pc spEx g2p =>
      let e2Hi := mulHi B.aHi B.bHi + mulHi B.aHi B.cHi + mulHi B.bHi B.cHi
      boxSane B sLo sHi && B.aHi ≤ SCALE &&
      phiPlusPtValid B.aLo pa.p pa.q pa.t &&
      phiPlusPtValid B.bLo pb.p pb.q pb.t &&
      phiPlusPtValid B.cLo pc.p pc.q pc.t &&
      g2pValid sLo sHi B.kLo B.kHi false g2p spEx &&
      0 < 2 * (pa.p + pb.p + pc.p) - 216 * SCALE * e2Hi + 108 * SCALE * B.kLo + 864 * SCALE * spEx
  | .xGap isSp xa xb maxSp spEx sp g2p spW qw =>
      boxSane B sLo sHi &&
      sMinLoValid B.aLo xa.xLo xa.q xa.t && sMinLoValid B.bLo xb.xLo xb.q xb.t &&
      qcolBoxValid B sLo sHi qw &&
      let gsq := gapSqLo B xa.xLo xb.xLo
      if !isSp then
        maxSpValid B maxSp && g2pValid sLo sHi B.kLo B.kHi false g2p spEx &&
        0 < -432 * maxSp + 864 * SCALE * B.kLo + 1728 * SCALE * spEx + 648 * gsq - 3 * qcolBoxVal qw
      else
        sPartValid B sLo sHi 0 (3 * SCALE) sp spW &&
        0 < 1728 * SCALE * sp + 432 * SCALE * boxULo B sLo - 1296 * SCALE * boxDHi B -
          3 * qcolBoxVal qw + 648 * gsq
  | .cs1 cHi mHi csPen fa fb fc qw =>
      let e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
      boxSane B sLo sHi && csBoundsOk B cHi mHi &&
      f38IvValid B.aLo B.aHi fa.f2 fa.qML fa.qMH fa.tML fa.tMH &&
      f38IvValid B.bLo B.bHi fb.f2 fb.qML fb.qMH fb.tML fb.tMH &&
      f38IvValid B.cLo B.cHi fc.f2 fc.qML fc.qMH fc.tML fc.tMH &&
      qcolBoxValid B sLo sHi qw &&
      csPenValid cHi mHi (qcolBoxVal qw) 6 csPen &&
      0 < 108 * SCALE * sLo + 216 * SCALE * e2Lo + (fa.f2 + fb.f2 + fc.f2) + 216 * SCALE * B.kLo - 2 * csPen
  | .cs2 cHi mHi csPen rowMin8 xa xb qw =>
      boxSane B sLo sHi && csBoundsOk B cHi mHi &&
      sMinLoValid B.aLo xa.xLo xa.q xa.t && sMinLoValid B.bLo xb.xLo xb.q xb.t &&
      qcolBoxValid B sLo sHi qw &&
      csPenValid cHi mHi (qcolBoxVal qw) 3 csPen &&
      forAllCorners (fun av bv cv =>
        decide (rowMin8 ≤ (av + bv + cv) * SCALE + 2 * (av * bv + av * cv + bv * cv) -
          3 * (av * av + bv * bv + cv * cv))) B &&
      0 < 216 * rowMin8 + 432 * SCALE * B.kLo + 648 * gapSqLo B xa.xLo xb.xLo - 4 * csPen

private lemma qcol_nonneg (Y : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ Qcol Y := by
  unfold Qcol
  positivity

private lemma tier1Valid_cs1_sound {B : Box4} {sLo sHi cHi mHi csPen : Int}
    {fa fb fc : F38IvWit} {qw : QColBoxWit}
    (hv : tier1Valid B sLo sHi (.cs1 cHi mHi csPen fa fb fc qw) = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  unfold tier1Valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨hsane, hcsb⟩, hfa⟩, hfb⟩, hfc⟩, hqw⟩, hpen⟩, hpos⟩
  have hcsb' := csBoundsOk_sound hsane hcsb hA hIn
  have hfa' := f38IvValid_sound hfa hIn.1 hIn.2.1
  have hfb' := f38IvValid_sound hfb hIn.2.2.1 hIn.2.2.2.1
  have hfc' := f38IvValid_sound hfc hIn.2.2.2.2.1 hIn.2.2.2.2.2.1
  have hqw' := qcolBoxValid_sound hqw hA h21 h10 hIn hs0 hs1
  have hpen' := csPenValid_sound hpen hA hcsb'.1 hcsb'.2 hqw'
  have hLcs := bernA2_ge_L_cs hA
  dsimp only at hLcs
  set e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
  have he2Lo_le : toR e2Lo ≤ walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
      walshZ A 1 1 * walshZ A 2 2 := by
    unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane
    rcases hsane with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, _⟩, hb0⟩, _⟩, hc0⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have haR := toR_nonneg_of_int ha0
    have hbR := toR_nonneg_of_int hb0
    have hcR := toR_nonneg_of_int hc0
    dsimp only [e2Lo]; rw [toR_add, toR_add]
    have hm1 := mulLo_le (a := B.aLo) (b := B.bLo)
    have hm2 := mulLo_le (a := B.aLo) (b := B.cLo)
    have hm3 := mulLo_le (a := B.bLo) (b := B.cLo)
    have haL := hIn.1; have hbL := hIn.2.2.1; have hcL := hIn.2.2.2.2.1
    nlinarith only [haR, hbR, hcR, hm1, hm2, hm3, haL, hbL, hcL]
  have hperm_neg : -|(walshY A).permanent| ≤ (walshY A).permanent := neg_abs_le _
  have hQ_pos : 0 ≤ Qcol (walshY A) := qcol_nonneg (walshY A)
  have hposR : 0 < (108 * (SCALE : ℝ) * (sLo : ℝ) + 216 * (SCALE : ℝ) * (e2Lo : ℝ) +
      ((fa.f2 : ℝ) + (fb.f2 : ℝ) + (fc.f2 : ℝ)) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) -
      2 * (csPen : ℝ)) / (864 * (SCALE : ℝ) ^ 2) := by
    apply div_pos _ (by positivity)
    have : (0 : ℝ) < ((108 * SCALE * sLo + 216 * SCALE * e2Lo + (fa.f2 + fb.f2 + fc.f2) +
        216 * SCALE * B.kLo - 2 * csPen : Int) : ℝ) := by exact_mod_cast hpos
    push_cast at this; exact this
  have hsplit : (108 * (SCALE : ℝ) * (sLo : ℝ) + 216 * (SCALE : ℝ) * (e2Lo : ℝ) +
      ((fa.f2 : ℝ) + (fb.f2 : ℝ) + (fc.f2 : ℝ)) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) -
      2 * (csPen : ℝ)) / (864 * (SCALE : ℝ) ^ 2) =
      toR sLo / 8 + toR e2Lo / 4 +
        ((fa.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) + (fb.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) +
          (fc.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2)) +
        toR B.kLo / 4 - (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
    unfold toR; field_simp [hS.ne']; ring
  have hfa'' : (fa.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) ≤ f38 (walshZ A 0 0) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hfa'])
  have hfb'' : (fb.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) ≤ f38 (walshZ A 1 1) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hfb'])
  have hfc'' : (fc.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) ≤ f38 (walshZ A 2 2) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hfc'])
  simp only [Int.cast_ofNat] at hpen'
  have hkLo := hIn.2.2.2.2.2.2.1
  linarith only [hposR, hsplit, hfa'', hfb'', hfc'', hpen', hLcs, he2Lo_le, hs0, hperm_neg, hQ_pos, hkLo]

private lemma tier1Valid_cs2_sound {B : Box4} {sLo sHi cHi mHi csPen rowMin8 : Int}
    {xa xb : SMinLoWit} {qw : QColBoxWit}
    (hv : tier1Valid B sLo sHi (.cs2 cHi mHi csPen rowMin8 xa xb qw) = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS 2
  unfold tier1Valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨hsane, hcsb⟩, hxa⟩, hxb⟩, hqw⟩, hpen⟩, hcorn⟩, hpos⟩
  have hcsb' := csBoundsOk_sound hsane hcsb hA hIn
  have hxa' := sMinLoValid_sound hxa hA 0 hIn.1
  have hxb' := sMinLoValid_sound hxb hA 1 hIn.2.2.1
  have hqw' := qcolBoxValid_sound hqw hA h21 h10 hIn hs0 hs1
  have hpen' := csPenValid_sound hpen hA hcsb'.1 hcsb'.2 hqw'
  have hgsq := gapSqLo_le hA hIn hxa' hxb'
  have hqrh := Qrow_add_half_Qcol_le A; dsimp only at hqrh
  have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
  have hc := forAllCorners_sound hcorn
  have hbox : (rowMin8 : ℝ) / (8 * (SCALE : ℝ) ^ 2) ≤
      (walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
        walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A) / 8 := by
    have hsub : (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 ≤
        (-3 : ℝ) * walshZ A 0 0 ^ 2 + (-3 : ℝ) * walshZ A 1 1 ^ 2 + (-3 : ℝ) * walshZ A 2 2 ^ 2 +
        2 * walshZ A 0 0 * walshZ A 1 1 + 2 * walshZ A 0 0 * walshZ A 2 2 + 2 * walshZ A 1 1 * walshZ A 2 2 +
        1 * walshZ A 0 0 + 1 * walshZ A 1 1 + 1 * walshZ A 2 2 := by
      refine concave_3d_box_min (by norm_num) (by norm_num) (by norm_num)
        ⟨hIn.1, hIn.2.1⟩ ⟨hIn.2.2.1, hIn.2.2.2.1⟩ ⟨hIn.2.2.2.2.1, hIn.2.2.2.2.2.1⟩ ?_
      intro av hav bv hbv cv hcv
      have hpt : ∀ {a0 b0 c0 : Int},
          decide (rowMin8 ≤ (a0 + b0 + c0) * SCALE + 2 * (a0 * b0 + a0 * c0 + b0 * c0) -
            3 * (a0 * a0 + b0 * b0 + c0 * c0)) = true →
          (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 ≤
            (-3 : ℝ) * toR a0 ^ 2 + (-3 : ℝ) * toR b0 ^ 2 + (-3 : ℝ) * toR c0 ^ 2 +
            2 * toR a0 * toR b0 + 2 * toR a0 * toR c0 + 2 * toR b0 * toR c0 +
            1 * toR a0 + 1 * toR b0 + 1 * toR c0 := fun {a0 b0 c0} hd => by
        have hI : (rowMin8 : ℝ) ≤ (((a0 + b0 + c0) * SCALE + 2 * (a0 * b0 + a0 * c0 + b0 * c0) -
            3 * (a0 * a0 + b0 * b0 + c0 * c0) : Int) : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hd)
        push_cast at hI; unfold toR
        have hdiv := div_le_div_of_nonneg_right hI hS2.le
        refine hdiv.trans_eq ?_; field_simp [hS.ne']; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hav hbv hcv
      rcases hav with rfl | rfl <;> rcases hbv with rfl | rfl <;> rcases hcv with rfl | rfl
      · exact hpt hc.1.1
      · exact hpt hc.1.2
      · exact hpt hc.2.1.1
      · exact hpt hc.2.1.2
      · exact hpt hc.2.2.1.1
      · exact hpt hc.2.2.1.2
      · exact hpt hc.2.2.2.1
      · exact hpt hc.2.2.2.2
    have hid : walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
        walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A =
        (-3 : ℝ) * walshZ A 0 0 ^ 2 + (-3 : ℝ) * walshZ A 1 1 ^ 2 + (-3 : ℝ) * walshZ A 2 2 ^ 2 +
        2 * walshZ A 0 0 * walshZ A 1 1 + 2 * walshZ A 0 0 * walshZ A 2 2 + 2 * walshZ A 1 1 * walshZ A 2 2 +
        1 * walshZ A 0 0 + 1 * walshZ A 1 1 + 1 * walshZ A 2 2 := by
      rw [walshS_eq_trace_Z A]
      have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
      rw [hD]; ring
    have hdiv := div_le_div_of_nonneg_right (by linarith only [hsub, hid] :
      (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 ≤
        walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
          walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A) (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [hdiv, show (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 / 8 = (rowMin8 : ℝ) / (8 * (SCALE : ℝ) ^ 2) by ring]
  have hbm : (walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
      walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A) / 8 + walshK A / 4 +
      3 / 8 * ((rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 1) ^ 2 +
        (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 2) ^ 2 +
        (rowSqNorm4 (walshY A) 1 - rowSqNorm4 (walshY A) 2) ^ 2) -
      (3 / 4 * |(walshY A).permanent| + 3 / 4 * Qcol (walshY A)) ≤ bernA2 A := by
    have hUD := walshU_eq_D_add_K A
    have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
    have hS2_eq : walshS A ^ 2 = walshD A + 2 * (walshZ A 0 0 * walshZ A 1 1 +
        walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) := by
      rw [walshS_eq_trace_Z A, hD]; ring
    have hp := neg_abs_le (walshY A).permanent
    linarith only [bernA2_eq hA, hqrh, hqm, hUD, hD, hS2_eq, hp]
  have hposR : 0 < (216 * (rowMin8 : ℝ) + 432 * (SCALE : ℝ) * (B.kLo : ℝ) +
      648 * (gapSqLo B xa.xLo xb.xLo : ℝ) - 4 * (csPen : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) := by
    apply div_pos _ (by positivity)
    have : (0 : ℝ) < ((216 * rowMin8 + 432 * SCALE * B.kLo +
        648 * gapSqLo B xa.xLo xb.xLo - 4 * csPen : Int) : ℝ) := by exact_mod_cast hpos
    push_cast at this; exact this
  have hsplit : (216 * (rowMin8 : ℝ) + 432 * (SCALE : ℝ) * (B.kLo : ℝ) +
      648 * (gapSqLo B xa.xLo xb.xLo : ℝ) - 4 * (csPen : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) =
      (rowMin8 : ℝ) / (8 * (SCALE : ℝ) ^ 2) + toR B.kLo / 4 +
        3 / 8 * ((gapSqLo B xa.xLo xb.xLo : ℝ) / (SCALE : ℝ) ^ 2) - (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
    unfold toR; field_simp [hS.ne']; ring
  simp only [Int.cast_ofNat] at hpen'
  have hkLo := hIn.2.2.2.2.2.2.1
  linarith only [hposR, hsplit, hbox, hbm, hgsq, hpen', hkLo]

private lemma tier1Valid_orthS_sound {B : Box4} {sLo sHi : Int} {mode : Nat}
    {perY2Hi cub1Lo min24 spEx sp : Int} {g2p : G2pWit} {spW : SPartWit}
    (hv : tier1Valid B sLo sHi (.orthS mode perY2Hi cub1Lo min24 spEx sp g2p spW) = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hkCol0 : toR (0 : Int) ≤ walshK Aᵀ) (hkCol1 : walshK Aᵀ ≤ toR (3 * SCALE)) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS 2
  unfold tier1Valid at hv
  have hsane : boxSane B sLo sHi = true := by
    rcases Bool.and_eq_true _ _ |>.mp hv with ⟨h1, _⟩; exact h1
  have hrm : sPartRow A - walshS A ^ 2 / 6 - walshD A / 4 ≤ bernA2 A := by
    unfold sPartRow
    have hDc : 0 ≤ (walshU A - walshDcol (walshY A)) / 4 := by
      have : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
      linarith only [this]
    linarith only [orth_U_sub_Qmat_ge A, hDc]
  have hd_hi := le_boxDHi hA hIn
  have hsLo0 : 0 ≤ sLo := by
    unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane; exact hsane.1.2
  have hsLoR : 0 ≤ toR sLo := toR_nonneg_of_int hsLo0
  rw [Bool.and_eq_true] at hv
  rcases hv with ⟨_, hbr⟩
  by_cases hm0 : mode = 0
  · rw [if_pos (by simp [hm0])] at hbr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    rcases hbr with ⟨⟨⟨⟨⟨hp0, hc0⟩, hsq⟩, hbd⟩, hcorn⟩, hpos⟩
    have hsane0 : boxSane B 0 0 = true := by
      unfold boxSane at hsane ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane ⊢
      exact ⟨⟨hsane.1.1, le_rfl⟩, le_rfl⟩
    have hperm := perm_abs_le_of_sp1 hsane0 hp0 hc0 hsq hbd hA hIn
    have hc := forAllCorners_sound hcorn
    have hbox : (min24 : ℝ) / (24 * (SCALE : ℝ) ^ 2) ≤
        ((3 * walshS A - walshS A ^ 2 - 6 * walshD A) / 24) := by
      have hsub : (min24 : ℝ) / (SCALE : ℝ) ^ 2 ≤
          (-7 : ℝ) * walshZ A 0 0 ^ 2 + (-7 : ℝ) * walshZ A 1 1 ^ 2 + (-7 : ℝ) * walshZ A 2 2 ^ 2 +
          (-2 : ℝ) * walshZ A 0 0 * walshZ A 1 1 + (-2 : ℝ) * walshZ A 0 0 * walshZ A 2 2 +
          (-2 : ℝ) * walshZ A 1 1 * walshZ A 2 2 +
          3 * walshZ A 0 0 + 3 * walshZ A 1 1 + 3 * walshZ A 2 2 := by
        refine concave_3d_box_min (by norm_num) (by norm_num) (by norm_num)
          ⟨hIn.1, hIn.2.1⟩ ⟨hIn.2.2.1, hIn.2.2.2.1⟩ ⟨hIn.2.2.2.2.1, hIn.2.2.2.2.2.1⟩ ?_
        intro av hav bv hbv cv hcv
        have hpt : ∀ {a0 b0 c0 : Int},
            decide (min24 ≤ 3 * (a0 + b0 + c0) * SCALE - (a0 + b0 + c0) * (a0 + b0 + c0) -
              6 * (a0 * a0 + b0 * b0 + c0 * c0)) = true →
            (min24 : ℝ) / (SCALE : ℝ) ^ 2 ≤
              (-7 : ℝ) * toR a0 ^ 2 + (-7 : ℝ) * toR b0 ^ 2 + (-7 : ℝ) * toR c0 ^ 2 +
              (-2 : ℝ) * toR a0 * toR b0 + (-2 : ℝ) * toR a0 * toR c0 + (-2 : ℝ) * toR b0 * toR c0 +
              3 * toR a0 + 3 * toR b0 + 3 * toR c0 := fun {a0 b0 c0} hd => by
          have hI : (min24 : ℝ) ≤ ((3 * (a0 + b0 + c0) * SCALE - (a0 + b0 + c0) * (a0 + b0 + c0) -
              6 * (a0 * a0 + b0 * b0 + c0 * c0) : Int) : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hd)
          push_cast at hI; unfold toR
          have hdiv := div_le_div_of_nonneg_right hI hS2.le
          refine hdiv.trans_eq ?_; field_simp [hS.ne']; ring
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hav hbv hcv
        rcases hav with rfl | rfl <;> rcases hbv with rfl | rfl <;> rcases hcv with rfl | rfl
        · exact hpt hc.1.1
        · exact hpt hc.1.2
        · exact hpt hc.2.1.1
        · exact hpt hc.2.1.2
        · exact hpt hc.2.2.1.1
        · exact hpt hc.2.2.1.2
        · exact hpt hc.2.2.2.1
        · exact hpt hc.2.2.2.2
      have hid : 3 * walshS A - walshS A ^ 2 - 6 * walshD A =
          (-7 : ℝ) * walshZ A 0 0 ^ 2 + (-7 : ℝ) * walshZ A 1 1 ^ 2 + (-7 : ℝ) * walshZ A 2 2 ^ 2 +
          (-2 : ℝ) * walshZ A 0 0 * walshZ A 1 1 + (-2 : ℝ) * walshZ A 0 0 * walshZ A 2 2 +
          (-2 : ℝ) * walshZ A 1 1 * walshZ A 2 2 +
          3 * walshZ A 0 0 + 3 * walshZ A 1 1 + 3 * walshZ A 2 2 := by
        rw [walshS_eq_trace_Z A]
        have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
        rw [hD]; ring
      have hdiv := div_le_div_of_nonneg_right (by linarith only [hsub, hid] :
        (min24 : ℝ) / (SCALE : ℝ) ^ 2 ≤ 3 * walshS A - walshS A ^ 2 - 6 * walshD A) (by norm_num : (0 : ℝ) ≤ 24)
      linarith only [hdiv, show (min24 : ℝ) / (SCALE : ℝ) ^ 2 / 24 = (min24 : ℝ) / (24 * (SCALE : ℝ) ^ 2) by ring]
    have hposR : 0 < ((min24 : ℝ) + 72 * (SCALE : ℝ) * (cub1Lo : ℝ)) / (24 * (SCALE : ℝ) ^ 2) := by
      apply div_pos _ (by positivity)
      have : (0 : ℝ) < ((min24 + 72 * SCALE * cub1Lo : Int) : ℝ) := by exact_mod_cast hpos
      push_cast at this; exact this
    have hsp1 := sPartRow_eq_sp1 hA
    have hsplit : ((min24 : ℝ) + 72 * (SCALE : ℝ) * (cub1Lo : ℝ)) / (24 * (SCALE : ℝ) ^ 2) =
        (min24 : ℝ) / (24 * (SCALE : ℝ) ^ 2) + 3 * toR cub1Lo := by
      unfold toR; field_simp [hS.ne']; ring
    linarith
  · rw [if_neg (by simp [hm0])] at hbr
    by_cases hm1 : mode = 1
    · rw [if_pos (by simp [hm1])] at hbr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
      have hg2p := g2pValid_sound hbr.1 hA hs0 hs1 hIn.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hg2p
      have hs2 : toR sLo ^ 2 / 12 ≤ walshS A ^ 2 / 12 := by nlinarith [hs0, hsLoR]
      have hlt : 0 < ((sLo : ℝ) ^ 2 + 3 * (SCALE : ℝ) * (B.kLo : ℝ) + 12 * (SCALE : ℝ) * (spEx : ℝ) -
          3 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (12 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : ((3 * SCALE * boxDHi B : Int) : ℝ) < ((sLo * sLo + 3 * SCALE * B.kLo + 12 * SCALE * spEx : Int) : ℝ) := by
          exact_mod_cast hbr.2
        push_cast at this; linarith
      have hsplit : ((sLo : ℝ) ^ 2 + 3 * (SCALE : ℝ) * (B.kLo : ℝ) + 12 * (SCALE : ℝ) * (spEx : ℝ) -
          3 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (12 * (SCALE : ℝ) ^ 2) =
          toR sLo ^ 2 / 12 + toR B.kLo / 4 + toR spEx - toR (boxDHi B) / 4 := by
        unfold toR; field_simp [hS.ne']; ring
      linarith [sPartRow_ge_m3 hA, hIn.2.2.2.2.2.2.1]
    · rw [if_neg (by simp [hm1])] at hbr
      by_cases hm2 : mode = 2
      · rw [if_pos (by simp [hm2])] at hbr
        simp only [decide_eq_true_eq] at hbr
        have hlt : 0 < (-(sLo : ℝ) ^ 2 + 12 * (sLo : ℝ) * (SCALE : ℝ) - 9 * (SCALE : ℝ) ^ 2 -
            6 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (24 * (SCALE : ℝ) ^ 2) := by
          apply div_pos _ (by positivity)
          have : ((6 * SCALE * boxDHi B : Int) : ℝ) < ((-sLo * sLo + 12 * sLo * SCALE - 9 * SCALE * SCALE : Int) : ℝ) := by
            exact_mod_cast hbr
          push_cast at this; linarith
        have hsplit : (-(sLo : ℝ) ^ 2 + 12 * (sLo : ℝ) * (SCALE : ℝ) - 9 * (SCALE : ℝ) ^ 2 -
            6 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (24 * (SCALE : ℝ) ^ 2) =
            (-toR sLo ^ 2 + 12 * toR sLo - 9) / 24 - toR (boxDHi B) / 4 := by
          unfold toR; field_simp [hS.ne']; ring
        have hmono : (-toR sLo ^ 2 + 12 * toR sLo - 9) / 24 ≤ (-walshS A ^ 2 + 12 * walshS A - 9) / 24 := by
          have hS3 := (walshS_mem_Icc hA).2
          nlinarith [hs0, hsLoR]
        have hsub : (-walshS A ^ 2 + 12 * walshS A - 9) / 24 ≤ sPartRow A - walshS A ^ 2 / 6 := by
          linarith [sPartRow_ge_b3 hA]
        linarith
      · rw [if_neg (by simp [hm2])] at hbr
        by_cases hm3 : mode = 3
        · rw [if_pos (by simp [hm3])] at hbr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
          have hs65 : walshS A ≤ 6 / 5 := by
            have h1 : (5 * (sHi : ℝ)) ≤ 6 * (SCALE : ℝ) := by exact_mod_cast hbr.1
            have h2 : toR sHi ≤ 6 / 5 := by
              unfold toR; rw [div_le_iff₀ hS]; linarith
            linarith
          have hmono : (-5 * toR sLo ^ 2 + 12 * toR sLo - 3) / 48 ≤
              (-5 * walshS A ^ 2 + 12 * walshS A - 3) / 48 := by
            nlinarith [hs0, hsLoR]
          have hlt : 0 < (-5 * (sLo : ℝ) ^ 2 + 12 * (sLo : ℝ) * (SCALE : ℝ) - 3 * (SCALE : ℝ) ^ 2 -
              6 * (SCALE : ℝ) * (B.kHi : ℝ) - 12 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (48 * (SCALE : ℝ) ^ 2) := by
            apply div_pos _ (by positivity)
            have : ((6 * SCALE * B.kHi + 12 * SCALE * boxDHi B : Int) : ℝ) <
                ((-5 * sLo * sLo + 12 * sLo * SCALE - 3 * SCALE * SCALE : Int) : ℝ) := by
              exact_mod_cast hbr.2
            push_cast at this; linarith
          have hsplit : (-5 * (sLo : ℝ) ^ 2 + 12 * (sLo : ℝ) * (SCALE : ℝ) - 3 * (SCALE : ℝ) ^ 2 -
              6 * (SCALE : ℝ) * (B.kHi : ℝ) - 12 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (48 * (SCALE : ℝ) ^ 2) =
              (-5 * toR sLo ^ 2 + 12 * toR sLo - 3) / 48 - toR B.kHi / 8 - toR (boxDHi B) / 4 := by
            unfold toR; field_simp [hS.ne']; ring
          have hsub : (-walshS A ^ 2 * 5 + 12 * walshS A - 3) / 48 - walshK A / 8 ≤
              sPartRow A - walshS A ^ 2 / 6 := by
            linarith [sPartRow_ge_b2 hA]
          linarith [hIn.2.2.2.2.2.2.2]
        · rw [if_neg (by simp [hm3])] at hbr
          by_cases hm4 : mode = 4
          · rw [if_pos (by simp [hm4])] at hbr
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
            rcases hbr with ⟨⟨⟨⟨⟨hs32, hp0⟩, hc0⟩, hsq⟩, hbd⟩, hpos⟩
            have hsane0 : boxSane B 0 0 = true := by
              unfold boxSane at hsane ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane ⊢
              exact ⟨⟨hsane.1.1, le_rfl⟩, le_rfl⟩
            have hperm := perm_abs_le_of_sp1 hsane0 hp0 hc0 hsq hbd hA hIn
            have hs23 : walshS A ≤ 3 / 2 := by
              have h1 : (2 * (sHi : ℝ)) ≤ 3 * (SCALE : ℝ) := by exact_mod_cast hs32
              have h2 : toR sHi ≤ 3 / 2 := by unfold toR; rw [div_le_iff₀ hS]; linarith
              linarith
            have hmono : (3 * toR sLo - toR sLo ^ 2) / 24 ≤ (3 * walshS A - walshS A ^ 2) / 24 := by
              nlinarith [hs0, hsLoR]
            have hlt : 0 < (3 * (sLo : ℝ) * (SCALE : ℝ) - (sLo : ℝ) ^ 2 + 72 * (SCALE : ℝ) * (cub1Lo : ℝ) -
                6 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (24 * (SCALE : ℝ) ^ 2) := by
              apply div_pos _ (by positivity)
              have : ((6 * SCALE * boxDHi B : Int) : ℝ) <
                  ((3 * sLo * SCALE - sLo * sLo + 72 * SCALE * cub1Lo : Int) : ℝ) := by
                exact_mod_cast hpos
              push_cast at this; linarith
            have hsplit : (3 * (sLo : ℝ) * (SCALE : ℝ) - (sLo : ℝ) ^ 2 + 72 * (SCALE : ℝ) * (cub1Lo : ℝ) -
                6 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (24 * (SCALE : ℝ) ^ 2) =
                (3 * toR sLo - toR sLo ^ 2) / 24 + 3 * toR cub1Lo - toR (boxDHi B) / 4 := by
              unfold toR; field_simp [hS.ne']; ring
            have hsp1 := sPartRow_eq_sp1 hA
            linarith
          · rw [if_neg (by simp [hm4])] at hbr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
            have hsp := sPartValid_sound hsane hbr.1 hA hIn hs0 hs1 hkCol0 hkCol1
            have hsr : walshS A ^ 2 / 6 ≤ toR sHi ^ 2 / 6 := by
              have h0 := (walshS_mem_Icc hA).1
              nlinarith
            have hlt : 0 < (12 * (SCALE : ℝ) * (sp : ℝ) - 2 * (sHi : ℝ) ^ 2 -
                3 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (12 * (SCALE : ℝ) ^ 2) := by
              apply div_pos _ (by positivity)
              have : ((2 * sHi * sHi + 3 * SCALE * boxDHi B : Int) : ℝ) < ((12 * SCALE * sp : Int) : ℝ) := by
                exact_mod_cast hbr.2
              push_cast at this; linarith
            have hsplit : (12 * (SCALE : ℝ) * (sp : ℝ) - 2 * (sHi : ℝ) ^ 2 -
                3 * (SCALE : ℝ) * (boxDHi B : ℝ)) / (12 * (SCALE : ℝ) ^ 2) =
                toR sp - toR sHi ^ 2 / 6 - toR (boxDHi B) / 4 := by
              unfold toR; field_simp [hS.ne']; ring
            linarith

private lemma tier1Valid_xGap_sound {B : Box4} {sLo sHi : Int} {isSp : Bool}
    {xa xb : SMinLoWit} {maxSp spEx sp : Int} {g2p : G2pWit} {spW : SPartWit} {qw : QColBoxWit}
    (hv : tier1Valid B sLo sHi (.xGap isSp xa xb maxSp spEx sp g2p spW qw) = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    (hkCol0 : toR (0 : Int) ≤ walshK Aᵀ) (hkCol1 : walshK Aᵀ ≤ toR (3 * SCALE)) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  unfold tier1Valid at hv
  rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hv0, hbr⟩
  simp only [Bool.and_eq_true] at hv0
  rcases hv0 with ⟨⟨⟨hsane, hxa⟩, hxb⟩, hqw⟩
  have hxa' := sMinLoValid_sound hxa hA 0 hIn.1
  have hxb' := sMinLoValid_sound hxb hA 1 hIn.2.2.1
  have hqw' := qcolBoxValid_sound hqw hA h21 h10 hIn hs0 hs1
  have hgsq := gapSqLo_le hA hIn hxa' hxb'
  have hqrh := Qrow_add_half_Qcol_le A
  dsimp only at hqrh
  have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
  have hqw'' : Qcol (walshY A) ≤ (qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  by_cases his : isSp = true
  · rw [his] at hbr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
    have hsp' := sPartValid_sound hsane hbr.1 hA hIn hs0 hs1 hkCol0 hkCol1
    have hu := boxULo_le hsane hIn hs0
    have hd := le_boxDHi hA hIn
    have hbm : sPartRow A + walshU A / 4 - 3 / 4 * walshD A +
        3 / 8 * ((rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 1) ^ 2 +
          (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 2) ^ 2 +
          (rowSqNorm4 (walshY A) 1 - rowSqNorm4 (walshY A) 2) ^ 2) -
        3 / 4 * Qcol (walshY A) ≤ bernA2 A := by
      unfold sPartRow
      have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
      linarith only [hqrh, hqm, hD]
    have hposR : 0 < (1728 * (SCALE : ℝ) * (sp : ℝ) + 432 * (SCALE : ℝ) * (boxULo B sLo : ℝ) -
        1296 * (SCALE : ℝ) * (boxDHi B : ℝ) - 3 * (qcolBoxVal qw : ℝ) +
        648 * (gapSqLo B xa.xLo xb.xLo : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) := by
      apply div_pos _ (by positivity)
      have : (0 : ℝ) < ((1728 * SCALE * sp + 432 * SCALE * boxULo B sLo -
          1296 * SCALE * boxDHi B - 3 * qcolBoxVal qw + 648 * gapSqLo B xa.xLo xb.xLo : Int) : ℝ) := by
        exact_mod_cast hbr.2
      push_cast at this; exact this
    have hsplit : (1728 * (SCALE : ℝ) * (sp : ℝ) + 432 * (SCALE : ℝ) * (boxULo B sLo : ℝ) -
        1296 * (SCALE : ℝ) * (boxDHi B : ℝ) - 3 * (qcolBoxVal qw : ℝ) +
        648 * (gapSqLo B xa.xLo xb.xLo : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) =
        toR sp + toR (boxULo B sLo) / 4 - 3 / 4 * toR (boxDHi B) -
          3 / 4 * ((qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2)) +
          3 / 8 * ((gapSqLo B xa.xLo xb.xLo : ℝ) / (SCALE : ℝ) ^ 2) := by
      unfold toR; field_simp [hS.ne']; ring
    linarith only [hposR, hsplit, hsp', hu, hd, hqw'', hgsq, hbm]
  · have hisF : isSp = false := eq_false_of_ne_true his
    rw [hisF] at hbr; simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
    have hmsp := maxSpValid_sound hbr.1.1 hIn
    have hg2p := g2pValid_sound hbr.1.2 hA hs0 hs1 hIn.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hg2p
    have hsd_ineq : -(((walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
        (walshZ A 1 1 - walshZ A 2 2) ^ 2) / 4) ≤ walshS A ^ 2 / 4 - walshD A / 2 := by
      have hSe := walshS_eq_trace_Z A
      have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
      rw [hSe, hD]
      nlinarith only [sq_nonneg (walshZ A 0 0), sq_nonneg (walshZ A 1 1), sq_nonneg (walshZ A 2 2)]
    have hbm : -(maxSp : ℝ) / (4 * (SCALE : ℝ) ^ 2) + walshK A / 2 +
        1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) +
        3 / 8 * ((rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 1) ^ 2 +
          (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 2) ^ 2 +
          (rowSqNorm4 (walshY A) 1 - rowSqNorm4 (walshY A) 2) ^ 2) -
        3 / 4 * Qcol (walshY A) ≤ bernA2 A := by
      have hUD := walshU_eq_D_add_K A
      have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
      have h1 : walshS A ^ 2 / 4 - walshD A / 2 + walshK A / 2 +
          1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) +
          3 / 8 * ((rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 1) ^ 2 +
            (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 2) ^ 2 +
            (rowSqNorm4 (walshY A) 1 - rowSqNorm4 (walshY A) 2) ^ 2) -
          3 / 4 * Qcol (walshY A) ≤ bernA2 A := by
        linarith only [bernA2_ge_row_m3 hA, hqrh, hqm, hUD, hD]
      have hmsp' : -(maxSp : ℝ) / (4 * (SCALE : ℝ) ^ 2) ≤
          -(((walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
            (walshZ A 1 1 - walshZ A 2 2) ^ 2) / 4) := by
        have h4 := div_le_div_of_nonneg_right hmsp (by norm_num : (0 : ℝ) ≤ 4)
        have heq : -(maxSp : ℝ) / (4 * (SCALE : ℝ) ^ 2) = -((maxSp : ℝ) / (SCALE : ℝ) ^ 2 / 4) := by ring
        linarith only [h4, heq]
      linarith only [h1, hsd_ineq, hmsp']
    have hposR : 0 < (-432 * (maxSp : ℝ) + 864 * (SCALE : ℝ) * (B.kLo : ℝ) +
        1728 * (SCALE : ℝ) * (spEx : ℝ) + 648 * (gapSqLo B xa.xLo xb.xLo : ℝ) -
        3 * (qcolBoxVal qw : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) := by
      apply div_pos _ (by positivity)
      have : (0 : ℝ) < ((-432 * maxSp + 864 * SCALE * B.kLo + 1728 * SCALE * spEx +
          648 * gapSqLo B xa.xLo xb.xLo - 3 * qcolBoxVal qw : Int) : ℝ) := by exact_mod_cast hbr.2
      push_cast at this; exact this
    have hsplit : (-432 * (maxSp : ℝ) + 864 * (SCALE : ℝ) * (B.kLo : ℝ) +
        1728 * (SCALE : ℝ) * (spEx : ℝ) + 648 * (gapSqLo B xa.xLo xb.xLo : ℝ) -
        3 * (qcolBoxVal qw : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) =
        -(maxSp : ℝ) / (4 * (SCALE : ℝ) ^ 2) + toR B.kLo / 2 + toR spEx +
          3 / 8 * ((gapSqLo B xa.xLo xb.xLo : ℝ) / (SCALE : ℝ) ^ 2) -
          3 / 4 * ((qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2)) := by
      unfold toR; field_simp [hS.ne']; ring
    have hkLo := hIn.2.2.2.2.2.2.1
    linarith only [hposR, hsplit, hkLo, hg2p, hgsq, hqw'', hbm]

lemma tier1Valid_sound {B : Box4} {sLo sHi : Int} {w : Tier1Wit}
    (hv : tier1Valid B sLo sHi w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS 2
  have hkCol0 : toR (0 : Int) ≤ walshK Aᵀ := by simp [toR]; exact walshK_nonneg Aᵀ
  have hkCol1 : walshK Aᵀ ≤ toR (3 * SCALE) := by
    have h1 := walshS_mem_Icc (isDoublyStochastic_transpose hA)
    have h3 : toR (3 * SCALE) = 3 := by unfold toR; push_cast; field_simp [hS.ne']
    have hu : walshU Aᵀ ≤ toR (uMaxHi (3 * SCALE)) :=
      (walshU_le_uMax (isDoublyStochastic_transpose hA)).trans
        (uMax_le_uMaxHi h1.1 (h1.2.trans_eq h3.symm))
    have hum : uMaxHi (3 * SCALE) = 3 * SCALE := by decide
    have hd : 0 ≤ walshD Aᵀ := by unfold walshD; positivity
    have huk := walshU_eq_D_add_K Aᵀ
    rw [hum] at hu; linarith
  cases w with
  | orthDiag maxSp spEx g2p =>
      unfold tier1Valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨_, hmsp⟩, hg2p⟩, hpos⟩
      have hmsp' := maxSpValid_sound hmsp hIn
      have hg2p' := g2pValid_sound hg2p hA hs0 hs1 hIn.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hg2p'
      have hposR : 0 < (3 * (SCALE : ℝ) * (B.kLo : ℝ) + 12 * (SCALE : ℝ) * (spEx : ℝ) - (maxSp : ℝ)) /
          (12 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : ((maxSp : ℝ)) < ((3 * SCALE * B.kLo + 12 * SCALE * spEx : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; linarith
      have hsplit : (3 * (SCALE : ℝ) * (B.kLo : ℝ) + 12 * (SCALE : ℝ) * (spEx : ℝ) - (maxSp : ℝ)) /
          (12 * (SCALE : ℝ) ^ 2) =
          toR B.kLo / 4 + toR spEx - (maxSp : ℝ) / (12 * (SCALE : ℝ) ^ 2) := by
        unfold toR; field_simp [hS.ne']; ring
      have h1 : walshK A / 4 + 1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) -
          ((walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
            (walshZ A 1 1 - walshZ A 2 2) ^ 2) / 12 ≤ bernA2 A := by
        have hUD := walshU_eq_D_add_K A
        have hDc : walshDcol (walshY A) ≤ walshU A := walshDcol_le_u (walshY A)
        linarith only [bernA2_ge_row_m3 hA, orth_U_sub_Qmat_ge A, orth_diag_diff_identity A, hUD, hDc]
      have hmsp12 : ((walshZ A 0 0 - walshZ A 1 1) ^ 2 + (walshZ A 0 0 - walshZ A 2 2) ^ 2 +
            (walshZ A 1 1 - walshZ A 2 2) ^ 2) / 12 ≤ (maxSp : ℝ) / (12 * (SCALE : ℝ) ^ 2) := by
        have hdiv := div_le_div_of_nonneg_right hmsp' (by norm_num : (0 : ℝ) ≤ 12)
        refine hdiv.trans_eq ?_; ring
      have hkLo := hIn.2.2.2.2.2.2.1
      linarith only [hposR, hsplit, h1, hmsp12, hg2p', hkLo]
  | orthS _ _ _ _ _ _ _ _ => exact tier1Valid_orthS_sound hv hA hIn hs0 hs1 hkCol0 hkCol1
  | h3Corner sp spW pa pb pc qw =>
      unfold tier1Valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨hsane, hsp⟩, hpa⟩, hpb⟩, hpc⟩, hqw⟩, hpos⟩
      have hsp' := sPartValid_sound hsane hsp hA hIn hs0 hs1 hkCol0 hkCol1
      have hpa' := psiIvValid_sound hpa hIn.1 hIn.2.1
      have hpb' := psiIvValid_sound hpb hIn.2.2.1 hIn.2.2.2.1
      have hpc' := psiIvValid_sound hpc hIn.2.2.2.2.1 hIn.2.2.2.2.2.1
      have hqw' := qcolBoxValid_sound hqw hA h21 h10 hIn hs0 hs1
      have hbm := bernA2_ge_sPartRow_H3 hA
      have hposR : 0 < (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) +
          2 * ((pa.p : ℝ) + (pb.p : ℝ) + (pc.p : ℝ)) - 3 * (qcolBoxVal qw : ℝ)) / (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((864 * SCALE * sp + 216 * SCALE * B.kLo + 2 * (pa.p + pb.p + pc.p) -
            3 * qcolBoxVal qw : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) +
          2 * ((pa.p : ℝ) + (pb.p : ℝ) + (pc.p : ℝ)) - 3 * (qcolBoxVal qw : ℝ)) / (864 * (SCALE : ℝ) ^ 2) =
          toR sp + toR B.kLo / 4 +
            ((pa.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) + (pb.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) +
              (pc.p : ℝ) / (432 * (SCALE : ℝ) ^ 2)) -
            3 / 2 * ((qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2)) := by
        unfold toR; field_simp [hS.ne']; ring
      have hpa'' : (pa.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ psiH3 (walshZ A 0 0) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpb'' : (pb.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ psiH3 (walshZ A 1 1) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpc'' : (pc.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ psiH3 (walshZ A 2 2) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hqw'' : Qcol (walshY A) ≤ (qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hkLo := hIn.2.2.2.2.2.2.1
      linarith only [hposR, hsplit, hsp', hpa'', hpb'', hpc'', hqw'', hbm, hkLo]
  | a2U sp spW =>
      unfold tier1Valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hsp' := sPartValid_sound hv.1.1 hv.1.2 hA hIn hs0 hs1 hkCol0 hkCol1
      have hu := le_boxUHi hA hIn hs1
      have hlt : 3 * toR (boxUHi B sHi) < 4 * toR sp := by
        have h1 : ((3 * boxUHi B sHi : Int) : ℝ) < ((4 * sp : Int) : ℝ) := by exact_mod_cast hv.2
        push_cast at h1; unfold toR
        have := div_lt_div_of_pos_right h1 hS
        linarith [show (3 * (boxUHi B sHi : ℝ)) / (SCALE : ℝ) = 3 * ((boxUHi B sHi : ℝ) / (SCALE : ℝ)) by ring,
          show (4 * (sp : ℝ)) / (SCALE : ℝ) = 4 * ((sp : ℝ) / (SCALE : ℝ)) by ring]
      linarith [bernA2_ge_sPartRow_sub_3qU (A := A)]
  | bPair sp spW qrw qw =>
      unfold tier1Valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨hsane, hsp⟩, hqr⟩, hqw⟩, hpos⟩
      have hsp' := sPartValid_sound hsane hsp hA hIn hs0 hs1 hkCol0 hkCol1
      have hqr' := qrowMinValid_sound hqr hA h21 h10 hIn
      have hqw' := qcolBoxValid_sound hqw hA h21 h10 hIn hs0 hs1
      have hu := boxULo_le hsane hIn hs0
      have hposR : 0 < (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (boxULo B sLo : ℝ) -
          3 * ((qrw.qrowHi : ℝ) + (qcolBoxVal qw : ℝ))) / (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((864 * SCALE * sp + 216 * SCALE * boxULo B sLo -
            3 * (qrw.qrowHi + qcolBoxVal qw) : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (boxULo B sLo : ℝ) -
          3 * ((qrw.qrowHi : ℝ) + (qcolBoxVal qw : ℝ))) / (864 * (SCALE : ℝ) ^ 2) =
          toR sp + toR (boxULo B sLo) / 4 -
            3 / 2 * ((qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) + (qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2)) := by
        unfold toR; field_simp [hS.ne']; ring
      have hqr'' : Qrow (walshY A) ≤ (qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hqw'' : Qcol (walshY A) ≤ (qcolBoxVal qw : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
      have hspt : sPartRow A + walshU A / 4 - 3 / 2 * Qmat (walshY A) = bernA2 A := by
        unfold sPartRow; ring
      linarith
  | b2U sp spW qrw =>
      unfold tier1Valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hsane, hsp⟩, hqr⟩, hpos⟩
      have hsp' := sPartValid_sound hsane hsp hA hIn hs0 hs1 hkCol0 hkCol1
      have hqr' := qrowMinValid_sound hqr hA h21 h10 hIn
      have hu := le_boxUHi hA hIn hs1
      have hposR : 0 < (864 * (SCALE : ℝ) * (sp : ℝ) - 3 * (qrw.qrowHi : ℝ) -
          216 * (SCALE : ℝ) * (boxUHi B sHi : ℝ)) / (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((864 * SCALE * sp - 3 * qrw.qrowHi - 216 * SCALE * boxUHi B sHi : Int) : ℝ) := by
          exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (864 * (SCALE : ℝ) * (sp : ℝ) - 3 * (qrw.qrowHi : ℝ) -
          216 * (SCALE : ℝ) * (boxUHi B sHi : ℝ)) / (864 * (SCALE : ℝ) ^ 2) =
          toR sp - 3 / 2 * ((qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2)) - toR (boxUHi B sHi) / 4 := by
        unfold toR; field_simp [hS.ne']; ring
      have hqr'' : Qrow (walshY A) ≤ (qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith [bernA2_ge_sPartRow_sub_Qrow_U (A := A)]
  | lbpPhiT pa pb pc spEx g2p =>
      unfold tier1Valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨hsane, haS⟩, hpa⟩, hpb⟩, hpc⟩, hg2p⟩, hpos⟩
      have ha1 : walshZ A 0 0 ≤ 1 := walshZ_diag_le_one hA 0
      have hb1 : walshZ A 1 1 ≤ 1 := walshZ_diag_le_one hA 1
      have hc1 : walshZ A 2 2 ≤ 1 := walshZ_diag_le_one hA 2
      have hpa' := phiPlusPtValid_sound hpa hIn.1 ha1
      have hpb' := phiPlusPtValid_sound hpb hIn.2.2.1 hb1
      have hpc' := phiPlusPtValid_sound hpc hIn.2.2.2.2.1 hc1
      have hg2p' := g2pValid_sound hg2p hA hs0 hs1 hIn.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hg2p'
      set e2Hi := mulHi B.aHi B.bHi + mulHi B.aHi B.cHi + mulHi B.bHi B.cHi
      set E2 := walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2
      have hE2 : E2 ≤ toR e2Hi := by
        unfold e2Hi; rw [toR_add, toR_add]
        have ha0 := walshZ_diag_nonneg A 0; have hb0 := walshZ_diag_nonneg A 1; have hc0 := walshZ_diag_nonneg A 2
        nlinarith [le_mulHi (a := B.aHi) (b := B.bHi), le_mulHi (a := B.aHi) (b := B.cHi),
          le_mulHi (a := B.bHi) (b := B.cHi), hIn.2.1, hIn.2.2.2.1, hIn.2.2.2.2.2.1]
      have hbm : phiPlus (walshZ A 0 0) + phiPlus (walshZ A 1 1) + phiPlus (walshZ A 2 2) -
          E2 / 4 + walshK A / 8 + 1 / 2 * ∑ i : Fin 4, g3 (∑ j : Fin 4, A i j ^ 2) ≤ bernA2 A := by
        have hrm := bernA2_ge_row_m3 hA
        have hqr := Qrow_le_sum_qStar hA; rw [Fin.sum_univ_three] at hqr
        have hqc := Qcol_le_half_e2_add_quarter_K A; dsimp only at hqc
        have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
        have hUD := walshU_eq_D_add_K A
        have he2 : walshS A ^ 2 = walshD A + 2 * E2 := by
          rw [walshS_eq_trace_Z A]
          have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
          rw [hD]; dsimp only [E2]; ring
        have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
        unfold phiPlus
        linarith only [hrm, hqr, hqc, hqm, hUD, he2, hD]
      have hposR : 0 < (2 * ((pa.p : ℝ) + (pb.p : ℝ) + (pc.p : ℝ)) - 216 * (SCALE : ℝ) * (e2Hi : ℝ) +
          108 * (SCALE : ℝ) * (B.kLo : ℝ) + 864 * (SCALE : ℝ) * (spEx : ℝ)) / (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((2 * (pa.p + pb.p + pc.p) - 216 * SCALE * e2Hi + 108 * SCALE * B.kLo +
            864 * SCALE * spEx : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (2 * ((pa.p : ℝ) + (pb.p : ℝ) + (pc.p : ℝ)) - 216 * (SCALE : ℝ) * (e2Hi : ℝ) +
          108 * (SCALE : ℝ) * (B.kLo : ℝ) + 864 * (SCALE : ℝ) * (spEx : ℝ)) / (864 * (SCALE : ℝ) ^ 2) =
          ((pa.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) + (pb.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) +
            (pc.p : ℝ) / (432 * (SCALE : ℝ) ^ 2)) - toR e2Hi / 4 +
            toR B.kLo / 8 + toR spEx := by
        unfold toR; field_simp [hS.ne']; ring
      have hpa'' : (pa.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ phiPlus (walshZ A 0 0) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpb'' : (pb.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ phiPlus (walshZ A 1 1) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpc'' : (pc.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ phiPlus (walshZ A 2 2) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hkLo := hIn.2.2.2.2.2.2.1
      linarith only [hposR, hsplit, hpa'', hpb'', hpc'', hE2, hkLo, hg2p', hbm]
  | xGap _ _ _ _ _ _ _ _ _ => exact tier1Valid_xGap_sound hv hA h21 h10 hIn hs0 hs1 hkCol0 hkCol1
  | cs1 _ _ _ _ _ _ _ => exact tier1Valid_cs1_sound hv hA h21 h10 hIn hs0 hs1
  | cs2 _ _ _ _ _ _ _ => exact tier1Valid_cs2_sound hv hA h21 h10 hIn hs0 hs1

def colS2Lo (sLo cMin r1 : Int) : Int := max (2 * cMin) (sLo - r1)
def colS2Hi (sHi l1 r1 : Int) : Int := min (2 * r1) (sHi - l1)

def colL3 (sLo cMin r1 r2 dmaxC : Int) : Int :=
  max (max cMin (divFloor (colS2Lo sLo cMin r1 - dmaxC) 2)) (sLo - r1 - r2)

def colR3 (sHi l1 r1 l2 r2 : Int) : Int :=
  min (min r2 (divCeil (colS2Hi sHi l1 r1) 2)) (sHi - l1 - l2)

def colDcolLo (sLo l1 r1 l2 l3 : Int) : Int :=
  let d0 := max (divFloor (sLo * sLo) (3 * SCALE)) (mulLo l1 l1 + mulLo l2 l2 + mulLo l3 l3)
  let rem := max 0 (sLo - r1)
  if 2 * l2 ≤ rem then max d0 (mulLo l1 l1 + divFloor (rem * rem) (2 * SCALE))
  else if l2 + l3 < rem then
    max d0 (mulLo l1 l1 + mulLo l2 l2 + mulLo (max l3 (rem - l2)) (max l3 (rem - l2)))
  else d0

def colDcolHi (B : Box4) (sHi l1 r1 l2 r2 l3 r3 : Int) : Int :=
  min (boxUHi B sHi) (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE)

def colDmaxOk (B : Box4) (sLo sHi cMin l1 r1 dmaxC : Int) : Bool :=
  let s2Lo := colS2Lo sLo cMin r1
  0 ≤ dmaxC && 2 * (boxUHi B sHi * SCALE - l1 * l1) - s2Lo * s2Lo ≤ dmaxC * dmaxC

def colEmptyCell (B : Box4) (sLo sHi cMin l1 r1 l2 r2 dmaxC : Int) : Bool :=
  let s2Lo := colS2Lo sLo cMin r1
  let s2Hi := colS2Hi sHi l1 r1
  if l1 > r1 || l2 > r2 || l2 > r1 || s2Lo > s2Hi ||
      2 * (boxUHi B sHi * SCALE - l1 * l1) < s2Lo * s2Lo then true
  else if !colDmaxOk B sLo sHi cMin l1 r1 dmaxC then false
  else
    let l3 := colL3 sLo cMin r1 r2 dmaxC
    let r3 := colR3 sHi l1 r1 l2 r2
    if l3 > r3 then true
    else
      let dcolLo := colDcolLo sLo l1 r1 l2 l3
      let dcolHi := colDcolHi B sHi l1 r1 l2 r2 l3 r3
      let kColLo := max 0 (boxULo B sLo - dcolHi)
      let kColHi := max 0 (boxUHi B sHi - dcolLo)
      dcolLo > boxUHi B sHi || dcolHi < divFloor (sLo * sLo) (3 * SCALE) || kColHi < kColLo

def colGeomValid (B : Box4) (sLo sHi cMin l1 r1 l2 r2 dmaxC : Int) : Bool :=
  0 ≤ cMin && 0 ≤ l1 && 0 ≤ l2 && l1 ≤ r1 && l2 ≤ r2 && l2 ≤ r1 &&
  colS2Lo sLo cMin r1 ≤ colS2Hi sHi l1 r1 &&
  colDmaxOk B sLo sHi cMin l1 r1 dmaxC &&
  (let l3 := colL3 sLo cMin r1 r2 dmaxC
   let r3 := colR3 sHi l1 r1 l2 r2
   0 ≤ l3 && l3 ≤ r3 && r3 ≤ SCALE)

lemma col_k_transpose_eq (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshK Aᵀ = walshU A - walshDcol (walshY A) := by
  have h1 := walshU_eq_D_add_K Aᵀ
  have hD : walshD Aᵀ = walshDcol (walshY A) := by
    simp only [walshD, walshDcol, walshZ, walshY_transpose, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
  linarith [walshU_transpose A]

private lemma col_geom_basics {B : Box4} {sLo sHi cMin l1 r1 l2 r2 dmaxC : Int}
    (_hsane : boxSane B sLo sHi = true) (hcMin0 : 0 ≤ cMin)
    (hl10 : 0 ≤ l1) (_hl20 : 0 ≤ l2) (_hlr1 : l1 ≤ r1) (_hlr2 : l2 ≤ r2) (_hl2r1 : l2 ≤ r1)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    {σ : Equiv.Perm (Fin 3)}
    (hsort : ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
             ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0))
    (hcMin_all : ∀ j : Fin 3, toR cMin ≤ ((walshY A)ᵀ * walshY A) j j)
    (hc0 : toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ∧
           ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1)
    (hc1 : toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
           ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2) :
    let C1 := ((walshY A)ᵀ * walshY A) (σ 1) (σ 1)
    let C2 := ((walshY A)ᵀ * walshY A) (σ 2) (σ 2)
    let s2Lo := colS2Lo sLo cMin r1
    let s2Hi := colS2Hi sHi l1 r1
    toR s2Lo ≤ C1 + C2 ∧ C1 + C2 ≤ toR s2Hi ∧
    s2Lo ≤ s2Hi ∧
    (C1 - C2) ^ 2 ≤ 2 * (toR (boxUHi B sHi) - toR l1 ^ 2) - toR s2Lo ^ 2 ∧
    toR s2Lo ^ 2 ≤ 2 * (toR (boxUHi B sHi) - toR l1 ^ 2) ∧
    (colDmaxOk B sLo sHi cMin l1 r1 dmaxC = true →
      toR (colL3 sLo cMin r1 r2 dmaxC) ≤ C2 ∧ C2 ≤ toR (colR3 sHi l1 r1 l2 r2)) := by
  intro C1 C2 s2Lo s2Hi
  set C0 := ((walshY A)ᵀ * walshY A) (σ 0) (σ 0)
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hSC : walshS A = C0 + C1 + C2 := by
    rw [walshS_eq_sum_col, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hDc : walshDcol (walshY A) = C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    unfold walshDcol; rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hs2_lo : toR s2Lo ≤ C1 + C2 := by
    unfold s2Lo colS2Lo
    rcases max_cases (2 * cMin) (sLo - r1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, show toR (2 * cMin) = 2 * toR cMin by unfold toR; push_cast; ring]
      linarith [hcMin_all (σ 1), hcMin_all (σ 2)]
    · rw [hm, toR_sub]; linarith [hs0, hc0.2, hSC]
  have hs2_hi : C1 + C2 ≤ toR s2Hi := by
    unfold s2Hi colS2Hi
    rcases min_cases (2 * r1) (sHi - l1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, show toR (2 * r1) = 2 * toR r1 by unfold toR; push_cast; ring]
      linarith [hsort.2, hsort.1, hc0.2]
    · rw [hm, toR_sub]; linarith [hs1, hc0.1, hSC]
  have hs2_le : s2Lo ≤ s2Hi := by
    have h1 := hs2_lo.trans hs2_hi
    unfold toR at h1
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp h1
  have hu_hi := (walshDcol_le_u (walshY A)).trans (le_boxUHi hA hIn hs1)
  have hl1_sq : toR l1 ^ 2 ≤ C0 ^ 2 := by
    have := toR_nonneg_of_int hl10; nlinarith [hc0.1]
  have hs2Lo_nn : 0 ≤ toR s2Lo := by
    have : 0 ≤ s2Lo := le_trans (by omega : 0 ≤ 2 * cMin) (le_max_left _ _)
    exact toR_nonneg_of_int this
  have hs2Lo_sq : toR s2Lo ^ 2 ≤ (C1 + C2) ^ 2 := by nlinarith [hs2_lo]
  have hvar : (C1 - C2) ^ 2 ≤ 2 * (toR (boxUHi B sHi) - toR l1 ^ 2) - toR s2Lo ^ 2 := by
    have hid : (C1 - C2) ^ 2 = 2 * (C1 ^ 2 + C2 ^ 2) - (C1 + C2) ^ 2 := by ring
    linarith [hDc, hu_hi, hl1_sq, hs2Lo_sq]
  have hdiff_nn : 0 ≤ 2 * (toR (boxUHi B sHi) - toR l1 ^ 2) - toR s2Lo ^ 2 :=
    (sq_nonneg (C1 - C2)).trans hvar
  refine ⟨hs2_lo, hs2_hi, hs2_le, hvar, by linarith, fun hdm => ?_⟩
  unfold colDmaxOk at hdm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm
  have hd_sq : C1 - C2 ≤ toR dmaxC := by
    have hnn_d : 0 ≤ toR dmaxC := toR_nonneg_of_int hdm.1
    have h1 : ((2 * (boxUHi B sHi * SCALE - l1 * l1) - s2Lo * s2Lo : Int) : ℝ) ≤
        ((dmaxC * dmaxC : Int) : ℝ) := by exact_mod_cast hdm.2
    push_cast at h1
    have hdiv := div_le_div_of_nonneg_right h1 (pow_pos hS 2).le
    have hbd : 2 * (toR (boxUHi B sHi) - toR l1 ^ 2) - toR s2Lo ^ 2 ≤ toR dmaxC ^ 2 := by
      unfold toR
      nlinarith [show (2 * ((boxUHi B sHi : ℝ) * (SCALE : ℝ) - (l1 : ℝ) * (l1 : ℝ)) -
          (s2Lo : ℝ) * (s2Lo : ℝ)) / (SCALE : ℝ) ^ 2 =
          2 * ((boxUHi B sHi : ℝ) / (SCALE : ℝ) - ((l1 : ℝ) / (SCALE : ℝ)) ^ 2) -
          ((s2Lo : ℝ) / (SCALE : ℝ)) ^ 2 by field_simp [hS.ne'],
        show ((dmaxC : ℝ) * (dmaxC : ℝ)) / (SCALE : ℝ) ^ 2 =
          ((dmaxC : ℝ) / (SCALE : ℝ)) ^ 2 by ring]
    have hnn12 : 0 ≤ C1 - C2 := by linarith [hsort.1]
    nlinarith [hvar.trans hbd]
  constructor
  · unfold colL3
    rcases max_cases (max cMin (divFloor (s2Lo - dmaxC) 2)) (sLo - r1 - r2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      rcases max_cases cMin (divFloor (s2Lo - dmaxC) 2) with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · rw [hm2]; exact hcMin_all (σ 2)
      · rw [hm2]
        have hfl : toR (divFloor (s2Lo - dmaxC) 2) ≤ (toR s2Lo - toR dmaxC) / 2 := by
          have h1 : ((divFloor (s2Lo - dmaxC) 2 * 2 : Int) : ℝ) ≤ ((s2Lo - dmaxC : Int) : ℝ) := by
            exact_mod_cast divFloor_mul_le (by norm_num : (0 : Int) < 2)
          push_cast at h1; unfold toR
          have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (SCALE : ℝ))
          linarith [show ((divFloor (s2Lo - dmaxC) 2 : ℝ) * 2) / (2 * (SCALE : ℝ)) =
              (divFloor (s2Lo - dmaxC) 2 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
            show ((s2Lo : ℝ) - (dmaxC : ℝ)) / (2 * (SCALE : ℝ)) =
              ((s2Lo : ℝ) / (SCALE : ℝ) - (dmaxC : ℝ) / (SCALE : ℝ)) / 2 by ring]
        linarith
    · rw [hm, toR_sub, toR_sub]; linarith [hs0, hc0.2, hc1.2, hSC]
  · unfold colR3
    rcases min_cases (min r2 (divCeil s2Hi 2)) (sHi - l1 - l2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      rcases min_cases r2 (divCeil s2Hi 2) with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · rw [hm2]; linarith [hsort.1, hc1.2]
      · rw [hm2]
        have hcl : (toR s2Hi) / 2 ≤ toR (divCeil s2Hi 2) := by
          have h1 : (s2Hi : ℝ) ≤ ((divCeil s2Hi 2 * 2 : Int) : ℝ) := by
            exact_mod_cast le_divCeil_mul (by norm_num : (0 : Int) < 2)
          push_cast at h1; unfold toR
          have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (SCALE : ℝ))
          linarith [show ((divCeil s2Hi 2 : ℝ) * 2) / (2 * (SCALE : ℝ)) =
              (divCeil s2Hi 2 : ℝ) / (SCALE : ℝ) by field_simp [hS.ne'],
            show (s2Hi : ℝ) / (2 * (SCALE : ℝ)) = ((s2Hi : ℝ) / (SCALE : ℝ)) / 2 by ring]
        linarith [hsort.1]
    · rw [hm, toR_sub, toR_sub]; linarith [hs1, hc0.1, hc1.1, hSC]

lemma colDcolLo_le {sLo l1 r1 l2 l3 : Int} (hsLo0 : 0 ≤ sLo) (hl10 : 0 ≤ l1) (hl20 : 0 ≤ l2) (hl30 : 0 ≤ l3)
    {C0 C1 C2 : ℝ} (hS : C0 + C1 + C2 ≥ toR sLo)
    (hc0 : toR l1 ≤ C0 ∧ C0 ≤ toR r1) (hc1 : toR l2 ≤ C1) (hc2 : toR l3 ≤ C2) :
    toR (colDcolLo sLo l1 r1 l2 l3) ≤ C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hsR : 0 ≤ toR sLo := toR_nonneg_of_int hsLo0
  have hl1R : 0 ≤ toR l1 := toR_nonneg_of_int hl10
  have hl2R : 0 ≤ toR l2 := toR_nonneg_of_int hl20
  have hl3R : 0 ≤ toR l3 := toR_nonneg_of_int hl30
  have hsum_sq : toR (divFloor (sLo * sLo) (3 * SCALE)) ≤ C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    have hp : (0 : Int) < 3 * SCALE := by have := scale_pos_int; omega
    have hfl := divFloor_le hp (n := sLo * sLo)
    push_cast at hfl
    have h1 : toR (divFloor (sLo * sLo) (3 * SCALE)) ≤ toR sLo ^ 2 / 3 := by
      unfold toR
      have hdiv := div_le_div_of_nonneg_right hfl hS_pos.le
      refine hdiv.trans_eq ?_; field_simp [hS_pos.ne']
    have h2 : toR sLo ^ 2 ≤ (C0 + C1 + C2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (C0 - C1), sq_nonneg (C0 - C2), sq_nonneg (C1 - C2)]
  have hbox_sq : toR (mulLo l1 l1 + mulLo l2 l2 + mulLo l3 l3) ≤ C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    rw [toR_add, toR_add]
    have hm1 := mulLo_le (a := l1) (b := l1)
    have hm2 := mulLo_le (a := l2) (b := l2)
    have hm3 := mulLo_le (a := l3) (b := l3)
    nlinarith [hc0.1, hc1, hc2]
  have hd0 : toR (max (divFloor (sLo * sLo) (3 * SCALE)) (mulLo l1 l1 + mulLo l2 l2 + mulLo l3 l3)) ≤
      C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    rcases max_cases (divFloor (sLo * sLo) (3 * SCALE)) (mulLo l1 l1 + mulLo l2 l2 + mulLo l3 l3) with
      ⟨hm, _⟩ | ⟨hm, _⟩ <;> [rw [hm]; rw [hm]] <;> assumption
  unfold colDcolLo
  dsimp only
  set rem := max 0 (sLo - r1)
  have hrem0 : 0 ≤ toR rem := toR_nonneg_of_int (le_max_left _ _)
  have hrem : toR rem ≤ C1 + C2 := by
    unfold rem
    rcases max_cases 0 (sLo - r1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; simp [toR]; linarith
    · rw [hm, toR_sub]; linarith [hS, hc0.2]
  have hc0_sq : toR (mulLo l1 l1) ≤ C0 ^ 2 := by
    have := mulLo_le (a := l1) (b := l1); nlinarith [hc0.1]
  by_cases h2l : 2 * l2 ≤ rem
  · rw [if_pos h2l]
    have hd23 : toR (divFloor (rem * rem) (2 * SCALE)) ≤ C1 ^ 2 + C2 ^ 2 := by
      have hp : (0 : Int) < 2 * SCALE := by have := scale_pos_int; omega
      have hfl := divFloor_le hp (n := rem * rem)
      push_cast at hfl
      have h1 : toR (divFloor (rem * rem) (2 * SCALE)) ≤ toR rem ^ 2 / 2 := by
        unfold toR
        have hdiv := div_le_div_of_nonneg_right hfl hS_pos.le
        refine hdiv.trans_eq ?_; field_simp [hS_pos.ne']
      nlinarith [sq_nonneg (C1 - C2)]
    rcases max_cases (max (divFloor (sLo * sLo) (3 * SCALE)) (mulLo l1 l1 + mulLo l2 l2 + mulLo l3 l3))
        (mulLo l1 l1 + divFloor (rem * rem) (2 * SCALE)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hd0
    · rw [hm, toR_add]; linarith
  · rw [if_neg h2l]
    by_cases hsum23 : l2 + l3 < rem
    · rw [if_pos hsum23]
      have h2lR : toR rem < 2 * toR l2 := by
        have : ((rem : ℝ)) < ((2 * l2 : Int) : ℝ) := by exact_mod_cast (by omega : rem < 2 * l2)
        push_cast at this; unfold toR
        have := div_lt_div_of_pos_right this hS_pos
        linarith [show (2 * (l2 : ℝ)) / (SCALE : ℝ) = 2 * ((l2 : ℝ) / (SCALE : ℝ)) by ring]
      set c3m := max l3 (rem - l2)
      have hc3m_nn : 0 ≤ toR c3m := toR_nonneg_of_int (le_max_left _ _ |>.trans' hl30)
      have hc3m_sq : toR (mulLo l2 l2 + mulLo c3m c3m) ≤ C1 ^ 2 + C2 ^ 2 := by
        have hm2 := mulLo_le (a := l2) (b := l2)
        have hm3 := mulLo_le (a := c3m) (b := c3m)
        rcases max_cases l3 (rem - l2) with ⟨hm, hle⟩ | ⟨hm, _⟩
        · have : toR c3m ≤ C2 := by unfold c3m; rw [hm]; exact hc2
          rw [toR_add]; nlinarith [hc1]
        · have hrl : toR c3m = toR rem - toR l2 := by unfold c3m; rw [hm, toR_sub]
          have hc23_le : toR c3m ≤ toR l2 := by linarith
          have hc12 : toR l2 + toR c3m ≤ C1 + C2 := by linarith
          have hid : C1 ^ 2 + C2 ^ 2 - (toR l2 ^ 2 + toR c3m ^ 2) =
              2 * (toR l2 - toR c3m) * (C1 - toR l2) +
              2 * toR c3m * (C1 + C2 - toR l2 - toR c3m) +
              (C1 - toR l2) ^ 2 + (C2 - toR c3m) ^ 2 := by ring
          have hdiff : toR l2 ^ 2 + toR c3m ^ 2 ≤ C1 ^ 2 + C2 ^ 2 := by
            have ht1 : 0 ≤ 2 * (toR l2 - toR c3m) * (C1 - toR l2) :=
              mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
            have ht2 : 0 ≤ 2 * toR c3m * (C1 + C2 - toR l2 - toR c3m) :=
              mul_nonneg (mul_nonneg (by norm_num) hc3m_nn) (by linarith)
            linarith only [hid, ht1, ht2, sq_nonneg (C1 - toR l2), sq_nonneg (C2 - toR c3m)]
          rw [toR_add]; nlinarith
      rcases max_cases (max (divFloor (sLo * sLo) (3 * SCALE)) (mulLo l1 l1 + mulLo l2 l2 + mulLo l3 l3))
          (mulLo l1 l1 + mulLo l2 l2 + mulLo c3m c3m) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact hd0
      · rw [hm, toR_add, toR_add]; rw [toR_add] at hc3m_sq; linarith
    · rw [if_neg hsum23]; exact hd0

lemma colEmptyCell_absurd {B : Box4} {sLo sHi cMin l1 r1 l2 r2 dmaxC : Int}
    (hsane : boxSane B sLo sHi = true) (hcMin0 : 0 ≤ cMin)
    (hl10 : 0 ≤ l1) (hl20 : 0 ≤ l2)
    (hemp : colEmptyCell B sLo sHi cMin l1 r1 l2 r2 dmaxC = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (hIn : realInBox A B)
    (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    {σ : Equiv.Perm (Fin 3)}
    (hsort : ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
             ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0))
    (hcMin_all : ∀ j : Fin 3, toR cMin ≤ ((walshY A)ᵀ * walshY A) j j)
    (hc0 : toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ∧
           ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1)
    (hc1 : toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
           ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2) : False := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  set C0 := ((walshY A)ᵀ * walshY A) (σ 0) (σ 0)
  set C1 := ((walshY A)ᵀ * walshY A) (σ 1) (σ 1)
  set C2 := ((walshY A)ᵀ * walshY A) (σ 2) (σ 2)
  have hSC : walshS A = C0 + C1 + C2 := by
    rw [walshS_eq_sum_col, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hDc : walshDcol (walshY A) = C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    unfold walshDcol; rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hlr1 : l1 ≤ r1 := by
    by_contra hc; push Not at hc
    have : toR r1 < toR l1 := (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast hc)
    linarith [hc0.1, hc0.2]
  have hlr2 : l2 ≤ r2 := by
    by_contra hc; push Not at hc
    have : toR r2 < toR l2 := (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast hc)
    linarith [hc1.1, hc1.2]
  have hl2r1 : l2 ≤ r1 := by
    by_contra hc; push Not at hc
    have : toR r1 < toR l2 := (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast hc)
    linarith [hc1.1, hsort.2, hc0.2]
  have hs2Lo_bd : toR (colS2Lo sLo cMin r1) ≤ C1 + C2 := by
    unfold colS2Lo
    rcases max_cases (2 * cMin) (sLo - r1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, show toR (2 * cMin) = 2 * toR cMin by unfold toR; push_cast; ring]
      linarith [hcMin_all (σ 1), hcMin_all (σ 2)]
    · rw [hm, toR_sub]; linarith [hs0, hc0.2, hSC]
  have hs2Hi_bd : C1 + C2 ≤ toR (colS2Hi sHi l1 r1) := by
    unfold colS2Hi
    rcases min_cases (2 * r1) (sHi - l1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, show toR (2 * r1) = 2 * toR r1 by unfold toR; push_cast; ring]
      linarith [hsort.2, hsort.1, hc0.2]
    · rw [hm, toR_sub]; linarith [hs1, hc0.1, hSC]
  unfold colEmptyCell at hemp
  dsimp only at hemp
  by_cases hc1b : l1 > r1 ∨ l2 > r2 ∨ l2 > r1 ∨ colS2Lo sLo cMin r1 > colS2Hi sHi l1 r1 ∨
      2 * (boxUHi B sHi * SCALE - l1 * l1) < colS2Lo sLo cMin r1 * colS2Lo sLo cMin r1
  · rcases hc1b with h | h | h | h | h
    · omega
    · omega
    · omega
    · have : toR (colS2Hi sHi l1 r1) < toR (colS2Lo sLo cMin r1) :=
        (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
      linarith
    · have hu := (walshDcol_le_u (walshY A)).trans (le_boxUHi hA hIn hs1)
      have hs2Lo_nn : 0 ≤ toR (colS2Lo sLo cMin r1) :=
        toR_nonneg_of_int (le_trans (by omega : 0 ≤ 2 * cMin) (le_max_left _ _))
      have h1 : ((2 * (boxUHi B sHi * SCALE - l1 * l1) : Int) : ℝ) <
          ((colS2Lo sLo cMin r1 * colS2Lo sLo cMin r1 : Int) : ℝ) := by exact_mod_cast h
      push_cast at h1
      have hdiv := div_lt_div_of_pos_right h1 (pow_pos hS 2)
      have h2 : 2 * (toR (boxUHi B sHi) - toR l1 ^ 2) < toR (colS2Lo sLo cMin r1) ^ 2 := by
        unfold toR
        nlinarith [show (2 * ((boxUHi B sHi : ℝ) * (SCALE : ℝ) - (l1 : ℝ) * (l1 : ℝ))) / (SCALE : ℝ) ^ 2 =
            2 * ((boxUHi B sHi : ℝ) / (SCALE : ℝ) - ((l1 : ℝ) / (SCALE : ℝ)) ^ 2) by
              field_simp [hS.ne'],
          show ((colS2Lo sLo cMin r1 : ℝ) * (colS2Lo sLo cMin r1 : ℝ)) / (SCALE : ℝ) ^ 2 =
            ((colS2Lo sLo cMin r1 : ℝ) / (SCALE : ℝ)) ^ 2 by ring]
      have hl1_sq : toR l1 ^ 2 ≤ C0 ^ 2 := by
        have := toR_nonneg_of_int hl10; nlinarith [hc0.1]
      have hs2Lo_sq : toR (colS2Lo sLo cMin r1) ^ 2 ≤ (C1 + C2) ^ 2 := by nlinarith [hs2Lo_bd]
      have hvar : 0 ≤ 2 * (C1 ^ 2 + C2 ^ 2) - (C1 + C2) ^ 2 := by
        have hid : 2 * (C1 ^ 2 + C2 ^ 2) - (C1 + C2) ^ 2 = (C1 - C2) ^ 2 := by ring
        rw [hid]; exact sq_nonneg _
      linarith [hDc]
  · push Not at hc1b
    have hcond1 : (l1 > r1 || l2 > r2 || l2 > r1 || colS2Lo sLo cMin r1 > colS2Hi sHi l1 r1 ||
        2 * (boxUHi B sHi * SCALE - l1 * l1) < colS2Lo sLo cMin r1 * colS2Lo sLo cMin r1) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨⟨⟨⟨hc1b.1, hc1b.2.1⟩, hc1b.2.2.1⟩, hc1b.2.2.2.1⟩, hc1b.2.2.2.2⟩
    rw [if_neg (by simp [hcond1])] at hemp
    by_cases hdmax : colDmaxOk B sLo sHi cMin l1 r1 dmaxC = true
    · rw [if_neg (by simp [hdmax])] at hemp
      have hgb := col_geom_basics (dmaxC := dmaxC) hsane hcMin0 hl10 hl20 hlr1 hlr2 hl2r1 hA hIn hs0 hs1
        hsort hcMin_all hc0 hc1
      obtain ⟨hl3_le, hC2_r3⟩ := hgb.2.2.2.2.2 hdmax
      set l3 := colL3 sLo cMin r1 r2 dmaxC
      set r3 := colR3 sHi l1 r1 l2 r2
      by_cases hl3r3 : l3 > r3
      · have : toR r3 < toR l3 := (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast hl3r3)
        linarith
      · have hl3_le_r3 : l3 ≤ r3 := not_lt.mp hl3r3
        rw [if_neg (by simp [hl3r3])] at hemp
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hemp
        have hsLo0 : 0 ≤ sLo := by
          unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane; exact hsane.1.2
        have hl30 : 0 ≤ l3 := by
          unfold l3 colL3
          exact le_trans (le_trans hcMin0 (le_max_left _ _)) (le_max_left _ _)
        have hdcolLo_le := colDcolLo_le hsLo0 hl10 hl20 hl30 (by linarith [hSC]) hc0 hc1.1 hl3_le
        rw [← hDc] at hdcolLo_le
        have hu_hi := (walshDcol_le_u (walshY A)).trans (le_boxUHi hA hIn hs1)
        have hd12 := dcol12Hi_sound hl10 hl20 hl30 hc0.1 hc0.2 hc1.1 hc1.2 hl3_le hC2_r3
          (by linarith only [hs1, hSC])
        rw [← hDc] at hd12
        have hdceil : walshDcol (walshY A) ≤ toR (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE) := by
          have hc : ((dcol12Hi l1 r1 l2 r2 l3 r3 sHi : Int) : ℝ) ≤
              ((divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE * SCALE : Int) : ℝ) := by
            exact_mod_cast le_divCeil_mul scale_pos_int
          push_cast at hc
          have hdiv := div_le_div_of_nonneg_right hc (pow_pos hS 2).le
          have h1 := div_le_div_of_nonneg_right hd12 (pow_pos hS 2).le
          unfold toR
          have heq1 : ((SCALE : ℝ) ^ 2 * walshDcol (walshY A)) / (SCALE : ℝ) ^ 2 = walshDcol (walshY A) := by
            field_simp [hS.ne']
          have heq2 : ((divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE : ℝ) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 =
              (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE : ℝ) / (SCALE : ℝ) := by
            field_simp [hS.ne']
          linarith
        have hdcolHi_ge : walshDcol (walshY A) ≤ toR (colDcolHi B sHi l1 r1 l2 r2 l3 r3) := by
          unfold colDcolHi
          rcases min_cases (boxUHi B sHi) (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rw [hm] <;> [exact hu_hi; exact hdceil]
        have hsfl_le : toR (divFloor (sLo * sLo) (3 * SCALE)) ≤ walshDcol (walshY A) := by
          have hfl : ((divFloor (sLo * sLo) (3 * SCALE) * (3 * SCALE) : Int) : ℝ) ≤ ((sLo * sLo : Int) : ℝ) := by
            exact_mod_cast divFloor_mul_le (by have := scale_pos_int; omega : 0 < 3 * SCALE)
          push_cast at hfl
          have hdiv := div_le_div_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ 3 * (SCALE : ℝ) ^ 2)
          have h1 : toR (divFloor (sLo * sLo) (3 * SCALE)) ≤ toR sLo ^ 2 / 3 := by
            unfold toR
            have heq1 : ((divFloor (sLo * sLo) (3 * SCALE) : ℝ) * (3 * (SCALE : ℝ))) / (3 * (SCALE : ℝ) ^ 2) =
                (divFloor (sLo * sLo) (3 * SCALE) : ℝ) / (SCALE : ℝ) := by field_simp [hS.ne']
            have heq2 : ((sLo : ℝ) * (sLo : ℝ)) / (3 * (SCALE : ℝ) ^ 2) = ((sLo : ℝ) / (SCALE : ℝ)) ^ 2 / 3 := by ring
            linarith
          have hsLoR := toR_nonneg_of_int hsLo0
          have hs_sq : toR sLo ^ 2 ≤ (C0 + C1 + C2) ^ 2 := by nlinarith only [hsLoR, hs0, hSC]
          have hcs : (C0 + C1 + C2) ^ 2 ≤ 3 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) := by
            nlinarith only [sq_nonneg (C0 - C1), sq_nonneg (C0 - C2), sq_nonneg (C1 - C2)]
          rw [hDc]; linarith only [h1, hs_sq, hcs]
        have hkColLo_le : toR (max 0 (boxULo B sLo - colDcolHi B sHi l1 r1 l2 r2 l3 r3)) ≤ walshK Aᵀ := by
          rw [col_k_transpose_eq]
          rcases max_cases (0 : Int) (boxULo B sLo - colDcolHi B sHi l1 r1 l2 r2 l3 r3) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; simp only [toR, Int.cast_zero, zero_div]
            have hkn := walshK_nonneg Aᵀ; rw [col_k_transpose_eq] at hkn; exact hkn
          · rw [hm, toR_sub]; linarith only [boxULo_le hsane hIn hs0, hdcolHi_ge]
        have hkColHi_ge : walshK Aᵀ ≤ toR (max 0 (boxUHi B sHi - colDcolLo sLo l1 r1 l2 l3)) := by
          rw [col_k_transpose_eq]
          have hsub : walshU A - walshDcol (walshY A) ≤ toR (boxUHi B sHi - colDcolLo sLo l1 r1 l2 l3) := by
            rw [toR_sub]; linarith only [le_boxUHi hA hIn hs1, hdcolLo_le]
          exact hsub.trans (toR_mono (le_max_right _ _))
        rcases hemp with (h | h) | h
        · have hlt : toR (boxUHi B sHi) < toR (colDcolLo sLo l1 r1 l2 l3) :=
            (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
          linarith only [hlt, hdcolLo_le, hu_hi]
        · have hlt : toR (colDcolHi B sHi l1 r1 l2 r2 l3 r3) < toR (divFloor (sLo * sLo) (3 * SCALE)) :=
            (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
          linarith only [hlt, hdcolHi_ge, hsfl_le]
        · have hlt : toR (max 0 (boxUHi B sHi - colDcolLo sLo l1 r1 l2 l3)) <
              toR (max 0 (boxULo B sLo - colDcolHi B sHi l1 r1 l2 r2 l3 r3)) :=
            (div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast h)
          linarith only [hlt, hkColLo_le, hkColHi_ge]
    · rw [if_pos (by simp [hdmax])] at hemp
      simp at hemp

inductive QColCellWit where
  | box (qb : QColBoxWit)
  | dcol3 (qcolUb : Int)
  | sum3 (qcolUb q0 t0 q1 t1 q2 t2 : Int)
  | chk2 (qcolUb q0 t0 q23 : Int) (cs : List Chk2Case)
  deriving Repr, DecidableEq

def qColCellVal : QColCellWit → Int
  | .box qb => qcolBoxVal qb
  | .dcol3 q => q
  | .sum3 q _ _ _ _ _ _ => q
  | .chk2 q _ _ _ _ => q

def qColCellValid (B : Box4) (sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi : Int) : QColCellWit → Bool
  | .box qb => qcolBoxValid B sLo sHi qb
  | .dcol3 q => decide (144 * SCALE * dcolHi ≤ q)
  | .sum3 q q0 t0 q1 t1 q2 t2 =>
      qStarIvValid l1 r1 q0 t0 && qStarIvValid l2 r2 q1 t1 &&
      qStarIvValid l3 r3 q2 t2 && decide (q0 + q1 + q2 ≤ q)
  | .chk2 q q0 t0 q23 cs =>
      qStarIvValid l1 r1 q0 t0 &&
      chk2FullValid l2 r2 l3 r3 (colS2Lo sLo cMin r1) (colS2Hi sHi l1 r1) q23 cs &&
      decide (q0 + q23 ≤ q)

lemma qColCellValid_sound {B : Box4} {sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi : Int}
    {qcw : QColCellWit}
    (hv : qColCellValid B sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi qcw = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    {σ : Equiv.Perm (Fin 3)}
    (hsort : ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
             ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0))
    (hc0 : toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ∧
           ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1)
    (hc1 : toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
           ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2)
    (hc2 : toR l3 ≤ ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ∧
           ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ toR r3)
    (hs2_0 : toR (colS2Lo sLo cMin r1) ≤
      ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) + ((walshY A)ᵀ * walshY A) (σ 2) (σ 2))
    (hs2_1 : ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) + ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤
      toR (colS2Hi sHi l1 r1))
    (hdcol1 : walshDcol (walshY A) ≤ toR dcolHi) :
    432 * (SCALE : ℝ) ^ 2 * Qcol (walshY A) ≤ (qColCellVal qcw : ℝ) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  cases qcw with
  | box qb => exact qcolBoxValid_sound hv hA h21 h10 hIn hs0 hs1
  | dcol3 q =>
      dsimp only [qColCellValid, qColCellVal] at hv ⊢
      simp only [decide_eq_true_eq] at hv
      have hQc : 3 * Qcol (walshY A) ≤ walshDcol (walshY A) := by
        have hdiff : walshDcol (walshY A) - 3 * Qcol (walshY A) =
            1 / 2 * ∑ j : Fin 3,
              ((walshY A 0 j ^ 2 - walshY A 1 j ^ 2) ^ 2 +
               (walshY A 0 j ^ 2 - walshY A 2 j ^ 2) ^ 2 +
               (walshY A 1 j ^ 2 - walshY A 2 j ^ 2) ^ 2) := by
          simp only [walshDcol, Qcol, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          ring
        have hnn : 0 ≤ walshDcol (walshY A) - 3 * Qcol (walshY A) := by
          rw [hdiff]; positivity
        linarith
      have h1 : ((144 * SCALE * dcolHi : Int) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hv
      push_cast at h1
      have h2 : 144 * (SCALE : ℝ) ^ 2 * walshDcol (walshY A) ≤ 144 * (SCALE : ℝ) * (dcolHi : ℝ) := by
        unfold toR at hdcol1
        have hmul := mul_le_mul_of_nonneg_left hdcol1 (by positivity : 0 ≤ 144 * (SCALE : ℝ) ^ 2)
        refine hmul.trans_eq ?_; field_simp [hS.ne']
      have h3 : 432 * (SCALE : ℝ) ^ 2 * Qcol (walshY A) ≤ 144 * (SCALE : ℝ) ^ 2 * walshDcol (walshY A) := by
        nlinarith [hQc]
      linarith
  | sum3 q q0 t0 q1 t1 q2 t2 =>
      dsimp only [qColCellValid, qColCellVal] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hq0, hq1⟩, hq2⟩, hsum⟩
      have hQ := Qcol_le_sum_qStar hA
      rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at hQ
      have hb0 := qStarIvValid_sound hq0 hc0.1 hc0.2
      have hb1 := qStarIvValid_sound hq1 hc1.1 hc1.2
      have hb2 := qStarIvValid_sound hq2 hc2.1 hc2.2
      have hle : ((q0 + q1 + q2 : Int) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hsum
      push_cast at hle
      have hmul := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
      linarith
  | chk2 q q0 t0 q23 cs =>
      dsimp only [qColCellValid, qColCellVal] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hq0, hchk⟩, hsum⟩
      have hQ := Qcol_le_sum_qStar hA
      rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at hQ
      have hb0 := qStarIvValid_sound hq0 hc0.1 hc0.2
      have hb23 := chk2FullValid_sound hchk hc1.1 hc1.2 hc2.1 hc2.2 hsort.1 hs2_0 hs2_1
      have hle : ((q0 + q23 : Int) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hsum
      push_cast at hle
      have hmul := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 432 * (SCALE : ℝ) ^ 2)
      linarith

inductive ColIntWit where
  | s4Lin (w : S4LinWit)
  | s4Ray (w : S4RayWit)
  | rowMain (sp : Int) (spW : SPartWit) (qrw : QrowMinWit) (qcw : QColCellWit)
  | rowPcol (sp : Int) (spW : SPartWit) (qrw : QrowMinWit)
      (p0 q0 t0 p1 q1 t1 p2 q2 t2 : Int)
  | h3CornerCol (sp : Int) (spW : SPartWit) (pa pb pc : PsiIvWit) (qcw : QColCellWit)
  | cs1Col (cHi mHi csPen : Int) (fa fb fc : F38IvWit) (qcw : QColCellWit)
  | cs2Col (cHi mHi csPen rowMin8 : Int) (xa xb : SMinLoWit) (qcw : QColCellWit)
  | tier1 (w : Tier1Wit)
  deriving Repr, DecidableEq

def colIntValid (B : Box4) (sLo sHi cMin l1 r1 l2 r2 dmaxC : Int) (w : ColIntWit) : Bool :=
  let l3 := colL3 sLo cMin r1 r2 dmaxC
  let r3 := colR3 sHi l1 r1 l2 r2
  let dcolLo := colDcolLo sLo l1 r1 l2 l3
  let dcolHi := colDcolHi B sHi l1 r1 l2 r2 l3 r3
  let kColLo := max 0 (boxULo B sLo - dcolHi)
  let kColHi := max 0 (boxUHi B sHi - dcolLo)
  match w with
  | .s4Lin sw => s4LinValid B sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 sw
  | .s4Ray sw => s4RayValid B sLo sHi kColLo kColHi dcolLo l1 r1 l2 r2 l3 r3 sw
  | .rowMain sp spW qrw qcw =>
      sPartValid B sLo sHi kColLo kColHi sp spW && qrowMinValid B qrw &&
      qColCellValid B sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi qcw &&
      decide (0 < 288 * SCALE * sp + 72 * SCALE * max (boxULo B sLo) (dcolLo + kColLo) -
        (qrw.qrowHi + qColCellVal qcw))
  | .rowPcol sp spW qrw p0 q0 t0 p1 q1 t1 p2 q2 t2 =>
      sPartValid B sLo sHi kColLo kColHi sp spW && qrowMinValid B qrw &&
      qStarIvValid l1 r1 q0 t0 && qStarIvValid l2 r2 q1 t1 && qStarIvValid l3 r3 q2 t2 &&
      pcolIvValid l1 r1 B.bHi B.cHi p0 q0 &&
      pcolIvValid l2 r2 B.bHi B.cHi p1 q1 &&
      pcolIvValid l3 r3 B.bHi B.cHi p2 q2 &&
      decide (0 < 864 * SCALE * sp + 216 * SCALE * kColLo - 108 * SCALE * dcolHi -
        3 * qrw.qrowHi - (p0 + p1 + p2))
  | .h3CornerCol sp spW pa pb pc qcw =>
      sPartValid B sLo sHi kColLo kColHi sp spW &&
      psiIvValid B.aLo B.aHi pa.p pa.qML pa.qMH pa.tML pa.tMH &&
      psiIvValid B.bLo B.bHi pb.p pb.qML pb.qMH pb.tML pb.tMH &&
      psiIvValid B.cLo B.cHi pc.p pc.qML pc.qMH pc.tML pc.tMH &&
      qColCellValid B sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi qcw &&
      decide (0 < 864 * SCALE * sp + 216 * SCALE * B.kLo + 2 * (pa.p + pb.p + pc.p) -
        3 * qColCellVal qcw)
  | .cs1Col cHi mHi csPen fa fb fc qcw =>
      let e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
      csBoundsOk B cHi mHi &&
      f38IvValid B.aLo B.aHi fa.f2 fa.qML fa.qMH fa.tML fa.tMH &&
      f38IvValid B.bLo B.bHi fb.f2 fb.qML fb.qMH fb.tML fb.tMH &&
      f38IvValid B.cLo B.cHi fc.f2 fc.qML fc.qMH fc.tML fc.tMH &&
      qColCellValid B sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi qcw &&
      csPenValid cHi mHi (qColCellVal qcw) 6 csPen &&
      decide (0 < 108 * SCALE * sLo + 216 * SCALE * e2Lo + (fa.f2 + fb.f2 + fc.f2) +
        216 * SCALE * B.kLo - 2 * csPen)
  | .cs2Col cHi mHi csPen rowMin8 xa xb qcw =>
      csBoundsOk B cHi mHi &&
      sMinLoValid B.aLo xa.xLo xa.q xa.t && sMinLoValid B.bLo xb.xLo xb.q xb.t &&
      qColCellValid B sLo sHi cMin l1 r1 l2 r2 l3 r3 dcolHi qcw &&
      csPenValid cHi mHi (qColCellVal qcw) 3 csPen &&
      forAllCorners (fun av bv cv =>
        decide (rowMin8 ≤ (av + bv + cv) * SCALE + 2 * (av * bv + av * cv + bv * cv) -
          3 * (av * av + bv * bv + cv * cv))) B &&
      decide (0 < 216 * rowMin8 + 432 * SCALE * B.kLo +
        648 * gapSqLo B xa.xLo xb.xLo - 4 * csPen)
  | .tier1 tw => tier1Valid B sLo sHi tw

lemma colIntValid_sound {B : Box4} {sLo sHi cMin l1 r1 l2 r2 dmaxC : Int} {w : ColIntWit}
    (hsane : boxSane B sLo sHi = true)
    (hgeom : colGeomValid B sLo sHi cMin l1 r1 l2 r2 dmaxC = true)
    (hv : colIntValid B sLo sHi cMin l1 r1 l2 r2 dmaxC w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi)
    {σ : Equiv.Perm (Fin 3)}
    (hsort : ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
             ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0))
    (hcMin_all : ∀ j : Fin 3, toR cMin ≤ ((walshY A)ᵀ * walshY A) j j)
    (hc0 : toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ∧
           ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1)
    (hc1 : toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ∧
           ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2) :
    0 < bernA2 A := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS 2
  have hgeom' := hgeom
  unfold colGeomValid at hgeom'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgeom'
  rcases hgeom' with ⟨⟨⟨⟨⟨⟨⟨⟨hcMin0, hl10⟩, hl20⟩, hlr1⟩, hlr2⟩, hl2r1⟩, hs2_int⟩, hdmax⟩,
    ⟨⟨hl30, hl3r3⟩, hr3S⟩⟩
  set C0 := ((walshY A)ᵀ * walshY A) (σ 0) (σ 0)
  set C1 := ((walshY A)ᵀ * walshY A) (σ 1) (σ 1)
  set C2 := ((walshY A)ᵀ * walshY A) (σ 2) (σ 2)
  have hSC : walshS A = C0 + C1 + C2 := by
    rw [walshS_eq_sum_col, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hDc : walshDcol (walshY A) = C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    unfold walshDcol; rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hgb := col_geom_basics (dmaxC := dmaxC) hsane hcMin0 hl10 hl20 hlr1 hlr2 hl2r1 hA hIn hs0 hs1
    hsort hcMin_all hc0 hc1
  have hs2_0 : toR (colS2Lo sLo cMin r1) ≤ C1 + C2 := hgb.1
  have hs2_1 : C1 + C2 ≤ toR (colS2Hi sHi l1 r1) := hgb.2.1
  have hc2 : toR (colL3 sLo cMin r1 r2 dmaxC) ≤ C2 ∧ C2 ≤ toR (colR3 sHi l1 r1 l2 r2) :=
    hgb.2.2.2.2.2 hdmax
  set l3 := colL3 sLo cMin r1 r2 dmaxC
  set r3 := colR3 sHi l1 r1 l2 r2
  set dcolLo := colDcolLo sLo l1 r1 l2 l3
  set dcolHi := colDcolHi B sHi l1 r1 l2 r2 l3 r3
  set kColLo := max 0 (boxULo B sLo - dcolHi)
  set kColHi := max 0 (boxUHi B sHi - dcolLo)
  have hsLo0 : 0 ≤ sLo := by
    unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane; exact hsane.1.2
  have hdcol0 : toR dcolLo ≤ walshDcol (walshY A) := by
    rw [hDc]; exact colDcolLo_le hsLo0 hl10 hl20 hl30 (by linarith [hSC]) hc0 hc1.1 hc2.1
  have hdcol1 : walshDcol (walshY A) ≤ toR dcolHi := by
    have hu_hi := (walshDcol_le_u (walshY A)).trans (le_boxUHi hA hIn hs1)
    have hd12 := dcol12Hi_sound hl10 hl20 hl30 hc0.1 hc0.2 hc1.1 hc1.2 hc2.1 hc2.2
      (by linarith only [hs1, hSC])
    rw [← hDc] at hd12
    have hdceil : walshDcol (walshY A) ≤ toR (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE) := by
      have hc : ((dcol12Hi l1 r1 l2 r2 l3 r3 sHi : Int) : ℝ) ≤
          ((divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE * SCALE : Int) : ℝ) := by
        exact_mod_cast le_divCeil_mul scale_pos_int
      push_cast at hc
      have hdiv := div_le_div_of_nonneg_right hc hS2.le
      have h1 := div_le_div_of_nonneg_right hd12 hS2.le
      unfold toR
      have heq1 : ((SCALE : ℝ) ^ 2 * walshDcol (walshY A)) / (SCALE : ℝ) ^ 2 = walshDcol (walshY A) := by
        field_simp [hS.ne']
      have heq2 : ((divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE : ℝ) * (SCALE : ℝ)) / (SCALE : ℝ) ^ 2 =
          (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE : ℝ) / (SCALE : ℝ) := by
        field_simp [hS.ne']
      linarith
    unfold dcolHi colDcolHi
    rcases min_cases (boxUHi B sHi) (divCeil (dcol12Hi l1 r1 l2 r2 l3 r3 sHi) SCALE) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      rw [hm] <;> [exact hu_hi; exact hdceil]
  have hkCol0 : toR kColLo ≤ walshK Aᵀ := by
    rw [col_k_transpose_eq]
    rcases max_cases (0 : Int) (boxULo B sLo - dcolHi) with ⟨hm, _⟩ | ⟨hm, _⟩
    · unfold kColLo; rw [hm]; simp only [toR, Int.cast_zero, zero_div]
      have := walshK_nonneg Aᵀ; rw [col_k_transpose_eq] at this; exact this
    · unfold kColLo; rw [hm, toR_sub]; linarith [boxULo_le hsane hIn hs0]
  have hkCol1 : walshK Aᵀ ≤ toR kColHi := by
    rw [col_k_transpose_eq]
    have hsub : walshU A - walshDcol (walshY A) ≤ toR (boxUHi B sHi - dcolLo) := by
      rw [toR_sub]; linarith [le_boxUHi hA hIn hs1]
    exact hsub.trans (toR_mono (le_max_right _ _))
  cases w with
  | s4Lin sw => exact s4LinValid_sound hv hA hIn hs0 hs1 hkCol0 hkCol1 hdcol0 hc0 hc1 hc2
  | s4Ray sw => exact s4RayValid_sound hv hA hIn hs0 hs1 hkCol0 hkCol1 hdcol0 hc0 hc1 hc2
  | rowMain sp spW qrw qcw =>
      unfold colIntValid at hv; dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hsp, hqr⟩, hqc⟩, hpos⟩
      have hsp' := sPartValid_sound hsane hsp hA hIn hs0 hs1 hkCol0 hkCol1
      have hqr' := qrowMinValid_sound hqr hA h21 h10 hIn
      have hqc' := qColCellValid_sound hqc hA h21 h10 hIn hs0 hs1 hsort hc0 hc1 hc2
        hs2_0 hs2_1 hdcol1
      set mx := max (boxULo B sLo) (dcolLo + kColLo)
      have hu_lo : toR mx ≤ walshU A := by
        dsimp only [mx]
        rcases max_cases (boxULo B sLo) (dcolLo + kColLo) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact boxULo_le hsane hIn hs0
        · rw [hm, toR_add]; have := col_k_transpose_eq A; linarith
      have hposR : 0 < (288 * (SCALE : ℝ) * (sp : ℝ) +
          72 * (SCALE : ℝ) * (mx : ℝ) -
          ((qrw.qrowHi : ℝ) + (qColCellVal qcw : ℝ))) / (288 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((288 * SCALE * sp + 72 * SCALE * mx -
            (qrw.qrowHi + qColCellVal qcw) : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (288 * (SCALE : ℝ) * (sp : ℝ) +
          72 * (SCALE : ℝ) * (mx : ℝ) -
          ((qrw.qrowHi : ℝ) + (qColCellVal qcw : ℝ))) / (288 * (SCALE : ℝ) ^ 2) =
          toR sp + toR mx / 4 -
            3 / 2 * ((qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) +
              (qColCellVal qcw : ℝ) / (432 * (SCALE : ℝ) ^ 2)) := by
        unfold toR; field_simp [hS.ne']; ring
      have hqr'' : Qrow (walshY A) ≤ (qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hqc'' : Qcol (walshY A) ≤ (qColCellVal qcw : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
      have hspt : sPartRow A + walshU A / 4 - 3 / 2 * Qmat (walshY A) = bernA2 A := by
        unfold sPartRow; rw [bernA2_eq hA]; ring
      linarith only [hposR, hsplit, hsp', hu_lo, hqr'', hqc'', hqm, hspt]
  | rowPcol sp spW qrw p0 q0 t0 p1 q1 t1 p2 q2 t2 =>
      unfold colIntValid at hv; dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hsp, hqr⟩, hq0⟩, hq1⟩, hq2⟩, hp0⟩, hp1⟩, hp2⟩, hpos⟩
      have hsp' := sPartValid_sound hsane hsp hA hIn hs0 hs1 hkCol0 hkCol1
      have hqr' := qrowMinValid_sound hqr hA h21 h10 hIn
      have hb0 := qStarIvValid_sound hq0 hc0.1 hc0.2
      have hb1 := qStarIvValid_sound hq1 hc1.1 hc1.2
      have hb2 := qStarIvValid_sound hq2 hc2.1 hc2.2
      have hp0' := pcolIvValid_sound hp0 hA (σ 0) hIn.2.2.2.1 hIn.2.2.2.2.2.1 h21 hc0.1 hc0.2 hb0
      have hp1' := pcolIvValid_sound hp1 hA (σ 1) hIn.2.2.2.1 hIn.2.2.2.2.2.1 h21 hc1.1 hc1.2 hb1
      have hp2' := pcolIvValid_sound hp2 hA (σ 2) hIn.2.2.2.1 hIn.2.2.2.2.2.1 h21 hc2.1 hc2.2 hb2
      have hsum_P : 432 * (SCALE : ℝ) ^ 2 * (3 * Qcol (walshY A) - 3 / 4 * walshDcol (walshY A)) ≤
          (p0 : ℝ) + (p1 : ℝ) + (p2 : ℝ) := by
        set Pfn : Fin 3 → ℝ := fun j =>
          3 * (walshY A 0 j ^ 2 * walshY A 1 j ^ 2 + walshY A 0 j ^ 2 * walshY A 2 j ^ 2 +
            walshY A 1 j ^ 2 * walshY A 2 j ^ 2) -
          3 / 4 * ((walshY A)ᵀ * walshY A) j j ^ 2
        have hsum_eq : ∑ j : Fin 3, Pfn j = 3 * Qcol (walshY A) - 3 / 4 * walshDcol (walshY A) := by
          simp only [Pfn, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hq : ∑ j : Fin 3, (walshY A 0 j ^ 2 * walshY A 1 j ^ 2 +
              walshY A 0 j ^ 2 * walshY A 2 j ^ 2 + walshY A 1 j ^ 2 * walshY A 2 j ^ 2) =
              Qcol (walshY A) := rfl
          have hd : ∑ j : Fin 3, ((walshY A)ᵀ * walshY A) j j ^ 2 = walshDcol (walshY A) := by
            unfold walshDcol; rfl
          rw [hq, hd]
        rw [← hsum_eq, ← Equiv.sum_comp σ, Fin.sum_univ_three]
        dsimp only [Pfn] at *
        linarith
      have hP_le : 3 * Qcol (walshY A) - 3 / 4 * walshDcol (walshY A) ≤
          ((p0 : ℝ) + (p1 : ℝ) + (p2 : ℝ)) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hqr'' : Qrow (walshY A) ≤ (qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hkU : walshU A = walshDcol (walshY A) + walshK Aᵀ := by
        have := col_k_transpose_eq A; linarith
      have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
      have hspt : sPartRow A + walshU A / 4 - 3 / 2 * Qmat (walshY A) = bernA2 A := by
        unfold sPartRow; ring
      have hposR : 0 < (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (kColLo : ℝ) -
          108 * (SCALE : ℝ) * (dcolHi : ℝ) - 3 * (qrw.qrowHi : ℝ) -
          ((p0 : ℝ) + (p1 : ℝ) + (p2 : ℝ))) / (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((864 * SCALE * sp + 216 * SCALE * kColLo - 108 * SCALE * dcolHi -
            3 * qrw.qrowHi - (p0 + p1 + p2) : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (kColLo : ℝ) -
          108 * (SCALE : ℝ) * (dcolHi : ℝ) - 3 * (qrw.qrowHi : ℝ) -
          ((p0 : ℝ) + (p1 : ℝ) + (p2 : ℝ))) / (864 * (SCALE : ℝ) ^ 2) =
          toR sp + toR kColLo / 4 - toR dcolHi / 8 -
            3 / 2 * ((qrw.qrowHi : ℝ) / (432 * (SCALE : ℝ) ^ 2)) -
            1 / 2 * (((p0 : ℝ) + (p1 : ℝ) + (p2 : ℝ)) / (432 * (SCALE : ℝ) ^ 2)) := by
        unfold toR; field_simp [hS.ne']; ring
      linarith
  | h3CornerCol sp spW pa pb pc qcw =>
      unfold colIntValid at hv; dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨hsp, hpa⟩, hpb⟩, hpc⟩, hqc⟩, hpos⟩
      have hsp' := sPartValid_sound hsane hsp hA hIn hs0 hs1 hkCol0 hkCol1
      have hpa' := psiIvValid_sound hpa hIn.1 hIn.2.1
      have hpb' := psiIvValid_sound hpb hIn.2.2.1 hIn.2.2.2.1
      have hpc' := psiIvValid_sound hpc hIn.2.2.2.2.1 hIn.2.2.2.2.2.1
      have hqc' := qColCellValid_sound hqc hA h21 h10 hIn hs0 hs1 hsort hc0 hc1 hc2
        hs2_0 hs2_1 hdcol1
      have hbm := bernA2_ge_sPartRow_H3 hA
      have hposR : 0 < (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) +
          2 * ((pa.p : ℝ) + (pb.p : ℝ) + (pc.p : ℝ)) - 3 * (qColCellVal qcw : ℝ)) /
          (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((864 * SCALE * sp + 216 * SCALE * B.kLo + 2 * (pa.p + pb.p + pc.p) -
            3 * qColCellVal qcw : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (864 * (SCALE : ℝ) * (sp : ℝ) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) +
          2 * ((pa.p : ℝ) + (pb.p : ℝ) + (pc.p : ℝ)) - 3 * (qColCellVal qcw : ℝ)) /
          (864 * (SCALE : ℝ) ^ 2) =
          toR sp + toR B.kLo / 4 +
            ((pa.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) + (pb.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) +
              (pc.p : ℝ) / (432 * (SCALE : ℝ) ^ 2)) -
            3 / 2 * ((qColCellVal qcw : ℝ) / (432 * (SCALE : ℝ) ^ 2)) := by
        unfold toR; field_simp [hS.ne']; ring
      have hpa'' : (pa.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ psiH3 (walshZ A 0 0) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpb'' : (pb.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ psiH3 (walshZ A 1 1) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpc'' : (pc.p : ℝ) / (432 * (SCALE : ℝ) ^ 2) ≤ psiH3 (walshZ A 2 2) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hqc'' : Qcol (walshY A) ≤ (qColCellVal qcw : ℝ) / (432 * (SCALE : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hkLo := hIn.2.2.2.2.2.2.1
      linarith only [hposR, hsplit, hsp', hpa'', hpb'', hpc'', hqc'', hbm, hkLo]
  | cs1Col cHi mHi csPen fa fb fc qcw =>
      unfold colIntValid at hv; dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨hcsb, hfa⟩, hfb⟩, hfc⟩, hqc⟩, hpen⟩, hpos⟩
      have hcsb' := csBoundsOk_sound hsane hcsb hA hIn
      have hfa' := f38IvValid_sound hfa hIn.1 hIn.2.1
      have hfb' := f38IvValid_sound hfb hIn.2.2.1 hIn.2.2.2.1
      have hfc' := f38IvValid_sound hfc hIn.2.2.2.2.1 hIn.2.2.2.2.2.1
      have hqc' := qColCellValid_sound hqc hA h21 h10 hIn hs0 hs1 hsort hc0 hc1 hc2
        hs2_0 hs2_1 hdcol1
      have hpen' := csPenValid_sound hpen hA hcsb'.1 hcsb'.2 hqc'
      have hLcs := bernA2_ge_L_cs hA; dsimp only at hLcs
      set e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
      have he2Lo_le : toR e2Lo ≤ walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
          walshZ A 1 1 * walshZ A 2 2 := by
        unfold boxSane at hsane; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsane
        rcases hsane with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, _⟩, hb0⟩, _⟩, hc0'⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        have haR := toR_nonneg_of_int ha0
        have hbR := toR_nonneg_of_int hb0
        have hcR := toR_nonneg_of_int hc0'
        dsimp only [e2Lo]; rw [toR_add, toR_add]
        have hm1 := mulLo_le (a := B.aLo) (b := B.bLo)
        have hm2 := mulLo_le (a := B.aLo) (b := B.cLo)
        have hm3 := mulLo_le (a := B.bLo) (b := B.cLo)
        have haL := hIn.1; have hbL := hIn.2.2.1; have hcL := hIn.2.2.2.2.1
        nlinarith only [haR, hbR, hcR, hm1, hm2, hm3, haL, hbL, hcL]
      have hperm_neg : -|(walshY A).permanent| ≤ (walshY A).permanent := neg_abs_le _
      have hQ_pos : 0 ≤ Qcol (walshY A) := qcol_nonneg (walshY A)
      have hposR : 0 < (108 * (SCALE : ℝ) * (sLo : ℝ) + 216 * (SCALE : ℝ) * (e2Lo : ℝ) +
          ((fa.f2 : ℝ) + (fb.f2 : ℝ) + (fc.f2 : ℝ)) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) -
          2 * (csPen : ℝ)) / (864 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((108 * SCALE * sLo + 216 * SCALE * e2Lo + (fa.f2 + fb.f2 + fc.f2) +
            216 * SCALE * B.kLo - 2 * csPen : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (108 * (SCALE : ℝ) * (sLo : ℝ) + 216 * (SCALE : ℝ) * (e2Lo : ℝ) +
          ((fa.f2 : ℝ) + (fb.f2 : ℝ) + (fc.f2 : ℝ)) + 216 * (SCALE : ℝ) * (B.kLo : ℝ) -
          2 * (csPen : ℝ)) / (864 * (SCALE : ℝ) ^ 2) =
          toR sLo / 8 + toR e2Lo / 4 +
            ((fa.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) + (fb.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) +
              (fc.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2)) +
            toR B.kLo / 4 - (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
        unfold toR; field_simp [hS.ne']; ring
      have hfa'' : (fa.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) ≤ f38 (walshZ A 0 0) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith only [hfa'])
      have hfb'' : (fb.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) ≤ f38 (walshZ A 1 1) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith only [hfb'])
      have hfc'' : (fc.f2 : ℝ) / (864 * (SCALE : ℝ) ^ 2) ≤ f38 (walshZ A 2 2) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith only [hfc'])
      simp only [Int.cast_ofNat] at hpen'
      have hkLo := hIn.2.2.2.2.2.2.1
      linarith only [hposR, hsplit, hfa'', hfb'', hfc'', hpen', hLcs, he2Lo_le, hs0, hperm_neg, hQ_pos, hkLo]
  | cs2Col cHi mHi csPen rowMin8 xa xb qcw =>
      unfold colIntValid at hv; dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨hcsb, hxa⟩, hxb⟩, hqc⟩, hpen⟩, hcorn⟩, hpos⟩
      have hcsb' := csBoundsOk_sound hsane hcsb hA hIn
      have hxa' := sMinLoValid_sound hxa hA 0 hIn.1
      have hxb' := sMinLoValid_sound hxb hA 1 hIn.2.2.1
      have hqc' := qColCellValid_sound hqc hA h21 h10 hIn hs0 hs1 hsort hc0 hc1 hc2
        hs2_0 hs2_1 hdcol1
      have hpen' := csPenValid_sound hpen hA hcsb'.1 hcsb'.2 hqc'
      have hgsq := gapSqLo_le hA hIn hxa' hxb'
      have hc := forAllCorners_sound hcorn
      have hbox : (rowMin8 : ℝ) / (8 * (SCALE : ℝ) ^ 2) ≤
          (walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
            walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A) / 8 := by
        have hsub : (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 ≤
            (-3 : ℝ) * walshZ A 0 0 ^ 2 + (-3 : ℝ) * walshZ A 1 1 ^ 2 + (-3 : ℝ) * walshZ A 2 2 ^ 2 +
            2 * walshZ A 0 0 * walshZ A 1 1 + 2 * walshZ A 0 0 * walshZ A 2 2 + 2 * walshZ A 1 1 * walshZ A 2 2 +
            1 * walshZ A 0 0 + 1 * walshZ A 1 1 + 1 * walshZ A 2 2 := by
          refine concave_3d_box_min (by norm_num) (by norm_num) (by norm_num)
            ⟨hIn.1, hIn.2.1⟩ ⟨hIn.2.2.1, hIn.2.2.2.1⟩ ⟨hIn.2.2.2.2.1, hIn.2.2.2.2.2.1⟩ ?_
          intro av hav bv hbv cv hcv
          have hpt : ∀ {a0 b0 c0 : Int},
              decide (rowMin8 ≤ (a0 + b0 + c0) * SCALE + 2 * (a0 * b0 + a0 * c0 + b0 * c0) -
                3 * (a0 * a0 + b0 * b0 + c0 * c0)) = true →
              (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 ≤
                (-3 : ℝ) * toR a0 ^ 2 + (-3 : ℝ) * toR b0 ^ 2 + (-3 : ℝ) * toR c0 ^ 2 +
                2 * toR a0 * toR b0 + 2 * toR a0 * toR c0 + 2 * toR b0 * toR c0 +
                1 * toR a0 + 1 * toR b0 + 1 * toR c0 := fun {a0 b0 c0} hd => by
            have hI : (rowMin8 : ℝ) ≤ (((a0 + b0 + c0) * SCALE + 2 * (a0 * b0 + a0 * c0 + b0 * c0) -
                3 * (a0 * a0 + b0 * b0 + c0 * c0) : Int) : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hd)
            push_cast at hI; unfold toR
            have hdiv := div_le_div_of_nonneg_right hI hS2.le
            refine hdiv.trans_eq ?_; field_simp [hS.ne']; ring
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hav hbv hcv
          rcases hav with rfl | rfl <;> rcases hbv with rfl | rfl <;> rcases hcv with rfl | rfl
          · exact hpt hc.1.1
          · exact hpt hc.1.2
          · exact hpt hc.2.1.1
          · exact hpt hc.2.1.2
          · exact hpt hc.2.2.1.1
          · exact hpt hc.2.2.1.2
          · exact hpt hc.2.2.2.1
          · exact hpt hc.2.2.2.2
        have hid : walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
            walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A =
            (-3 : ℝ) * walshZ A 0 0 ^ 2 + (-3 : ℝ) * walshZ A 1 1 ^ 2 + (-3 : ℝ) * walshZ A 2 2 ^ 2 +
            2 * walshZ A 0 0 * walshZ A 1 1 + 2 * walshZ A 0 0 * walshZ A 2 2 + 2 * walshZ A 1 1 * walshZ A 2 2 +
            1 * walshZ A 0 0 + 1 * walshZ A 1 1 + 1 * walshZ A 2 2 := by
          rw [walshS_eq_trace_Z A]
          have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
          rw [hD]; ring
        have hdiv := div_le_div_of_nonneg_right (by linarith only [hsub, hid] :
          (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 ≤
            walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
              walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A) (by norm_num : (0 : ℝ) ≤ 8)
        linarith only [hdiv, show (rowMin8 : ℝ) / (SCALE : ℝ) ^ 2 / 8 = (rowMin8 : ℝ) / (8 * (SCALE : ℝ) ^ 2) by ring]
      have hbm : (walshS A + 2 * (walshZ A 0 0 * walshZ A 1 1 + walshZ A 0 0 * walshZ A 2 2 +
          walshZ A 1 1 * walshZ A 2 2) - 3 * walshD A) / 8 + walshK A / 4 +
          3 / 8 * ((rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 1) ^ 2 +
            (rowSqNorm4 (walshY A) 0 - rowSqNorm4 (walshY A) 2) ^ 2 +
            (rowSqNorm4 (walshY A) 1 - rowSqNorm4 (walshY A) 2) ^ 2) -
          (3 / 4 * |(walshY A).permanent| + 3 / 4 * Qcol (walshY A)) ≤ bernA2 A := by
        have hUD := walshU_eq_D_add_K A
        have hD : walshD A = walshZ A 0 0 ^ 2 + walshZ A 1 1 ^ 2 + walshZ A 2 2 ^ 2 := rfl
        have hS2_eq : walshS A ^ 2 = walshD A + 2 * (walshZ A 0 0 * walshZ A 1 1 +
            walshZ A 0 0 * walshZ A 2 2 + walshZ A 1 1 * walshZ A 2 2) := by
          rw [walshS_eq_trace_Z A, hD]; ring
        have hqrh := Qrow_add_half_Qcol_le A; dsimp only at hqrh
        have hqm : Qmat (walshY A) = Qrow (walshY A) + Qcol (walshY A) := rfl
        have hp := neg_abs_le (walshY A).permanent
        linarith only [bernA2_eq hA, hqrh, hqm, hUD, hD, hS2_eq, hp]
      have hposR : 0 < (216 * (rowMin8 : ℝ) + 432 * (SCALE : ℝ) * (B.kLo : ℝ) +
          648 * (gapSqLo B xa.xLo xb.xLo : ℝ) - 4 * (csPen : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) := by
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < ((216 * rowMin8 + 432 * SCALE * B.kLo +
            648 * gapSqLo B xa.xLo xb.xLo - 4 * csPen : Int) : ℝ) := by exact_mod_cast hpos
        push_cast at this; exact this
      have hsplit : (216 * (rowMin8 : ℝ) + 432 * (SCALE : ℝ) * (B.kLo : ℝ) +
          648 * (gapSqLo B xa.xLo xb.xLo : ℝ) - 4 * (csPen : ℝ)) / (1728 * (SCALE : ℝ) ^ 2) =
          (rowMin8 : ℝ) / (8 * (SCALE : ℝ) ^ 2) + toR B.kLo / 4 +
            3 / 8 * ((gapSqLo B xa.xLo xb.xLo : ℝ) / (SCALE : ℝ) ^ 2) - (csPen : ℝ) / (432 * (SCALE : ℝ) ^ 2) := by
        unfold toR; field_simp [hS.ne']; ring
      simp only [Int.cast_ofNat] at hpen'
      have hkLo := hIn.2.2.2.2.2.2.1
      linarith only [hposR, hsplit, hbox, hbm, hgsq, hpen', hkLo]
  | tier1 tw => exact tier1Valid_sound hv hA h21 h10 hIn hs0 hs1

inductive ColTree where
  | emptyCase (dmaxC : Int)
  | leaf (dmaxC : Int) (w : ColIntWit)
  | splitC0 (left right : ColTree)
  | splitC1 (left right : ColTree)
  deriving Repr, DecidableEq

def checkColTree (B : Box4) (sLo sHi cMin l1 r1 l2 r2 : Int) : ColTree → Bool
  | .emptyCase dmaxC => colEmptyCell B sLo sHi cMin l1 r1 l2 r2 dmaxC
  | .leaf dmaxC w =>
      colGeomValid B sLo sHi cMin l1 r1 l2 r2 dmaxC &&
      colIntValid B sLo sHi cMin l1 r1 l2 r2 dmaxC w
  | .splitC0 left right =>
      l1 < r1 &&
      (let m := (l1 + r1) / 2
       checkColTree B sLo sHi cMin l1 m l2 (min r2 m) left &&
       checkColTree B sLo sHi cMin m r1 l2 r2 right)
  | .splitC1 left right =>
      l2 < r2 &&
      (let m := (l2 + r2) / 2
       checkColTree B sLo sHi cMin l1 r1 l2 m left &&
       checkColTree B sLo sHi cMin l1 r1 m r2 right)

lemma checkColTree_sound {B : Box4} {sLo sHi cMin : Int}
    (hsane : boxSane B sLo sHi = true) (hcMin0 : 0 ≤ cMin) :
    ∀ (t : ColTree) (l1 r1 l2 r2 : Int),
      0 ≤ l1 → 0 ≤ l2 →
      checkColTree B sLo sHi cMin l1 r1 l2 r2 t = true →
      ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
        walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
        realInBox A B → toR sLo ≤ walshS A → walshS A ≤ toR sHi →
        ∀ {σ : Equiv.Perm (Fin 3)},
          ((walshY A)ᵀ * walshY A) (σ 2) (σ 2) ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) →
          ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) →
          (∀ j : Fin 3, toR cMin ≤ ((walshY A)ᵀ * walshY A) j j) →
          toR l1 ≤ ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) →
          ((walshY A)ᵀ * walshY A) (σ 0) (σ 0) ≤ toR r1 →
          toR l2 ≤ ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) →
          ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR r2 →
          0 < bernA2 A := by
  intro t
  induction t with
  | emptyCase dmaxC =>
      intro l1 r1 l2 r2 hl10 hl20 hv A hA _ _ hIn hs0 hs1 σ h32 h21 hcMin hc0a hc0b hc1a hc1b
      exact absurd (colEmptyCell_absurd hsane hcMin0 hl10 hl20 hv hA hIn hs0 hs1
        ⟨h32, h21⟩ hcMin ⟨hc0a, hc0b⟩ ⟨hc1a, hc1b⟩) False.elim
  | leaf dmaxC w =>
      intro l1 r1 l2 r2 _ _ hv A hA h21 h10 hIn hs0 hs1 σ h32 h21' hcMin hc0a hc0b hc1a hc1b
      unfold checkColTree at hv; simp only [Bool.and_eq_true] at hv
      exact colIntValid_sound hsane hv.1 hv.2 hA h21 h10 hIn hs0 hs1 ⟨h32, h21'⟩ hcMin
        ⟨hc0a, hc0b⟩ ⟨hc1a, hc1b⟩
  | splitC0 left right ihl ihr =>
      intro l1 r1 l2 r2 hl10 hl20 hv A hA h21 h10 hIn hs0 hs1 σ h32 h21' hcMin hc0a hc0b hc1a hc1b
      unfold checkColTree at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hl1r1, ⟨hl, hr⟩⟩
      set m := (l1 + r1) / 2
      have hm0 : 0 ≤ m := by dsimp only [m]; omega
      rcases le_or_gt (((walshY A)ᵀ * walshY A) (σ 0) (σ 0)) (toR m) with hc0m | hc0m
      · have hc1m : ((walshY A)ᵀ * walshY A) (σ 1) (σ 1) ≤ toR (min r2 m) := by
          rcases min_cases r2 m with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
          · exact hc1b
          · exact h21'.trans hc0m
        exact ihl l1 m l2 (min r2 m) hl10 hl20 hl hA h21 h10 hIn hs0 hs1 h32 h21' hcMin
          hc0a hc0m hc1a hc1m
      · exact ihr m r1 l2 r2 hm0 hl20 hr hA h21 h10 hIn hs0 hs1 h32 h21' hcMin
          hc0m.le hc0b hc1a hc1b
  | splitC1 left right ihl ihr =>
      intro l1 r1 l2 r2 hl10 hl20 hv A hA h21 h10 hIn hs0 hs1 σ h32 h21' hcMin hc0a hc0b hc1a hc1b
      unfold checkColTree at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hl2r2, ⟨hl, hr⟩⟩
      set m := (l2 + r2) / 2
      have hm0 : 0 ≤ m := by dsimp only [m]; omega
      rcases le_or_gt (((walshY A)ᵀ * walshY A) (σ 1) (σ 1)) (toR m) with hc1m | hc1m
      · exact ihl l1 r1 l2 m hl10 hl20 hl hA h21 h10 hIn hs0 hs1 h32 h21' hcMin
          hc0a hc0b hc1a hc1m
      · exact ihr l1 r1 m r2 hl10 hm0 hr hA h21 h10 hIn hs0 hs1 h32 h21' hcMin
          hc0a hc0b hc1m.le hc1b

inductive CoreLeafWit where
  | infeas
  | fourCycle
  | tier1 (w : Tier1Wit)
  | col (cb : ColBoundWit) (t : ColTree)
  deriving Repr, DecidableEq

def checkCoreLeaf (B : Box4) (sLo sHi : Int) : CoreLeafWit → Bool
  | .infeas => boxInfeasValid B sLo sHi
  | .fourCycle => in4CycleBall B
  | .tier1 w => tier1Valid B sLo sHi w
  | .col cb t =>
      colBoundValid B sLo sHi cb &&
      checkColTree B sLo sHi cb.cMin cb.cMin cb.cMax cb.cMin cb.cMax t

lemma checkCoreLeaf_sound {B : Box4} {sLo sHi : Int} {w : CoreLeafWit}
    (hv : checkCoreLeaf B sLo sHi w = true)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hn4 : ¬ in4CycleBallReal A)
    (hIn : realInBox A B) (hs0 : toR sLo ≤ walshS A) (hs1 : walshS A ≤ toR sHi) :
    0 < bernA2 A := by
  cases w with
  | infeas =>
      exact absurd (boxInfeasValid_absurd hv hA hIn hs0 hs1) False.elim
  | fourCycle =>
      exact absurd (in4CycleBall_implies hv hIn) hn4
  | tier1 tw =>
      exact tier1Valid_sound hv hA h21 h10 hIn hs0 hs1
  | col cb t =>
      unfold checkCoreLeaf at hv; simp only [Bool.and_eq_true] at hv
      rcases hv with ⟨hcb, htree⟩
      have hcb_sane : boxSane B sLo sHi = true := by
        unfold colBoundValid at hcb; simp only [Bool.and_eq_true] at hcb; exact hcb.1.1.1.1.1.1
      have hcMin0 : 0 ≤ cb.cMin := by
        unfold colBoundValid at hcb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb
        exact hcb.1.1.1.1.1.2
      have hcb_bd := colBoundValid_sound hcb hA h21 h10 hIn hs0 hs1
      obtain ⟨σ, h32, h21'⟩ := exists_perm_fin3_antitone (fun j => ((walshY A)ᵀ * walshY A) j j)
      exact checkColTree_sound hcb_sane hcMin0 t cb.cMin cb.cMax cb.cMin cb.cMax hcMin0 hcMin0 htree
        hA h21 h10 hIn hs0 hs1 h32 h21' (fun j => (hcb_bd j).1)
        (hcb_bd (σ 0)).1 (hcb_bd (σ 0)).2 (hcb_bd (σ 1)).1 (hcb_bd (σ 1)).2

inductive CertTree where
  | tightenNone
  | tighten (next : CertTree)
  | leaf (w : CoreLeafWit)
  | splitA (mid : Int) (left right : CertTree)
  | splitB (mid : Int) (left right : CertTree)
  | splitC (mid : Int) (left right : CertTree)
  | splitK (mid : Int) (left right : CertTree)
  | splitS (mid : Int) (left right : CertTree)
  deriving Repr, DecidableEq

def checkTree (B : Box4) (sLo sHi : Int) : CertTree → Bool
  | .tightenNone =>
      match tighten4 B with
      | none => true
      | some _ => false
  | .tighten next =>
      match tighten4 B with
      | none => true
      | some B' =>
          checkTree B' (max sLo (B'.aLo + B'.bLo + B'.cLo)) (min sHi (B'.aHi + B'.bHi + B'.cHi)) next
  | .leaf w => checkCoreLeaf B sLo sHi w
  | .splitA mid left right =>
      decide (B.aLo ≤ mid ∧ mid ≤ B.aHi) &&
      checkTree { B with aHi := mid } sLo (min sHi (mid + B.bHi + B.cHi)) left &&
      checkTree { B with aLo := mid } (max sLo (mid + B.bLo + B.cLo)) sHi right
  | .splitB mid left right =>
      decide (B.bLo ≤ mid ∧ mid ≤ B.bHi) &&
      checkTree { B with bHi := mid } sLo (min sHi (B.aHi + mid + B.cHi)) left &&
      checkTree { B with bLo := mid } (max sLo (B.aLo + mid + B.cLo)) sHi right
  | .splitC mid left right =>
      decide (B.cLo ≤ mid ∧ mid ≤ B.cHi) &&
      checkTree { B with cHi := mid } sLo (min sHi (B.aHi + B.bHi + mid)) left &&
      checkTree { B with cLo := mid } (max sLo (B.aLo + B.bLo + mid)) sHi right
  | .splitK mid left right =>
      decide (B.kLo ≤ mid ∧ mid ≤ B.kHi) &&
      checkTree { B with kHi := mid } sLo sHi left &&
      checkTree { B with kLo := mid } sLo sHi right
  | .splitS mid left right =>
      decide (sLo ≤ mid ∧ mid ≤ sHi) &&
      checkTree B sLo mid left &&
      checkTree B mid sHi right

lemma checkTree_sound :
    ∀ (t : CertTree) (B : Box4) (sLo sHi : Int),
      checkTree B sLo sHi t = true →
      ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
        walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
        1 / 5 < walshS A → ¬ in4CycleBallReal A →
        realInBox A B → toR sLo ≤ walshS A → walshS A ≤ toR sHi →
        0 < bernA2 A := by
  intro t
  induction t with
  | tightenNone =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht
      cases htg : tighten4 B with
      | none => exact absurd (tighten4_none_absurd hA h21 h10 hs 6 B hIn htg) False.elim
      | some _ => simp [htg] at ht
  | tighten next ih =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht
      cases htg : tighten4 B with
      | none => exact absurd (tighten4_none_absurd hA h21 h10 hs 6 B hIn htg) False.elim
      | some B' =>
          simp only [htg] at ht
          have hIn' := tighten4_sound hA h21 h10 hs 6 B B' hIn htg
          have hs_eq := walshS_eq_trace_Z A
          have hs0' : toR (max sLo (B'.aLo + B'.bLo + B'.cLo)) ≤ walshS A := by
            rcases max_cases sLo (B'.aLo + B'.bLo + B'.cLo) with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hs0
            · rw [hm, toR_add, toR_add]; linarith [hIn'.1, hIn'.2.2.1, hIn'.2.2.2.2.1]
          have hs1' : walshS A ≤ toR (min sHi (B'.aHi + B'.bHi + B'.cHi)) := by
            rcases min_cases sHi (B'.aHi + B'.bHi + B'.cHi) with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hs1
            · rw [hm, toR_add, toR_add]; linarith [hIn'.2.1, hIn'.2.2.2.1, hIn'.2.2.2.2.2.1]
          exact ih B' _ _ ht hA h21 h10 hs hn4 hIn' hs0' hs1'
  | leaf w =>
      intro B sLo sHi ht A hA h21 h10 _ hn4 hIn hs0 hs1
      exact checkCoreLeaf_sound ht hA h21 h10 hn4 hIn hs0 hs1
  | splitA mid left right ihl ihr =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hs_eq := walshS_eq_trace_Z A
      rcases le_or_gt (walshZ A 0 0) (toR mid) with ha | ha
      · have hInL : realInBox A { B with aHi := mid } :=
          ⟨hIn.1, ha, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs1' : walshS A ≤ toR (min sHi (mid + B.bHi + B.cHi)) := by
          rcases min_cases sHi (mid + B.bHi + B.cHi) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs1
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.2.2.1, hIn.2.2.2.2.2.1]
        exact ihl { B with aHi := mid } sLo _ hl hA h21 h10 hs hn4 hInL hs0 hs1'
      · have hInR : realInBox A { B with aLo := mid } :=
          ⟨ha.le, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs0' : toR (max sLo (mid + B.bLo + B.cLo)) ≤ walshS A := by
          rcases max_cases sLo (mid + B.bLo + B.cLo) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs0
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.2.1, hIn.2.2.2.2.1]
        exact ihr { B with aLo := mid } _ sHi hr hA h21 h10 hs hn4 hInR hs0' hs1
  | splitB mid left right ihl ihr =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hs_eq := walshS_eq_trace_Z A
      rcases le_or_gt (walshZ A 1 1) (toR mid) with hb | hb
      · have hInL : realInBox A { B with bHi := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hb, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs1' : walshS A ≤ toR (min sHi (B.aHi + mid + B.cHi)) := by
          rcases min_cases sHi (B.aHi + mid + B.cHi) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs1
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.1, hIn.2.2.2.2.2.1]
        exact ihl { B with bHi := mid } sLo _ hl hA h21 h10 hs hn4 hInL hs0 hs1'
      · have hInR : realInBox A { B with bLo := mid } :=
          ⟨hIn.1, hIn.2.1, hb.le, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs0' : toR (max sLo (B.aLo + mid + B.cLo)) ≤ walshS A := by
          rcases max_cases sLo (B.aLo + mid + B.cLo) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs0
          · rw [hm, toR_add, toR_add]; linarith [hIn.1, hIn.2.2.2.2.1]
        exact ihr { B with bLo := mid } _ sHi hr hA h21 h10 hs hn4 hInR hs0' hs1
  | splitC mid left right ihl ihr =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hs_eq := walshS_eq_trace_Z A
      rcases le_or_gt (walshZ A 2 2) (toR mid) with hc | hc
      · have hInL : realInBox A { B with cHi := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hc,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs1' : walshS A ≤ toR (min sHi (B.aHi + B.bHi + mid)) := by
          rcases min_cases sHi (B.aHi + B.bHi + mid) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs1
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.1, hIn.2.2.2.1]
        exact ihl { B with cHi := mid } sLo _ hl hA h21 h10 hs hn4 hInL hs0 hs1'
      · have hInR : realInBox A { B with cLo := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hc.le, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs0' : toR (max sLo (B.aLo + B.bLo + mid)) ≤ walshS A := by
          rcases max_cases sLo (B.aLo + B.bLo + mid) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs0
          · rw [hm, toR_add, toR_add]; linarith [hIn.1, hIn.2.2.1]
        exact ihr { B with cLo := mid } _ sHi hr hA h21 h10 hs hn4 hInR hs0' hs1
  | splitK mid left right ihl ihr =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      rcases le_or_gt (walshK A) (toR mid) with hk | hk
      · have hInL : realInBox A { B with kHi := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hk⟩
        exact ihl { B with kHi := mid } sLo sHi hl hA h21 h10 hs hn4 hInL hs0 hs1
      · have hInR : realInBox A { B with kLo := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hk.le, hIn.2.2.2.2.2.2.2⟩
        exact ihr { B with kLo := mid } sLo sHi hr hA h21 h10 hs hn4 hInR hs0 hs1
  | splitS mid left right ihl ihr =>
      intro B sLo sHi ht A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTree at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      rcases le_or_gt (walshS A) (toR mid) with hsm | hsm
      · exact ihl B sLo mid hl hA h21 h10 hs hn4 hIn hs0 hsm
      · exact ihr B mid sHi hr hA h21 h10 hs hn4 hIn hsm.le hs1

inductive TopCover where
  | leaf (B : Box4) (sLo sHi : Int)
  | splitA (mid : Int) (left right : TopCover)
  | splitB (mid : Int) (left right : TopCover)
  | splitC (mid : Int) (left right : TopCover)
  | splitK (mid : Int) (left right : TopCover)
  | splitS (mid : Int) (left right : TopCover)
  deriving Repr, DecidableEq

def topLeaves : TopCover → List (Box4 × Int × Int)
  | .leaf B sLo sHi => [(B, sLo, sHi)]
  | .splitA _ l r => topLeaves l ++ topLeaves r
  | .splitB _ l r => topLeaves l ++ topLeaves r
  | .splitC _ l r => topLeaves l ++ topLeaves r
  | .splitK _ l r => topLeaves l ++ topLeaves r
  | .splitS _ l r => topLeaves l ++ topLeaves r

def checkTop (B : Box4) (sLo sHi : Int) : TopCover → Bool
  | .leaf B0 s0 s1 => decide (B = B0 ∧ sLo = s0 ∧ sHi = s1)
  | .splitA mid left right =>
      decide (B.aLo ≤ mid ∧ mid ≤ B.aHi) &&
      checkTop { B with aHi := mid } sLo (min sHi (mid + B.bHi + B.cHi)) left &&
      checkTop { B with aLo := mid } (max sLo (mid + B.bLo + B.cLo)) sHi right
  | .splitB mid left right =>
      decide (B.bLo ≤ mid ∧ mid ≤ B.bHi) &&
      checkTop { B with bHi := mid } sLo (min sHi (B.aHi + mid + B.cHi)) left &&
      checkTop { B with bLo := mid } (max sLo (B.aLo + mid + B.cLo)) sHi right
  | .splitC mid left right =>
      decide (B.cLo ≤ mid ∧ mid ≤ B.cHi) &&
      checkTop { B with cHi := mid } sLo (min sHi (B.aHi + B.bHi + mid)) left &&
      checkTop { B with cLo := mid } (max sLo (B.aLo + B.bLo + mid)) sHi right
  | .splitK mid left right =>
      decide (B.kLo ≤ mid ∧ mid ≤ B.kHi) &&
      checkTop { B with kHi := mid } sLo sHi left &&
      checkTop { B with kLo := mid } sLo sHi right
  | .splitS mid left right =>
      decide (sLo ≤ mid ∧ mid ≤ sHi) &&
      checkTop B sLo mid left &&
      checkTop B mid sHi right

lemma checkTop_sound :
    ∀ (top : TopCover) (B : Box4) (sLo sHi : Int),
      checkTop B sLo sHi top = true →
      (∀ p ∈ topLeaves top,
        ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A) →
      ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
        walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
        1 / 5 < walshS A → ¬ in4CycleBallReal A →
        realInBox A B → toR sLo ≤ walshS A → walshS A ≤ toR sHi →
        0 < bernA2 A := by
  intro top
  induction top with
  | leaf B0 s0 s1 =>
      intro B sLo sHi ht hleaves A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTop at ht; simp only [decide_eq_true_eq] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩
      exact hleaves (B, sLo, sHi) (by simp [topLeaves]) hA h21 h10 hs hn4 hIn hs0 hs1
  | splitA mid left right ihl ihr =>
      intro B sLo sHi ht hleaves A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTop at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hleavesL : ∀ p ∈ topLeaves left, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inl hp) (A := A)
      have hleavesR : ∀ p ∈ topLeaves right, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inr hp) (A := A)
      have hs_eq := walshS_eq_trace_Z A
      rcases le_or_gt (walshZ A 0 0) (toR mid) with ha | ha
      · have hInL : realInBox A { B with aHi := mid } :=
          ⟨hIn.1, ha, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs1' : walshS A ≤ toR (min sHi (mid + B.bHi + B.cHi)) := by
          rcases min_cases sHi (mid + B.bHi + B.cHi) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs1
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.2.2.1, hIn.2.2.2.2.2.1]
        exact ihl { B with aHi := mid } sLo _ hl hleavesL hA h21 h10 hs hn4 hInL hs0 hs1'
      · have hInR : realInBox A { B with aLo := mid } :=
          ⟨ha.le, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs0' : toR (max sLo (mid + B.bLo + B.cLo)) ≤ walshS A := by
          rcases max_cases sLo (mid + B.bLo + B.cLo) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs0
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.2.1, hIn.2.2.2.2.1]
        exact ihr { B with aLo := mid } _ sHi hr hleavesR hA h21 h10 hs hn4 hInR hs0' hs1
  | splitB mid left right ihl ihr =>
      intro B sLo sHi ht hleaves A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTop at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hleavesL : ∀ p ∈ topLeaves left, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inl hp) (A := A)
      have hleavesR : ∀ p ∈ topLeaves right, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inr hp) (A := A)
      have hs_eq := walshS_eq_trace_Z A
      rcases le_or_gt (walshZ A 1 1) (toR mid) with hb | hb
      · have hInL : realInBox A { B with bHi := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hb, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs1' : walshS A ≤ toR (min sHi (B.aHi + mid + B.cHi)) := by
          rcases min_cases sHi (B.aHi + mid + B.cHi) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs1
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.1, hIn.2.2.2.2.2.1]
        exact ihl { B with bHi := mid } sLo _ hl hleavesL hA h21 h10 hs hn4 hInL hs0 hs1'
      · have hInR : realInBox A { B with bLo := mid } :=
          ⟨hIn.1, hIn.2.1, hb.le, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs0' : toR (max sLo (B.aLo + mid + B.cLo)) ≤ walshS A := by
          rcases max_cases sLo (B.aLo + mid + B.cLo) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs0
          · rw [hm, toR_add, toR_add]; linarith [hIn.1, hIn.2.2.2.2.1]
        exact ihr { B with bLo := mid } _ sHi hr hleavesR hA h21 h10 hs hn4 hInR hs0' hs1
  | splitC mid left right ihl ihr =>
      intro B sLo sHi ht hleaves A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTop at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hleavesL : ∀ p ∈ topLeaves left, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inl hp) (A := A)
      have hleavesR : ∀ p ∈ topLeaves right, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inr hp) (A := A)
      have hs_eq := walshS_eq_trace_Z A
      rcases le_or_gt (walshZ A 2 2) (toR mid) with hc | hc
      · have hInL : realInBox A { B with cHi := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hc,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs1' : walshS A ≤ toR (min sHi (B.aHi + B.bHi + mid)) := by
          rcases min_cases sHi (B.aHi + B.bHi + mid) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs1
          · rw [hm, toR_add, toR_add]; linarith [hIn.2.1, hIn.2.2.2.1]
        exact ihl { B with cHi := mid } sLo _ hl hleavesL hA h21 h10 hs hn4 hInL hs0 hs1'
      · have hInR : realInBox A { B with cLo := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hc.le, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2⟩
        have hs0' : toR (max sLo (B.aLo + B.bLo + mid)) ≤ walshS A := by
          rcases max_cases sLo (B.aLo + B.bLo + mid) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hs0
          · rw [hm, toR_add, toR_add]; linarith [hIn.1, hIn.2.2.1]
        exact ihr { B with cLo := mid } _ sHi hr hleavesR hA h21 h10 hs hn4 hInR hs0' hs1
  | splitK mid left right ihl ihr =>
      intro B sLo sHi ht hleaves A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTop at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hleavesL : ∀ p ∈ topLeaves left, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inl hp) (A := A)
      have hleavesR : ∀ p ∈ topLeaves right, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inr hp) (A := A)
      rcases le_or_gt (walshK A) (toR mid) with hk | hk
      · have hInL : realInBox A { B with kHi := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hIn.2.2.2.2.2.2.1, hk⟩
        exact ihl { B with kHi := mid } sLo sHi hl hleavesL hA h21 h10 hs hn4 hInL hs0 hs1
      · have hInR : realInBox A { B with kLo := mid } :=
          ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
            hk.le, hIn.2.2.2.2.2.2.2⟩
        exact ihr { B with kLo := mid } sLo sHi hr hleavesR hA h21 h10 hs hn4 hInR hs0 hs1
  | splitS mid left right ihl ihr =>
      intro B sLo sHi ht hleaves A hA h21 h10 hs hn4 hIn hs0 hs1
      unfold checkTop at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨_, hl⟩, hr⟩
      have hleavesL : ∀ p ∈ topLeaves left, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inl hp) (A := A)
      have hleavesR : ∀ p ∈ topLeaves right, ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
          walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
          1 / 5 < walshS A → ¬ in4CycleBallReal A →
          realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A :=
        fun p hp A => hleaves p (by simp only [topLeaves, List.mem_append]; exact Or.inr hp) (A := A)
      rcases le_or_gt (walshS A) (toR mid) with hsm | hsm
      · exact ihl B sLo mid hl hleavesL hA h21 h10 hs hn4 hIn hs0 hsm
      · exact ihr B mid sHi hr hleavesR hA h21 h10 hs hn4 hIn hsm.le hs1

def rawRootBox : Box4 := ⟨0, SCALE, 0, SCALE, 0, SCALE, 0, 3 * SCALE⟩

lemma realInBox_rawRoot {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    realInBox A rawRootBox ∧ walshS A ≤ toR (3 * SCALE) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_R
  have h0 : toR (0 : Int) = 0 := by simp [toR]
  have h1 : toR SCALE = 1 := toR_SCALE_eq_one
  have h3 : toR (3 * SCALE) = 3 := by unfold toR; push_cast; field_simp [hS.ne']
  have hs := walshS_mem_Icc hA
  have hK : walshK A ≤ 3 := by
    have hu : walshU A ≤ toR (uMaxHi (3 * SCALE)) :=
      (walshU_le_uMax hA).trans (uMax_le_uMaxHi hs.1 (hs.2.trans_eq h3.symm))
    have hum : uMaxHi (3 * SCALE) = 3 * SCALE := by decide
    have hUD := walshU_eq_D_add_K A
    have hd : 0 ≤ walshD A := by unfold walshD; positivity
    rw [hum, h3] at hu; linarith
  dsimp only [rawRootBox, realInBox]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h0]; exact walshZ_diag_nonneg A 0
  · rw [h1]; exact walshZ_diag_le_one hA 0
  · rw [h0]; exact walshZ_diag_nonneg A 1
  · rw [h1]; exact walshZ_diag_le_one hA 1
  · rw [h0]; exact walshZ_diag_nonneg A 2
  · rw [h1]; exact walshZ_diag_le_one hA 2
  · rw [h0]; exact walshK_nonneg A
  · rw [h3]; exact hK
  · rw [h3]; exact hs.2

theorem order4_outer_of_top {top : TopCover}
    (htop : checkTop rawRootBox S0_LO (3 * SCALE) top = true)
    (hleaves : ∀ p ∈ topLeaves top,
      ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, IsDoublyStochastic A →
        walshZ A 2 2 ≤ walshZ A 1 1 → walshZ A 1 1 ≤ walshZ A 0 0 →
        1 / 5 < walshS A → ¬ in4CycleBallReal A →
        realInBox A p.1 → toR p.2.1 ≤ walshS A → walshS A ≤ toR p.2.2 → 0 < bernA2 A)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hs : 1 / 5 < walshS A) (hn4 : ¬ in4CycleBallReal A) :
    0 < bernA2 A := by
  have ⟨hIn, hs1⟩ := realInBox_rawRoot hA
  have hS0 : toR S0_LO ≤ 1 / 5 := by unfold toR S0_LO SCALE; norm_num
  exact checkTop_sound top rawRootBox S0_LO (3 * SCALE) htop hleaves hA h21 h10 hs hn4
    hIn (hS0.trans hs.le) hs1

end OuterSection4

end MincProblem8
