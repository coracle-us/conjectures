import Conjectures.LiebOrder5.Defs
import Conjectures.LiebOrder5.BlockLieb
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): Core Definitions, WB-SOS Engine & Hadamard/Compound Identities

This file provides the core infrastructure for `Conjectures.LiebOrder6`:
1. Exact algebraic number rings (`ZGauss`, `ZSqrt5`, `omega3`, `ZOmega`) with embeddings into `ℂ`.
2. Fast unboxed permutation arithmetic `P6` and lexicographic `perm6Equiv : Fin 720 ≃ Equiv.Perm (Fin 6)`.
3. Universal `dominance_of_cert6_C` bridge and fast generator-closure subgroup membership helpers.
4. Unified degree-6 Walled-Brauer SOS positivity engine (`wb6_canonical_realizable`) covering all 6
   canonical contraction blocks (`B51_1`, `B42_1`, `B42_2`, `B33_1`, `B33_2`, `B33_3`) and all 96
   raw `S_6`-conjugate blocks simultaneously, with pure unboxed `P6` pair computation.
5. Balanced binary tree accumulator `BT`, upper-triangular sparse fold `foldUpper`, and the Dual
   Orbit-Sum Bridge (`OrbitData6`, `cert6_generic_nonneg`) for kernel-checked (`by decide`, zero
   `native_decide`) certificate verification over `ℤ`, `ℤ[√5]`, `ℤ[i]`, and `ℤ[ω]`.
6. Universal block-compound PSD theorem (`blockCompound_posSemidef`), 2×2 and 3×3 Hadamard
   inequalities, Order-6 Lieb block inequalities (`(1,5)`, `(2,4)`, `(3,3)`, `(2,2,2)`), the 16
   canonical transitive subgroups `canonC41..canonC56`, all 5 Hadamard+Lieb identities
   (`#51 ch1/ch3`, `#53 ch1/ch3`, `#45 ch3`), and all 3 compound/index-2 reductions
   (`#48 ch4 ≤ #51 ch2`, `#48 ch2 ≤ #51 ch0`, `#52 ch0 = ½(#54 ch0 + #54 ch1)`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ## 1. Exact Algebraic Number Rings (`ZGauss`, `ZSqrt5`, `ZOmega`) -/

/-- Gaussian integers `re + im * i`. -/
structure ZGauss where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace ZGauss
def zero : ZGauss := ⟨0, 0⟩
def add (x y : ZGauss) : ZGauss := ⟨x.re + y.re, x.im + y.im⟩
def mul (x y : ZGauss) : ZGauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZGauss) : ZGauss := ⟨x.re, -x.im⟩
def smulInt (k : ℤ) (x : ZGauss) : ZGauss := ⟨k * x.re, k * x.im⟩
noncomputable def toC (x : ZGauss) : ℂ := (x.re : ℂ) + (x.im : ℂ) * Complex.I

@[simp] lemma toC_zero : toC zero = 0 := by simp [toC, zero]
lemma toC_add (x y : ZGauss) : toC (add x y) = toC x + toC y := by simp [toC, add]; ring
lemma toC_mul (x y : ZGauss) : toC (mul x y) = toC x * toC y := by
  simp [toC, mul]; ring_nf; rw [Complex.I_sq]; ring
lemma toC_conj (x : ZGauss) : toC (conj x) = star (toC x) := by simp [toC, conj]
lemma toC_smulInt (k : ℤ) (x : ZGauss) : toC (smulInt k x) = (k : ℂ) * toC x := by
  simp [toC, smulInt]; ring
end ZGauss

/-- Real quadratic integers `a + b * √5`. -/
structure ZSqrt5 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZSqrt5
def zero : ZSqrt5 := ⟨0, 0⟩
def add (x y : ZSqrt5) : ZSqrt5 := ⟨x.a + y.a, x.b + y.b⟩
def smulInt (k : ℤ) (x : ZSqrt5) : ZSqrt5 := ⟨k * x.a, k * x.b⟩
noncomputable def toR (x : ZSqrt5) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5
noncomputable def toC (x : ZSqrt5) : ℂ := (toR x : ℂ)

def isPos (x : ZSqrt5) : Bool :=
  if 0 ≤ x.a ∧ 0 ≤ x.b then decide (0 < x.a ∨ 0 < x.b)
  else if x.a ≤ 0 ∧ x.b ≤ 0 then false
  else if 0 < x.a ∧ x.b < 0 then decide (5 * x.b * x.b < x.a * x.a)
  else decide (x.a * x.a < 5 * x.b * x.b)

lemma toR_nonneg_of_isPos {x : ZSqrt5} (h : x.isPos = true) : 0 ≤ x.toR := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  dsimp [isPos] at h
  by_cases h1 : 0 ≤ x.a ∧ 0 ≤ x.b
  · dsimp [toR]
    have ha : (0 : ℝ) ≤ (x.a : ℝ) := by exact_mod_cast h1.1
    have hb : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast h1.2
    positivity
  · rw [if_neg h1] at h
    by_cases h2 : x.a ≤ 0 ∧ x.b ≤ 0
    · rw [if_pos h2] at h; simp at h
    · rw [if_neg h2] at h
      by_cases h3 : 0 < x.a ∧ x.b < 0
      · rw [if_pos h3] at h
        have hsq : 5 * x.b * x.b < x.a * x.a := of_decide_eq_true h
        have hsqR : 5 * (x.b : ℝ) * (x.b : ℝ) < (x.a : ℝ) * (x.a : ℝ) := by exact_mod_cast hsq
        have ha : (0 : ℝ) < (x.a : ℝ) := by exact_mod_cast h3.1
        have hb : (x.b : ℝ) < 0 := by exact_mod_cast h3.2
        have h5b : ((x.b : ℝ) * Real.sqrt 5) ^ 2 = 5 * (x.b : ℝ) * (x.b : ℝ) := by
          rw [mul_pow, hs5]; ring
        have hdiff : 0 < (x.a : ℝ) - (x.b : ℝ) * Real.sqrt 5 := by nlinarith [ha, hb, hs5_pos]
        dsimp [toR]; nlinarith [h5b, hdiff]
      · rw [if_neg h3] at h
        have hsq : x.a * x.a < 5 * x.b * x.b := of_decide_eq_true h
        have hsqR : (x.a : ℝ) * (x.a : ℝ) < 5 * (x.b : ℝ) * (x.b : ℝ) := by exact_mod_cast hsq
        have ha_le : (x.a : ℝ) ≤ 0 := by
          have : x.a ≤ 0 := by omega
          exact_mod_cast this
        have hb : (0 : ℝ) < (x.b : ℝ) := by
          have : 0 < x.b := by omega
          exact_mod_cast this
        have h5b : ((x.b : ℝ) * Real.sqrt 5) ^ 2 = 5 * (x.b : ℝ) * (x.b : ℝ) := by
          rw [mul_pow, hs5]; ring
        have hdiff : 0 < (x.b : ℝ) * Real.sqrt 5 - (x.a : ℝ) := by nlinarith [ha_le, hb, hs5_pos]
        dsimp [toR]; nlinarith [h5b, hdiff]

@[simp] lemma toC_zero : toC zero = 0 := by simp [toC, toR, zero]
lemma toC_add (x y : ZSqrt5) : toC (add x y) = toC x + toC y := by simp [toC, toR, add]; ring
lemma toC_smulInt (k : ℤ) (x : ZSqrt5) : toC (smulInt k x) = (k : ℂ) * toC x := by
  simp [toC, toR, smulInt]; ring
end ZSqrt5

/-- Primitive cube root of unity `ω = -1/2 + i * √3 / 2`. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3, sq, Complex.mul_re]
    nlinarith [hsq3]
  · simp [omega3, sq, Complex.mul_im]
    ring

lemma omega3_cube : omega3 ^ 3 = 1 := by
  calc omega3 ^ 3 = omega3 * omega3 ^ 2 := by ring
    _ = omega3 * (-1 - omega3) := by rw [omega3_sq]
    _ = -omega3 - omega3 ^ 2 := by ring
    _ = -omega3 - (-1 - omega3) := by rw [omega3_sq]
    _ = 1 := by ring

lemma omega3_star : star omega3 = -1 - omega3 := by
  apply Complex.ext
  · simp [omega3]; ring
  · simp [omega3]

lemma omega3_star_eq_sq : star omega3 = omega3 ^ 2 := by
  rw [omega3_star, omega3_sq]

/-- Eisenstein integers `a + b * ω` (`ω² = -1 - ω`, `conj ω = -1 - ω`). -/
structure ZOmega where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZOmega
def zero : ZOmega := ⟨0, 0⟩
def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : ZOmega) : ZOmega := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩
def smulInt (k : ℤ) (x : ZOmega) : ZOmega := ⟨k * x.a, k * x.b⟩
noncomputable def toC (x : ZOmega) : ℂ := (x.a : ℂ) + (x.b : ℂ) * omega3

@[simp] lemma toC_zero : toC zero = 0 := by simp [toC, zero]
lemma toC_add (x y : ZOmega) : toC (add x y) = toC x + toC y := by simp [toC, add]; ring
lemma toC_mul (x y : ZOmega) : toC (mul x y) = toC x * toC y := by
  dsimp [toC, mul]
  push_cast
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * omega3_sq
lemma toC_conj (x : ZOmega) : toC (conj x) = star (toC x) := by
  dsimp [toC, conj]
  simp only [map_add, map_mul, map_intCast]
  simp only [← Complex.star_def, omega3_star]
  push_cast
  ring
lemma toC_smulInt (k : ℤ) (x : ZOmega) : toC (smulInt k x) = (k : ℂ) * toC x := by
  simp [toC, smulInt]; ring
end ZOmega

/-! ## 2. Unboxed `P6` & Lexicographic `Fin 720 ≃ Equiv.Perm (Fin 6)` -/

/-- Unboxed 6-element tuple of naturals representing a permutation of `{0,1,2,3,4,5}` with zero
proof overhead during kernel reduction. -/
structure P6 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  deriving DecidableEq, Repr

namespace P6

def get (p : P6) : Nat → Nat
  | 0 => p.p0
  | 1 => p.p1
  | 2 => p.p2
  | 3 => p.p3
  | 4 => p.p4
  | _ => p.p5

def comp (p q : P6) : P6 :=
  ⟨p.get q.p0, p.get q.p1, p.get q.p2, p.get q.p3, p.get q.p4, p.get q.p5⟩

def findPos (p : P6) (y : Nat) : Nat :=
  if p.p0 == y then 0
  else if p.p1 == y then 1
  else if p.p2 == y then 2
  else if p.p3 == y then 3
  else if p.p4 == y then 4
  else 5

def inv (p : P6) : P6 :=
  ⟨p.findPos 0, p.findPos 1, p.findPos 2, p.findPos 3, p.findPos 4, p.findPos 5⟩

def lehmer (p : P6) : Nat :=
  let a := p.p0
  let b := p.p1
  let c := p.p2
  let d := p.p3
  let e := p.p4
  let b' := if b < a then b else b - 1
  let c' := c - ((if c < a then 0 else 1) + (if c < b then 0 else 1))
  let d' := d - ((if d < a then 0 else 1) + (if d < b then 0 else 1) + (if d < c then 0 else 1))
  let e' := e - ((if e < a then 0 else 1) + (if e < b then 0 else 1) + (if e < c then 0 else 1) + (if e < d then 0 else 1))
  120 * a + 24 * b' + 6 * c' + 2 * d' + e'

def ofPerm (σ : Equiv.Perm (Fin 6)) : P6 :=
  ⟨(σ 0).1, (σ 1).1, (σ 2).1, (σ 3).1, (σ 4).1, (σ 5).1⟩

lemma get_ofPerm (σ : Equiv.Perm (Fin 6)) (i : Fin 6) : (ofPerm σ).get i.1 = (σ i).1 := by
  fin_cases i <;> rfl

lemma ofPerm_mul (σ τ : Equiv.Perm (Fin 6)) : ofPerm (σ * τ) = (ofPerm σ).comp (ofPerm τ) := by
  unfold ofPerm comp
  simp only [Equiv.Perm.mul_apply, ← get_ofPerm σ]
  rfl

lemma ext_fin6 {p q : P6} (h : ∀ i : Fin 6, p.get i.1 = q.get i.1) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [get] at h0 h1 h2 h3 h4 h5
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; rfl

end P6

private def popAt6 : List Nat → Nat → Nat × List Nat
  | x :: xs, 0 => (x, xs)
  | x :: xs, n + 1 => let r := popAt6 xs n; (r.1, x :: r.2)
  | [], _ => (0, [])

/-- Lexicographic Lehmer decoder `k ∈ [0..719] ↦ P6`, matching `itertools.permutations(range(6))`. -/
def p6OfNat (k : Nat) : P6 :=
  let d0 := k / 120; let r1 := k % 120
  let d1 := r1 / 24; let r2 := r1 % 24
  let d2 := r2 / 6;  let r3 := r2 % 6
  let d3 := r3 / 2;  let d4 := r3 % 2
  let (v0, l1) := popAt6 [0, 1, 2, 3, 4, 5] d0
  let (v1, l2) := popAt6 l1 d1
  let (v2, l3) := popAt6 l2 d2
  let (v3, l4) := popAt6 l3 d3
  let (v4, l5) := popAt6 l4 d4
  let v5 := l5.headD 0
  ⟨v0, v1, v2, v3, v4, v5⟩

/-- Split universal quantification over `Fin 720` into `Fin 30 × Fin 24` for fast kernel `decide`. -/
lemma forall_fin720 {P : Fin 720 → Prop}
    (h : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨24 * q.1 + r.1, by omega⟩) :
    ∀ k : Fin 720, P k := by
  intro k
  have hk : (⟨24 * (k.1 / 24) + k.1 % 24, by omega⟩ : Fin 720) = k := by
    apply Fin.ext; dsimp; omega
  rw [← hk]
  exact h ⟨k.1 / 24, by omega⟩ ⟨k.1 % 24, by omega⟩

private lemma p6OfNat_lt : ∀ k : Fin 720, ∀ i : Fin 6, (p6OfNat k.1).get i.1 < 6 :=
  forall_fin720 (by decide)

private lemma p6OfNat_inv_lt : ∀ k : Fin 720, ∀ i : Fin 6, (p6OfNat k.1).inv.get i.1 < 6 :=
  forall_fin720 (by decide)

private lemma p6OfNat_left_inv :
    ∀ k : Fin 720, ∀ i : Fin 6, (p6OfNat k.1).inv.get ((p6OfNat k.1).get i.1) = i.1 :=
  forall_fin720 (by decide)

private lemma p6OfNat_right_inv :
    ∀ k : Fin 720, ∀ i : Fin 6, (p6OfNat k.1).get ((p6OfNat k.1).inv.get i.1) = i.1 :=
  forall_fin720 (by decide)

lemma p6OfNat_lehmer : ∀ k : Fin 720, (p6OfNat k.1).lehmer = k.1 :=
  forall_fin720 (by decide)

/-- Lexicographic enumeration `Fin 720 → Equiv.Perm (Fin 6)`. -/
def perm6OfFin (k : Fin 720) : Equiv.Perm (Fin 6) where
  toFun i := ⟨(p6OfNat k.1).get i.1, p6OfNat_lt k i⟩
  invFun i := ⟨(p6OfNat k.1).inv.get i.1, p6OfNat_inv_lt k i⟩
  left_inv i := Fin.ext (p6OfNat_left_inv k i)
  right_inv i := Fin.ext (p6OfNat_right_inv k i)

/-- Lehmer-code index `Equiv.Perm (Fin 6) → Fin 720`. -/
def finOfPerm6 (σ : Equiv.Perm (Fin 6)) : Fin 720 :=
  ⟨(P6.ofPerm σ).lehmer % 720, Nat.mod_lt _ (by decide)⟩

lemma p6_ofPerm_perm6OfFin (k : Fin 720) : P6.ofPerm (perm6OfFin k) = p6OfNat k.1 := by
  apply P6.ext_fin6
  intro i
  rw [P6.get_ofPerm]
  rfl

lemma finOfPerm6_perm6OfFin (k : Fin 720) : finOfPerm6 (perm6OfFin k) = k := by
  apply Fin.ext
  change (P6.ofPerm (perm6OfFin k)).lehmer % 720 = k.1
  rw [p6_ofPerm_perm6OfFin, p6OfNat_lehmer, Nat.mod_eq_of_lt k.2]

lemma perm6OfFin_finOfPerm6 : ∀ σ : Equiv.Perm (Fin 6), perm6OfFin (finOfPerm6 σ) = σ := by
  have hbij : Function.Bijective perm6OfFin :=
    (Fintype.bijective_iff_injective_and_card perm6OfFin).mpr
      ⟨Function.LeftInverse.injective finOfPerm6_perm6OfFin, by simp [Fintype.card_perm]; decide⟩
  intro σ
  rcases hbij.2 σ with ⟨k, rfl⟩
  rw [finOfPerm6_perm6OfFin]

/-- Canonical lexicographic bijection `Fin 720 ≃ Equiv.Perm (Fin 6)`. -/
def perm6Equiv : Fin 720 ≃ Equiv.Perm (Fin 6) :=
  ⟨perm6OfFin, finOfPerm6, finOfPerm6_perm6OfFin, perm6OfFin_finOfPerm6⟩

lemma p6_ofPerm_inv (σ : Equiv.Perm (Fin 6)) : P6.ofPerm σ⁻¹ = (P6.ofPerm σ).inv := by
  have h := perm6OfFin_finOfPerm6 σ
  rw [← h, p6_ofPerm_perm6OfFin]
  apply P6.ext_fin6
  intro i
  rw [P6.get_ofPerm]
  rfl

lemma p6_lehmer_ofPerm (σ : Equiv.Perm (Fin 6)) : (P6.ofPerm σ).lehmer = (finOfPerm6 σ).1 := by
  have h := perm6OfFin_finOfPerm6 σ
  conv_lhs => rw [← h]
  rw [p6_ofPerm_perm6OfFin, p6OfNat_lehmer]

lemma perm6_conj_sum_equiv (g : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 6) → ℂ) :
    ∑ k : Fin 720, f (g * perm6OfFin k * g⁻¹) = ∑ k : Fin 720, f (perm6OfFin k) := by
  let e : Fin 720 ≃ Fin 720 :=
    perm6Equiv.trans ((Equiv.mulLeft g).trans ((Equiv.mulRight g⁻¹).trans perm6Equiv.symm))
  refine Fintype.sum_equiv e _ _ fun k => ?_
  change f (g * perm6OfFin k * g⁻¹) = f (perm6OfFin (finOfPerm6 (g * perm6OfFin k * g⁻¹)))
  rw [perm6OfFin_finOfPerm6]

/-! ## 3. Universal Certificate Dominance Bridge & Fast Subgroup Closure Helpers -/

open scoped Classical in
/-- Universal bridge converting any nonnegative linear form over `Fin 720 → ℂ` matching
`scale * (1 - (χ 1)⁻¹ χ)` into permanental dominance `(d_chi_H H χ A).re ≤ A.permanent.re`. -/
lemma dominance_of_cert6_C (H : Subgroup (Equiv.Perm (Fin 6))) (χ : H → ℂ)
    (target : Fin 720 → ℂ) (scale : ℕ) (hscale : 0 < scale)
    (hmatch : ∀ k : Fin 720, target k = (scale : ℂ) *
      (1 - if h : perm6OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm6OfFin k, h⟩ else 0))
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 720, target k * permProd A (perm6OfFin k)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have hsum :
      ∑ k : Fin 720, target k * permProd A (perm6OfFin k) =
        (scale : ℂ) * (A.permanent - d_chi_H H χ A) := by
    simp_rw [hmatch, mul_assoc, ← Finset.mul_sum]
    apply congrArg ((scale : ℂ) * ·)
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm6Equiv _ _ (fun _ => rfl)]
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    apply congrArg (_ - ·)
    unfold d_chi_H
    rw [Finset.mul_sum]
    have hs :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ ∈ H),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ =
        ∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [Finset.sum_filter] at hs
    have hrhs : ∑ σ : Equiv.Perm (Fin 6),
        (if σ ∈ H then (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ else 0) =
        ∑ σ : Equiv.Perm (Fin 6),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ H <;> simp [h]
    rw [hrhs] at hs
    have hperm : ∑ k : Fin 720,
        (if h : perm6OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm6OfFin k, h⟩ else 0) *
          permProd A (perm6OfFin k) =
        ∑ σ : Equiv.Perm (Fin 6),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ :=
      Fintype.sum_equiv perm6Equiv _ _ (fun _ => rfl)
    rw [hperm, hs]
    have hfin_eq :
        (∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1) =
        ∑ σ : H, (χ 1)⁻¹ * (χ σ * permProd A σ.1) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [dif_pos σ.2]
      ring
    convert hfin_eq
  rw [hsum] at hcert
  have hre : ((scale : ℂ) * (A.permanent - d_chi_H H χ A)).re =
      (scale : ℝ) * (A.permanent.re - (d_chi_H H χ A).re) := by
    have : (scale : ℂ) = ((scale : ℝ) : ℂ) := (Complex.ofReal_natCast scale).symm
    rw [this, Complex.re_ofReal_mul, Complex.sub_re]
  rw [hre] at hcert
  have hpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hnn := nonneg_of_mul_nonneg_right hcert hpos
  linarith

/-- Fast BFS-certificate membership characterization for any 2-generator subgroup of `S_6`:
checks only `O(720)` `P6` operations instead of `|H|²`. -/
lemma closure2_mem_iff (g1 g2 : Fin 720) (inH : Fin 720 → Bool)
    (depth : Fin 720 → Nat) (parent : Fin 720 → Fin 720 × Bool)
    (h0 : inH 0 = true)
    (hg1 : inH g1 = true) (hg2 : inH g2 = true)
    (hstep : ∀ k : Fin 720, inH k = true → k ≠ 0 →
      inH (parent k).1 = true ∧ depth (parent k).1 < depth k ∧
      p6OfNat k.1 = (p6OfNat (parent k).1.1).comp (p6OfNat (if (parent k).2 then g2.1 else g1.1)))
    (hmul1 : ∀ k : Fin 720, inH k = true →
      inH ⟨((p6OfNat k.1).comp (p6OfNat g1.1)).lehmer % 720, Nat.mod_lt _ (by decide)⟩ = true)
    (hmul2 : ∀ k : Fin 720, inH k = true →
      inH ⟨((p6OfNat k.1).comp (p6OfNat g2.1)).lehmer % 720, Nat.mod_lt _ (by decide)⟩ = true)
    (hinv : ∀ k : Fin 720, inH k = true →
      inH ⟨(p6OfNat k.1).inv.lehmer % 720, Nat.mod_lt _ (by decide)⟩ = true) :
    ∀ k : Fin 720, perm6OfFin k ∈ Subgroup.closure ({perm6OfFin g1, perm6OfFin g2} : Set (Equiv.Perm (Fin 6))) ↔
      inH k = true := by
  have h_one : perm6OfFin 0 = 1 := by
    apply Equiv.ext; intro i; fin_cases i <;> decide
  have h_mul_eq : ∀ a b : Fin 720,
      finOfPerm6 (perm6OfFin a * perm6OfFin b) =
        ⟨((p6OfNat a.1).comp (p6OfNat b.1)).lehmer % 720, Nat.mod_lt _ (by decide)⟩ := by
    intro a b
    apply Fin.ext
    change (P6.ofPerm (perm6OfFin a * perm6OfFin b)).lehmer % 720 = _
    rw [P6.ofPerm_mul, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]
  have h_inv_eq : ∀ a : Fin 720,
      finOfPerm6 (perm6OfFin a)⁻¹ =
        ⟨(p6OfNat a.1).inv.lehmer % 720, Nat.mod_lt _ (by decide)⟩ := by
    intro a
    apply Fin.ext
    change (P6.ofPerm (perm6OfFin a)⁻¹).lehmer % 720 = _
    rw [p6_ofPerm_inv, p6_ofPerm_perm6OfFin]
  have h_in_closure : ∀ n : Nat, ∀ k : Fin 720, depth k ≤ n → inH k = true →
      perm6OfFin k ∈ Subgroup.closure ({perm6OfFin g1, perm6OfFin g2} : Set (Equiv.Perm (Fin 6))) := by
    intro n
    induction n with
    | zero =>
      intro k hdk hk
      by_cases hk0 : k = 0
      · rw [hk0, h_one]; exact Subgroup.one_mem _
      · have hs := (hstep k hk hk0).2.1
        omega
    | succ n ih =>
      intro k hdk hk
      by_cases hk0 : k = 0
      · rw [hk0, h_one]; exact Subgroup.one_mem _
      · obtain ⟨hp_in, hp_lt, hp_eq⟩ := hstep k hk hk0
        have hp_mem := ih (parent k).1 (by omega) hp_in
        have hperm_eq : perm6OfFin k =
            perm6OfFin (parent k).1 * perm6OfFin (if (parent k).2 then g2 else g1) := by
          apply Equiv.ext; intro i
          have hget := congr_arg (fun p : P6 => p.get i.1) hp_eq
          have h1 : (perm6OfFin k i).1 = (p6OfNat k.1).get i.1 := rfl
          have h2 : ((perm6OfFin (parent k).1 * perm6OfFin (if (parent k).2 then g2 else g1)) i).1 =
              ((p6OfNat (parent k).1.1).comp (p6OfNat (if (parent k).2 then g2.1 else g1.1))).get i.1 := by
            rw [← P6.get_ofPerm, P6.ofPerm_mul, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]
            cases (parent k).2 <;> rfl
          exact Fin.ext (h1.trans (hget.trans h2.symm))
        rw [hperm_eq]
        refine Subgroup.mul_mem _ hp_mem ?_
        cases (parent k).2
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
  have h_mul_closed : ∀ n : Nat, ∀ b : Fin 720, depth b ≤ n → inH b = true →
      ∀ a : Fin 720, inH a = true → inH (finOfPerm6 (perm6OfFin a * perm6OfFin b)) = true := by
    intro n
    induction n with
    | zero =>
      intro b hdb hb a ha
      by_cases hb0 : b = 0
      · rw [hb0, h_one, mul_one, finOfPerm6_perm6OfFin]; exact ha
      · have hs := (hstep b hb hb0).2.1; omega
    | succ n ih =>
      intro b hdb hb a ha
      by_cases hb0 : b = 0
      · rw [hb0, h_one, mul_one, finOfPerm6_perm6OfFin]; exact ha
      · obtain ⟨hp_in, hp_lt, hp_eq⟩ := hstep b hb hb0
        have hperm_eq : perm6OfFin b =
            perm6OfFin (parent b).1 * perm6OfFin (if (parent b).2 then g2 else g1) := by
          apply Equiv.ext; intro i
          have hget := congr_arg (fun p : P6 => p.get i.1) hp_eq
          have h1 : (perm6OfFin b i).1 = (p6OfNat b.1).get i.1 := rfl
          have h2 : ((perm6OfFin (parent b).1 * perm6OfFin (if (parent b).2 then g2 else g1)) i).1 =
              ((p6OfNat (parent b).1.1).comp (p6OfNat (if (parent b).2 then g2.1 else g1.1))).get i.1 := by
            rw [← P6.get_ofPerm, P6.ofPerm_mul, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]
            cases (parent b).2 <;> rfl
          exact Fin.ext (h1.trans (hget.trans h2.symm))
        rw [hperm_eq, ← mul_assoc]
        let c := finOfPerm6 (perm6OfFin a * perm6OfFin (parent b).1)
        have hc : inH c = true := ih (parent b).1 (by omega) hp_in a ha
        have hpc : perm6OfFin a * perm6OfFin (parent b).1 = perm6OfFin c :=
          (perm6OfFin_finOfPerm6 _).symm
        rw [hpc]
        cases hbool : (parent b).2
        · simp only [Bool.false_eq_true, ↓reduceIte, h_mul_eq]; exact hmul1 c hc
        · simp only [↓reduceIte, h_mul_eq]; exact hmul2 c hc
  let H_inH : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {σ | inH (finOfPerm6 σ) = true}
      one_mem' := by
        change inH (finOfPerm6 1) = true
        rw [← h_one, finOfPerm6_perm6OfFin]; exact h0
      mul_mem' := by
        intro σ τ hσ hτ
        change inH (finOfPerm6 (σ * τ)) = true
        rw [← perm6OfFin_finOfPerm6 σ, ← perm6OfFin_finOfPerm6 τ]
        exact h_mul_closed (depth (finOfPerm6 τ)) (finOfPerm6 τ) le_rfl hτ (finOfPerm6 σ) hσ
      inv_mem' := by
        intro σ hσ
        change inH (finOfPerm6 σ⁻¹) = true
        rw [← perm6OfFin_finOfPerm6 σ, h_inv_eq]
        exact hinv (finOfPerm6 σ) hσ }
  have hle : Subgroup.closure ({perm6OfFin g1, perm6OfFin g2} : Set (Equiv.Perm (Fin 6))) ≤ H_inH := by
    rw [Subgroup.closure_le]
    intro σ hσ
    rcases hσ with rfl | rfl
    · change inH (finOfPerm6 (perm6OfFin g1)) = true; rw [finOfPerm6_perm6OfFin]; exact hg1
    · change inH (finOfPerm6 (perm6OfFin g2)) = true; rw [finOfPerm6_perm6OfFin]; exact hg2
  intro k
  constructor
  · intro hk
    have hmem : perm6OfFin k ∈ H_inH := hle hk
    change inH (finOfPerm6 (perm6OfFin k)) = true at hmem
    rwa [finOfPerm6_perm6OfFin] at hmem
  · intro hk
    exact h_in_closure (depth k) k le_rfl hk

/-! ## 4. Unified Degree-6 Walled-Brauer SOS Engine -/

private lemma perm_preserves_lt_iff {k : ℕ} (σ : Equiv.Perm (Fin 6))
    (h : ∀ i : Fin 6, i.1 < k → (σ i).1 < k) (i : Fin 6) :
    (σ i).1 < k ↔ i.1 < k := by
  let S : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => x.1 < k)
  have hsub : S.image σ ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩
  have heq : S.image σ = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective S σ.injective])
  constructor
  · intro hσ
    have hy : σ i ∈ S.image σ := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, hji⟩
    have hij : j = i := σ.injective hji
    subst hij
    exact (Finset.mem_filter.mp hj).2
  · exact h i

private lemma perm_inv_preserves_lt_iff {k : ℕ} (σ : Equiv.Perm (Fin 6))
    (h : ∀ i : Fin 6, i.1 < k → (σ i).1 < k) (i : Fin 6) :
    (σ⁻¹ i).1 < k ↔ i.1 < k := by
  have h1 := perm_preserves_lt_iff σ h (σ⁻¹ i)
  simpa using h1.symm

/-- Composite domain bijection `wbDom k σ₁ σ₂`: acts as `σ₂` on `{0..k-1}` and `σ₁` on `{k..5}`. -/
def wbDom (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin 6))
    (h₁ : ∀ i : Fin 6, i.1 < k → (σ₁ i).1 < k)
    (h₂ : ∀ i : Fin 6, i.1 < k → (σ₂ i).1 < k) : Equiv.Perm (Fin 6) where
  toFun i := if i.1 < k then σ₂ i else σ₁ i
  invFun x := if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x
  left_inv i := by
    by_cases hi : i.1 < k
    · have h2 : (σ₂ i).1 < k := h₂ i hi
      simp [hi, h2]
    · have h1 : ¬ (σ₁ i).1 < k := fun hc => hi ((perm_preserves_lt_iff σ₁ h₁ i).mp hc)
      simp [hi, h1]
  right_inv x := by
    by_cases hx : x.1 < k
    · have h2 : (σ₂⁻¹ x).1 < k := (perm_inv_preserves_lt_iff σ₂ h₂ x).mpr hx
      change (if (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x).1 < k
        then σ₂ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)
        else σ₁ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)) = x
      rw [if_pos hx, if_pos h2]
      exact Equiv.apply_symm_apply σ₂ x
    · have h1 : ¬ (σ₁⁻¹ x).1 < k := fun hc => hx ((perm_inv_preserves_lt_iff σ₁ h₁ x).mp hc)
      change (if (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x).1 < k
        then σ₂ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)
        else σ₁ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)) = x
      rw [if_neg hx, if_neg h1]
      exact Equiv.apply_symm_apply σ₁ x

/-- Canonical contraction involution swapping `s ↔ k + s` for `0 ≤ s < t`. -/
def wbSwap (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) : Equiv.Perm (Fin 6) where
  toFun i :=
    if h1 : i.1 < t then ⟨i.1 + k, by omega⟩
    else if h2 : k ≤ i.1 ∧ i.1 < k + t then ⟨i.1 - k, by omega⟩
    else i
  invFun i :=
    if h1 : i.1 < t then ⟨i.1 + k, by omega⟩
    else if h2 : k ≤ i.1 ∧ i.1 < k + t then ⟨i.1 - k, by omega⟩
    else i
  left_inv i := by
    dsimp only
    by_cases h1 : i.1 < t
    · rw [dif_pos h1]
      have ha : ¬ (⟨i.1 + k, by omega⟩ : Fin 6).1 < t := by dsimp; omega
      have hb : k ≤ (⟨i.1 + k, by omega⟩ : Fin 6).1 ∧ (⟨i.1 + k, by omega⟩ : Fin 6).1 < k + t := by dsimp; omega
      rw [dif_neg ha, dif_pos hb]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h1]
      by_cases h2 : k ≤ i.1 ∧ i.1 < k + t
      · rw [dif_pos h2]
        have ha : (⟨i.1 - k, by omega⟩ : Fin 6).1 < t := by dsimp; omega
        rw [dif_pos ha]; apply Fin.ext; dsimp; omega
      · rw [dif_neg h2, dif_neg h1, dif_neg h2]
  right_inv i := by
    dsimp only
    by_cases h1 : i.1 < t
    · rw [dif_pos h1]
      have ha : ¬ (⟨i.1 + k, by omega⟩ : Fin 6).1 < t := by dsimp; omega
      have hb : k ≤ (⟨i.1 + k, by omega⟩ : Fin 6).1 ∧ (⟨i.1 + k, by omega⟩ : Fin 6).1 < k + t := by dsimp; omega
      rw [dif_neg ha, dif_pos hb]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h1]
      by_cases h2 : k ≤ i.1 ∧ i.1 < k + t
      · rw [dif_pos h2]
        have ha : (⟨i.1 - k, by omega⟩ : Fin 6).1 < t := by dsimp; omega
        rw [dif_pos ha]; apply Fin.ext; dsimp; omega
      · rw [dif_neg h2, dif_neg h1, dif_neg h2]

lemma wbSwap_inv (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) :
    (wbSwap k t hk ht)⁻¹ = wbSwap k t hk ht := rfl

/-- Canonical Walled-Brauer permutation table `wbTbl k t τ hτ a b`. -/
def wbTbl (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 6))
    (hτ : ∀ a (i : Fin 6), i.1 < k → (τ a i).1 < k)
    (a b : Fin rd) : Equiv.Perm (Fin 6) :=
  wbDom k (τ b) (τ a) (hτ b) (hτ a) * wbSwap k t hk ht *
    (wbDom k (τ a) (τ b) (hτ a) (hτ b))⁻¹

lemma wbTbl_inv (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 6))
    (hτ : ∀ a (i : Fin 6), i.1 < k → (τ a i).1 < k)
    (a b : Fin rd) :
    (wbTbl k t hk ht τ hτ a b)⁻¹ = wbTbl k t hk ht τ hτ b a := by
  unfold wbTbl
  simp [mul_assoc, wbSwap_inv]

/-- **Unified Degree-6 Walled-Brauer Gram Realization Theorem:**
Simultaneously proves Gram-SOS nonnegativity for ALL 6 canonical degree-6 contraction blocks
`(k, t) ∈ {(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}`. -/
theorem wb6_canonical_realizable (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 6))
    (hτ : ∀ a (i : Fin 6), i.1 < k → (τ a i).1 < k)
    {B : Matrix (Fin 6) (Fin 6) ℂ} (hB : B.PosSemidef) (c : Fin rd → ℂ) :
    0 ≤ (∑ a : Fin rd, ∑ b : Fin rd, star (c a) * c b *
      permProd B (wbTbl k t hk ht τ hτ a b)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let sw := wbSwap k t hk ht
  let S_con : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => i.1 < t
  let S_con2 : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => k ≤ i.1 ∧ i.1 < k + t
  let S_free : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => (t ≤ i.1 ∧ i.1 < k) ∨ k + t ≤ i.1
  let v : Fin rd → ({i : Fin 6 // i ∈ S_free} → Fin 6) → ℂ := fun a p =>
    (∏ i ∈ S_con, B (τ a i) (τ a (sw i))) *
    (∏ i : {i : Fin 6 // i ∈ S_free},
      if i.1.1 < k then star (U (p i) (τ a i.1)) else U (p i) (τ a i.1))
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hfree_sum :
      ∑ p : {i : Fin 6 // i ∈ S_free} → Fin 6,
        (∏ i : {i : Fin 6 // i ∈ S_free},
          star (if i.1.1 < k then star (U (p i) (τ a i.1)) else U (p i) (τ a i.1)) *
          (if i.1.1 < k then star (U (p i) (τ b i.1)) else U (p i) (τ b i.1))) =
      ∏ i ∈ S_free, if i.1 < k then B (τ b i) (τ a i) else B (τ a i) (τ b i) := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin 6 // i ∈ S_free}) (u : Fin 6) =>
      star (if i.1.1 < k then star (U u (τ a i.1)) else U u (τ a i.1)) *
      (if i.1.1 < k then star (U u (τ b i.1)) else U u (τ b i.1)))]
    rw [← Finset.prod_coe_sort S_free (fun i =>
      if i.1 < k then B (τ b i) (τ a i) else B (τ a i) (τ b i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hik
    · simp only [star_star]
      exact (gram_entry_swap_eq hU (τ a i.1) (τ b i.1)).symm
    · exact (gram_entry_eq hU (τ a i.1) (τ b i.1)).symm
  have hsum :
      ∑ p : {i : Fin 6 // i ∈ S_free} → Fin 6, star (v a p) * v b p =
        (∏ i ∈ S_con, B (τ a (sw i)) (τ a i)) *
        (∏ i ∈ S_con, B (τ b i) (τ b (sw i))) *
        (∏ i ∈ S_free, if i.1 < k then B (τ b i) (τ a i) else B (τ a i) (τ b i)) := by
    calc
      ∑ p : {i : Fin 6 // i ∈ S_free} → Fin 6, star (v a p) * v b p
          = (star (∏ i ∈ S_con, B (τ a i) (τ a (sw i))) *
              (∏ i ∈ S_con, B (τ b i) (τ b (sw i)))) *
            ∑ p : {i : Fin 6 // i ∈ S_free} → Fin 6,
              (∏ i : {i : Fin 6 // i ∈ S_free},
                star (if i.1.1 < k then star (U (p i) (τ a i.1)) else U (p i) (τ a i.1)) *
                (if i.1.1 < k then star (U (p i) (τ b i.1)) else U (p i) (τ b i.1))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [v, star_mul', star_prod, Finset.prod_mul_distrib]
            ring
      _ = (∏ i ∈ S_con, B (τ a (sw i)) (τ a i)) *
            (∏ i ∈ S_con, B (τ b i) (τ b (sw i))) *
            (∏ i ∈ S_free, if i.1 < k then B (τ b i) (τ a i) else B (τ a i) (τ b i)) := by
            rw [hfree_sum, star_prod]
            congr 2
            refine Finset.prod_congr rfl fun i _ => star_gram_entry_eq hU _ _
  rw [hsum]
  -- Reindex the first `S_con` product onto `S_con2` via `sw`
  have hcon2 :
      ∏ i ∈ S_con, B (τ a (sw i)) (τ a i) =
        ∏ j ∈ S_con2, B (τ a j) (τ a (sw j)) := by
    refine Finset.prod_bij (fun i _ => sw i) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt : i.1 < t := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [sw, wbSwap, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
      omega
    · intro i₁ _ i₂ _ h; exact sw.injective h
    · intro j hj
      have hj' : k ≤ j.1 ∧ j.1 < k + t := (Finset.mem_filter.mp hj).2
      refine ⟨sw j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hnot : ¬ j.1 < t := by omega
        change (sw j).1 < t
        simp only [sw, wbSwap, Equiv.coe_fn_mk, dif_neg hnot, dif_pos hj', Fin.val_mk]
        omega
      · exact Equiv.apply_symm_apply sw j
    · intro i _
      have hinv : sw (sw i) = i := Equiv.apply_symm_apply sw i
      rw [hinv]
  rw [hcon2]
  -- Rewrite RHS `permProd B (wbTbl ...)` by change of variable `wbDom k (τ a) (τ b)`
  let D_ab := wbDom k (τ a) (τ b) (hτ a) (hτ b)
  let D_ba := wbDom k (τ b) (τ a) (hτ b) (hτ a)
  change _ = permProd B (D_ba * sw * D_ab⁻¹)
  unfold permProd
  have hprod :
      ∏ x : Fin 6, B x ((D_ba * sw * D_ab⁻¹) x) =
        ∏ i : Fin 6, B (D_ab i) (D_ba (sw i)) := by
    refine (Fintype.prod_equiv D_ab _ _ fun i => ?_).symm
    simp
  rw [hprod]
  -- Partition `Finset.univ` into `S_con2 ∪ S_con ∪ S_free`
  have hd1 : Disjoint S_con2 S_con := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    omega
  have hd2 : Disjoint (S_con2 ∪ S_con) S_free := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have h2 := (Finset.mem_filter.mp hi2).2
    rcases Finset.mem_union.mp hi1 with h1 | h1
    · have h1' := (Finset.mem_filter.mp h1).2; omega
    · have h1' := (Finset.mem_filter.mp h1).2; omega
  have hunion : (S_con2 ∪ S_con) ∪ S_free = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_con, S_con2, S_free]
    omega
  rw [← hunion, Finset.prod_union hd2, Finset.prod_union hd1]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : k ≤ i.1 ∧ i.1 < k + t := (Finset.mem_filter.mp hi).2
      have hnotk : ¬ i.1 < k := by omega
      have hnott : ¬ i.1 < t := by omega
      have hswk : (sw i).1 < k := by
        change (wbSwap k t hk ht i).1 < k
        simp only [wbSwap, Equiv.coe_fn_mk, dif_neg hnott, dif_pos h1, Fin.val_mk]
        omega
      simp only [D_ab, D_ba, wbDom, Equiv.coe_fn_mk, hnotk, hswk, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : i.1 < t := (Finset.mem_filter.mp hi).2
      have hk_i : i.1 < k := by omega
      have hsw_notk : ¬ (sw i).1 < k := by
        change ¬ (wbSwap k t hk ht i).1 < k
        simp only [wbSwap, Equiv.coe_fn_mk, dif_pos h1, Fin.val_mk]
        omega
      simp only [D_ab, D_ba, wbDom, Equiv.coe_fn_mk, hk_i, hsw_notk, ↓reduceIte]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : (t ≤ i.1 ∧ i.1 < k) ∨ k + t ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hsw_fix : sw i = i := by
      change wbSwap k t hk ht i = i
      simp only [wbSwap, Equiv.coe_fn_mk]
      have hnt : ¬ i.1 < t := by omega
      have hnk : ¬ (k ≤ i.1 ∧ i.1 < k + t) := by omega
      simp [hnt, hnk]
    rw [hsw_fix]
    simp only [D_ab, D_ba, wbDom, Equiv.coe_fn_mk]
    split_ifs <;> rfl

/-- Pure unboxed `P6` computation of `π * wbTbl k t τ hτ a b * π⁻¹`, where `pa = P6.ofPerm (π * τ a)`
and `ipa = pa.inv`. Zero `Equiv` or `Fin` proof overhead! -/
def wbPairP6 (k t : Nat) (pa ipa pb ipb : P6) : P6 :=
  let step (x : Nat) : Nat :=
    let r := if ipa.get x < k then ipb.get x else ipa.get x
    let r' := if r < t then r + k else if k ≤ r && r < k + t then r - k else r
    if r' < k then pa.get r' else pb.get r'
  ⟨step 0, step 1, step 2, step 3, step 4, step 5⟩

lemma wbPairP6_eq (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 6))
    (hτ : ∀ a (i : Fin 6), i.1 < k → (τ a i).1 < k)
    (π : Equiv.Perm (Fin 6)) (a b : Fin rd) :
    wbPairP6 k t
      (P6.ofPerm (π * τ a)) (P6.ofPerm (π * τ a)).inv
      (P6.ofPerm (π * τ b)) (P6.ofPerm (π * τ b)).inv =
    P6.ofPerm (π * wbTbl k t hk ht τ hτ a b * π⁻¹) := by
  rw [← p6_ofPerm_inv (π * τ a), ← p6_ofPerm_inv (π * τ b)]
  apply P6.ext_fin6
  intro x
  rw [P6.get_ofPerm]
  have hstep :
      (wbPairP6 k t (P6.ofPerm (π * τ a)) (P6.ofPerm (π * τ a)⁻¹)
        (P6.ofPerm (π * τ b)) (P6.ofPerm (π * τ b)⁻¹)).get x.1 =
      let r := if (P6.ofPerm (π * τ a)⁻¹).get x.1 < k
        then (P6.ofPerm (π * τ b)⁻¹).get x.1
        else (P6.ofPerm (π * τ a)⁻¹).get x.1
      let r' := if r < t then r + k else if k ≤ r && r < k + t then r - k else r
      if r' < k then (P6.ofPerm (π * τ a)).get r' else (P6.ofPerm (π * τ b)).get r' := by
    fin_cases x <;> rfl
  rw [hstep, P6.get_ofPerm, P6.get_ofPerm]
  have hinv_a : ((π * τ a)⁻¹ x).1 = ((τ a)⁻¹ (π⁻¹ x)).1 := by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
  have hinv_b : ((π * τ b)⁻¹ x).1 = ((τ b)⁻¹ (π⁻¹ x)).1 := by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
  have hiff : ((π * τ a)⁻¹ x).1 < k ↔ (π⁻¹ x).1 < k := by
    rw [hinv_a]; exact perm_inv_preserves_lt_iff (τ a) (hτ a) (π⁻¹ x)
  let rFin : Fin 6 := (wbDom k (τ a) (τ b) (hτ a) (hτ b))⁻¹ (π⁻¹ x)
  have hr_eq : (if ((π * τ a)⁻¹ x).1 < k then ((π * τ b)⁻¹ x).1 else ((π * τ a)⁻¹ x).1) = rFin.1 := by
    change _ = (if (π⁻¹ x).1 < k then (τ b)⁻¹ (π⁻¹ x) else (τ a)⁻¹ (π⁻¹ x)).1
    by_cases hxk : (π⁻¹ x).1 < k
    · have hxa : ((π * τ a)⁻¹ x).1 < k := hiff.mpr hxk
      rw [if_pos hxa, if_pos hxk, hinv_b]
    · have hxa : ¬ ((π * τ a)⁻¹ x).1 < k := fun hc => hxk (hiff.mp hc)
      rw [if_neg hxa, if_neg hxk, hinv_a]
  dsimp only
  rw [hr_eq]
  let r'Fin : Fin 6 := wbSwap k t hk ht rFin
  have hr'_eq :
      (if rFin.1 < t then rFin.1 + k
       else if k ≤ rFin.1 && rFin.1 < k + t then rFin.1 - k else rFin.1) = r'Fin.1 := by
    change _ = (wbSwap k t hk ht rFin).1
    dsimp only [wbSwap, Equiv.coe_fn_mk]
    by_cases h1 : rFin.1 < t
    · rw [if_pos h1, dif_pos h1]
    · rw [if_neg h1, dif_neg h1]
      by_cases h2 : k ≤ rFin.1 ∧ rFin.1 < k + t
      · have hb : (decide (k ≤ rFin.1) && decide (rFin.1 < k + t)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h2
        rw [if_pos hb, dif_pos h2]
      · have hb : (decide (k ≤ rFin.1) && decide (rFin.1 < k + t)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases ha : k ≤ rFin.1
          · right; exact decide_eq_false (fun hlt => h2 ⟨ha, hlt⟩)
          · left; exact decide_eq_false ha
        rw [if_neg (by rw [hb]; exact Bool.false_ne_true), dif_neg h2]
  rw [hr'_eq, P6.get_ofPerm, P6.get_ofPerm]
  have hrhs_eq :
      (π * wbTbl k t hk ht τ hτ a b * π⁻¹) x =
        π (wbDom k (τ b) (τ a) (hτ b) (hτ a) r'Fin) := by
    simp only [wbTbl, Equiv.Perm.mul_apply, r'Fin, rFin]
  rw [hrhs_eq]
  change (if r'Fin.1 < k then (π (τ a r'Fin)).1 else (π (τ b r'Fin)).1) =
    (π (if r'Fin.1 < k then τ a r'Fin else τ b r'Fin)).1
  split_ifs <;> rfl

/-- The 6 canonical degree-6 Walled-Brauer contraction blocks. -/
inductive WB6Canon where
  | B51_1
  | B42_1
  | B42_2
  | B33_1
  | B33_2
  | B33_3
  deriving DecidableEq, Repr

namespace WB6Canon

def k : WB6Canon → ℕ
  | .B51_1 => 1
  | .B42_1 | .B42_2 => 2
  | .B33_1 | .B33_2 | .B33_3 => 3

def t : WB6Canon → ℕ
  | .B51_1 | .B42_1 | .B33_1 => 1
  | .B42_2 | .B33_2 => 2
  | .B33_3 => 3

def rd : WB6Canon → ℕ
  | .B51_1 => 120
  | .B42_1 => 48
  | .B42_2 => 24
  | .B33_1 => 36
  | .B33_2 => 18
  | .B33_3 => 6

lemma hk (blk : WB6Canon) : blk.k ≤ 3 := by cases blk <;> decide
lemma ht (blk : WB6Canon) : blk.t ≤ blk.k := by cases blk <;> decide

/-- Closed-form lexicographic `Fin 720` basis index matching `build_raw_wb_n6([0..k-1], t)` verbatim. -/
def tauIdx : (blk : WB6Canon) → Fin blk.rd → Fin 720
  | .B51_1, a => ⟨a.1, by have := a.2; dsimp only [rd] at this; omega⟩
  | .B42_1, a => ⟨120 * (a.1 / 24) + a.1 % 24, by have := a.2; dsimp only [rd] at this; omega⟩
  | .B42_2, a => ⟨a.1, by have := a.2; dsimp only [rd] at this; omega⟩
  | .B33_1, a => ⟨120 * (a.1 / 12) + 24 * (a.1 % 2) + (a.1 % 12) / 2, by have := a.2; dsimp only [rd] at this; omega⟩
  | .B33_2, a => ⟨(if a.1 < 6 then 0 else if a.1 < 12 then 24 else 144) + a.1 % 6, by have := a.2; dsimp only [rd] at this; split_ifs <;> omega⟩
  | .B33_3, a => ⟨a.1, by have := a.2; dsimp only [rd] at this; omega⟩

def tau (blk : WB6Canon) (a : Fin blk.rd) : Equiv.Perm (Fin 6) :=
  perm6OfFin (blk.tauIdx a)

lemma tau_pres (blk : WB6Canon) :
    ∀ (a : Fin blk.rd) (i : Fin 6), i.1 < blk.k → (blk.tau a i).1 < blk.k := by
  cases blk
  · dsimp only [rd, k]
    have h : ∀ q : Fin 12, ∀ r : Fin 10, ∀ i : Fin 6,
        i.1 < 1 → (WB6Canon.tau .B51_1 ⟨10 * q.1 + r.1, by dsimp only [rd]; omega⟩ i).1 < 1 := by decide
    intro a i hi
    have ha : (⟨10 * (a.1 / 10) + a.1 % 10, by omega⟩ : Fin 120) = a := by
      apply Fin.ext; dsimp; omega
    rw [← ha]; exact h ⟨a.1 / 10, by omega⟩ ⟨a.1 % 10, by omega⟩ i hi
  · decide
  · decide
  · decide
  · decide
  · decide

def tbl (blk : WB6Canon) (a b : Fin blk.rd) : Equiv.Perm (Fin 6) :=
  wbTbl blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres a b

lemma tbl_inv (blk : WB6Canon) (a b : Fin blk.rd) :
    (blk.tbl a b)⁻¹ = blk.tbl b a :=
  wbTbl_inv blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres a b

lemma sos_nonneg (blk : WB6Canon) {B : Matrix (Fin 6) (Fin 6) ℂ} (hB : B.PosSemidef)
    (c : Fin blk.rd → ℂ) :
    0 ≤ (∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (c a) * c b * permProd B (blk.tbl a b)).re :=
  wb6_canonical_realizable blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres hB c

end WB6Canon

/-! ## 5. Balanced Binary Tree Accumulator, Upper-Triangular Sparse Fold & Dual Orbit-Sum Bridge -/

/-- Complete balanced binary tree of depth `d` (`2^d` leaves) for `O(d)` kernel accumulation. -/
inductive BT (α : Type) : ℕ → Type
  | leaf : α → BT α 0
  | node : {d : ℕ} → BT α d → BT α d → BT α (d + 1)
  deriving DecidableEq, Repr

namespace BT

def zero {α : Type} (z : α) : (d : ℕ) → BT α d
  | 0 => .leaf z
  | d + 1 => .node (zero z d) (zero z d)

def get {α : Type} : {d : ℕ} → BT α d → Nat → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, i => if i % 2 == 0 then get l (i / 2) else get r (i / 2)

def addAt {α : Type} (add : α → α → α) : {d : ℕ} → BT α d → Nat → α → BT α d
  | 0, .leaf cur, _, v => .leaf (add cur v)
  | _ + 1, .node l r, i, v =>
    if i % 2 == 0 then .node (addAt add l (i / 2) v) r
    else .node l (addAt add r (i / 2) v)

def map {α β : Type} (f : α → β) : {d : ℕ} → BT α d → BT β d
  | 0, .leaf v => .leaf (f v)
  | _ + 1, .node l r => .node (map f l) (map f r)

def zipWith {α β γ : Type} (f : α → β → γ) : {d : ℕ} → BT α d → BT β d → BT γ d
  | 0, .leaf a, .leaf b => .leaf (f a b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (zipWith f l1 l2) (zipWith f r1 r2)

def ofFn {α : Type} : (d : ℕ) → (Nat → α) → BT α d
  | 0, f => .leaf (f 0)
  | d + 1, f => .node (ofFn d (fun i => f (2 * i))) (ofFn d (fun i => f (2 * i + 1)))

lemma get_ofFn {α : Type} : ∀ (d : ℕ) (f : Nat → α) (i : Nat),
    i < 2 ^ d → (ofFn d f).get i = f i
  | 0, f, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | d + 1, f, i, hi => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hi2 : i / 2 < 2 ^ d := by omega
    change (if (i % 2 == 0) = true then (ofFn d (fun j => f (2 * j))).get (i / 2)
            else (ofFn d (fun j => f (2 * j + 1))).get (i / 2)) = f i
    by_cases he : i % 2 = 0
    · have hb : (i % 2 == 0) = true := by simp [he]
      rw [if_pos hb, get_ofFn d (fun j => f (2 * j)) (i / 2) hi2]
      congr 1; omega
    · have hb : (i % 2 == 0) = false := by simp [he]
      rw [if_neg (by rw [hb]; exact Bool.false_ne_true), get_ofFn d (fun j => f (2 * j + 1)) (i / 2) hi2]
      congr 1; omega

lemma get_zero {α : Type} (z : α) : ∀ (d : ℕ) (i : Nat), (zero z d).get i = z
  | 0, _ => rfl
  | d + 1, i => by
    change (if (i % 2 == 0) = true then (zero z d).get (i / 2) else (zero z d).get (i / 2)) = z
    split_ifs <;> exact get_zero z d (i / 2)

lemma get_map {α β : Type} (f : α → β) : ∀ {d : ℕ} (t : BT α d) (i : Nat),
    (t.map f).get i = f (t.get i)
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, i => by
    change (if (i % 2 == 0) = true then (l.map f).get (i / 2) else (r.map f).get (i / 2)) =
      f (if (i % 2 == 0) = true then l.get (i / 2) else r.get (i / 2))
    split_ifs
    · exact get_map f l (i / 2)
    · exact get_map f r (i / 2)

lemma get_zipWith {α β γ : Type} (f : α → β → γ) :
    ∀ {d : ℕ} (t1 : BT α d) (t2 : BT β d) (i : Nat),
      (zipWith f t1 t2).get i = f (t1.get i) (t2.get i)
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, i => by
    change (if (i % 2 == 0) = true then (zipWith f l1 l2).get (i / 2) else (zipWith f r1 r2).get (i / 2)) =
      f (if (i % 2 == 0) = true then l1.get (i / 2) else r1.get (i / 2))
        (if (i % 2 == 0) = true then l2.get (i / 2) else r2.get (i / 2))
    split_ifs
    · exact get_zipWith f l1 l2 (i / 2)
    · exact get_zipWith f r1 r2 (i / 2)

lemma get_addAt {α : Type} (add : α → α → α) :
    ∀ {d : ℕ} (t : BT α d) (i j : Nat) (v : α),
      i < 2 ^ d → j < 2 ^ d →
      (t.addAt add j v).get i = if i = j then add (t.get i) v else t.get i
  | 0, .leaf cur, i, j, v, hi, hj => by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; rfl
  | d + 1, .node l r, i, j, v, hi, hj => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hi2 : i / 2 < 2 ^ d := by omega
    have hj2 : j / 2 < 2 ^ d := by omega
    change (if (j % 2 == 0) = true then BT.node (l.addAt add (j / 2) v) r
            else BT.node l (r.addAt add (j / 2) v)).get i =
      if i = j then add (if (i % 2 == 0) = true then l.get (i / 2) else r.get (i / 2)) v
      else if (i % 2 == 0) = true then l.get (i / 2) else r.get (i / 2)
    by_cases hje : j % 2 = 0 <;> by_cases hie : i % 2 = 0
    · have hjb : (j % 2 == 0) = true := by simp [hje]
      have hib : (i % 2 == 0) = true := by simp [hie]
      rw [if_pos hjb, if_pos hib]
      change (if (i % 2 == 0) = true then (l.addAt add (j / 2) v).get (i / 2) else r.get (i / 2)) = _
      rw [if_pos hib, get_addAt add l (i / 2) (j / 2) v hi2 hj2]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i / 2 ≠ j / 2 := by omega
        simp [hij, hne]
    · have hjb : (j % 2 == 0) = true := by simp [hje]
      have hib : (i % 2 == 0) = false := by simp [hie]
      have hne : i ≠ j := by omega
      rw [if_pos hjb, if_neg hne, if_neg (by rw [hib]; exact Bool.false_ne_true)]
      change (if (i % 2 == 0) = true then (l.addAt add (j / 2) v).get (i / 2) else r.get (i / 2)) = _
      rw [if_neg (by rw [hib]; exact Bool.false_ne_true)]
    · have hjb : (j % 2 == 0) = false := by simp [hje]
      have hib : (i % 2 == 0) = true := by simp [hie]
      have hne : i ≠ j := by omega
      rw [if_neg (by rw [hjb]; exact Bool.false_ne_true), if_neg hne, if_pos hib]
      change (if (i % 2 == 0) = true then l.get (i / 2) else (r.addAt add (j / 2) v).get (i / 2)) = _
      rw [if_pos hib]
    · have hjb : (j % 2 == 0) = false := by simp [hje]
      have hib : (i % 2 == 0) = false := by simp [hie]
      simp only [hjb, hib, Bool.false_eq_true, ↓reduceIte, get]
      rw [get_addAt add r (i / 2) (j / 2) v hi2 hj2]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i / 2 ≠ j / 2 := by omega
        simp [hij, hne]

/-- Weighted sum of leaves `∑ i : Fin (2^d), toC (t.get i) * val i`. -/
def dotC {α : Type} {d : ℕ} (toC : α → ℂ) (t : BT α d) (val : Nat → ℂ) : ℂ :=
  ∑ i : Fin (2 ^ d), toC (t.get i.1) * val i.1

lemma dotC_zero {α : Type} {d : ℕ} (z : α) (toC : α → ℂ) (hz : toC z = 0) (val : Nat → ℂ) :
    (zero z d).dotC toC val = 0 := by
  unfold dotC
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [get_zero, hz, zero_mul]

lemma dotC_addAt {α : Type} {d : ℕ} (add : α → α → α) (toC : α → ℂ)
    (hadd : ∀ x y, toC (add x y) = toC x + toC y)
    (t : BT α d) (j : Nat) (hj : j < 2 ^ d) (v : α) (val : Nat → ℂ) :
    (t.addAt add j v).dotC toC val = t.dotC toC val + toC v * val j := by
  unfold dotC
  let jFin : Fin (2 ^ d) := ⟨j, hj⟩
  have hterm : ∀ i : Fin (2 ^ d),
      toC ((t.addAt add j v).get i.1) * val i.1 =
        toC (t.get i.1) * val i.1 + if i = jFin then toC v * val j else 0 := by
    intro i
    rw [get_addAt add t i.1 j v i.2 hj]
    by_cases hij : i = jFin
    · subst hij
      simp only [jFin, ↓reduceIte, hadd]
      ring
    · have hne : i.1 ≠ j := fun h => hij (Fin.ext h)
      simp [hij, hne]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [jFin]

lemma dotC_zipWith_add {α : Type} {d : ℕ} (add : α → α → α) (toC : α → ℂ)
    (hadd : ∀ x y, toC (add x y) = toC x + toC y)
    (t1 t2 : BT α d) (val : Nat → ℂ) :
    (zipWith add t1 t2).dotC toC val = t1.dotC toC val + t2.dotC toC val := by
  unfold dotC
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get_zipWith, hadd, add_mul]

lemma dotC_map_scale {α β : Type} {d : ℕ} (f : α → β) (toCa : α → ℂ) (toCb : β → ℂ) (w : ℂ)
    (hf : ∀ x, toCb (f x) = w * toCa x) (t : BT α d) (val : Nat → ℂ) :
    (t.map f).dotC toCb val = w * t.dotC toCa val := by
  unfold dotC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get_map, hf, mul_assoc]

end BT

/-- Pairwise balanced merge step for `BT` lists, keeping kernel WHNF recursion depth logarithmic. -/
def mergePair {α : Type} {d : ℕ} (add : α → α → α) : List (BT α d) → List (BT α d)
  | [] => []
  | [t] => [t]
  | t1 :: t2 :: ts => BT.zipWith add t1 t2 :: mergePair add ts

/-- Balanced binary-tree reduction of a list of `BT` accumulators (`O(log N)` WHNF depth). -/
def mergeAll {α : Type} {d : ℕ} (z : α) (add : α → α → α) : Nat → List (BT α d) → BT α d
  | _, [] => BT.zero z d
  | _, [t] => t
  | 0, t :: ts => ts.foldl (BT.zipWith add) t
  | fuel + 1, ts => mergeAll z add fuel (mergePair add ts)

private lemma mergePair_dotC {α : Type} {d : ℕ} (add : α → α → α) (toC : α → ℂ)
    (hadd : ∀ x y, toC (add x y) = toC x + toC y) (val : Nat → ℂ) :
    ∀ ts : List (BT α d),
      ((mergePair add ts).map fun t => t.dotC toC val).sum = (ts.map fun t => t.dotC toC val).sum
  | [] => rfl
  | [_] => rfl
  | t1 :: t2 :: ts => by
    simp only [mergePair, List.map_cons, List.sum_cons, BT.dotC_zipWith_add add toC hadd,
      mergePair_dotC add toC hadd val ts, add_assoc]

private lemma foldl_zipWith_dotC {α : Type} {d : ℕ} (add : α → α → α) (toC : α → ℂ)
    (hadd : ∀ x y, toC (add x y) = toC x + toC y) (val : Nat → ℂ) :
    ∀ (ts : List (BT α d)) (acc : BT α d),
      (ts.foldl (BT.zipWith add) acc).dotC toC val =
        acc.dotC toC val + (ts.map fun t => t.dotC toC val).sum
  | [], acc => by simp
  | t :: ts, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      foldl_zipWith_dotC add toC hadd val ts, BT.dotC_zipWith_add add toC hadd]
    ring

private lemma mergeAll_dotC {α : Type} {d : ℕ} (z : α) (add : α → α → α) (toC : α → ℂ)
    (hz : toC z = 0) (hadd : ∀ x y, toC (add x y) = toC x + toC y) (val : Nat → ℂ) :
    ∀ (fuel : Nat) (ts : List (BT α d)),
      (mergeAll z add fuel ts).dotC toC val = (ts.map fun t => t.dotC toC val).sum
  | _, [] => by simp [mergeAll, BT.dotC_zero z toC hz]
  | _, [t] => by simp [mergeAll]
  | 0, t :: t' :: ts => by
    simp only [mergeAll, List.map_cons, List.sum_cons, foldl_zipWith_dotC add toC hadd val]
  | fuel + 1, t1 :: t2 :: ts => by
    change (mergeAll z add fuel (mergePair add (t1 :: t2 :: ts))).dotC toC val = _
    rw [mergeAll_dotC z add toC hz hadd val fuel (mergePair add (t1 :: t2 :: ts)),
      mergePair_dotC add toC hadd val (t1 :: t2 :: ts)]

private lemma list_map_add_sum {α : Type} (f g : α → ℂ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_add_sum f g xs]; ring

/-- Chunked upper-triangular off-diagonal row fold: flushes `acc` into `done` every 32 pairs so
kernel WHNF `addAt` stack depth never exceeds 64! -/
def foldRowAcc {R : Type} {d : ℕ} (z : R) (add mul : R → R → R) (conj : R → R)
    (orb invOrb : Nat → Nat) (k t : Nat) (pa ipa : P6) (ca : R) :
    List (P6 × P6 × R) → Nat → BT R d → List (BT R d) → Nat × BT R d × List (BT R d)
  | [], cnt, acc, done => (cnt, acc, done)
  | (pb, ipb, cb) :: rest, cnt, acc, done =>
    let o := orb (wbPairP6 k t pa ipa pb ipb).lehmer
    let v := mul (conj ca) cb
    let o' := invOrb o
    let acc2 :=
      if o == o' then acc.addAt add o (add v (conj v))
      else (acc.addAt add o v).addAt add o' (conj v)
    if cnt < 31 then foldRowAcc z add mul conj orb invOrb k t pa ipa ca rest (cnt + 1) acc2 done
    else foldRowAcc z add mul conj orb invOrb k t pa ipa ca rest 0 (BT.zero z d) (acc2 :: done)

/-- Chunked upper-triangular sparse fold producing `≤ N/32` shallow `BT` chunks for balanced merging. -/
def foldUpperAcc {R : Type} {d : ℕ} (z : R) (add mul : R → R → R) (conj : R → R)
    (orb invOrb : Nat → Nat) (k t : Nat) :
    List (P6 × P6 × R) → Nat → BT R d → List (BT R d) → List (BT R d)
  | [], _, acc, done => acc :: done
  | (pa, ipa, ca) :: rest, cnt, acc, done =>
    let o := orb (wbPairP6 k t pa ipa pa ipa).lehmer
    let acc1 := acc.addAt add o (mul (conj ca) ca)
    let (cnt1, acc1', done1) :=
      if cnt < 31 then (cnt + 1, acc1, done)
      else (0, BT.zero z d, acc1 :: done)
    let (cnt2, acc2, done2) := foldRowAcc z add mul conj orb invOrb k t pa ipa ca rest cnt1 acc1' done1
    foldUpperAcc z add mul conj orb invOrb k t rest cnt2 acc2 done2

private lemma foldRowAcc_dotC {R : Type} {d : ℕ}
    (z : R) (add mul : R → R → R) (conj : R → R) (toC : R → ℂ)
    (hz : toC z = 0)
    (hadd : ∀ x y, toC (add x y) = toC x + toC y)
    (hmul : ∀ x y, toC (mul x y) = toC x * toC y)
    (hconj : ∀ x, toC (conj x) = star (toC x))
    (orb invOrb : Nat → Nat) (k t : Nat) (val : Nat → ℂ)
    (pa ipa : P6) (ca : R) (rest : List (P6 × P6 × R))
    (hbound : ∀ q ∈ rest,
      orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer < 2 ^ d ∧
      invOrb (orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer) < 2 ^ d ∧
      orb (wbPairP6 k t q.1 q.2.1 pa ipa).lehmer = invOrb (orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer))
    (cnt : Nat) (acc : BT R d) (done : List (BT R d)) :
    let res := foldRowAcc z add mul conj orb invOrb k t pa ipa ca rest cnt acc done
    res.2.1.dotC toC val + (res.2.2.map fun bt => bt.dotC toC val).sum =
      acc.dotC toC val + (done.map fun bt => bt.dotC toC val).sum +
        (rest.map fun q =>
          star (toC ca) * toC q.2.2 * val (orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer) +
          star (toC q.2.2) * toC ca * val (orb (wbPairP6 k t q.1 q.2.1 pa ipa).lehmer)).sum := by
  induction rest generalizing cnt acc done with
  | nil => simp [foldRowAcc]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs,
        orb (wbPairP6 k t pa ipa x.1 x.2.1).lehmer < 2 ^ d ∧
        invOrb (orb (wbPairP6 k t pa ipa x.1 x.2.1).lehmer) < 2 ^ d ∧
        orb (wbPairP6 k t x.1 x.2.1 pa ipa).lehmer = invOrb (orb (wbPairP6 k t pa ipa x.1 x.2.1).lehmer) :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowAcc]
    set o := orb (wbPairP6 k t pa ipa pb ipb).lehmer
    set o' := invOrb o
    set v := mul (conj ca) cb
    set acc2 : BT R d :=
      if o == o' then acc.addAt add o (add v (conj v))
      else (acc.addAt add o v).addAt add o' (conj v)
    have hv : toC v = star (toC ca) * toC cb := by rw [hmul, hconj]
    have hcv : toC (conj v) = star (toC cb) * toC ca := by
      rw [hconj, hv, star_mul', star_star, mul_comm]
    have hstep : acc2.dotC toC val =
        acc.dotC toC val + (star (toC ca) * toC cb * val o + star (toC cb) * toC ca * val o') := by
      dsimp only [acc2]
      by_cases heq : o = o'
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
        rw [BT.dotC_addAt add toC hadd acc o' hq.2.1, hadd, hv, hcv]
        ring
      · have hbeq : (o == o') = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [BT.dotC_addAt add toC hadd _ o' hq.2.1, BT.dotC_addAt add toC hadd acc o hq.1, hv, hcv]
        ring
    have ho' : orb (wbPairP6 k t pb ipb pa ipa).lehmer = o' := hq.2.2
    split_ifs
    · rw [ih hqs (cnt + 1) acc2 done, hstep]
      simp only [List.map_cons, List.sum_cons, ho']; ring
    · rw [ih hqs 0 (BT.zero z d) (acc2 :: done), BT.dotC_zero z toC hz,
        List.map_cons, List.sum_cons, hstep]
      simp only [List.map_cons, List.sum_cons, ho']; ring

private lemma foldUpperAcc_dotC {R : Type} {d : ℕ}
    (z : R) (add mul : R → R → R) (conj : R → R) (toC : R → ℂ)
    (hz : toC z = 0)
    (hadd : ∀ x y, toC (add x y) = toC x + toC y)
    (hmul : ∀ x y, toC (mul x y) = toC x * toC y)
    (hconj : ∀ x, toC (conj x) = star (toC x))
    (orb invOrb : Nat → Nat) (k t : Nat) (val : Nat → ℂ)
    (l : List (P6 × P6 × R))
    (hbound : ∀ p ∈ l, ∀ q ∈ l,
      orb (wbPairP6 k t p.1 p.2.1 q.1 q.2.1).lehmer < 2 ^ d ∧
      invOrb (orb (wbPairP6 k t p.1 p.2.1 q.1 q.2.1).lehmer) < 2 ^ d ∧
      orb (wbPairP6 k t q.1 q.2.1 p.1 p.2.1).lehmer =
        invOrb (orb (wbPairP6 k t p.1 p.2.1 q.1 q.2.1).lehmer))
    (cnt : Nat) (acc : BT R d) (done : List (BT R d)) :
    ((foldUpperAcc z add mul conj orb invOrb k t l cnt acc done).map fun bt => bt.dotC toC val).sum =
      acc.dotC toC val + (done.map fun bt => bt.dotC toC val).sum +
        (l.map fun p => (l.map fun q =>
          star (toC p.2.2) * toC q.2.2 *
            val (orb (wbPairP6 k t p.1 p.2.1 q.1 q.2.1).lehmer)).sum).sum := by
  induction l generalizing cnt acc done with
  | nil => simp [foldUpperAcc]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hpp := hbound (pa, ipa, ca) (by simp) (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest,
        orb (wbPairP6 k t x.1 x.2.1 y.1 y.2.1).lehmer < 2 ^ d ∧
        invOrb (orb (wbPairP6 k t x.1 x.2.1 y.1 y.2.1).lehmer) < 2 ^ d ∧
        orb (wbPairP6 k t y.1 y.2.1 x.1 x.2.1).lehmer =
          invOrb (orb (wbPairP6 k t x.1 x.2.1 y.1 y.2.1).lehmer) :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest,
        orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer < 2 ^ d ∧
        invOrb (orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer) < 2 ^ d ∧
        orb (wbPairP6 k t q.1 q.2.1 pa ipa).lehmer =
          invOrb (orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer) :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperAcc]
    set acc1 : BT R d := acc.addAt add (orb (wbPairP6 k t pa ipa pa ipa).lehmer) (mul (conj ca) ca)
    have hacc1 : acc1.dotC toC val =
        acc.dotC toC val + star (toC ca) * toC ca * val (orb (wbPairP6 k t pa ipa pa ipa).lehmer) := by
      dsimp only [acc1]
      rw [BT.dotC_addAt add toC hadd acc _ hpp.1, hmul, hconj]
    have hflush : ∀ (c1 : Nat) (a1 : BT R d) (d1 : List (BT R d)),
        a1.dotC toC val + (d1.map fun bt => bt.dotC toC val).sum =
          acc1.dotC toC val + (done.map fun bt => bt.dotC toC val).sum →
        let res := foldRowAcc z add mul conj orb invOrb k t pa ipa ca rest c1 a1 d1
        ((foldUpperAcc z add mul conj orb invOrb k t rest res.1 res.2.1 res.2.2).map fun bt => bt.dotC toC val).sum =
          acc.dotC toC val + (done.map fun bt => bt.dotC toC val).sum +
            (((pa, ipa, ca) :: rest).map fun x => (((pa, ipa, ca) :: rest).map fun y =>
              star (toC x.2.2) * toC y.2.2 *
                val (orb (wbPairP6 k t x.1 x.2.1 y.1 y.2.1).lehmer)).sum).sum := by
      intro c1 a1 d1 hfl
      dsimp only
      rw [ih hrest]
      have hrc := foldRowAcc_dotC z add mul conj toC hz hadd hmul hconj orb invOrb k t val pa ipa ca rest hrow c1 a1 d1
      dsimp only at hrc
      rw [hrc, hfl, hacc1]
      simp only [List.map_cons, List.sum_cons]
      rw [list_map_add_sum (fun q : P6 × P6 × R => star (toC ca) * toC q.2.2 * val (orb (wbPairP6 k t pa ipa q.1 q.2.1).lehmer))
        (fun q : P6 × P6 × R => star (toC q.2.2) * toC ca * val (orb (wbPairP6 k t q.1 q.2.1 pa ipa).lehmer)) rest]
      rw [list_map_add_sum (fun x : P6 × P6 × R => star (toC x.2.2) * toC ca * val (orb (wbPairP6 k t x.1 x.2.1 pa ipa).lehmer))
        (fun x : P6 × P6 × R => (rest.map fun y => star (toC x.2.2) * toC y.2.2 * val (orb (wbPairP6 k t x.1 x.2.1 y.1 y.2.1).lehmer)).sum) rest]
      ring
    split_ifs
    · exact hflush (cnt + 1) acc1 done rfl
    · exact hflush 0 (BT.zero z d) (acc1 :: done) (by
        rw [BT.dotC_zero z toC hz, List.map_cons, List.sum_cons, zero_add])

/-- Sparse degree-6 WB-SOS term parameterized by weight type `W` and inner coefficient type `R_in`. -/
structure Cert6Term (W R_in : Type) where
  w : W
  blk : WB6Canon
  piIdx : Fin 720
  cs : List (Fin blk.rd × R_in)

/-- Evaluate one sparse WB-SOS term into a balanced binary tree of orbit weights over `R_in`. -/
def evalTermBT {W R_in : Type} {d : ℕ}
    (zero_in : R_in) (add_in mul_in : R_in → R_in → R_in) (conj_in : R_in → R_in)
    (orb invOrb : Nat → Nat) (tm : Cert6Term W R_in) : BT R_in d :=
  let piP6 := p6OfNat tm.piIdx.1
  let preCs := tm.cs.map fun p =>
    let pa := piP6.comp (p6OfNat (tm.blk.tauIdx p.1).1)
    (pa, pa.inv, p.2)
  mergeAll zero_in add_in 12
    (foldUpperAcc zero_in add_in mul_in conj_in orb invOrb tm.blk.k tm.blk.t preCs 0 (BT.zero zero_in d) [])

/-- Evaluate a list of sparse WB-SOS terms into a balanced binary tree of orbit weights over `R_out`. -/
def evalCertBT {W R_in R_out : Type} {d : ℕ}
    (zero_in : R_in) (add_in mul_in : R_in → R_in → R_in) (conj_in : R_in → R_in)
    (zero_out : R_out) (add_out : R_out → R_out → R_out) (scale : W → R_in → R_out)
    (orb invOrb : Nat → Nat) (terms : List (Cert6Term W R_in)) : BT R_out d :=
  mergeAll zero_out add_out 12
    (terms.map fun tm => (evalTermBT zero_in add_in mul_in conj_in orb invOrb tm).map (scale tm.w))

/-- `H`-conjugacy orbit decomposition data on `S_6` for the Dual Orbit-Sum Bridge. -/
structure OrbitData6 (H : Subgroup (Equiv.Perm (Fin 6))) (norb d : ℕ) where
  hnorb : norb ≤ 2 ^ d
  orb : Nat → Nat
  orb_lt : ∀ k : Fin 720, orb k.1 < norb
  rep : Fin norb → Fin 720
  toRep : Fin 720 → Fin 720
  invOrb : Nat → Nat
  invOrb_lt : ∀ c : Fin norb, invOrb c.1 < norb
  toRep_mem : ∀ k : Fin 720, perm6OfFin (toRep k) ∈ H
  toRep_conj : ∀ k : Fin 720,
    (perm6OfFin (toRep k))⁻¹ * perm6OfFin k * perm6OfFin (toRep k) =
      perm6OfFin (rep ⟨orb k.1, orb_lt k⟩)
  orb_conj_inv : ∀ g : H, ∀ k : Fin 720,
    orb (finOfPerm6 (g.1 * perm6OfFin k * g.1⁻¹)).1 = orb k.1
  invOrb_spec : ∀ k : Fin 720,
    orb (finOfPerm6 (perm6OfFin k)⁻¹).1 = invOrb (orb k.1)
  orbSize : Fin norb → ℕ
  orbSize_spec : ∀ c : Fin norb,
    (Finset.univ.filter fun k : Fin 720 => orb k.1 = c.1).card = orbSize c

/-- Fast helper proving `toRep_conj` from pure unboxed `P6` arithmetic (`forall_fin720 (by decide)`). -/
lemma toRep_conj_of_p6 {norb : ℕ} (orb : Nat → Nat) (orb_lt : ∀ k : Fin 720, orb k.1 < norb)
    (rep : Fin norb → Fin 720) (toRep : Fin 720 → Fin 720)
    (h : ∀ k : Fin 720,
      (((p6OfNat (toRep k).1).inv.comp (p6OfNat k.1)).comp (p6OfNat (toRep k).1)).lehmer =
        (rep ⟨orb k.1, orb_lt k⟩).1) :
    ∀ k : Fin 720,
      (perm6OfFin (toRep k))⁻¹ * perm6OfFin k * perm6OfFin (toRep k) =
        perm6OfFin (rep ⟨orb k.1, orb_lt k⟩) := by
  intro k
  apply perm6Equiv.symm.injective
  apply Fin.ext
  change (finOfPerm6 ((perm6OfFin (toRep k))⁻¹ * perm6OfFin k * perm6OfFin (toRep k))).1 =
    (finOfPerm6 (perm6OfFin (rep ⟨orb k.1, orb_lt k⟩))).1
  rw [finOfPerm6_perm6OfFin, ← p6_lehmer_ofPerm, P6.ofPerm_mul, P6.ofPerm_mul,
    p6_ofPerm_inv, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]
  exact h k

/-- Fast helper proving `invOrb_spec` from pure unboxed `P6` arithmetic. -/
lemma invOrb_spec_of_p6 (orb invOrb : Nat → Nat)
    (h : ∀ k : Fin 720, orb (p6OfNat k.1).inv.lehmer = invOrb (orb k.1)) :
    ∀ k : Fin 720, orb (finOfPerm6 (perm6OfFin k)⁻¹).1 = invOrb (orb k.1) := by
  intro k
  rw [← p6_lehmer_ofPerm, p6_ofPerm_inv, p6_ofPerm_perm6OfFin]
  exact h k

/-- Depth-30 `30 × 24` orbit-size counter avoiding `List.finRange 720` recursion depth. -/
def countOrb720 (orb : Nat → Nat) (c : Nat) : Nat :=
  ((List.finRange 30).map fun q =>
    (List.finRange 24).countP fun r => orb (24 * q.1 + r.1) == c).sum

/-- Fast depth-30 helper proving `orbSize_spec` via `countOrb720` (`30 × 24` split). -/
lemma orbSize_spec_of_countP {norb : ℕ} (orb : Nat → Nat) (orbSize : Fin norb → ℕ)
    (h : ∀ c : Fin norb, countOrb720 orb c.1 = orbSize c) :
    ∀ c : Fin norb, (Finset.univ.filter fun k : Fin 720 => orb k.1 = c.1).card = orbSize c := by
  intro c
  rw [← h c]
  let e : Fin 30 × Fin 24 ≃ Fin 720 :=
    { toFun := fun p => ⟨24 * p.1.1 + p.2.1, by omega⟩
      invFun := fun k => (⟨k.1 / 24, by omega⟩, ⟨k.1 % 24, by omega⟩)
      left_inv := fun ⟨q, r⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun k => by apply Fin.ext; dsimp; omega }
  have hcard :
      (Finset.univ.filter fun k : Fin 720 => orb k.1 = c.1).card =
      ∑ q : Fin 30, ∑ r : Fin 24, if orb (24 * q.1 + r.1) = c.1 then 1 else 0 := by
    rw [Finset.card_filter, ← Fintype.sum_equiv e (fun p => if orb (24 * p.1.1 + p.2.1) = c.1 then 1 else 0)
      (fun k => if orb k.1 = c.1 then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type]
  rw [hcard]
  have hsum_fin : ∀ (n : ℕ) (f : Fin n → ℕ), ∑ i : Fin n, f i = ((List.finRange n).map f).sum := fun n f => by
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    rw [← List.sum_toFinset _ hnodup]
    have htf : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [htf]
  rw [hsum_fin 30]
  unfold countOrb720
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  rw [hsum_fin 24, List.countP_eq_length_filter]
  clear h hcard hsum_fin e
  generalize List.finRange 24 = L
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hr : orb (24 * q.1 + r.1) = c.1
    · have hb : (orb (24 * q.1 + r.1) == c.1) = true := beq_iff_eq.mpr hr
      rw [if_pos hr, if_pos hb, List.length_cons, ih, add_comm]
    · have hb : ¬((orb (24 * q.1 + r.1) == c.1) = true) := by
        simpa [beq_iff_eq] using hr
      rw [if_neg hr, if_neg hb, zero_add, ih]

/-- Generator-only proof of `orb_conj_inv` for any 2-generator subgroup `H = closure {g1, g2}`. -/
lemma orb_conj_inv_of_closure2 (g1 g2 : Fin 720) (orb : Nat → Nat)
    (h1 : ∀ k : Fin 720,
      orb (((p6OfNat g1.1).comp (p6OfNat k.1)).comp (p6OfNat g1.1).inv).lehmer = orb k.1)
    (h2 : ∀ k : Fin 720,
      orb (((p6OfNat g2.1).comp (p6OfNat k.1)).comp (p6OfNat g2.1).inv).lehmer = orb k.1) :
    ∀ g : Subgroup.closure ({perm6OfFin g1, perm6OfFin g2} : Set (Equiv.Perm (Fin 6))),
    ∀ k : Fin 720, orb (finOfPerm6 (g.1 * perm6OfFin k * g.1⁻¹)).1 = orb k.1 := by
  have hgen : ∀ x ∈ ({perm6OfFin g1, perm6OfFin g2} : Set (Equiv.Perm (Fin 6))),
      ∀ k : Fin 720, orb (finOfPerm6 (x * perm6OfFin k * x⁻¹)).1 = orb k.1 := by
    intro x hx k
    rcases hx with rfl | rfl
    · have hle : (finOfPerm6 (perm6OfFin g1 * perm6OfFin k * (perm6OfFin g1)⁻¹)).1 =
          (((p6OfNat g1.1).comp (p6OfNat k.1)).comp (p6OfNat g1.1).inv).lehmer := by
        rw [← p6_lehmer_ofPerm, P6.ofPerm_mul, P6.ofPerm_mul, p6_ofPerm_inv,
          p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]
      rw [hle]; exact h1 k
    · have hle : (finOfPerm6 (perm6OfFin g2 * perm6OfFin k * (perm6OfFin g2)⁻¹)).1 =
          (((p6OfNat g2.1).comp (p6OfNat k.1)).comp (p6OfNat g2.1).inv).lehmer := by
        rw [← p6_lehmer_ofPerm, P6.ofPerm_mul, P6.ofPerm_mul, p6_ofPerm_inv,
          p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]
      rw [hle]; exact h2 k
  intro g
  refine Subgroup.closure_induction (p := fun x _ =>
      ∀ k : Fin 720, orb (finOfPerm6 (x * perm6OfFin k * x⁻¹)).1 = orb k.1)
    hgen ?_ ?_ ?_ g.2
  · intro k; simp [finOfPerm6_perm6OfFin]
  · intro x y _ _ ihx ihy k
    have hassoc : x * y * perm6OfFin k * (x * y)⁻¹ =
        x * perm6OfFin (finOfPerm6 (y * perm6OfFin k * y⁻¹)) * x⁻¹ := by
      rw [perm6OfFin_finOfPerm6]; group
    rw [hassoc, ihx, ihy]
  · intro x _ ihx k
    let k' := finOfPerm6 (x⁻¹ * perm6OfFin k * x)
    have hback : x * perm6OfFin k' * x⁻¹ = perm6OfFin k := by
      dsimp [k']; rw [perm6OfFin_finOfPerm6]; group
    have h := ihx k'
    rw [hback, finOfPerm6_perm6OfFin] at h
    simpa [k'] using h.symm

/-- Helper converting sparse list sum `cs.map (·.2 * v ·.1)` to full `Fin rd` sum `∑ a, c a * v a`. -/
private lemma sparse_double_sum_eq {rd : ℕ} (cs : List (Fin rd × ℂ))
    (f : Fin rd → Fin rd → ℂ) :
    (cs.map fun p => (cs.map fun q => star p.2 * q.2 * f p.1 q.1).sum).sum =
      ∑ a : Fin rd, ∑ b : Fin rd,
        star ((cs.filter fun p => p.1 == a).map fun p => p.2).sum *
        ((cs.filter fun q => q.1 == b).map fun q => q.2).sum * f a b := by
  have hsingle : ∀ (l : List (Fin rd × ℂ)) (g : Fin rd → ℂ),
      (l.map fun p => p.2 * g p.1).sum =
        ∑ a : Fin rd, ((l.filter fun p => p.1 == a).map fun p => p.2).sum * g a := by
    intro l g
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hterm : ∀ a : Fin rd,
          (((x :: xs).filter fun p => p.1 == a).map fun p => p.2).sum * g a =
            (if x.1 = a then x.2 * g a else 0) +
            ((xs.filter fun p => p.1 == a).map fun p => p.2).sum * g a := by
        intro a
        rw [List.filter_cons]
        by_cases hxa : x.1 = a
        · simp [hxa, add_mul]
        · have hbf : (x.1 == a) = false := beq_false_of_ne hxa
          simp [hxa, hbf]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
  have hsingle_star : ∀ (l : List (Fin rd × ℂ)) (g : Fin rd → ℂ),
      (l.map fun p => star p.2 * g p.1).sum =
        ∑ a : Fin rd, star ((l.filter fun p => p.1 == a).map fun p => p.2).sum * g a := by
    intro l g
    have h1 := hsingle (l.map fun p => (p.1, star p.2)) g
    simp only [List.map_map, Function.comp_def] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    clear h1
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hxa : (x.1 == a) = true
      · simp only [hxa, ↓reduceIte, List.map_cons, List.sum_cons, star_add, ih]
      · have hbf : (x.1 == a) = false := by cases h : x.1 == a <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih]
  calc
    (cs.map fun p => (cs.map fun q => star p.2 * q.2 * f p.1 q.1).sum).sum
        = (cs.map fun p => star p.2 * (cs.map fun q => q.2 * f p.1 q.1).sum).sum := by
          congr 1; refine List.map_congr_left fun p _ => ?_
          rw [← List.sum_map_mul_left]
          congr 1; refine List.map_congr_left fun q _ => mul_assoc _ _ _
    _ = ∑ a : Fin rd, star ((cs.filter fun p => p.1 == a).map fun p => p.2).sum *
          (cs.map fun q => q.2 * f a q.1).sum :=
          hsingle_star cs (fun a => (cs.map fun q => q.2 * f a q.1).sum)
    _ = ∑ a : Fin rd, ∑ b : Fin rd,
          star ((cs.filter fun p => p.1 == a).map fun p => p.2).sum *
          ((cs.filter fun q => q.1 == b).map fun q => q.2).sum * f a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hsingle cs (fun b => f a b), Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

open scoped Classical in
/-- **Universal Dual Orbit-Sum Bridge Theorem:**
Handles ALL 4 number fields (`ℤ`, `ℤ[√5]`, `ℤ[i]`, `ℤ[ω]`) and ALL subgroups `H ≤ S_6` via ONE
polymorphic soundness theorem! Zero `pre` tables, zero `insSort`, zero 720-leaf targets. -/
theorem cert6_generic_nonneg
    {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d)
    {W R_in R_out : Type}
    (zero_in : R_in) (add_in mul_in : R_in → R_in → R_in) (conj_in : R_in → R_in)
    (toC_in : R_in → ℂ)
    (hzero_in : toC_in zero_in = 0)
    (hadd_in : ∀ x y, toC_in (add_in x y) = toC_in x + toC_in y)
    (hmul_in : ∀ x y, toC_in (mul_in x y) = toC_in x * toC_in y)
    (hconj_in : ∀ x, toC_in (conj_in x) = star (toC_in x))
    (zero_out : R_out) (add_out : R_out → R_out → R_out) (toC_out : R_out → ℂ)
    (hzero_out : toC_out zero_out = 0)
    (hadd_out : ∀ x y, toC_out (add_out x y) = toC_out x + toC_out y)
    (wToR : W → ℝ) (scale : W → R_in → R_out)
    (hscale : ∀ w x, toC_out (scale w x) = (wToR w : ℂ) * toC_in x)
    (terms : List (Cert6Term W R_in))
    (hwpos : ∀ tm ∈ terms, 0 ≤ wToR tm.w)
    (targetScaled : Fin norb → R_out)
    (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, toC_out (targetScaled c) = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb,
      (evalCertBT (d := d) zero_in add_in mul_in conj_in zero_out add_out scale O.orb O.invOrb terms).get c.1 =
        targetScaled c)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re := by
  let orbSum : Nat → ℂ := fun c =>
    if h : c < norb then ∑ g : H, permProd A (g.1 * perm6OfFin (O.rep ⟨c, h⟩) * g.1⁻¹) else 0
  have horbSum_eq : ∀ k : Fin 720,
      ∑ g : H, permProd A (g.1 * perm6OfFin k * g.1⁻¹) = orbSum (O.orb k.1) := by
    intro k
    dsimp only [orbSum]
    rw [dif_pos (O.orb_lt k)]
    let h : H := ⟨perm6OfFin (O.toRep k), O.toRep_mem k⟩
    refine (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun g => ?_).symm
    change permProd A (g.1 * perm6OfFin (O.rep ⟨O.orb k.1, O.orb_lt k⟩) * g.1⁻¹) =
      permProd A ((g * h⁻¹).1 * perm6OfFin k * (g * h⁻¹).1⁻¹)
    rw [← O.toRep_conj k]
    apply congrArg (permProd A)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, h]
    group
  -- Step 1: LHS scaled by `|H|` equals `certBT.dotC toC_out orbSum`
  let certBT := evalCertBT (d := d) zero_in add_in mul_in conj_in zero_out add_out scale O.orb O.invOrb terms
  have hlhs_eq :
      (Fintype.card H : ℂ) *
        ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k) =
      certBT.dotC toC_out orbSum := by
    have h1 :
        (Fintype.card H : ℂ) *
          ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k) =
        ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum (O.orb k.1) := by
      calc
        (Fintype.card H : ℂ) *
            ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)
            = ∑ _g : H, ∑ k : Fin 720,
                targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ g : H, ∑ k : Fin 720,
              targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (g.1 * perm6OfFin k * g.1⁻¹) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              calc
                ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)
                    = ∑ k : Fin 720,
                        targetOrb ⟨O.orb (finOfPerm6 (perm6OfFin k)).1, O.orb_lt _⟩ *
                          permProd A (perm6OfFin k) :=
                      Finset.sum_congr rfl fun k _ => by simp only [finOfPerm6_perm6OfFin]
                _ = ∑ k : Fin 720,
                        targetOrb ⟨O.orb (finOfPerm6 (g.1 * perm6OfFin k * g.1⁻¹)).1, O.orb_lt _⟩ *
                          permProd A (g.1 * perm6OfFin k * g.1⁻¹) :=
                      (perm6_conj_sum_equiv g.1 (fun σ =>
                        targetOrb ⟨O.orb (finOfPerm6 σ).1, O.orb_lt _⟩ * permProd A σ)).symm
                _ = ∑ k : Fin 720,
                        targetOrb ⟨O.orb k.1, O.orb_lt k⟩ *
                          permProd A (g.1 * perm6OfFin k * g.1⁻¹) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      have hfin : (⟨O.orb (finOfPerm6 (g.1 * perm6OfFin k * g.1⁻¹)).1,
                          O.orb_lt _⟩ : Fin norb) = ⟨O.orb k.1, O.orb_lt k⟩ := Fin.ext (O.orb_conj_inv g k)
                      rw [hfin]
        _ = ∑ k : Fin 720, ∑ g : H,
              targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (g.1 * perm6OfFin k * g.1⁻¹) :=
              Finset.sum_comm
        _ = ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum (O.orb k.1) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, horbSum_eq k]
    rw [h1]
    have h2 :
        ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum (O.orb k.1) =
        ∑ c : Fin norb, toC_out (targetScaled c) * orbSum c.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun k : Fin 720 => (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfilt :
          Finset.univ.filter (fun k : Fin 720 => (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb) = c) =
          Finset.univ.filter (fun k : Fin 720 => O.orb k.1 = c.1) := by
        ext k; simp [Fin.ext_iff]
      rw [hfilt]
      have hconst :
          ∑ k ∈ Finset.univ.filter (fun k : Fin 720 => O.orb k.1 = c.1),
            targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum (O.orb k.1) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin 720 => O.orb k.1 = c.1),
            (targetOrb c * orbSum c.1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : O.orb k.1 = c.1 := (Finset.mem_filter.mp hk).2
        have hkf : (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb) = c := Fin.ext hkc
        rw [hkf, hkc]
      rw [hconst, Finset.sum_const, O.orbSize_spec c, nsmul_eq_mul, htarg c]
      ring
    rw [h2]
    unfold BT.dotC
    have hsplit :
        ∑ i : Fin (2 ^ d), toC_out (certBT.get i.1) * orbSum i.1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
          toC_out (certBT.get i.1) * orbSum i.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < norb
      · simp [hi]
      · simp [hi, orbSum]
    rw [hsplit]
    refine Finset.sum_bij (fun c _ => ⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro i hi
      have hilt : i.1 < norb := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro c _
      rw [hcheck c]
  -- Step 2: Each single term has `0 ≤ ((wToR tm.w : ℂ) * (evalTermBT ... tm).dotC toC_in orbSum).re`
  have hterm_nonneg : ∀ tm ∈ terms,
      0 ≤ ((wToR tm.w : ℂ) *
        (evalTermBT (d := d) zero_in add_in mul_in conj_in O.orb O.invOrb tm).dotC toC_in orbSum).re := by
    intro tm htm
    rw [Complex.re_ofReal_mul]
    refine mul_nonneg (hwpos tm htm) ?_
    unfold evalTermBT
    let piP6 := p6OfNat tm.piIdx.1
    let preCs := tm.cs.map fun p =>
      let pa := piP6.comp (p6OfNat (tm.blk.tauIdx p.1).1)
      (pa, pa.inv, p.2)
    have hpa_eq : ∀ a : Fin tm.blk.rd,
        piP6.comp (p6OfNat (tm.blk.tauIdx a).1) =
          P6.ofPerm (perm6OfFin tm.piIdx * tm.blk.tau a) := by
      intro a
      rw [P6.ofPerm_mul, p6_ofPerm_perm6OfFin, WB6Canon.tau, p6_ofPerm_perm6OfFin]
    have hpair_lehmer : ∀ a b : Fin tm.blk.rd,
        (wbPairP6 tm.blk.k tm.blk.t
          (piP6.comp (p6OfNat (tm.blk.tauIdx a).1)) (piP6.comp (p6OfNat (tm.blk.tauIdx a).1)).inv
          (piP6.comp (p6OfNat (tm.blk.tauIdx b).1)) (piP6.comp (p6OfNat (tm.blk.tauIdx b).1)).inv).lehmer =
        (finOfPerm6 (perm6OfFin tm.piIdx * tm.blk.tbl a b * (perm6OfFin tm.piIdx)⁻¹)).1 := by
      intro a b
      rw [hpa_eq a, hpa_eq b]
      rw [wbPairP6_eq tm.blk.k tm.blk.t tm.blk.hk tm.blk.ht tm.blk.tau tm.blk.tau_pres
        (perm6OfFin tm.piIdx) a b, p6_lehmer_ofPerm]
      rfl
    have hbd : ∀ p ∈ preCs, ∀ q ∈ preCs,
        O.orb (wbPairP6 tm.blk.k tm.blk.t p.1 p.2.1 q.1 q.2.1).lehmer < 2 ^ d ∧
        O.invOrb (O.orb (wbPairP6 tm.blk.k tm.blk.t p.1 p.2.1 q.1 q.2.1).lehmer) < 2 ^ d ∧
        O.orb (wbPairP6 tm.blk.k tm.blk.t q.1 q.2.1 p.1 p.2.1).lehmer =
          O.invOrb (O.orb (wbPairP6 tm.blk.k tm.blk.t p.1 p.2.1 q.1 q.2.1).lehmer) := by
      intro p hp q hq
      rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
      dsimp only
      rw [hpair_lehmer a b, hpair_lehmer b a]
      let k_ab := finOfPerm6 (perm6OfFin tm.piIdx * tm.blk.tbl a b * (perm6OfFin tm.piIdx)⁻¹)
      have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
      have hlt' : O.invOrb (O.orb k_ab.1) < norb := O.invOrb_lt ⟨O.orb k_ab.1, hlt⟩
      refine ⟨lt_of_lt_of_le hlt O.hnorb, lt_of_lt_of_le hlt' O.hnorb, ?_⟩
      have hinv_ab :
          perm6OfFin tm.piIdx * tm.blk.tbl b a * (perm6OfFin tm.piIdx)⁻¹ = (perm6OfFin k_ab)⁻¹ := by
        rw [perm6OfFin_finOfPerm6, ← tm.blk.tbl_inv a b]
        group
      rw [hinv_ab]
      exact O.invOrb_spec k_ab
    rw [mergeAll_dotC zero_in add_in toC_in hzero_in hadd_in orbSum 12,
      foldUpperAcc_dotC zero_in add_in mul_in conj_in toC_in hzero_in hadd_in hmul_in hconj_in
        O.orb O.invOrb tm.blk.k tm.blk.t orbSum preCs hbd 0 (BT.zero zero_in d) [],
      BT.dotC_zero zero_in toC_in hzero_in orbSum]
    simp only [List.map_nil, List.sum_nil, add_zero, zero_add]
    let fPair : Fin tm.blk.rd → Fin tm.blk.rd → ℂ := fun a b =>
      ∑ g : H, permProd A ((g.1 * perm6OfFin tm.piIdx) * tm.blk.tbl a b *
        (g.1 * perm6OfFin tm.piIdx)⁻¹)
    have hmap :
        (preCs.map fun p => (preCs.map fun q =>
          star (toC_in p.2.2) * toC_in q.2.2 *
            orbSum (O.orb (wbPairP6 tm.blk.k tm.blk.t p.1 p.2.1 q.1 q.2.1).lehmer)).sum).sum =
        ((tm.cs.map fun p => (p.1, toC_in p.2)).map fun p =>
          ((tm.cs.map fun q => (q.1, toC_in q.2)).map fun q =>
            star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
      simp only [preCs, List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun p _ => ?_
      congr 1; refine List.map_congr_left fun q _ => ?_
      rw [hpair_lehmer p.1 q.1, ← horbSum_eq]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [perm6OfFin_finOfPerm6]
      apply congrArg (permProd A)
      group
    rw [hmap, sparse_double_sum_eq (tm.cs.map fun p => (p.1, toC_in p.2)) fPair]
    let cVec : Fin tm.blk.rd → ℂ := fun a =>
      (((tm.cs.map fun p => (p.1, toC_in p.2)).filter fun p => p.1 == a).map fun p => p.2).sum
    have hswap :
        ∑ a : Fin tm.blk.rd, ∑ b : Fin tm.blk.rd,
          star (cVec a) * cVec b * fPair a b =
        ∑ g : H, ∑ a : Fin tm.blk.rd, ∑ b : Fin tm.blk.rd,
          star (cVec a) * cVec b *
            permProd A ((g.1 * perm6OfFin tm.piIdx) * tm.blk.tbl a b *
              (g.1 * perm6OfFin tm.piIdx)⁻¹) := by
      dsimp only [fPair]
      calc
        ∑ a : Fin tm.blk.rd, ∑ b : Fin tm.blk.rd,
            star (cVec a) * cVec b *
              ∑ g : H, permProd A ((g.1 * perm6OfFin tm.piIdx) * tm.blk.tbl a b *
                (g.1 * perm6OfFin tm.piIdx)⁻¹)
            = ∑ a : Fin tm.blk.rd, ∑ b : Fin tm.blk.rd, ∑ g : H,
                star (cVec a) * cVec b *
                  permProd A ((g.1 * perm6OfFin tm.piIdx) * tm.blk.tbl a b *
                    (g.1 * perm6OfFin tm.piIdx)⁻¹) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.mul_sum _ _ _
        _ = ∑ a : Fin tm.blk.rd, ∑ g : H, ∑ b : Fin tm.blk.rd,
              star (cVec a) * cVec b *
                permProd A ((g.1 * perm6OfFin tm.piIdx) * tm.blk.tbl a b *
                  (g.1 * perm6OfFin tm.piIdx)⁻¹) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ g : H, ∑ a : Fin tm.blk.rd, ∑ b : Fin tm.blk.rd,
              star (cVec a) * cVec b *
                permProd A ((g.1 * perm6OfFin tm.piIdx) * tm.blk.tbl a b *
                  (g.1 * perm6OfFin tm.piIdx)⁻¹) := Finset.sum_comm
    rw [hswap, Complex.re_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    exact gram_sos_conj_nonneg tm.blk.tbl (fun hB => tm.blk.sos_nonneg hB) hA
      (g.1 * perm6OfFin tm.piIdx) cVec
  -- Step 3: Balanced merge over `terms` preserves nonnegativity
  have hcert_nonneg : 0 ≤ (certBT.dotC toC_out orbSum).re := by
    dsimp only [certBT, evalCertBT]
    rw [mergeAll_dotC zero_out add_out toC_out hzero_out hadd_out orbSum 12]
    have hsum_nonneg : ∀ ts : List (Cert6Term W R_in),
        (∀ tm ∈ ts, 0 ≤ ((wToR tm.w : ℂ) *
          (evalTermBT (d := d) zero_in add_in mul_in conj_in O.orb O.invOrb tm).dotC toC_in orbSum).re) →
        0 ≤ ((ts.map fun tm =>
          ((evalTermBT (d := d) zero_in add_in mul_in conj_in O.orb O.invOrb tm).map (scale tm.w)).dotC toC_out orbSum)).sum.re := by
      intro ts
      induction ts with
      | nil => intro _; simp
      | cons tm tms ih =>
        intro hts
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [BT.dotC_map_scale (scale tm.w) toC_in toC_out (wToR tm.w : ℂ) (hscale tm.w)]
        exact add_nonneg (hts tm (by simp)) (ih fun x hx => hts x (by simp [hx]))
    simpa only [List.map_map, Function.comp_def] using hsum_nonneg terms hterm_nonneg
  rw [← hlhs_eq] at hcert_nonneg
  have hre : ((Fintype.card H : ℂ) *
      ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re =
      (Fintype.card H : ℝ) *
      (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re := by
    simp
  rw [hre] at hcert_nonneg
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right hcert_nonneg hcard_pos

/-- Specialized evaluator & theorem for `ℤ`-coefficient, `ℕ`-weight certificates. -/
def evalCert6Int {d : ℕ} (orb invOrb : Nat → Nat) (terms : List (Cert6Term ℕ ℤ)) : BT ℤ d :=
  evalCertBT (0 : ℤ) (· + ·) (· * ·) id (0 : ℤ) (· + ·) (fun (w : ℕ) (x : ℤ) => (w : ℤ) * x) orb invOrb terms

theorem cert6_int_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (terms : List (Cert6Term ℕ ℤ))
    (targetScaled : Fin norb → ℤ) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, (targetScaled c : ℂ) = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, (evalCert6Int (d := d) O.orb O.invOrb terms).get c.1 = targetScaled c)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re :=
  cert6_generic_nonneg O (0 : ℤ) (· + ·) (· * ·) id (fun x : ℤ => (x : ℂ))
    (by simp) (fun x y => by simp) (fun x y => by simp) (fun x => by simp)
    (0 : ℤ) (· + ·) (fun x : ℤ => (x : ℂ)) (by simp) (fun x y => by simp)
    (fun w : ℕ => (w : ℝ)) (fun (w : ℕ) (x : ℤ) => (w : ℤ) * x) (fun w x => by simp)
    terms (fun tm _ => Nat.cast_nonneg tm.w) targetScaled targetOrb htarg hcheck hA

/-- Specialized evaluator & theorem for `ℤ`-coefficient, `ZSqrt5`-weight certificates (`A_6`, `PSL(2,5)`). -/
def evalCert6Sqrt5 {d : ℕ} (orb invOrb : Nat → Nat) (terms : List (Cert6Term ZSqrt5 ℤ)) : BT ZSqrt5 d :=
  evalCertBT (0 : ℤ) (· + ·) (· * ·) id ZSqrt5.zero ZSqrt5.add (fun w x => ZSqrt5.smulInt x w) orb invOrb terms

theorem cert6_sqrt5_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (terms : List (Cert6Term ZSqrt5 ℤ))
    (hwpos : (terms.all fun tm => tm.w.isPos) = true)
    (targetScaled : Fin norb → ZSqrt5) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, (targetScaled c).toC = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, (evalCert6Sqrt5 (d := d) O.orb O.invOrb terms).get c.1 = targetScaled c)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re :=
  cert6_generic_nonneg O (0 : ℤ) (· + ·) (· * ·) id (fun x : ℤ => (x : ℂ))
    (by simp) (fun x y => by simp) (fun x y => by simp) (fun x => by simp)
    ZSqrt5.zero ZSqrt5.add ZSqrt5.toC ZSqrt5.toC_zero ZSqrt5.toC_add
    ZSqrt5.toR (fun w x => ZSqrt5.smulInt x w)
    (fun w x => by rw [ZSqrt5.toC_smulInt, mul_comm]; rfl)
    terms (fun tm htm => ZSqrt5.toR_nonneg_of_isPos (List.all_eq_true.mp hwpos tm htm))
    targetScaled targetOrb htarg hcheck hA

/-- Specialized evaluator & theorem for `ZGauss`-coefficient, `ℕ`-weight certificates (`C49`). -/
def evalCert6Gauss {d : ℕ} (orb invOrb : Nat → Nat) (terms : List (Cert6Term ℕ ZGauss)) : BT ZGauss d :=
  evalCertBT ZGauss.zero ZGauss.add ZGauss.mul ZGauss.conj
    ZGauss.zero ZGauss.add (fun (w : ℕ) (x : ZGauss) => ZGauss.smulInt (w : ℤ) x) orb invOrb terms

theorem cert6_gauss_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (terms : List (Cert6Term ℕ ZGauss))
    (targetScaled : Fin norb → ZGauss) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, (targetScaled c).toC = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, (evalCert6Gauss (d := d) O.orb O.invOrb terms).get c.1 = targetScaled c)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re :=
  cert6_generic_nonneg O ZGauss.zero ZGauss.add ZGauss.mul ZGauss.conj ZGauss.toC
    ZGauss.toC_zero ZGauss.toC_add ZGauss.toC_mul ZGauss.toC_conj
    ZGauss.zero ZGauss.add ZGauss.toC ZGauss.toC_zero ZGauss.toC_add
    (fun w : ℕ => (w : ℝ)) (fun (w : ℕ) (x : ZGauss) => ZGauss.smulInt (w : ℤ) x)
    (fun w x => by rw [ZGauss.toC_smulInt]; simp)
    terms (fun tm _ => Nat.cast_nonneg tm.w) targetScaled targetOrb htarg hcheck hA

/-- Specialized evaluator & theorem for `ZOmega`-coefficient, `ℕ`-weight certificates (`C42`, `C43`). -/
def evalCert6Omega {d : ℕ} (orb invOrb : Nat → Nat) (terms : List (Cert6Term ℕ ZOmega)) : BT ZOmega d :=
  evalCertBT ZOmega.zero ZOmega.add ZOmega.mul ZOmega.conj
    ZOmega.zero ZOmega.add (fun (w : ℕ) (x : ZOmega) => ZOmega.smulInt (w : ℤ) x) orb invOrb terms

theorem cert6_omega_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (terms : List (Cert6Term ℕ ZOmega))
    (targetScaled : Fin norb → ZOmega) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, (targetScaled c).toC = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, (evalCert6Omega (d := d) O.orb O.invOrb terms).get c.1 = targetScaled c)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re :=
  cert6_generic_nonneg O ZOmega.zero ZOmega.add ZOmega.mul ZOmega.conj ZOmega.toC
    ZOmega.toC_zero ZOmega.toC_add ZOmega.toC_mul ZOmega.toC_conj
    ZOmega.zero ZOmega.add ZOmega.toC ZOmega.toC_zero ZOmega.toC_add
    (fun w : ℕ => (w : ℝ)) (fun (w : ℕ) (x : ZOmega) => ZOmega.smulInt (w : ℤ) x)
    (fun w x => by rw [ZOmega.toC_smulInt]; simp)
    terms (fun tm _ => Nat.cast_nonneg tm.w) targetScaled targetOrb htarg hcheck hA

/-! ## 6. Block Compound PSD Engine, Hadamard Inequalities & Order-6 Lieb Blocks -/

open scoped Classical in
/-- **Universal Block Compound PSD Theorem:**
For any block map `b : Fin m → Fin k → Fin 6`, any subgroup `H₀ ≤ S_k`, any unitary linear
character `χ : H₀ →* ℂ`, and any `6 × 6` Hermitian PSD matrix `A`, the `m × m` compound matrix
`M I J = ∑ g : H₀, χ g * ∏ r : Fin k, A (b I r) (b J (g r))` is Hermitian PSD. -/
theorem blockCompound_posSemidef {m k : ℕ} (b : Fin m → Fin k → Fin 6)
    (H₀ : Subgroup (Equiv.Perm (Fin k))) (χ : H₀ →* ℂ)
    (hstar : ∀ σ : H₀, star (χ σ) = χ σ⁻¹)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun I J : Fin m =>
      ∑ g : H₀, χ g * ∏ r : Fin k, A (b I r) (b J (g.1 r))).PosSemidef := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hA
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun I J =>
    ∑ g : H₀, χ g * ∏ r : Fin k, A (b I r) (b J (g.1 r))
  let V : Matrix (Fin k → Fin 6) (Fin m) ℂ := Matrix.of fun p I =>
    ∑ σ : H₀, χ σ * ∏ r : Fin k, U (p r) (b I (σ.1 r))
  have hgram : Vᴴ * V = (Fintype.card H₀ : ℂ) • M := by
    ext I J
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      V, M, Matrix.of_apply]
    have hprod : ∀ σ τ : H₀,
        ∑ p : Fin k → Fin 6,
          (∏ r : Fin k, star (U (p r) (b I (σ.1 r)))) *
          (∏ r : Fin k, U (p r) (b J (τ.1 r))) =
        ∏ r : Fin k, A (b I r) (b J ((τ * σ⁻¹).1 r)) := by
      intro σ τ
      calc
        ∑ p : Fin k → Fin 6,
            (∏ r : Fin k, star (U (p r) (b I (σ.1 r)))) *
            (∏ r : Fin k, U (p r) (b J (τ.1 r)))
            = ∑ p : Fin k → Fin 6,
                ∏ r : Fin k, (star (U (p r) (b I (σ.1 r))) * U (p r) (b J (τ.1 r))) := by
              refine Finset.sum_congr rfl fun p _ => (Finset.prod_mul_distrib).symm
        _ = ∏ r : Fin k, ∑ u : Fin 6, star (U u (b I (σ.1 r))) * U u (b J (τ.1 r)) :=
              (Fintype.prod_sum (fun (r : Fin k) (u : Fin 6) =>
                star (U u (b I (σ.1 r))) * U u (b J (τ.1 r)))).symm
        _ = ∏ r : Fin k, A (b I (σ.1 r)) (b J (τ.1 r)) := by
              refine Finset.prod_congr rfl fun r _ => (gram_entry_eq hU _ _).symm
        _ = ∏ r : Fin k, A (b I r) (b J ((τ * σ⁻¹).1 r)) := by
              refine Fintype.prod_equiv σ.1 _ _ fun r => ?_
              simp [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    calc
      ∑ p : Fin k → Fin 6,
          star (∑ σ : H₀, χ σ * ∏ r : Fin k, U (p r) (b I (σ.1 r))) *
          (∑ τ : H₀, χ τ * ∏ r : Fin k, U (p r) (b J (τ.1 r)))
          = ∑ p : Fin k → Fin 6, ∑ σ : H₀, ∑ τ : H₀,
              (star (χ σ) * χ τ) *
              ((∏ r : Fin k, star (U (p r) (b I (σ.1 r)))) *
               (∏ r : Fin k, U (p r) (b J (τ.1 r)))) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, star_mul', star_prod]
            refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ σ : H₀, ∑ τ : H₀,
            (star (χ σ) * χ τ) *
            (∑ p : Fin k → Fin 6,
              (∏ r : Fin k, star (U (p r) (b I (σ.1 r)))) *
              (∏ r : Fin k, U (p r) (b J (τ.1 r)))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ σ : H₀, ∑ τ : H₀, χ (τ * σ⁻¹) * ∏ r : Fin k, A (b I r) (b J ((τ * σ⁻¹).1 r)) := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [hprod σ τ, hstar σ, mul_comm (χ σ⁻¹) (χ τ), ← map_mul]
      _ = ∑ _σ : H₀, ∑ g : H₀, χ g * ∏ r : Fin k, A (b I r) (b J (g.1 r)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            exact Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => rfl
      _ = (Fintype.card H₀ : ℂ) * ∑ g : H₀, χ g * ∏ r : Fin k, A (b I r) (b J (g.1 r)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card H₀ : ℝ) := by positivity
  let s : ℝ := (Real.sqrt (Fintype.card H₀ : ℝ))⁻¹
  let sC : ℂ := (s : ℂ)
  let W : Matrix (Fin k → Fin 6) (Fin m) ℂ := sC • V
  have hM_eq : M = Wᴴ * W := by
    have hs2 : sC * sC * (Fintype.card H₀ : ℂ) = 1 := by
      have hsr : s * s * (Fintype.card H₀ : ℝ) = 1 := by
        dsimp [s]
        have hsq : Real.sqrt (Fintype.card H₀ : ℝ) * Real.sqrt (Fintype.card H₀ : ℝ) =
            (Fintype.card H₀ : ℝ) := Real.mul_self_sqrt hcard_pos.le
        have hne : Real.sqrt (Fintype.card H₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
        field_simp [hne]
        linarith
      dsimp only [sC]
      exact_mod_cast hsr
    have hstar_sC : star sC = sC := Complex.conj_ofReal s
    calc
      M = (1 : ℂ) • M := (one_smul _ _).symm
      _ = (sC * sC) • ((Fintype.card H₀ : ℂ) • M) := by rw [smul_smul, hs2]
      _ = (sC * sC) • (Vᴴ * V) := by rw [hgram]
      _ = Wᴴ * W := by
            dsimp [W]
            rw [Matrix.conjTranspose_smul, hstar_sC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change M.PosSemidef
  rw [hM_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self W

/-- `2 × 2` Hadamard inequality for Hermitian PSD matrices: `det(M).re ≤ (M 0 0 * M 1 1).re`. -/
lemma psd_fin2_det_le_prod_diag {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) :
    M.det.re ≤ (M 0 0 * M 1 1).re := by
  rw [Matrix.det_fin_two, Complex.sub_re]
  have h10 : M 1 0 = star (M 0 1) := (hM.isHermitian.apply 1 0).symm
  have hnn : 0 ≤ (M 0 1 * M 1 0).re := by
    rw [h10, mul_comm]; exact re_star_mul_self_nonneg (M 0 1)
  linarith

/-- Self-contained `3 × 3` Hadamard inequality for Hermitian PSD matrices via `2 × 2` Schur
complement: `det(M).re ≤ (M 0 0 * M 1 1 * M 2 2).re`. -/
theorem psd_fin3_det_le_prod_diag {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) :
    M.det.re ≤ (M 0 0 * M 1 1 * M 2 2).re := by
  have ha0 : 0 ≤ (M 0 0).re := psd_diag_re_nonneg hM 0
  have ha1 : 0 ≤ (M 1 1).re := psd_diag_re_nonneg hM 1
  have ha2 : 0 ≤ (M 2 2).re := psd_diag_re_nonneg hM 2
  have hi0 : (M 0 0).im = 0 := psd_diag_im_eq_zero hM 0
  have hi1 : (M 1 1).im = 0 := psd_diag_im_eq_zero hM 1
  have hi2 : (M 2 2).im = 0 := psd_diag_im_eq_zero hM 2
  have h10 : M 1 0 = star (M 0 1) := (hM.isHermitian.apply 1 0).symm
  have h20 : M 2 0 = star (M 0 2) := (hM.isHermitian.apply 2 0).symm
  have h21 : M 2 1 = star (M 1 2) := (hM.isHermitian.apply 2 1).symm
  rcases eq_or_lt_of_le ha0 with ha0_eq | ha0_pos
  · have hM00 : M 0 0 = 0 := Complex.ext ha0_eq.symm hi0
    have h01_sq : Complex.normSq (M 0 1) ≤ 0 := by
      have h := psd_2x2_det_re_nonneg hM 0 1; rw [← ha0_eq, zero_mul] at h; exact h
    have h02_sq : Complex.normSq (M 0 2) ≤ 0 := by
      have h := psd_2x2_det_re_nonneg hM 0 2; rw [← ha0_eq, zero_mul] at h; exact h
    have h01 : M 0 1 = 0 :=
      Complex.normSq_eq_zero.mp (le_antisymm h01_sq (Complex.normSq_nonneg _))
    have h02 : M 0 2 = 0 :=
      Complex.normSq_eq_zero.mp (le_antisymm h02_sq (Complex.normSq_nonneg _))
    rw [Matrix.det_fin_three, hM00, h01, h02]
    simp
  · let a : ℝ := (M 0 0).re
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0_pos.ne'
    have hM00 : M 0 0 = (a : ℂ) := Complex.ext rfl hi0
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
      M i.succ j.succ - ((a⁻¹ : ℝ) : ℂ) * M i.succ 0 * M 0 j.succ
    have hS_psd : S.PosSemidef := by
      obtain ⟨U, hU⟩ := posSemidef_exists_gram hM
      let L : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun r j =>
        if r = 0 then -((a⁻¹ : ℝ) : ℂ) * M 0 j.succ else if r = j.succ then 1 else 0
      have hS_eq : S = (U * L)ᴴ * (U * L) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U L, ← hU]
        ext i j
        simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
          Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;>
        · simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hM00, h10, h20,
            star_neg, star_mul', star_one, star_zero, Complex.star_def, Complex.conj_ofReal,
            Fin.zero_eta, Fin.mk_one, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
            show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_zero,
            mul_one, add_zero]
          simp only [← Complex.star_def]
          have ha_inv : ((a⁻¹ : ℝ) : ℂ) = (a : ℂ)⁻¹ := by simp
          rw [ha_inv]
          field_simp [ha_ne]
          ring
      rw [hS_eq]
      exact Matrix.posSemidef_conjTranspose_mul_self (U * L)
    have hdet_eq : M.det = (a : ℂ) * S.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp only [S, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hM00]
      have ha_inv : ((a⁻¹ : ℝ) : ℂ) = (a : ℂ)⁻¹ := by simp
      rw [ha_inv]
      field_simp [ha_ne]
      ring
    have hS_had := psd_fin2_det_le_prod_diag hS_psd
    have hS00_nn : 0 ≤ (S 0 0).re := psd_diag_re_nonneg hS_psd 0
    have hS11_nn : 0 ≤ (S 1 1).re := psd_diag_re_nonneg hS_psd 1
    have hS00_im : (S 0 0).im = 0 := psd_diag_im_eq_zero hS_psd 0
    have hS11_im : (S 1 1).im = 0 := psd_diag_im_eq_zero hS_psd 1
    have hS00_le : (S 0 0).re ≤ (M 1 1).re := by
      have h1 : (S 0 0).re = (M 1 1).re - a⁻¹ * Complex.normSq (M 0 1) := by
        simp only [S, Matrix.of_apply, Fin.succ_zero_eq_one, h10, Complex.sub_re]
        have : (((a⁻¹ : ℝ) : ℂ) * star (M 0 1) * M 0 1).re = a⁻¹ * Complex.normSq (M 0 1) := by
          rw [mul_assoc, Complex.re_ofReal_mul]
          congr 1; simp [Complex.mul_re, Complex.normSq_apply]
        rw [this]
      rw [h1]
      have : 0 ≤ a⁻¹ * Complex.normSq (M 0 1) :=
        mul_nonneg (inv_nonneg.mpr ha0) (Complex.normSq_nonneg _)
      linarith
    have hS11_le : (S 1 1).re ≤ (M 2 2).re := by
      have h1 : (S 1 1).re = (M 2 2).re - a⁻¹ * Complex.normSq (M 0 2) := by
        simp only [S, Matrix.of_apply, Fin.succ_one_eq_two, h20, Complex.sub_re]
        have : (((a⁻¹ : ℝ) : ℂ) * star (M 0 2) * M 0 2).re = a⁻¹ * Complex.normSq (M 0 2) := by
          rw [mul_assoc, Complex.re_ofReal_mul]
          congr 1; simp [Complex.mul_re, Complex.normSq_apply]
        rw [this]
      rw [h1]
      have : 0 ≤ a⁻¹ * Complex.normSq (M 0 2) :=
        mul_nonneg (inv_nonneg.mpr ha0) (Complex.normSq_nonneg _)
      linarith
    have hprod_S : (S 0 0 * S 1 1).re = (S 0 0).re * (S 1 1).re := by
      simp [Complex.mul_re, hS00_im, hS11_im]
    have hprod_M : (M 0 0 * M 1 1 * M 2 2).re = a * ((M 1 1).re * (M 2 2).re) := by
      simp [Complex.mul_re, hM00, hi1, hi2]; ring
    have hSdet_le : S.det.re ≤ (M 1 1).re * (M 2 2).re :=
      le_trans hS_had (by rw [hprod_S]; exact mul_le_mul hS00_le hS11_le hS11_nn ha1)
    rw [hdet_eq, Complex.re_ofReal_mul, hprod_M]
    exact mul_le_mul_of_nonneg_left hSdet_le ha0

/-- `(1, 5)` Lieb block permanent inequality on `Fin 6` (direct instance of `lieb_block_1_succ`). -/
lemma lieb_block_1_5 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re ≤ A.permanent.re :=
  lieb_block_1_succ (k := 4) hA

/-- Trivial-subgroup orbit data on `Fin 720` (for direct 720-permutation identities like Lieb `(2,4)`
and `(3,3)`). -/
def orbitBot6 : OrbitData6 (⊥ : Subgroup (Equiv.Perm (Fin 6))) 720 10 where
  hnorb := by decide
  orb := id
  orb_lt k := k.2
  rep := id
  toRep _ := 0
  invOrb k := (p6OfNat k).inv.lehmer
  invOrb_lt := forall_fin720 (by decide)
  toRep_mem _ := by
    have h0 : perm6OfFin 0 = 1 := by apply Equiv.ext; intro i; fin_cases i <;> decide
    rw [h0]; exact Subgroup.one_mem _
  toRep_conj k := by
    have h0 : perm6OfFin 0 = 1 := by apply Equiv.ext; intro i; fin_cases i <;> decide
    simp [h0]
  orb_conj_inv g k := by
    have hg : g.1 = 1 := Subgroup.mem_bot.mp g.2
    simp [hg, finOfPerm6_perm6OfFin]
  invOrb_spec := invOrb_spec_of_p6 id (fun k => (p6OfNat k).inv.lehmer) (fun _ => rfl)
  orbSize _ := 1
  orbSize_spec c := by
    have hset : Finset.univ.filter (fun k : Fin 720 => id k.1 = c.1) = {c} := by
      ext k; simp [Fin.ext_iff]
    rw [hset]; simp

private def onesList (n : ℕ) : List (Fin n × ℤ) :=
  (List.finRange n).map fun i => (i, 1)

private def e24 : Fin 2 ⊕ Fin 4 ≃ Fin 6 where
  toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun j => ⟨2 + j.1, by omega⟩)
  invFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
  left_inv s := by
    cases s with
    | inl i =>
      dsimp only [Sum.elim_inl]
      rw [dif_pos i.2]
    | inr j =>
      dsimp only [Sum.elim_inr]
      have hge : ¬ 2 + j.1 < 2 := by omega
      rw [dif_neg hge]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv i := by
    dsimp only
    split_ifs with h
    · rfl
    · apply Fin.ext; dsimp; omega

private def lift24Perm (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  e24.symm.trans ((Equiv.sumCongr p.1 p.2).trans e24)

private lemma e24_inl : ∀ i : Fin 2, e24 (Sum.inl i) = ![0, 1] i := by decide
private lemma e24_inr : ∀ j : Fin 4, e24 (Sum.inr j) = ![2, 3, 4, 5] j := by decide

private def lieb24Terms : List (Cert6Term ℕ ℤ) :=
  [⟨1, .B42_1, 0, onesList 48⟩, ⟨3, .B42_2, 0, onesList 24⟩]

private def lieb24Target (k : Fin 720) : ℤ :=
  let p := p6OfNat k.1
  if p.p0 < 2 && p.p1 < 2 then 0 else 6

set_option maxHeartbeats 2000000 in
private lemma lieb24_bt_eq :
    evalCert6Int (d := 10) orbitBot6.orb orbitBot6.invOrb lieb24Terms =
      BT.ofFn 10 (fun k => if h : k < 720 then lieb24Target ⟨k, h⟩ else 0) := by
  decide

private lemma lieb24_check :
    ∀ k : Fin 720, (evalCert6Int (d := 10) orbitBot6.orb orbitBot6.invOrb lieb24Terms).get k.1 =
      lieb24Target k := by
  intro k
  rw [lieb24_bt_eq, BT.get_ofFn 10 _ k.1 (by omega)]
  simp [k.2]

/-- **Lieb `(2, 4)` Block Permanent Inequality on `Fin 6`:**
`per(A_{0,1}) * per(A_{2,3,4,5}) ≤ per(A)` for every `6 × 6` Hermitian PSD matrix `A`. -/
theorem defs6_lieb_block_2_4 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent).re ≤ A.permanent.re := by
  have hcert : 0 ≤ (∑ k : Fin 720, (lieb24Target k : ℂ) * permProd A (perm6OfFin k)).re :=
    cert6_int_nonneg orbitBot6 lieb24Terms lieb24Target (fun c => (lieb24Target c : ℂ))
      (fun c => by simp [orbitBot6]) lieb24_check hA
  have hsum :
      ∑ k : Fin 720, (lieb24Target k : ℂ) * permProd A (perm6OfFin k) =
        (6 : ℂ) * (A.permanent -
          (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent) := by
    have hblk :
        ∑ k ∈ Finset.univ.filter (fun k : Fin 720 => (p6OfNat k.1).p0 < 2 ∧ (p6OfNat k.1).p1 < 2),
          permProd A (perm6OfFin k) =
        (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent := by
      rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.sum_mul_sum,
        ← Fintype.sum_prod_type']
      refine (Finset.sum_bij (fun p _ => finOfPerm6 (lift24Perm p)) ?_ ?_ ?_ ?_).symm
      · intro p _
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hget : ∀ i : Fin 6, (p6OfNat (finOfPerm6 (lift24Perm p)).1).get i.1 = (lift24Perm p i).1 := fun i => by
          change (perm6OfFin (finOfPerm6 (lift24Perm p)) i).1 = _; rw [perm6OfFin_finOfPerm6]
        change (p6OfNat _).get (0 : Fin 6).1 < 2 ∧ (p6OfNat _).get (1 : Fin 6).1 < 2
        rw [hget 0, hget 1]
        have h0 : lift24Perm p 0 = e24 (Sum.inl (p.1 0)) := by
          change e24 (Equiv.sumCongr p.1 p.2 (e24.symm (e24 (Sum.inl 0)))) = _; simp
        have h1 : lift24Perm p 1 = e24 (Sum.inl (p.1 1)) := by
          change e24 (Equiv.sumCongr p.1 p.2 (e24.symm (e24 (Sum.inl 1)))) = _; simp
        rw [h0, h1]; exact ⟨(p.1 0).2, (p.1 1).2⟩
      · intro p₁ _ p₂ _ h
        have hperm : lift24Perm p₁ = lift24Perm p₂ := by
          have := congr_arg perm6OfFin h; simpa only [perm6OfFin_finOfPerm6] using this
        have hsc : Equiv.sumCongr p₁.1 p₁.2 = Equiv.sumCongr p₂.1 p₂.2 := by
          apply Equiv.ext; intro s
          have hs := congr_arg (fun σ : Equiv.Perm (Fin 6) => σ (e24 s)) hperm
          simp only [lift24Perm, Equiv.trans_apply, e24.symm_apply_apply] at hs
          exact e24.injective hs
        apply Prod.ext
        · apply Equiv.ext; intro i
          exact Sum.inl.inj (congr_arg (fun f => f (Sum.inl i)) hsc)
        · apply Equiv.ext; intro j
          exact Sum.inr.inj (congr_arg (fun f => f (Sum.inr j)) hsc)
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        let σ := perm6OfFin k
        have hpres : ∀ i : Fin 6, i.1 < 2 → (σ i).1 < 2 := by
          intro i hi
          have hget : (σ i).1 = (p6OfNat k.1).get i.1 := rfl
          rw [hget]
          have : i.1 = 0 ∨ i.1 = 1 := by omega
          rcases this with h0 | h1
          · rw [h0]; exact hlt.1
          · rw [h1]; exact hlt.2
        have hiff := perm_preserves_lt_iff σ hpres
        have hiff_inv := perm_inv_preserves_lt_iff σ hpres
        let p1 : Equiv.Perm (Fin 2) :=
          { toFun := fun i => ⟨(σ ⟨i.1, by omega⟩).1, hpres ⟨i.1, by omega⟩ i.2⟩
            invFun := fun i => ⟨(σ.symm ⟨i.1, by omega⟩).1, (hiff_inv ⟨i.1, by omega⟩).mpr i.2⟩
            left_inv := fun i => by apply Fin.ext; dsimp; exact congr_arg Fin.val (Equiv.symm_apply_apply σ _)
            right_inv := fun i => by apply Fin.ext; dsimp; exact congr_arg Fin.val (Equiv.apply_symm_apply σ _) }
        let p2 : Equiv.Perm (Fin 4) :=
          { toFun := fun j => ⟨(σ ⟨2 + j.1, by omega⟩).1 - 2, by omega⟩
            invFun := fun j => ⟨(σ.symm ⟨2 + j.1, by omega⟩).1 - 2, by omega⟩
            left_inv := fun j => by
              apply Fin.ext; dsimp only [Fin.val_mk]
              have hge : ¬ (σ ⟨2 + j.1, by omega⟩).1 < 2 := fun hc => by
                have := (hiff ⟨2 + j.1, by omega⟩).mp hc; dsimp at this; omega
              have hfin : (⟨2 + ((σ ⟨2 + j.1, by omega⟩).1 - 2), by omega⟩ : Fin 6) =
                  σ ⟨2 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin, Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun j => by
              apply Fin.ext; dsimp only [Fin.val_mk]
              have hge : ¬ (σ.symm ⟨2 + j.1, by omega⟩).1 < 2 := fun hc => by
                have := (hiff_inv ⟨2 + j.1, by omega⟩).mp hc; dsimp at this; omega
              have hfin : (⟨2 + ((σ.symm ⟨2 + j.1, by omega⟩).1 - 2), by omega⟩ : Fin 6) =
                  σ.symm ⟨2 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin, Equiv.apply_symm_apply]; dsimp; omega }
        refine ⟨(p1, p2), Finset.mem_univ _, ?_⟩
        apply perm6Equiv.injective
        change perm6OfFin (finOfPerm6 (lift24Perm (p1, p2))) = σ
        rw [perm6OfFin_finOfPerm6]
        apply Equiv.ext; intro x
        obtain ⟨s, rfl⟩ := e24.surjective x
        simp only [lift24Perm, Equiv.trans_apply, e24.symm_apply_apply]
        cases s with
        | inl i => apply Fin.ext; rfl
        | inr j =>
          have hge : ¬ (σ ⟨2 + j.1, by omega⟩).1 < 2 := fun hc => by
            have := (hiff ⟨2 + j.1, by omega⟩).mp hc; dsimp at this; omega
          apply Fin.ext; dsimp [e24, p2]; omega
      · intro p _
        rw [perm6OfFin_finOfPerm6]
        unfold permProd
        rw [← Fintype.prod_equiv e24 _ _ (fun _ => rfl), Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp only [lift24Perm, Equiv.trans_apply, e24.symm_apply_apply, Equiv.sumCongr_apply,
            Sum.map_inl]
          simp only [e24_inl, Matrix.submatrix_apply]
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [lift24Perm, Equiv.trans_apply, e24.symm_apply_apply, Equiv.sumCongr_apply,
            Sum.map_inr]
          simp only [e24_inr, Matrix.submatrix_apply]
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm6Equiv _ _ (fun _ => rfl), ← hblk]
    conv_rhs =>
      arg 2; arg 1
      change ∑ k : Fin 720, permProd A (perm6OfFin k)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin 720 => (p6OfNat k.1).p0 < 2 ∧ (p6OfNat k.1).p1 < 2)]
    rw [add_sub_cancel_left, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold lieb24Target; dsimp only
    by_cases h : (p6OfNat k.1).p0 < 2 ∧ (p6OfNat k.1).p1 < 2
    · have hb : ((decide ((p6OfNat k.1).p0 < 2) && decide ((p6OfNat k.1).p1 < 2)) = true) := by
        simp [h.1, h.2]
      rw [if_pos hb, if_neg (not_not.mpr h)]
      simp
    · have hb : ¬((decide ((p6OfNat k.1).p0 < 2) && decide ((p6OfNat k.1).p1 < 2)) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact h hc
      rw [if_neg hb, if_pos h]
      simp
  rw [hsum] at hcert
  have hre : ((6 : ℂ) * (A.permanent -
      (A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent)).re =
      6 * (A.permanent.re -
        ((A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).permanent).re) := by
    have : (6 : ℂ) = ((6 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul, Complex.sub_re]
  rw [hre] at hcert
  linarith

/-- **Lieb `(2, 2, 2)` Block Permanent Inequality on `Fin 6`:**
`per(A_{0,1}) * per(A_{2,3}) * per(A_{4,5}) ≤ per(A)` for every `6 × 6` PSD matrix `A`. -/
theorem defs6_lieb_block_2_2_2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3] ![2, 3]).permanent *
      (A.submatrix ![4, 5] ![4, 5]).permanent).re ≤ A.permanent.re := by
  have h24 := defs6_lieb_block_2_4 hA
  let A4 : Matrix (Fin 4) (Fin 4) ℂ := A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]
  have hA4 : A4.PosSemidef := hA.submatrix ![2, 3, 4, 5]
  have h22 := lieb_block_2_2 hA4
  have hsub1 : A4.submatrix ![0, 1] ![0, 1] = A.submatrix ![2, 3] ![2, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub2 : A4.submatrix ![2, 3] ![2, 3] = A.submatrix ![4, 5] ![4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub1, hsub2] at h22
  have h01_nn : 0 ≤ (A.submatrix ![0, 1] ![0, 1]).permanent.re :=
    order2_permanent_re_nonneg (hA.submatrix ![0, 1])
  have h01_im : (A.submatrix ![0, 1] ![0, 1]).permanent.im = 0 :=
    permanent_im_eq_zero (hA.submatrix ![0, 1]).isHermitian
  have hA4_im : A4.permanent.im = 0 := permanent_im_eq_zero hA4.isHermitian
  have hre1 : ((A.submatrix ![0, 1] ![0, 1]).permanent *
      (A.submatrix ![2, 3] ![2, 3]).permanent *
      (A.submatrix ![4, 5] ![4, 5]).permanent).re =
      (A.submatrix ![0, 1] ![0, 1]).permanent.re *
      ((A.submatrix ![2, 3] ![2, 3]).permanent * (A.submatrix ![4, 5] ![4, 5]).permanent).re := by
    rw [mul_assoc, Complex.mul_re, h01_im]; simp
  have hre2 : ((A.submatrix ![0, 1] ![0, 1]).permanent * A4.permanent).re =
      (A.submatrix ![0, 1] ![0, 1]).permanent.re * A4.permanent.re := by
    rw [Complex.mul_re, h01_im, hA4_im]; simp
  rw [hre1]; rw [hre2] at h24
  exact le_trans (mul_le_mul_of_nonneg_left h22 h01_nn) h24

private def e33 : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun j => ⟨3 + j.1, by omega⟩)
  invFun i := if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 3, by omega⟩
  left_inv s := by
    cases s with
    | inl i => dsimp only [Sum.elim_inl]; rw [dif_pos i.2]
    | inr j =>
      dsimp only [Sum.elim_inr]
      have hge : ¬ 3 + j.1 < 3 := by omega
      rw [dif_neg hge]; congr 1; apply Fin.ext; dsimp; omega
  right_inv i := by
    dsimp only; split_ifs with h
    · rfl
    · apply Fin.ext; dsimp; omega

private def lift33Perm (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) :=
  e33.symm.trans ((Equiv.sumCongr p.1 p.2).trans e33)

private lemma e33_inl : ∀ i : Fin 3, e33 (Sum.inl i) = ![0, 1, 2] i := by decide
private lemma e33_inr : ∀ j : Fin 3, e33 (Sum.inr j) = ![3, 4, 5] j := by decide

private lemma sum_filter_diag33 (B : Matrix (Fin 6) (Fin 6) ℂ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin 720 =>
      (p6OfNat k.1).p0 < 3 ∧ (p6OfNat k.1).p1 < 3 ∧ (p6OfNat k.1).p2 < 3),
      permProd B (perm6OfFin k) =
    (B.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
    (B.submatrix ![3, 4, 5] ![3, 4, 5]).permanent := by
  rw [permanent_eq_sum_permProd, permanent_eq_sum_permProd, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine (Finset.sum_bij (fun p _ => finOfPerm6 (lift33Perm p)) ?_ ?_ ?_ ?_).symm
  · intro p _
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hget : ∀ i : Fin 6, (p6OfNat (finOfPerm6 (lift33Perm p)).1).get i.1 = (lift33Perm p i).1 := fun i => by
      change (perm6OfFin (finOfPerm6 (lift33Perm p)) i).1 = _; rw [perm6OfFin_finOfPerm6]
    change (p6OfNat _).get (0 : Fin 6).1 < 3 ∧ (p6OfNat _).get (1 : Fin 6).1 < 3 ∧
      (p6OfNat _).get (2 : Fin 6).1 < 3
    rw [hget 0, hget 1, hget 2]
    have h0 : lift33Perm p 0 = e33 (Sum.inl (p.1 0)) := by
      change e33 (Equiv.sumCongr p.1 p.2 (e33.symm (e33 (Sum.inl 0)))) = _; simp
    have h1 : lift33Perm p 1 = e33 (Sum.inl (p.1 1)) := by
      change e33 (Equiv.sumCongr p.1 p.2 (e33.symm (e33 (Sum.inl 1)))) = _; simp
    have h2 : lift33Perm p 2 = e33 (Sum.inl (p.1 2)) := by
      change e33 (Equiv.sumCongr p.1 p.2 (e33.symm (e33 (Sum.inl 2)))) = _; simp
    rw [h0, h1, h2]; exact ⟨(p.1 0).2, (p.1 1).2, (p.1 2).2⟩
  · intro p₁ _ p₂ _ h
    have hperm : lift33Perm p₁ = lift33Perm p₂ := by
      have := congr_arg perm6OfFin h; simpa only [perm6OfFin_finOfPerm6] using this
    have hsc : Equiv.sumCongr p₁.1 p₁.2 = Equiv.sumCongr p₂.1 p₂.2 := by
      apply Equiv.ext; intro s
      have hs := congr_arg (fun σ : Equiv.Perm (Fin 6) => σ (e33 s)) hperm
      simp only [lift33Perm, Equiv.trans_apply, e33.symm_apply_apply] at hs
      exact e33.injective hs
    apply Prod.ext
    · apply Equiv.ext; intro i; exact Sum.inl.inj (congr_arg (fun f => f (Sum.inl i)) hsc)
    · apply Equiv.ext; intro j; exact Sum.inr.inj (congr_arg (fun f => f (Sum.inr j)) hsc)
  · intro k hk
    have hlt := (Finset.mem_filter.mp hk).2
    let σ := perm6OfFin k
    have hpres : ∀ i : Fin 6, i.1 < 3 → (σ i).1 < 3 := by
      intro i hi
      have hget : (σ i).1 = (p6OfNat k.1).get i.1 := rfl
      rw [hget]
      have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases this with h0 | h1 | h2
      · rw [h0]; exact hlt.1
      · rw [h1]; exact hlt.2.1
      · rw [h2]; exact hlt.2.2
    have hiff := perm_preserves_lt_iff σ hpres
    have hiff_inv := perm_inv_preserves_lt_iff σ hpres
    let p1 : Equiv.Perm (Fin 3) :=
      { toFun := fun i => ⟨(σ ⟨i.1, by omega⟩).1, hpres ⟨i.1, by omega⟩ i.2⟩
        invFun := fun i => ⟨(σ.symm ⟨i.1, by omega⟩).1, (hiff_inv ⟨i.1, by omega⟩).mpr i.2⟩
        left_inv := fun i => by apply Fin.ext; dsimp; exact congr_arg Fin.val (Equiv.symm_apply_apply σ _)
        right_inv := fun i => by apply Fin.ext; dsimp; exact congr_arg Fin.val (Equiv.apply_symm_apply σ _) }
    let p2 : Equiv.Perm (Fin 3) :=
      { toFun := fun j => ⟨(σ ⟨3 + j.1, by omega⟩).1 - 3, by omega⟩
        invFun := fun j => ⟨(σ.symm ⟨3 + j.1, by omega⟩).1 - 3, by omega⟩
        left_inv := fun j => by
          apply Fin.ext; dsimp only [Fin.val_mk]
          have hge : ¬ (σ ⟨3 + j.1, by omega⟩).1 < 3 := fun hc => by
            have := (hiff ⟨3 + j.1, by omega⟩).mp hc; dsimp at this; omega
          have hfin : (⟨3 + ((σ ⟨3 + j.1, by omega⟩).1 - 3), by omega⟩ : Fin 6) =
              σ ⟨3 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin, Equiv.symm_apply_apply]; dsimp; omega
        right_inv := fun j => by
          apply Fin.ext; dsimp only [Fin.val_mk]
          have hge : ¬ (σ.symm ⟨3 + j.1, by omega⟩).1 < 3 := fun hc => by
            have := (hiff_inv ⟨3 + j.1, by omega⟩).mp hc; dsimp at this; omega
          have hfin : (⟨3 + ((σ.symm ⟨3 + j.1, by omega⟩).1 - 3), by omega⟩ : Fin 6) =
              σ.symm ⟨3 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin, Equiv.apply_symm_apply]; dsimp; omega }
    refine ⟨(p1, p2), Finset.mem_univ _, ?_⟩
    apply perm6Equiv.injective
    change perm6OfFin (finOfPerm6 (lift33Perm (p1, p2))) = σ
    rw [perm6OfFin_finOfPerm6]
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := e33.surjective x
    simp only [lift33Perm, Equiv.trans_apply, e33.symm_apply_apply]
    cases s with
    | inl i => apply Fin.ext; rfl
    | inr j =>
      have hge : ¬ (σ ⟨3 + j.1, by omega⟩).1 < 3 := fun hc => by
        have := (hiff ⟨3 + j.1, by omega⟩).mp hc; dsimp at this; omega
      apply Fin.ext; dsimp [e33, p2]; omega
  · intro p _
    rw [perm6OfFin_finOfPerm6]
    unfold permProd
    rw [← Fintype.prod_equiv e33 _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [lift33Perm, Equiv.trans_apply, e33.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl]
      simp only [e33_inl, Matrix.submatrix_apply]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [lift33Perm, Equiv.trans_apply, e33.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr]
      simp only [e33_inr, Matrix.submatrix_apply]

private def lieb33Terms : List (Cert6Term ℕ ℤ) :=
  [⟨1, .B33_1, 0, onesList 36⟩, ⟨4, .B33_2, 0, onesList 18⟩]

private def lieb33Target (k : Fin 720) : ℤ :=
  let p := p6OfNat k.1
  if (p.p0 < 3 && p.p1 < 3 && p.p2 < 3) || (3 ≤ p.p0 && 3 ≤ p.p1 && 3 ≤ p.p2) then 0 else 4

set_option maxHeartbeats 2000000 in
private lemma lieb33_bt_eq :
    evalCert6Int (d := 10) orbitBot6.orb orbitBot6.invOrb lieb33Terms =
      BT.ofFn 10 (fun k => if h : k < 720 then lieb33Target ⟨k, h⟩ else 0) := by
  decide

private lemma lieb33_check :
    ∀ k : Fin 720, (evalCert6Int (d := 10) orbitBot6.orb orbitBot6.invOrb lieb33Terms).get k.1 =
      lieb33Target k := by
  intro k
  rw [lieb33_bt_eq, BT.get_ofFn 10 _ k.1 (by omega)]
  simp [k.2]

/-- **Lieb `(3, 3)` Plus Off-Diagonal Inequality on `Fin 6` (also proves `#53 ch0`):**
`per(A_{012}) * per(A_{345}) + |per(A_{012, 345})|² ≤ per(A)` for every `6 × 6` PSD matrix `A`. -/
theorem lieb_block_3_3_plus_offdiag {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
      (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent +
      (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
      (A.submatrix ![3, 4, 5] ![0, 1, 2]).permanent).re ≤ A.permanent.re := by
  have hcert : 0 ≤ (∑ k : Fin 720, (lieb33Target k : ℂ) * permProd A (perm6OfFin k)).re :=
    cert6_int_nonneg orbitBot6 lieb33Terms lieb33Target (fun c => (lieb33Target c : ℂ))
      (fun c => by simp [orbitBot6]) lieb33_check hA
  let isDiag : Fin 720 → Prop := fun k =>
    (p6OfNat k.1).p0 < 3 ∧ (p6OfNat k.1).p1 < 3 ∧ (p6OfNat k.1).p2 < 3
  let isOff : Fin 720 → Prop := fun k =>
    3 ≤ (p6OfNat k.1).p0 ∧ 3 ≤ (p6OfNat k.1).p1 ∧ 3 ≤ (p6OfNat k.1).p2
  have hdisj : Disjoint (Finset.univ.filter isDiag) (Finset.univ.filter isOff) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1
    omega
  have hdiag :
      ∑ k ∈ Finset.univ.filter isDiag, permProd A (perm6OfFin k) =
        (A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
        (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent :=
    sum_filter_diag33 A
  have hoff :
      ∑ k ∈ Finset.univ.filter isOff, permProd A (perm6OfFin k) =
        (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
        (A.submatrix ![3, 4, 5] ![0, 1, 2]).permanent := by
    let sw := wbSwap 3 3 le_rfl le_rfl
    have hsw_val : ∀ i : Fin 6, (sw i).1 = if i.1 < 3 then i.1 + 3 else i.1 - 3 := by
      intro i; fin_cases i <;> decide
    have hbij :
        ∑ k ∈ Finset.univ.filter isOff, permProd A (perm6OfFin k) =
        ∑ k ∈ Finset.univ.filter isDiag, permProd A (sw * perm6OfFin k) := by
      refine (Finset.sum_bij (fun k _ => finOfPerm6 (sw * perm6OfFin k)) ?_ ?_ ?_ ?_).symm
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hget : ∀ i : Fin 6, (p6OfNat (finOfPerm6 (sw * perm6OfFin k)).1).get i.1 =
            (sw (perm6OfFin k i)).1 := fun i => by
          change (perm6OfFin (finOfPerm6 (sw * perm6OfFin k)) i).1 = _
          rw [perm6OfFin_finOfPerm6]; rfl
        change 3 ≤ (p6OfNat _).get (0 : Fin 6).1 ∧ 3 ≤ (p6OfNat _).get (1 : Fin 6).1 ∧
          3 ≤ (p6OfNat _).get (2 : Fin 6).1
        rw [hget 0, hget 1, hget 2, hsw_val, hsw_val, hsw_val]
        have a : (perm6OfFin k 0).1 < 3 := hlt.1
        have b : (perm6OfFin k 1).1 < 3 := hlt.2.1
        have c : (perm6OfFin k 2).1 < 3 := hlt.2.2
        simp [a, b, c]
      · intro a _ b _ hab
        have h1 := congr_arg perm6OfFin hab
        rw [perm6OfFin_finOfPerm6, perm6OfFin_finOfPerm6] at h1
        exact perm6Equiv.injective (mul_left_cancel h1)
      · intro k hk
        have hge := (Finset.mem_filter.mp hk).2
        refine ⟨finOfPerm6 (sw * perm6OfFin k), ?_, ?_⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hget : ∀ i : Fin 6, (p6OfNat (finOfPerm6 (sw * perm6OfFin k)).1).get i.1 =
              (sw (perm6OfFin k i)).1 := fun i => by
            change (perm6OfFin (finOfPerm6 (sw * perm6OfFin k)) i).1 = _
            rw [perm6OfFin_finOfPerm6]; rfl
          change (p6OfNat _).get (0 : Fin 6).1 < 3 ∧ (p6OfNat _).get (1 : Fin 6).1 < 3 ∧
            (p6OfNat _).get (2 : Fin 6).1 < 3
          rw [hget 0, hget 1, hget 2, hsw_val, hsw_val, hsw_val]
          have a : ¬ (perm6OfFin k 0).1 < 3 := by have := hge.1; change ¬ (p6OfNat k.1).p0 < 3; omega
          have b : ¬ (perm6OfFin k 1).1 < 3 := by have := hge.2.1; change ¬ (p6OfNat k.1).p1 < 3; omega
          have c : ¬ (perm6OfFin k 2).1 < 3 := by have := hge.2.2; change ¬ (p6OfNat k.1).p2 < 3; omega
          simp only [a, b, c, ↓reduceIte]
          exact ⟨by omega, by omega, by omega⟩
        · rw [perm6OfFin_finOfPerm6, ← mul_assoc]
          have hsw2 : sw * sw = 1 := by
            apply Equiv.ext; intro i; fin_cases i <;> decide
          rw [hsw2, one_mul, finOfPerm6_perm6OfFin]
      · intro k _
        rw [perm6OfFin_finOfPerm6]
    rw [hbij]
    have hperm_sw : ∀ k : Fin 720, permProd A (sw * perm6OfFin k) =
        permProd (A.submatrix id sw) (perm6OfFin k) := fun k => rfl
    simp_rw [hperm_sw]
    rw [sum_filter_diag33 (A.submatrix id sw)]
    have hsub1 : (A.submatrix id sw).submatrix ![0, 1, 2] ![0, 1, 2] =
        A.submatrix ![0, 1, 2] ![3, 4, 5] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hsub2 : (A.submatrix id sw).submatrix ![3, 4, 5] ![3, 4, 5] =
        A.submatrix ![3, 4, 5] ![0, 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub1, hsub2]
  have hsum :
      ∑ k : Fin 720, (lieb33Target k : ℂ) * permProd A (perm6OfFin k) =
        (4 : ℂ) * (A.permanent -
          ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
            (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent +
           (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
            (A.submatrix ![3, 4, 5] ![0, 1, 2]).permanent)) := by
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm6Equiv _ _ (fun _ => rfl),
      ← hdiag, ← hoff, ← Finset.sum_union hdisj]
    have hunion : Finset.univ.filter isDiag ∪ Finset.univ.filter isOff =
        Finset.univ.filter (fun k : Fin 720 => isDiag k ∨ isOff k) := by
      ext k; simp
    rw [hunion]
    conv_rhs =>
      arg 2; arg 1
      change ∑ k : Fin 720, permProd A (perm6OfFin k)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 720 => isDiag k ∨ isOff k)]
    rw [add_sub_cancel_left, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold lieb33Target; dsimp only
    by_cases h : isDiag k ∨ isOff k
    · have hb : (((decide ((p6OfNat k.1).p0 < 3) && decide ((p6OfNat k.1).p1 < 3) &&
          decide ((p6OfNat k.1).p2 < 3)) ||
          (decide (3 ≤ (p6OfNat k.1).p0) && decide (3 ≤ (p6OfNat k.1).p1) &&
          decide (3 ≤ (p6OfNat k.1).p2))) = true) := by
        rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
      rw [if_pos hb, if_neg (not_not.mpr h)]
      simp
    · have hb : ¬(((decide ((p6OfNat k.1).p0 < 3) && decide ((p6OfNat k.1).p1 < 3) &&
          decide ((p6OfNat k.1).p2 < 3)) ||
          (decide (3 ≤ (p6OfNat k.1).p0) && decide (3 ≤ (p6OfNat k.1).p1) &&
          decide (3 ≤ (p6OfNat k.1).p2))) = true) := by
        intro hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
        · exact h (Or.inl ⟨a, b, c⟩)
        · exact h (Or.inr ⟨a, b, c⟩)
      rw [if_neg hb, if_pos h]
      simp
  rw [hsum] at hcert
  have hre : ((4 : ℂ) * (A.permanent -
      ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
        (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent +
       (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
        (A.submatrix ![3, 4, 5] ![0, 1, 2]).permanent))).re =
      4 * (A.permanent.re -
        ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
          (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent +
         (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
          (A.submatrix ![3, 4, 5] ![0, 1, 2]).permanent).re) := by
    have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul, Complex.sub_re]
  rw [hre] at hcert
  linarith

/-- **Lieb `(3, 3)` Block Permanent Inequality on `Fin 6`:**
`per(A_{012}) * per(A_{345}) ≤ per(A)` for every `6 × 6` Hermitian PSD matrix `A`. -/
theorem defs6_lieb_block_3_3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    ((A.submatrix ![0, 1, 2] ![0, 1, 2]).permanent *
      (A.submatrix ![3, 4, 5] ![3, 4, 5]).permanent).re ≤ A.permanent.re := by
  have h := lieb_block_3_3_plus_offdiag hA
  have hconj : (A.submatrix ![3, 4, 5] ![0, 1, 2]).permanent =
      star (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent := by
    have hct : A.submatrix ![3, 4, 5] ![0, 1, 2] = (A.submatrix ![0, 1, 2] ![3, 4, 5])ᴴ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply]
      exact (hA.isHermitian.apply _ _).symm
    rw [hct, ← Matrix.permanent_transpose, permanent_eq_sum_permProd, permanent_eq_sum_permProd,
      star_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold permProd
    rw [star_prod]
    rfl
  rw [hconj, Complex.add_re] at h
  have hnn : 0 ≤ ((A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent *
      star (A.submatrix ![0, 1, 2] ![3, 4, 5]).permanent).re := by
    rw [mul_comm]; exact re_star_mul_self_nonneg _
  linarith

/-! ## 7. All 16 Canonical Transitive Subgroups, 5 Hadamard+Lieb Identities & 3 Reductions -/

/-- The 16 canonical transitive subgroup conjugacy class representatives of `S_6` matching
`certificates_order6_inside.json` verbatim. -/
def canonC41 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 208, perm6OfFin 341}
def canonC42 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 197}
def canonC43 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 67, perm6OfFin 148}
def canonC44 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 67, perm6OfFin 136}
def canonC45 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 81, perm6OfFin 136}
def canonC46 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 7, perm6OfFin 347}
def canonC47 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 9, perm6OfFin 316}
def canonC48 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 2, perm6OfFin 186}
def canonC49 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 7, perm6OfFin 160}
def canonC50 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 7, perm6OfFin 161}
def canonC51 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 7, perm6OfFin 320}
def canonC52 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 7, perm6OfFin 148}
def canonC53 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 1, perm6OfFin 160}
def canonC54 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 10, perm6OfFin 148}
def canonC55 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {perm6OfFin 3, perm6OfFin 151}
def canonC56 : Subgroup (Equiv.Perm (Fin 6)) := ⊤

/-- Universal wreath-product compound expansion: for any block bijection `e : Fin m × Fin k ≃ Fin 6`,
outer subgroup `H_out ≤ S_m`, inner subgroup `H_in ≤ S_k`, and weights `w_out, w_in`, expanding the
compound sum over `(op, ip)` produces a sum over wreath permutations `(op, ip) ↦ e (op I, ip I r)`. -/
def wreathPerm {m k : ℕ} (e : Fin m × Fin k ≃ Fin 6)
    (op : Equiv.Perm (Fin m)) (ip : Fin m → Equiv.Perm (Fin k)) : Equiv.Perm (Fin 6) :=
  e.symm.trans
    ({ toFun := fun p => (op p.1, ip p.1 p.2)
       invFun := fun p => (op⁻¹ p.1, (ip (op⁻¹ p.1))⁻¹ p.2)
       left_inv := fun ⟨I, r⟩ => by simp
       right_inv := fun ⟨I, r⟩ => by simp } : Equiv.Perm (Fin m × Fin k))
    |>.trans e

lemma wreathPerm_apply {m k : ℕ} (e : Fin m × Fin k ≃ Fin 6)
    (op : Equiv.Perm (Fin m)) (ip : Fin m → Equiv.Perm (Fin k)) (I : Fin m) (r : Fin k) :
    wreathPerm e op ip (e (I, r)) = e (op I, ip I r) := by
  simp [wreathPerm]

lemma wreathPerm_injective {m k : ℕ} (hk : 0 < k) (e : Fin m × Fin k ≃ Fin 6) :
    Function.Injective (fun p : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin k)) =>
      wreathPerm e p.1 p.2) := by
  intro ⟨op1, ip1⟩ ⟨op2, ip2⟩ h
  have happly : ∀ I r, (op1 I, ip1 I r) = (op2 I, ip2 I r) := by
    intro I r
    have := congr_arg (fun σ : Equiv.Perm (Fin 6) => σ (e (I, r))) h
    simp only [wreathPerm_apply] at this
    exact e.injective this
  have hop : op1 = op2 := by
    apply Equiv.ext; intro I
    exact congr_arg Prod.fst (happly I ⟨0, hk⟩)
  have hip : ip1 = ip2 := by
    funext I; apply Equiv.ext; intro r
    exact congr_arg Prod.snd (happly I r)
  exact Prod.ext hop hip

open scoped Classical in
lemma wreathPerm_compound_sum {m k : ℕ} (e : Fin m × Fin k ≃ Fin 6)
    (H_out : Subgroup (Equiv.Perm (Fin m))) (H_in : Subgroup (Equiv.Perm (Fin k)))
    (w_out : H_out → ℂ) (w_in : H_in → ℂ) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    ∑ op : H_out, w_out op *
        ∏ I : Fin m, (∑ ip : H_in, w_in ip * ∏ r : Fin k, A (e (I, r)) (e (op.1 I, ip.1 r))) =
    ∑ p : H_out × (Fin m → H_in),
        (w_out p.1 * ∏ I : Fin m, w_in (p.2 I)) *
          permProd A (wreathPerm e p.1.1 (fun I => (p.2 I).1)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun op _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  unfold permProd
  rw [← Fintype.prod_equiv e (fun p => A (e p) (wreathPerm e op.1 (fun I => (ip I).1) (e p)))
    (fun x => A x (wreathPerm e op.1 (fun I => (ip I).1) x)) (fun _ => rfl), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => ?_
  rw [wreathPerm_apply]

/-! ### Exact Block Bijections & Character Definitions for `#51`, `#53`, `#45`, `#48` -/

/-- Block bijection `e51 : Fin 3 × Fin 2 ≃ Fin 6` for `#51` (`[[0,1], [2,4], [3,5]]`). -/
def b51 (I : Fin 3) (r : Fin 2) : Fin 6 :=
  match I.1, r.1 with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 4
  | _, 0 => 3 | _, _ => 5

def e51 : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun p := b51 p.1 p.2
  invFun
    | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, 0)
    | ⟨3, _⟩ => (2, 0) | ⟨4, _⟩ => (1, 1) | ⟨_, _⟩ => (2, 1)
  left_inv := by decide
  right_inv := by decide

/-- Block bijection `e53 : Fin 2 × Fin 3 ≃ Fin 6` for `#53` & `#45` (`[[0,2,3], [1,4,5]]`). -/
def b53 (I : Fin 2) (r : Fin 3) : Fin 6 :=
  match I.1, r.1 with
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 3
  | _, 0 => 1 | _, 1 => 4 | _, _ => 5

def e53 : Fin 2 × Fin 3 ≃ Fin 6 where
  toFun p := b53 p.1 p.2
  invFun
    | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (1, 0) | ⟨2, _⟩ => (0, 1)
    | ⟨3, _⟩ => (0, 2) | ⟨4, _⟩ => (1, 1) | ⟨_, _⟩ => (1, 2)
  left_inv := by decide
  right_inv := by decide

/-- Block bijection `e48 : Fin 3 × Fin 2 ≃ Fin 6` for `#48` (`[[0,2], [1,5], [3,4]]`). -/
def b48 (I : Fin 3) (r : Fin 2) : Fin 6 :=
  match I.1, r.1 with
  | 0, 0 => 0 | 0, _ => 2
  | 1, 0 => 1 | 1, _ => 5
  | _, 0 => 3 | _, _ => 4

def e48 : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun p := b48 p.1 p.2
  invFun
    | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (1, 0) | ⟨2, _⟩ => (0, 1)
    | ⟨3, _⟩ => (2, 0) | ⟨4, _⟩ => (2, 1) | ⟨_, _⟩ => (1, 1)
  left_inv := by decide
  right_inv := by decide

/-- Cyclic 3-cycle character `c3OmegaHom : alternatingGroup (Fin 3) →* ℂ` (`(0 1 2) ↦ ω`). -/
noncomputable def c3OmegaHom : alternatingGroup (Fin 3) →* ℂ where
  toFun σ := omega3 ^ (σ.1 0).1
  map_one' := by simp
  map_mul' a b := by
    have hpow3 : ∀ n : ℕ, omega3 ^ n = omega3 ^ (n % 3) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
    have hmod : ∀ σ τ : Equiv.Perm (Fin 3),
        Equiv.Perm.sign σ = 1 → Equiv.Perm.sign τ = 1 →
        ((σ * τ) 0).1 = ((σ 0).1 + (τ 0).1) % 3 := by decide
    have ha : Equiv.Perm.sign a.1 = 1 := a.2
    have hb : Equiv.Perm.sign b.1 = 1 := b.2
    change omega3 ^ ((a.1 * b.1) 0).1 = omega3 ^ (a.1 0).1 * omega3 ^ (b.1 0).1
    rw [hmod a.1 b.1 ha hb, ← hpow3, pow_add]

lemma c3OmegaHom_star (σ : alternatingGroup (Fin 3)) :
    star (c3OmegaHom σ) = c3OmegaHom σ⁻¹ := by
  have hinv : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
      (τ⁻¹ 0).1 = (3 - (τ 0).1) % 3 := by decide
  have h := hinv σ.1 σ.2
  change star (omega3 ^ (σ.1 0).1) = omega3 ^ (σ.1⁻¹ 0).1
  rw [h, star_pow, omega3_star_eq_sq]
  have hlt : (σ.1 0).1 < 3 := (σ.1 0).2
  interval_cases (σ.1 0).1
  · simp
  · simp
  · calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [omega3_cube, one_mul]
      _ = omega3 ^ 1 := by simp

/-- Permutation `g_51_48 = (0, 2, 1, 3, 5, 4)` conjugating `e51` blocks to `e48` blocks. -/
def g_51_48 : Equiv.Perm (Fin 6) := perm6OfFin 25

lemma g_51_48_e51 : ∀ p : Fin 3 × Fin 2, g_51_48 (e51 p) = e48 p := by decide

private lemma perm_fin2_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide

private lemma perm_fin3_cases : ∀ σ : Equiv.Perm (Fin 3),
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
    σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
    σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

/-- Helper: any `σ ∈ S_6` preserving block partition `e : Fin m × Fin k ≃ Fin 6` factors uniquely as
`wreathPerm e op ip`. -/
private lemma wreath_mem_of_pres {m k : ℕ} (hk : 0 < k) (e : Fin m × Fin k ≃ Fin 6)
    (σ : Equiv.Perm (Fin 6))
    (hpres : ∀ I : Fin m, ∀ r : Fin k, (e.symm (σ (e (I, r)))).1 = (e.symm (σ (e (I, ⟨0, hk⟩)))).1) :
    ∃ (op : Equiv.Perm (Fin m)) (ip : Fin m → Equiv.Perm (Fin k)),
      σ = wreathPerm e op ip := by
  let f : Fin m → Fin m := fun I => (e.symm (σ (e (I, ⟨0, hk⟩)))).1
  have hf_inj : Function.Injective f := by
    intro I₁ I₂ h
    -- If `f I₁ = f I₂`, then `σ` maps the `2k` elements of blocks `I₁` and `I₂` into one block of size `k`!
    by_contra hne
    let blk : Finset (Fin 6) := Finset.univ.image fun r : Fin k => e (f I₁, r)
    let src : Finset (Fin 6) :=
      (Finset.univ.image fun r : Fin k => e (I₁, r)) ∪
      (Finset.univ.image fun r : Fin k => e (I₂, r))
    have hsub : src.image σ ⊆ blk := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_image]
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
        refine ⟨(e.symm (σ (e (I₁, r)))).2, Finset.mem_univ _, ?_⟩
        have hfst : (e.symm (σ (e (I₁, r)))).1 = f I₁ := hpres I₁ r
        rw [← hfst, Prod.mk.eta, e.apply_symm_apply]
      · rcases Finset.mem_image.mp h2 with ⟨r, _, rfl⟩
        refine ⟨(e.symm (σ (e (I₂, r)))).2, Finset.mem_univ _, ?_⟩
        have hfst : (e.symm (σ (e (I₂, r)))).1 = f I₁ := (hpres I₂ r).trans h.symm
        rw [← hfst, Prod.mk.eta, e.apply_symm_apply]
    have hdisj : Disjoint (Finset.univ.image fun r : Fin k => e (I₁, r))
        (Finset.univ.image fun r : Fin k => e (I₂, r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨r2, _, h12⟩
      exact hne (congr_arg Prod.fst (e.injective h12)).symm
    have hcard_le : src.card ≤ blk.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ σ.injective] at this
    have hc1 : (Finset.univ.image fun r : Fin k => e (I₁, r)).card = k := by
      rw [Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.snd (e.injective hab))]
      simp
    have hc2 : (Finset.univ.image fun r : Fin k => e (I₂, r)).card = k := by
      rw [Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.snd (e.injective hab))]
      simp
    have hcb : blk.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.snd (e.injective hab))]
      simp
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, hcb] at hcard_le
    omega
  let op : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hip_inj : ∀ I : Fin m, Function.Injective (fun r : Fin k => (e.symm (σ (e (I, r)))).2) := by
    intro I r₁ r₂ h
    have hfst : (e.symm (σ (e (I, r₁)))).1 = (e.symm (σ (e (I, r₂)))).1 :=
      (hpres I r₁).trans (hpres I r₂).symm
    have hp : e.symm (σ (e (I, r₁))) = e.symm (σ (e (I, r₂))) := Prod.ext hfst h
    exact congr_arg Prod.snd (e.injective (σ.injective (e.symm.injective hp)))
  let ip : Fin m → Equiv.Perm (Fin k) := fun I =>
    Equiv.ofBijective (fun r => (e.symm (σ (e (I, r)))).2) (Finite.injective_iff_bijective.mp (hip_inj I))
  refine ⟨op, ip, ?_⟩
  apply Equiv.ext; intro x
  obtain ⟨⟨I, r⟩, rfl⟩ := e.surjective x
  rw [wreathPerm_apply]
  have h1 : (op I, ip I r) = e.symm (σ (e (I, r))) := by
    apply Prod.ext
    · exact (hpres I r).symm
    · rfl
  rw [h1, e.apply_symm_apply]

/-! ### Exact Bijections for `canonC51`, `canonC53`, `canonC45`, `canonC48` -/

private lemma canonC51_pres (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ canonC51) :
    ∀ I : Fin 3, ∀ r : Fin 2, (e51.symm (σ (e51 (I, r)))).1 = (e51.symm (σ (e51 (I, 0)))).1 := by
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {τ | ∀ I : Fin 3, ∀ r : Fin 2,
        (e51.symm (τ (e51 (I, r)))).1 = (e51.symm (τ (e51 (I, 0)))).1}
      one_mem' := by intro I r; simp
      mul_mem' := by
        intro a b ha hb I r
        have hb0 := hb I r
        have hpair : e51.symm (b (e51 (I, r))) = ((e51.symm (b (e51 (I, 0)))).1, (e51.symm (b (e51 (I, r)))).2) :=
          Prod.ext hb0 rfl
        have hb_eq : b (e51 (I, r)) = e51 ((e51.symm (b (e51 (I, 0)))).1, (e51.symm (b (e51 (I, r)))).2) := by
          rw [← hpair, e51.apply_symm_apply]
        have hb0_eq : b (e51 (I, 0)) = e51 ((e51.symm (b (e51 (I, 0)))).1, (e51.symm (b (e51 (I, 0)))).2) := by
          rw [Prod.mk.eta, e51.apply_symm_apply]
        change (e51.symm (a (b (e51 (I, r))))).1 = (e51.symm (a (b (e51 (I, 0))))).1
        conv_lhs => rw [hb_eq]
        conv_rhs => rw [hb0_eq]
        exact (ha _ _).trans (ha _ _).symm
      inv_mem' := by
        intro a ha I r
        obtain ⟨op, ip, rfl⟩ := wreath_mem_of_pres (by decide) e51 a ha
        have hinv : (wreathPerm e51 op ip)⁻¹ (e51 (I, r)) = e51 (op⁻¹ I, (ip (op⁻¹ I))⁻¹ r) := by
          simp [wreathPerm, Equiv.Perm.inv_def]
        have hinv0 : (wreathPerm e51 op ip)⁻¹ (e51 (I, 0)) = e51 (op⁻¹ I, (ip (op⁻¹ I))⁻¹ 0) := by
          simp [wreathPerm, Equiv.Perm.inv_def]
        rw [hinv, hinv0, e51.symm_apply_apply, e51.symm_apply_apply] }
  have hle : canonC51 ≤ S := by
    rw [canonC51, Subgroup.closure_le]
    intro τ hτ
    rcases hτ with rfl | rfl
    · change ∀ I : Fin 3, ∀ r : Fin 2,
        (e51.symm (perm6OfFin 7 (e51 (I, r)))).1 = (e51.symm (perm6OfFin 7 (e51 (I, 0)))).1
      decide
    · change ∀ I : Fin 3, ∀ r : Fin 2,
        (e51.symm (perm6OfFin 320 (e51 (I, r)))).1 = (e51.symm (perm6OfFin 320 (e51 (I, 0)))).1
      decide
  exact hle hσ

private lemma wreath_e51_mem_canonC51 (op : Equiv.Perm (Fin 3)) (ip : Fin 3 → Equiv.Perm (Fin 2)) :
    wreathPerm e51 op ip ∈ canonC51 := by
  let g1 := perm6OfFin 7
  let g2 := perm6OfFin 320
  have hg1 : g1 ∈ canonC51 := Subgroup.subset_closure (by simp [g1])
  have hg2 : g2 ∈ canonC51 := Subgroup.subset_closure (by simp [g2])
  have hflip0 : wreathPerm e51 1 ![Equiv.swap 0 1, 1, 1] ∈ canonC51 := by
    have hw : wreathPerm e51 1 ![Equiv.swap 0 1, 1, 1] = g1 * g2 * g1 * g2⁻¹ * g1 * g2 := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ hg1 hg2) hg1) (Subgroup.inv_mem _ hg2)) hg1) hg2
  have hflip1 : wreathPerm e51 1 ![1, Equiv.swap 0 1, 1] ∈ canonC51 := by
    have hw : wreathPerm e51 1 ![1, Equiv.swap 0 1, 1] = g1 * g2 * g1 * g2⁻¹ * g1 * g2⁻¹ := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ hg1 hg2) hg1) (Subgroup.inv_mem _ hg2)) hg1) (Subgroup.inv_mem _ hg2)
  have hflip2 : wreathPerm e51 1 ![1, 1, Equiv.swap 0 1] ∈ canonC51 := by
    have hw : wreathPerm e51 1 ![1, 1, Equiv.swap 0 1] = g1 * g2 * g1 * g2 * g1 * g2⁻¹ := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ hg1 hg2) hg1) hg2) hg1) (Subgroup.inv_mem _ hg2)
  have hsw01 : wreathPerm e51 (Equiv.swap 0 1) (fun _ => 1) ∈ canonC51 := by
    have hw : wreathPerm e51 (Equiv.swap 0 1) (fun _ => 1) = g1 * g2⁻¹ * g1 * g2 * g1 := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      hg1 (Subgroup.inv_mem _ hg2)) hg1) hg2) hg1
  have hsw12 : wreathPerm e51 (Equiv.swap 1 2) (fun _ => 1) ∈ canonC51 := by
    have hw : wreathPerm e51 (Equiv.swap 1 2) (fun _ => 1) = g1 := by decide
    rw [hw]; exact hg1
  have hmul : ∀ (o1 o2 : Equiv.Perm (Fin 3)) (i1 i2 : Fin 3 → Equiv.Perm (Fin 2)),
      wreathPerm e51 o1 i1 * wreathPerm e51 o2 i2 =
        wreathPerm e51 (o1 * o2) (fun I => i1 (o2 I) * i2 I) := by
    intro o1 o2 i1 i2; apply Equiv.ext; intro x
    obtain ⟨⟨I, r⟩, rfl⟩ := e51.surjective x
    simp [wreathPerm_apply]
  have hop_mem : ∀ o : Equiv.Perm (Fin 3), wreathPerm e51 o (fun _ => 1) ∈ canonC51 := by
    intro o
    rcases perm_fin3_cases o with rfl | rfl | rfl | rfl | rfl | rfl
    · have : wreathPerm e51 1 (fun _ => 1) = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hsw01
    · exact hsw12
    · have : wreathPerm e51 (Equiv.swap 0 1 * Equiv.swap 1 2) (fun _ => 1) =
          wreathPerm e51 (Equiv.swap 0 1) (fun _ => 1) * wreathPerm e51 (Equiv.swap 1 2) (fun _ => 1) := by
        rw [hmul]; simp
      rw [this]; exact Subgroup.mul_mem _ hsw01 hsw12
    · have : wreathPerm e51 (Equiv.swap 1 2 * Equiv.swap 0 1) (fun _ => 1) =
          wreathPerm e51 (Equiv.swap 1 2) (fun _ => 1) * wreathPerm e51 (Equiv.swap 0 1) (fun _ => 1) := by
        rw [hmul]; simp
      rw [this]; exact Subgroup.mul_mem _ hsw12 hsw01
    · have : wreathPerm e51 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) (fun _ => 1) =
          wreathPerm e51 (Equiv.swap 0 1) (fun _ => 1) * wreathPerm e51 (Equiv.swap 1 2) (fun _ => 1) *
          wreathPerm e51 (Equiv.swap 0 1) (fun _ => 1) := by
        rw [hmul, hmul]; simp
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hsw01 hsw12) hsw01
  have hip_mem : ∀ j : Fin 3 → Equiv.Perm (Fin 2), wreathPerm e51 1 j ∈ canonC51 := by
    intro j
    have h0 := perm_fin2_cases (j 0)
    have h1 := perm_fin2_cases (j 1)
    have h2 := perm_fin2_cases (j 2)
    have hfact : wreathPerm e51 1 j =
        wreathPerm e51 1 ![j 0, 1, 1] * wreathPerm e51 1 ![1, j 1, 1] *
        wreathPerm e51 1 ![1, 1, j 2] := by
      rw [hmul, hmul, one_mul, one_mul]; congr 1; funext I; fin_cases I <;> simp
    rw [hfact]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · rcases h0 with h | h <;> rw [h]
      · have : wreathPerm e51 1 ![1, 1, 1] = 1 := by decide
        rw [this]; exact Subgroup.one_mem _
      · exact hflip0
    · rcases h1 with h | h <;> rw [h]
      · have : wreathPerm e51 1 ![1, 1, 1] = 1 := by decide
        rw [this]; exact Subgroup.one_mem _
      · exact hflip1
    · rcases h2 with h | h <;> rw [h]
      · have : wreathPerm e51 1 ![1, 1, 1] = 1 := by decide
        rw [this]; exact Subgroup.one_mem _
      · exact hflip2
  have hsplit : wreathPerm e51 op ip = wreathPerm e51 op (fun _ => 1) * wreathPerm e51 1 ip := by
    rw [hmul]; simp
  rw [hsplit]
  exact Subgroup.mul_mem _ (hop_mem op) (hip_mem ip)

/-- Exact equivalence `S_3 × (Fin 3 → S_2) ≃ canonC51`. -/
noncomputable def equivC51 :
    (Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2))) ≃ canonC51 :=
  Equiv.ofBijective
    (fun p => ⟨wreathPerm e51 p.1 p.2, wreath_e51_mem_canonC51 p.1 p.2⟩)
    ⟨fun a b h => wreathPerm_injective (by decide) e51 (congr_arg Subtype.val h),
     fun σ => by
       obtain ⟨op, ip, hσ⟩ := wreath_mem_of_pres (by decide) e51 σ.1 (canonC51_pres σ.1 σ.2)
       exact ⟨(op, ip), Subtype.ext hσ.symm⟩⟩

private lemma equivC51_coe (p : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2))) :
    (equivC51 p).1 = wreathPerm e51 p.1 p.2 := rfl

/-- Exact linear characters of `canonC51`: `ch1 = osgn`, `ch2 = isgn`, `ch3 = osgn * isgn`. -/
noncomputable def chi_C51_ch1 (σ : canonC51) : ℂ := ((equivC51.symm σ).1.sign : ℂ)
noncomputable def chi_C51_ch2 (σ : canonC51) : ℂ := ∏ I : Fin 3, (((equivC51.symm σ).2 I).sign : ℂ)
noncomputable def chi_C51_ch3 (σ : canonC51) : ℂ := chi_C51_ch1 σ * chi_C51_ch2 σ

private lemma equivC51_symm_one : equivC51.symm 1 = (1, fun _ => 1) := by
  apply equivC51.injective
  rw [equivC51.apply_symm_apply]
  apply Subtype.ext
  change (1 : Equiv.Perm (Fin 6)) = wreathPerm e51 1 (fun _ => 1)
  decide

open scoped Classical in
/-- **Hadamard+Lieb Identity #1 (`#51 ch1`: `C_2 ≀ S_3`, `det(B_per) ≤ per(A)`):** -/
theorem hadamard_C51_ch1_dominance {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 chi_C51_ch1 A).re ≤ A.permanent.re := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun I J =>
    ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), (1 : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (J, g.1 r))
  have hB_psd : B.PosSemidef := blockCompound_posSemidef (fun I r => e51 (I, r)) ⊤ 1 (fun _ => by simp) hA
  have hB_det : d_chi_H canonC51 chi_C51_ch1 A = B.det := by
    unfold d_chi_H
    have hc1 : chi_C51_ch1 1 = 1 := by simp [chi_C51_ch1, equivC51_symm_one]
    rw [hc1, inv_one, one_mul, ← Matrix.det_transpose, Matrix.det_apply]
    have hsum_top : ∀ I J : Fin 3,
        Bᵀ J I = ∑ ip : Equiv.Perm (Fin 2), (1 : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (J, ip r)) := by
      intro I J
      dsimp only [B, Matrix.transpose_apply, Matrix.of_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ (fun _ => rfl)
    have hdet_rw :
        ∑ op : Equiv.Perm (Fin 3), Equiv.Perm.sign op • ∏ I : Fin 3, Bᵀ (op I) I =
        ∑ op : Equiv.Perm (Fin 3), (op.sign : ℂ) *
          ∏ I : Fin 3, ∑ ip : Equiv.Perm (Fin 2), (1 : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (op I, ip r)) :=
      Finset.sum_congr rfl fun op _ => by
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
        exact Finset.prod_congr rfl fun I _ => hsum_top I (op I)
    rw [hdet_rw]
    have htop1 :
        ∑ op : Equiv.Perm (Fin 3), (op.sign : ℂ) *
            ∏ I : Fin 3, (∑ ip : Equiv.Perm (Fin 2), (1 : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (op I, ip r))) =
        ∑ p : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2)),
            ((p.1.sign : ℂ) * ∏ _I : Fin 3, (1 : ℂ)) * permProd A (wreathPerm e51 p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e51 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [htop1, ← Fintype.sum_equiv equivC51 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C51_ch1, equivC51_coe]
  rw [hB_det]
  have hhad := psd_fin3_det_le_prod_diag hB_psd
  -- Transport `A` by `π` mapping `![0,1,2,3,4,5] ↦ ![0,1,2,4,3,5]` (`perm6OfFin 2 = swap 3 4`)
  let π : Equiv.Perm (Fin 6) := perm6OfFin 2
  have hB0 : B 0 0 = ((A.submatrix π π).submatrix ![0, 1] ![0, 1]).permanent := by
    rw [permanent_eq_sum_permProd]
    dsimp only [B, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 2, e51 (0, r) = π (![0, 1] r) := by decide
    simp only [one_mul, permProd, Matrix.submatrix_apply, heq]; rfl
  have hB1 : B 1 1 = ((A.submatrix π π).submatrix ![2, 3] ![2, 3]).permanent := by
    rw [permanent_eq_sum_permProd]
    dsimp only [B, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 2, e51 (1, r) = π (![2, 3] r) := by decide
    simp only [one_mul, permProd, Matrix.submatrix_apply, heq]; rfl
  have hB2 : B 2 2 = ((A.submatrix π π).submatrix ![4, 5] ![4, 5]).permanent := by
    rw [permanent_eq_sum_permProd]
    dsimp only [B, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 2, e51 (2, r) = π (![4, 5] r) := by decide
    simp only [one_mul, permProd, Matrix.submatrix_apply, heq]; rfl
  rw [hB0, hB1, hB2] at hhad
  have h222 := defs6_lieb_block_2_2_2 (hA.submatrix π)
  rw [permanent_submatrix_perm A π] at h222
  exact le_trans hhad h222

open scoped Classical in
/-- **Hadamard+Lieb Identity #2 (`#51 ch3`: `C_2 ≀ S_3`, `det(B_det) ≤ per(A)`):** -/
theorem hadamard_C51_ch3_dominance {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC51 chi_C51_ch3 A).re ≤ A.permanent.re := by
  let sgn2 : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℂ :=
    { toFun := fun g => (g.1.sign : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun I J =>
    ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), sgn2 g * ∏ r : Fin 2, A (e51 (I, r)) (e51 (J, g.1 r))
  have hB_psd : B.PosSemidef := blockCompound_posSemidef (fun I r => e51 (I, r)) ⊤ sgn2
    (fun g => by simp [sgn2]) hA
  have hB_det : d_chi_H canonC51 chi_C51_ch3 A = B.det := by
    unfold d_chi_H
    have hc1 : chi_C51_ch3 1 = 1 := by simp [chi_C51_ch3, chi_C51_ch1, chi_C51_ch2, equivC51_symm_one]
    rw [hc1, inv_one, one_mul, ← Matrix.det_transpose, Matrix.det_apply]
    have hsum_top : ∀ I J : Fin 3,
        Bᵀ J I = ∑ ip : Equiv.Perm (Fin 2), (ip.sign : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (J, ip r)) := by
      intro I J
      dsimp only [B, Matrix.transpose_apply, Matrix.of_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ (fun _ => rfl)
    have hdet_rw :
        ∑ op : Equiv.Perm (Fin 3), Equiv.Perm.sign op • ∏ I : Fin 3, Bᵀ (op I) I =
        ∑ op : Equiv.Perm (Fin 3), (op.sign : ℂ) *
          ∏ I : Fin 3, ∑ ip : Equiv.Perm (Fin 2), (ip.sign : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (op I, ip r)) :=
      Finset.sum_congr rfl fun op _ => by
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
        exact Finset.prod_congr rfl fun I _ => hsum_top I (op I)
    rw [hdet_rw]
    have htop1 :
        ∑ op : Equiv.Perm (Fin 3), (op.sign : ℂ) *
            ∏ I : Fin 3, (∑ ip : Equiv.Perm (Fin 2), (ip.sign : ℂ) * ∏ r : Fin 2, A (e51 (I, r)) (e51 (op I, ip r))) =
        ∑ p : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2)),
            ((p.1.sign : ℂ) * ∏ I : Fin 3, ((p.2 I).sign : ℂ)) * permProd A (wreathPerm e51 p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e51 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [htop1, ← Fintype.sum_equiv equivC51 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C51_ch3, chi_C51_ch1, chi_C51_ch2, equivC51_coe]
  rw [hB_det]
  have hhad := psd_fin3_det_le_prod_diag hB_psd
  let π : Equiv.Perm (Fin 6) := perm6OfFin 2
  let M0 := (A.submatrix π π).submatrix ![0, 1] ![0, 1]
  let M1 := (A.submatrix π π).submatrix ![2, 3] ![2, 3]
  let M2 := (A.submatrix π π).submatrix ![4, 5] ![4, 5]
  have hM0 : M0.PosSemidef := (hA.submatrix π).submatrix ![0, 1]
  have hM1 : M1.PosSemidef := (hA.submatrix π).submatrix ![2, 3]
  have hM2 : M2.PosSemidef := (hA.submatrix π).submatrix ![4, 5]
  have hB0 : B 0 0 = M0.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    dsimp only [B, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 2, e51 (0, r) = π (![0, 1] r) := by decide
    simp only [sgn2, MonoidHom.coe_mk, OneHom.coe_mk, Units.smul_def, zsmul_eq_mul,
      M0, Matrix.transpose_apply, Matrix.submatrix_apply, heq]; rfl
  have hB1 : B 1 1 = M1.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    dsimp only [B, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 2, e51 (1, r) = π (![2, 3] r) := by decide
    simp only [sgn2, MonoidHom.coe_mk, OneHom.coe_mk, Units.smul_def, zsmul_eq_mul,
      M1, Matrix.transpose_apply, Matrix.submatrix_apply, heq]; rfl
  have hB2 : B 2 2 = M2.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    dsimp only [B, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 2, e51 (2, r) = π (![4, 5] r) := by decide
    simp only [sgn2, MonoidHom.coe_mk, OneHom.coe_mk, Units.smul_def, zsmul_eq_mul,
      M2, Matrix.transpose_apply, Matrix.submatrix_apply, heq]; rfl
  rw [hB0, hB1, hB2] at hhad
  have d0 := order2_det_nonneg_and_le_perm hM0
  have d1 := order2_det_nonneg_and_le_perm hM1
  have d2 := order2_det_nonneg_and_le_perm hM2
  have p0_im := permanent_im_eq_zero hM0.isHermitian
  have p1_im := permanent_im_eq_zero hM1.isHermitian
  have p2_im := permanent_im_eq_zero hM2.isHermitian
  have hre_det : (M0.det * M1.det * M2.det).re = M0.det.re * M1.det.re * M2.det.re := by
    simp [Complex.mul_re, d0.2.2, d1.2.2, d2.2.2]
  have hre_per : (M0.permanent * M1.permanent * M2.permanent).re =
      M0.permanent.re * M1.permanent.re * M2.permanent.re := by
    simp [Complex.mul_re, p0_im, p1_im, p2_im]
  have hle_prod : (M0.det * M1.det * M2.det).re ≤ (M0.permanent * M1.permanent * M2.permanent).re := by
    rw [hre_det, hre_per]
    have h01 : M0.det.re * M1.det.re ≤ M0.permanent.re * M1.permanent.re :=
      mul_le_mul d0.2.1 d1.2.1 d1.1 (le_trans d0.1 d0.2.1)
    exact mul_le_mul h01 d2.2.1 d2.1 (mul_nonneg (le_trans d0.1 d0.2.1) (le_trans d1.1 d1.2.1))
  have h222 := defs6_lieb_block_2_2_2 (hA.submatrix π)
  rw [permanent_submatrix_perm A π] at h222
  exact le_trans hhad (le_trans hle_prod h222)

/-! ### Exact Bijections & Hadamard+Lieb Identities for `#53` (`S_3 ≀ C_2`) and `#45` (`C_3 ≀ C_2`) -/

private lemma canonC53_pres (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ canonC53) :
    ∀ I : Fin 2, ∀ r : Fin 3, (e53.symm (σ (e53 (I, r)))).1 = (e53.symm (σ (e53 (I, 0)))).1 := by
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {τ | ∀ I : Fin 2, ∀ r : Fin 3,
        (e53.symm (τ (e53 (I, r)))).1 = (e53.symm (τ (e53 (I, 0)))).1}
      one_mem' := by intro I r; simp
      mul_mem' := by
        intro a b ha hb I r
        have hb0 := hb I r
        have hpair : e53.symm (b (e53 (I, r))) = ((e53.symm (b (e53 (I, 0)))).1, (e53.symm (b (e53 (I, r)))).2) :=
          Prod.ext hb0 rfl
        have hb_eq : b (e53 (I, r)) = e53 ((e53.symm (b (e53 (I, 0)))).1, (e53.symm (b (e53 (I, r)))).2) := by
          rw [← hpair, e53.apply_symm_apply]
        have hb0_eq : b (e53 (I, 0)) = e53 ((e53.symm (b (e53 (I, 0)))).1, (e53.symm (b (e53 (I, 0)))).2) := by
          rw [Prod.mk.eta, e53.apply_symm_apply]
        change (e53.symm (a (b (e53 (I, r))))).1 = (e53.symm (a (b (e53 (I, 0))))).1
        conv_lhs => rw [hb_eq]
        conv_rhs => rw [hb0_eq]
        exact (ha _ _).trans (ha _ _).symm
      inv_mem' := by
        intro a ha I r
        obtain ⟨op, ip, rfl⟩ := wreath_mem_of_pres (by decide) e53 a ha
        have hinv : (wreathPerm e53 op ip)⁻¹ (e53 (I, r)) = e53 (op⁻¹ I, (ip (op⁻¹ I))⁻¹ r) := by
          simp [wreathPerm, Equiv.Perm.inv_def]
        have hinv0 : (wreathPerm e53 op ip)⁻¹ (e53 (I, 0)) = e53 (op⁻¹ I, (ip (op⁻¹ I))⁻¹ 0) := by
          simp [wreathPerm, Equiv.Perm.inv_def]
        rw [hinv, hinv0, e53.symm_apply_apply, e53.symm_apply_apply] }
  have hle : canonC53 ≤ S := by
    rw [canonC53, Subgroup.closure_le]
    intro τ hτ
    rcases hτ with rfl | rfl
    · change ∀ I : Fin 2, ∀ r : Fin 3,
        (e53.symm (perm6OfFin 1 (e53 (I, r)))).1 = (e53.symm (perm6OfFin 1 (e53 (I, 0)))).1
      decide
    · change ∀ I : Fin 2, ∀ r : Fin 3,
        (e53.symm (perm6OfFin 160 (e53 (I, r)))).1 = (e53.symm (perm6OfFin 160 (e53 (I, 0)))).1
      decide
  exact hle hσ

private lemma wreath_e53_mem_canonC53 (op : Equiv.Perm (Fin 2)) (ip : Fin 2 → Equiv.Perm (Fin 3)) :
    wreathPerm e53 op ip ∈ canonC53 := by
  let g1 := perm6OfFin 1
  let g2 := perm6OfFin 160
  have hg1 : g1 ∈ canonC53 := Subgroup.subset_closure (by simp [g1])
  have hg2 : g2 ∈ canonC53 := Subgroup.subset_closure (by simp [g2])
  have hg22 : g2 * g2 ∈ canonC53 := Subgroup.mul_mem _ hg2 hg2
  have hs0a : wreathPerm e53 1 ![Equiv.swap 0 1, 1] ∈ canonC53 := by
    have hw : wreathPerm e53 1 ![Equiv.swap 0 1, 1] = g1 * (g2 * g2) * g1 * (g2 * g2) * g1 * (g2 * g2) := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ hg1 hg22) hg1) hg22) hg1) hg22
  have hs0b : wreathPerm e53 1 ![Equiv.swap 1 2, 1] ∈ canonC53 := by
    have hw : wreathPerm e53 1 ![Equiv.swap 1 2, 1] = g2⁻¹ * g1 * g2 := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg2) hg1) hg2
  have hs1a : wreathPerm e53 1 ![1, Equiv.swap 0 1] ∈ canonC53 := by
    have hw : wreathPerm e53 1 ![1, Equiv.swap 0 1] = g1 * (g2 * g2) * g1 * (g2 * g2) * g1 := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      hg1 hg22) hg1) hg22) hg1
  have hs1b : wreathPerm e53 1 ![1, Equiv.swap 1 2] ∈ canonC53 := by
    have hw : wreathPerm e53 1 ![1, Equiv.swap 1 2] = g1 := by decide
    rw [hw]; exact hg1
  have hsw : wreathPerm e53 (Equiv.swap 0 1) (fun _ => 1) ∈ canonC53 := by
    have hw : wreathPerm e53 (Equiv.swap 0 1) (fun _ => 1) =
        g1 * (g2 * g2) * g1 * (g2 * g2) * g1 * g2⁻¹ := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ hg1 hg22) hg1) hg22) hg1) (Subgroup.inv_mem _ hg2)
  have hmul : ∀ (o1 o2 : Equiv.Perm (Fin 2)) (i1 i2 : Fin 2 → Equiv.Perm (Fin 3)),
      wreathPerm e53 o1 i1 * wreathPerm e53 o2 i2 =
        wreathPerm e53 (o1 * o2) (fun I => i1 (o2 I) * i2 I) := by
    intro o1 o2 i1 i2; apply Equiv.ext; intro x
    obtain ⟨⟨I, r⟩, rfl⟩ := e53.surjective x
    simp [wreathPerm_apply]
  have hs3_mem : ∀ (f : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 6)),
      f 1 = 1 → (∀ x y, f (x * y) = f x * f y) →
      f (Equiv.swap 0 1) ∈ canonC53 → f (Equiv.swap 1 2) ∈ canonC53 →
      ∀ σ : Equiv.Perm (Fin 3), f σ ∈ canonC53 := by
    intro f h1 hfm ha hb σ
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h1]; exact Subgroup.one_mem _
    · exact ha
    · exact hb
    · rw [hfm]; exact Subgroup.mul_mem _ ha hb
    · rw [hfm]; exact Subgroup.mul_mem _ hb ha
    · rw [hfm, hfm]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) ha
  have hblk0 : wreathPerm e53 1 ![ip 0, 1] ∈ canonC53 :=
    hs3_mem (fun σ => wreathPerm e53 1 ![σ, 1]) (by decide)
      (fun x y => by rw [hmul]; congr 1; simp; funext I; fin_cases I <;> simp) hs0a hs0b (ip 0)
  have hblk1 : wreathPerm e53 1 ![1, ip 1] ∈ canonC53 :=
    hs3_mem (fun σ => wreathPerm e53 1 ![1, σ]) (by decide)
      (fun x y => by rw [hmul]; congr 1; simp; funext I; fin_cases I <;> simp) hs1a hs1b (ip 1)
  have hop_mem : wreathPerm e53 op (fun _ => 1) ∈ canonC53 := by
    rcases perm_fin2_cases op with rfl | rfl
    · have : wreathPerm e53 1 (fun _ => 1) = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hsw
  have hsplit : wreathPerm e53 op ip =
      wreathPerm e53 op (fun _ => 1) * (wreathPerm e53 1 ![ip 0, 1] * wreathPerm e53 1 ![1, ip 1]) := by
    rw [hmul, hmul, mul_one, mul_one]; congr 1; funext I; fin_cases I <;> simp
  rw [hsplit]
  exact Subgroup.mul_mem _ hop_mem (Subgroup.mul_mem _ hblk0 hblk1)

/-- Exact equivalence `S_2 × (Fin 2 → S_3) ≃ canonC53`. -/
noncomputable def equivC53 :
    (Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 3))) ≃ canonC53 :=
  Equiv.ofBijective
    (fun p => ⟨wreathPerm e53 p.1 p.2, wreath_e53_mem_canonC53 p.1 p.2⟩)
    ⟨fun a b h => wreathPerm_injective (by decide) e53 (congr_arg Subtype.val h),
     fun σ => by
       obtain ⟨op, ip, hσ⟩ := wreath_mem_of_pres (by decide) e53 σ.1 (canonC53_pres σ.1 σ.2)
       exact ⟨(op, ip), Subtype.ext hσ.symm⟩⟩

private lemma equivC53_coe (p : Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 3))) :
    (equivC53 p).1 = wreathPerm e53 p.1 p.2 := rfl

/-- Exact linear characters of `canonC53`: `ch1 = osgn`, `ch2 = isgn`, `ch3 = osgn * isgn`. -/
noncomputable def chi_C53_ch1 (σ : canonC53) : ℂ := ((equivC53.symm σ).1.sign : ℂ)
noncomputable def chi_C53_ch2 (σ : canonC53) : ℂ := ∏ I : Fin 2, (((equivC53.symm σ).2 I).sign : ℂ)
noncomputable def chi_C53_ch3 (σ : canonC53) : ℂ := chi_C53_ch1 σ * chi_C53_ch2 σ

private lemma equivC53_symm_one : equivC53.symm 1 = (1, fun _ => 1) := by
  apply equivC53.injective; rw [equivC53.apply_symm_apply]
  apply Subtype.ext; change (1 : Equiv.Perm (Fin 6)) = wreathPerm e53 1 (fun _ => 1); decide

open scoped Classical in
/-- **Hadamard+Lieb Identity #3 (`#53 ch1`: `S_3 ≀ C_2`, `det(M_per) ≤ per(A)`):** -/
theorem hadamard_C53_ch1_dominance {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 chi_C53_ch1 A).re ≤ A.permanent.re := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun I J =>
    ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), (1 : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (J, g.1 r))
  have hM_psd : M.PosSemidef := blockCompound_posSemidef (fun I r => e53 (I, r)) ⊤ 1 (fun _ => by simp) hA
  have hM_det : d_chi_H canonC53 chi_C53_ch1 A = M.det := by
    unfold d_chi_H
    have hc1 : chi_C53_ch1 1 = 1 := by simp [chi_C53_ch1, equivC53_symm_one]
    rw [hc1, inv_one, one_mul, ← Matrix.det_transpose, Matrix.det_apply]
    have hsum_top : ∀ I J : Fin 2,
        Mᵀ J I = ∑ ip : Equiv.Perm (Fin 3), (1 : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (J, ip r)) := by
      intro I J
      dsimp only [M, Matrix.transpose_apply, Matrix.of_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 3) => Subgroup.mem_top _)) _ _ (fun _ => rfl)
    have hdet_rw :
        ∑ op : Equiv.Perm (Fin 2), Equiv.Perm.sign op • ∏ I : Fin 2, Mᵀ (op I) I =
        ∑ op : Equiv.Perm (Fin 2), (op.sign : ℂ) *
          ∏ I : Fin 2, ∑ ip : Equiv.Perm (Fin 3), (1 : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (op I, ip r)) :=
      Finset.sum_congr rfl fun op _ => by
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
        exact Finset.prod_congr rfl fun I _ => hsum_top I (op I)
    rw [hdet_rw]
    have htop1 :
        ∑ op : Equiv.Perm (Fin 2), (op.sign : ℂ) *
            ∏ I : Fin 2, (∑ ip : Equiv.Perm (Fin 3), (1 : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (op I, ip r))) =
        ∑ p : Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 3)),
            ((p.1.sign : ℂ) * ∏ _I : Fin 2, (1 : ℂ)) * permProd A (wreathPerm e53 p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e53 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [htop1, ← Fintype.sum_equiv equivC53 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C53_ch1, equivC53_coe]
  rw [hM_det]
  have hhad := psd_fin2_det_le_prod_diag hM_psd
  -- Transport `A` by `π = perm6OfFin 30` (`![0, 2, 3, 1, 4, 5]`)
  let π : Equiv.Perm (Fin 6) := perm6OfFin 30
  have hM0 : M 0 0 = ((A.submatrix π π).submatrix ![0, 1, 2] ![0, 1, 2]).permanent := by
    rw [permanent_eq_sum_permProd]
    dsimp only [M, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 3) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 3, e53 (0, r) = π (![0, 1, 2] r) := by decide
    simp only [one_mul, permProd, Matrix.submatrix_apply, heq]; rfl
  have hM1 : M 1 1 = ((A.submatrix π π).submatrix ![3, 4, 5] ![3, 4, 5]).permanent := by
    rw [permanent_eq_sum_permProd]
    dsimp only [M, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 3) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 3, e53 (1, r) = π (![3, 4, 5] r) := by decide
    simp only [one_mul, permProd, Matrix.submatrix_apply, heq]; rfl
  rw [hM0, hM1] at hhad
  have h33 := defs6_lieb_block_3_3 (hA.submatrix π)
  rw [permanent_submatrix_perm A π] at h33
  exact le_trans hhad h33

open scoped Classical in
/-- **Hadamard+Lieb Identity #4 (`#53 ch3`: `S_3 ≀ C_2`, `det(M_det) ≤ per(A)`):** -/
theorem hadamard_C53_ch3_dominance {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC53 chi_C53_ch3 A).re ≤ A.permanent.re := by
  let sgn3 : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℂ :=
    { toFun := fun g => (g.1.sign : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun I J =>
    ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), sgn3 g * ∏ r : Fin 3, A (e53 (I, r)) (e53 (J, g.1 r))
  have hM_psd : M.PosSemidef := blockCompound_posSemidef (fun I r => e53 (I, r)) ⊤ sgn3
    (fun g => by simp [sgn3]) hA
  have hM_det : d_chi_H canonC53 chi_C53_ch3 A = M.det := by
    unfold d_chi_H
    have hc1 : chi_C53_ch3 1 = 1 := by simp [chi_C53_ch3, chi_C53_ch1, chi_C53_ch2, equivC53_symm_one]
    rw [hc1, inv_one, one_mul, ← Matrix.det_transpose, Matrix.det_apply]
    have hsum_top : ∀ I J : Fin 2,
        Mᵀ J I = ∑ ip : Equiv.Perm (Fin 3), (ip.sign : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (J, ip r)) := by
      intro I J
      dsimp only [M, Matrix.transpose_apply, Matrix.of_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 3) => Subgroup.mem_top _)) _ _ (fun _ => rfl)
    have hdet_rw :
        ∑ op : Equiv.Perm (Fin 2), Equiv.Perm.sign op • ∏ I : Fin 2, Mᵀ (op I) I =
        ∑ op : Equiv.Perm (Fin 2), (op.sign : ℂ) *
          ∏ I : Fin 2, ∑ ip : Equiv.Perm (Fin 3), (ip.sign : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (op I, ip r)) :=
      Finset.sum_congr rfl fun op _ => by
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
        exact Finset.prod_congr rfl fun I _ => hsum_top I (op I)
    rw [hdet_rw]
    have htop1 :
        ∑ op : Equiv.Perm (Fin 2), (op.sign : ℂ) *
            ∏ I : Fin 2, (∑ ip : Equiv.Perm (Fin 3), (ip.sign : ℂ) * ∏ r : Fin 3, A (e53 (I, r)) (e53 (op I, ip r))) =
        ∑ p : Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 3)),
            ((p.1.sign : ℂ) * ∏ I : Fin 2, ((p.2 I).sign : ℂ)) * permProd A (wreathPerm e53 p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e53 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [htop1, ← Fintype.sum_equiv equivC53 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C53_ch3, chi_C53_ch1, chi_C53_ch2, equivC53_coe]
  rw [hM_det]
  have hhad := psd_fin2_det_le_prod_diag hM_psd
  let π : Equiv.Perm (Fin 6) := perm6OfFin 30
  let M0 := (A.submatrix π π).submatrix ![0, 1, 2] ![0, 1, 2]
  let M1 := (A.submatrix π π).submatrix ![3, 4, 5] ![3, 4, 5]
  have hM0 : M0.PosSemidef := (hA.submatrix π).submatrix ![0, 1, 2]
  have hM1 : M1.PosSemidef := (hA.submatrix π).submatrix ![3, 4, 5]
  have hM0_eq : M 0 0 = M0.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    dsimp only [M, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 3) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 3, e53 (0, r) = π (![0, 1, 2] r) := by decide
    simp only [sgn3, MonoidHom.coe_mk, OneHom.coe_mk, Units.smul_def, zsmul_eq_mul,
      M0, Matrix.transpose_apply, Matrix.submatrix_apply, heq]; rfl
  have hM1_eq : M 1 1 = M1.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    dsimp only [M, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 3) => Subgroup.mem_top _)) _ _ fun g => ?_
    have heq : ∀ r : Fin 3, e53 (1, r) = π (![3, 4, 5] r) := by decide
    simp only [sgn3, MonoidHom.coe_mk, OneHom.coe_mk, Units.smul_def, zsmul_eq_mul,
      M1, Matrix.transpose_apply, Matrix.submatrix_apply, heq]; rfl
  rw [hM0_eq, hM1_eq] at hhad
  have h0_nn : 0 ≤ M0.det.re := (Complex.le_def.mp hM0.det_nonneg).1
  have h0_im : M0.det.im = 0 := (Complex.le_def.mp hM0.det_nonneg).2.symm
  have h1_nn : 0 ≤ M1.det.re := (Complex.le_def.mp hM1.det_nonneg).1
  have h1_im : M1.det.im = 0 := (Complex.le_def.mp hM1.det_nonneg).2.symm
  have h0_le : M0.det.re ≤ M0.permanent.re := order3_det_le_permanent hM0
  have h1_le : M1.det.re ≤ M1.permanent.re := order3_det_le_permanent hM1
  have hp0_im := permanent_im_eq_zero hM0.isHermitian
  have hp1_im := permanent_im_eq_zero hM1.isHermitian
  have hle_prod : (M0.det * M1.det).re ≤ (M0.permanent * M1.permanent).re := by
    simp only [Complex.mul_re, h0_im, h1_im, hp0_im, hp1_im, mul_zero, sub_zero]
    exact mul_le_mul h0_le h1_le h1_nn (le_trans h0_nn h0_le)
  have h33 := defs6_lieb_block_3_3 (hA.submatrix π)
  rw [permanent_submatrix_perm A π] at h33
  exact le_trans hhad (le_trans hle_prod h33)

/-! ### Exact Bijection & Hadamard+Lieb Identity #5 (`#45 ch3`: `C_3 ≀ C_2`, `det(M_omega) ≤ per(A)`) -/

private lemma canonC45_le_C53 : canonC45 ≤ canonC53 := by
  rw [canonC45, Subgroup.closure_le]
  intro σ hσ
  rcases hσ with rfl | rfl
  · have : perm6OfFin 81 = wreathPerm e53 1 ![1, Equiv.swap 0 1 * Equiv.swap 1 2] := by decide
    rw [this]; exact wreath_e53_mem_canonC53 _ _
  · have : perm6OfFin 136 = wreathPerm e53 (Equiv.swap 0 1) (fun _ => 1) := by decide
    rw [this]; exact wreath_e53_mem_canonC53 _ _

private lemma canonC45_inner_even (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ canonC45) :
    ∀ I : Fin 2, ((equivC53.symm ⟨σ, canonC45_le_C53 hσ⟩).2 I).sign = 1 := by
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {τ | ∃ (op : Equiv.Perm (Fin 2)) (ip : Fin 2 → alternatingGroup (Fin 3)),
        τ = wreathPerm e53 op (fun I => (ip I).1)}
      one_mem' := ⟨1, fun _ => 1, by decide⟩
      mul_mem' := by
        rintro _ _ ⟨o1, i1, rfl⟩ ⟨o2, i2, rfl⟩
        refine ⟨o1 * o2, fun I => i1 (o2 I) * i2 I, ?_⟩
        apply Equiv.ext; intro x; obtain ⟨⟨I, r⟩, rfl⟩ := e53.surjective x
        simp [wreathPerm_apply]
      inv_mem' := by
        rintro _ ⟨o, i, rfl⟩
        refine ⟨o⁻¹, fun I => (i (o⁻¹ I))⁻¹, ?_⟩
        apply Equiv.ext; intro x; obtain ⟨⟨I, r⟩, rfl⟩ := e53.surjective x
        simp [wreathPerm, Equiv.Perm.inv_def] }
  have hle : canonC45 ≤ S := by
    rw [canonC45, Subgroup.closure_le]
    intro τ hτ
    rcases hτ with rfl | rfl
    · refine ⟨1, ![1, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩], ?_⟩; decide
    · refine ⟨Equiv.swap 0 1, fun _ => 1, ?_⟩; decide
  obtain ⟨op, ip, hτ⟩ := hle hσ
  have heq : equivC53.symm ⟨σ, canonC45_le_C53 hσ⟩ = (op, fun I => (ip I).1) := by
    apply equivC53.injective; rw [equivC53.apply_symm_apply]
    exact Subtype.ext hτ
  intro I; rw [heq]; exact (ip I).2

private lemma wreath_e53_A3_mem_canonC45 (op : Equiv.Perm (Fin 2))
    (ip : Fin 2 → alternatingGroup (Fin 3)) :
    wreathPerm e53 op (fun I => (ip I).1) ∈ canonC45 := by
  let g1 := perm6OfFin 81
  let g2 := perm6OfFin 136
  have hg1 : g1 ∈ canonC45 := Subgroup.subset_closure (by simp [g1])
  have hg2 : g2 ∈ canonC45 := Subgroup.subset_closure (by simp [g2])
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc0 : wreathPerm e53 1 ![c3, 1] ∈ canonC45 := by
    have hw : wreathPerm e53 1 ![c3, 1] = g2 * g1 * g2 := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg2 hg1) hg2
  have hc1 : wreathPerm e53 1 ![1, c3] ∈ canonC45 := by
    have hw : wreathPerm e53 1 ![1, c3] = g1 := by decide
    rw [hw]; exact hg1
  have hsw : wreathPerm e53 (Equiv.swap 0 1) (fun _ => 1) ∈ canonC45 := by
    have hw : wreathPerm e53 (Equiv.swap 0 1) (fun _ => 1) = g2 := by decide
    rw [hw]; exact hg2
  have hmul : ∀ (o1 o2 : Equiv.Perm (Fin 2)) (i1 i2 : Fin 2 → Equiv.Perm (Fin 3)),
      wreathPerm e53 o1 i1 * wreathPerm e53 o2 i2 =
        wreathPerm e53 (o1 * o2) (fun I => i1 (o2 I) * i2 I) := by
    intro o1 o2 i1 i2; apply Equiv.ext; intro x
    obtain ⟨⟨I, r⟩, rfl⟩ := e53.surjective x; simp [wreathPerm_apply]
  have ha3_cases : ∀ τ : alternatingGroup (Fin 3), τ.1 = 1 ∨ τ.1 = c3 ∨ τ.1 = c3 * c3 := by
    intro τ; have h : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      σ = 1 ∨ σ = c3 ∨ σ = c3 * c3 := by decide
    exact h τ.1 τ.2
  have h0 : wreathPerm e53 1 ![(ip 0).1, 1] ∈ canonC45 := by
    rcases ha3_cases (ip 0) with h | h | h <;> rw [h]
    · have : wreathPerm e53 1 ![1, 1] = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hc0
    · have : wreathPerm e53 1 ![c3 * c3, 1] = wreathPerm e53 1 ![c3, 1] * wreathPerm e53 1 ![c3, 1] := by
        rw [hmul, one_mul]; congr 1; funext I; fin_cases I <;> simp
      rw [this]; exact Subgroup.mul_mem _ hc0 hc0
  have h1 : wreathPerm e53 1 ![1, (ip 1).1] ∈ canonC45 := by
    rcases ha3_cases (ip 1) with h | h | h <;> rw [h]
    · have : wreathPerm e53 1 ![1, 1] = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hc1
    · have : wreathPerm e53 1 ![1, c3 * c3] = wreathPerm e53 1 ![1, c3] * wreathPerm e53 1 ![1, c3] := by
        rw [hmul, one_mul]; congr 1; funext I; fin_cases I <;> simp
      rw [this]; exact Subgroup.mul_mem _ hc1 hc1
  have hop : wreathPerm e53 op (fun _ => 1) ∈ canonC45 := by
    rcases perm_fin2_cases op with rfl | rfl
    · have : wreathPerm e53 1 (fun _ => 1) = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hsw
  have hsplit : wreathPerm e53 op (fun I => (ip I).1) =
      wreathPerm e53 op (fun _ => 1) *
      (wreathPerm e53 1 ![(ip 0).1, 1] * wreathPerm e53 1 ![1, (ip 1).1]) := by
    rw [hmul, hmul, mul_one, mul_one]; congr 1; funext I; fin_cases I <;> simp
  rw [hsplit]
  exact Subgroup.mul_mem _ hop (Subgroup.mul_mem _ h0 h1)

/-- Exact equivalence `S_2 × (Fin 2 → A_3) ≃ canonC45`. -/
noncomputable def equivC45 :
    (Equiv.Perm (Fin 2) × (Fin 2 → alternatingGroup (Fin 3))) ≃ canonC45 :=
  Equiv.ofBijective
    (fun p => ⟨wreathPerm e53 p.1 (fun I => (p.2 I).1), wreath_e53_A3_mem_canonC45 p.1 p.2⟩)
    ⟨fun a b h => by
       have hinj := @wreathPerm_injective 2 3 (by decide) e53
         (a.1, fun I => (a.2 I).1) (b.1, fun I => (b.2 I).1) (congr_arg Subtype.val h)
       exact Prod.ext (Prod.mk.inj hinj).1
         (funext fun I => Subtype.ext (congr_fun (Prod.mk.inj hinj).2 I)),
     fun σ => by
       let p := equivC53.symm ⟨σ.1, canonC45_le_C53 σ.2⟩
       have hp_eq : wreathPerm e53 p.1 p.2 = σ.1 :=
         congr_arg Subtype.val (equivC53.apply_symm_apply ⟨σ.1, canonC45_le_C53 σ.2⟩)
       refine ⟨(p.1, fun I => ⟨p.2 I, canonC45_inner_even σ.1 σ.2 I⟩), Subtype.ext hp_eq⟩⟩

private lemma equivC45_coe (p : Equiv.Perm (Fin 2) × (Fin 2 → alternatingGroup (Fin 3))) :
    (equivC45 p).1 = wreathPerm e53 p.1 (fun I => (p.2 I).1) := rfl

/-- Exact linear characters `#45 ch2` (`ω` on `C_3²`, `+1` on swap) and `#45 ch3` (`-1` on swap). -/
noncomputable def chi_C45_ch2 (σ : canonC45) : ℂ :=
  ∏ I : Fin 2, c3OmegaHom ((equivC45.symm σ).2 I)

noncomputable def chi_C45_ch3 (σ : canonC45) : ℂ :=
  ((equivC45.symm σ).1.sign : ℂ) * chi_C45_ch2 σ

private lemma equivC45_symm_one : equivC45.symm 1 = (1, fun _ => 1) := by
  apply equivC45.injective; rw [equivC45.apply_symm_apply]
  apply Subtype.ext; change (1 : Equiv.Perm (Fin 6)) = wreathPerm e53 1 (fun _ => 1); decide

open scoped Classical in
/-- **Hadamard+Lieb Identity #5 (`#45 ch3`: `C_3 ≀ C_2`, `det(M_ω) ≤ per(A)`):** -/
theorem hadamard_C45_ch3_dominance {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC45 chi_C45_ch3 A).re ≤ A.permanent.re := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun I J =>
    ∑ g : alternatingGroup (Fin 3), c3OmegaHom g * ∏ r : Fin 3, A (e53 (I, r)) (e53 (J, g.1 r))
  have hM_psd : M.PosSemidef := by
    convert blockCompound_posSemidef (fun I r => e53 (I, r)) (alternatingGroup (Fin 3)) c3OmegaHom
      c3OmegaHom_star hA
  have hM_det : d_chi_H canonC45 chi_C45_ch3 A = M.det := by
    unfold d_chi_H
    have hc1 : chi_C45_ch3 1 = 1 := by simp [chi_C45_ch3, chi_C45_ch2, equivC45_symm_one]
    rw [hc1, inv_one, one_mul, ← Matrix.det_transpose, Matrix.det_apply]
    have hdet_rw :
        ∑ op : Equiv.Perm (Fin 2), Equiv.Perm.sign op • ∏ I : Fin 2, Mᵀ (op I) I =
        ∑ op : Equiv.Perm (Fin 2), (op.sign : ℂ) * ∏ I : Fin 2, M I (op I) :=
      Finset.sum_congr rfl fun op _ => by
        rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [hdet_rw]
    have hcomp :
        ∑ op : Equiv.Perm (Fin 2), (op.sign : ℂ) *
            ∏ I : Fin 2, M I (op I) =
        ∑ p : Equiv.Perm (Fin 2) × (Fin 2 → alternatingGroup (Fin 3)),
            ((p.1.sign : ℂ) * ∏ I : Fin 2, c3OmegaHom (p.2 I)) *
              permProd A (wreathPerm e53 p.1 (fun I => (p.2 I).1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      simp only [M, Matrix.of_apply]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e53 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [hcomp, ← Fintype.sum_equiv equivC45 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C45_ch3, chi_C45_ch2, equivC45_coe]
  rw [hM_det]
  have hhad := psd_fin2_det_le_prod_diag hM_psd
  let π : Equiv.Perm (Fin 6) := perm6OfFin 30
  let M0 := (A.submatrix π π).submatrix ![0, 1, 2] ![0, 1, 2]
  let M1 := (A.submatrix π π).submatrix ![3, 4, 5] ![3, 4, 5]
  have hM0 : M0.PosSemidef := (hA.submatrix π).submatrix ![0, 1, 2]
  have hM1 : M1.PosSemidef := (hA.submatrix π).submatrix ![3, 4, 5]
  -- Evaluate `M 0 0` and `M 1 1` as `d_ω^{C_3}(M0)` and `d_ω^{C_3}(M1)`
  have hA3_eval : ∀ (B : Matrix (Fin 3) (Fin 3) ℂ),
      ∑ g : alternatingGroup (Fin 3), c3OmegaHom g * ∏ r : Fin 3, B r (g.1 r) =
      B 0 0 * B 1 1 * B 2 2 + omega3 * (B 0 1 * B 1 2 * B 2 0) +
        star omega3 * (B 0 2 * B 2 1 * B 1 0) := by
    intro B
    let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let fA3 : Fin 3 → alternatingGroup (Fin 3)
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => ⟨c3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      | ⟨2, _⟩ => ⟨c3 * c3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let eA3 : Fin 3 ≃ alternatingGroup (Fin 3) :=
      ⟨fA3, fun g => ⟨(g.1 0).1, (g.1 0).2⟩, by decide,
       fun g => Subtype.ext (by
         have h : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
             (fA3 ⟨(σ 0).1, (σ 0).2⟩).1 = σ := by decide
         exact h g.1 g.2)⟩
    rw [← Fintype.sum_equiv eA3 _ _ (fun _ => rfl), Fin.sum_univ_three]
    have h0 : c3OmegaHom (fA3 0) = 1 := by simp [c3OmegaHom, fA3]
    have h1 : c3OmegaHom (fA3 1) = omega3 := by
      change omega3 ^ (c3 0).1 = omega3
      have : (c3 0).1 = 1 := by decide
      rw [this, pow_one]
    have h2 : c3OmegaHom (fA3 2) = star omega3 := by
      change omega3 ^ ((c3 * c3) 0).1 = star omega3
      have : ((c3 * c3) 0).1 = 2 := by decide
      rw [this, omega3_star_eq_sq]
    have h10 : c3 0 = 1 := by decide
    have h11 : c3 1 = 2 := by decide
    have h12 : c3 2 = 0 := by decide
    have h20 : (c3 * c3) 0 = 2 := by decide
    have h21 : (c3 * c3) 1 = 0 := by decide
    have h22 : (c3 * c3) 2 = 1 := by decide
    simp only [eA3, Equiv.coe_fn_mk, h0, h1, h2, Fin.prod_univ_three, fA3, Subgroup.coe_one,
      Equiv.Perm.one_apply, h10, h11, h12, h20, h21, h22]
    ring
  have hM0_eq : M 0 0 =
      M0 0 0 * M0 1 1 * M0 2 2 + omega3 * (M0 0 1 * M0 1 2 * M0 2 0) +
      star omega3 * (M0 0 2 * M0 2 1 * M0 1 0) := by
    rw [← hA3_eval M0]
    dsimp only [M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1; refine Finset.prod_congr rfl fun r _ => ?_
    have heq : ∀ x : Fin 3, e53 (0, x) = π (![0, 1, 2] x) := by decide
    simp only [M0, Matrix.submatrix_apply, heq]
  have hM1_eq : M 1 1 =
      M1 0 0 * M1 1 1 * M1 2 2 + omega3 * (M1 0 1 * M1 1 2 * M1 2 0) +
      star omega3 * (M1 0 2 * M1 2 1 * M1 1 0) := by
    rw [← hA3_eval M1]
    dsimp only [M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1; refine Finset.prod_congr rfl fun r _ => ?_
    have heq : ∀ x : Fin 3, e53 (1, x) = π (![3, 4, 5] x) := by decide
    simp only [M1, Matrix.submatrix_apply, heq]
  have h0_le : (M 0 0).re ≤ M0.permanent.re := by
    rw [hM0_eq]
    have h := order3_c3_cubic_dominance hM0 1 (by norm_num)
    simpa [omega3] using h
  have h1_le : (M 1 1).re ≤ M1.permanent.re := by
    rw [hM1_eq]
    have h := order3_c3_cubic_dominance hM1 1 (by norm_num)
    simpa [omega3] using h
  have h0_nn : 0 ≤ (M 0 0).re := psd_diag_re_nonneg hM_psd 0
  have h1_nn : 0 ≤ (M 1 1).re := psd_diag_re_nonneg hM_psd 1
  have h0_im : (M 0 0).im = 0 := psd_diag_im_eq_zero hM_psd 0
  have h1_im : (M 1 1).im = 0 := psd_diag_im_eq_zero hM_psd 1
  have hp0_im := permanent_im_eq_zero hM0.isHermitian
  have hp1_im := permanent_im_eq_zero hM1.isHermitian
  have hle_prod : (M 0 0 * M 1 1).re ≤ (M0.permanent * M1.permanent).re := by
    simp only [Complex.mul_re, h0_im, h1_im, hp0_im, hp1_im, mul_zero, sub_zero]
    exact mul_le_mul h0_le h1_le h1_nn (le_trans h0_nn h0_le)
  have h33 := defs6_lieb_block_3_3 (hA.submatrix π)
  rw [permanent_submatrix_perm A π] at h33
  exact le_trans hhad (le_trans hle_prod h33)

/-! ### All 3 Compound / Index-2 Reductions (`#48 ch4 ≤ #51 ch2`, `#48 ch2 ≤ #51 ch0`, `#52 ch0 = ½(#54 ch0 + #54 ch1)`) -/

private lemma canonC48_conj_le_C51 : conjSubgroup g_51_48⁻¹ canonC48 ≤ canonC51 := by
  rw [conjSubgroup, canonC48, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  intro τ hτ
  rcases hτ with rfl | rfl
  · change (MulAut.conj g_51_48⁻¹).toMonoidHom (perm6OfFin 2) ∈ canonC51
    have : (MulAut.conj g_51_48⁻¹).toMonoidHom (perm6OfFin 2) =
        wreathPerm e51 1 ![1, 1, Equiv.swap 0 1] := by decide
    rw [this]; exact wreath_e51_mem_canonC51 _ _
  · change (MulAut.conj g_51_48⁻¹).toMonoidHom (perm6OfFin 186) ∈ canonC51
    have : (MulAut.conj g_51_48⁻¹).toMonoidHom (perm6OfFin 186) =
        wreathPerm e51 (Equiv.swap 0 1 * Equiv.swap 1 2) (fun _ => 1) := by decide
    rw [this]; exact wreath_e51_mem_canonC51 _ _

private lemma canonC48_pres_even (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ canonC48) :
    ∃ (op : alternatingGroup (Fin 3)) (ip : Fin 3 → Equiv.Perm (Fin 2)),
      σ = wreathPerm e48 op.1 ip := by
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {τ | ∃ (op : alternatingGroup (Fin 3)) (ip : Fin 3 → Equiv.Perm (Fin 2)),
        τ = wreathPerm e48 op.1 ip}
      one_mem' := ⟨1, fun _ => 1, by decide⟩
      mul_mem' := by
        rintro _ _ ⟨o1, i1, rfl⟩ ⟨o2, i2, rfl⟩
        refine ⟨o1 * o2, fun I => i1 (o2.1 I) * i2 I, ?_⟩
        apply Equiv.ext; intro x; obtain ⟨⟨I, r⟩, rfl⟩ := e48.surjective x
        simp [wreathPerm_apply]
      inv_mem' := by
        rintro _ ⟨o, i, rfl⟩
        refine ⟨o⁻¹, fun I => (i (o.1⁻¹ I))⁻¹, ?_⟩
        apply Equiv.ext; intro x; obtain ⟨⟨I, r⟩, rfl⟩ := e48.surjective x
        simp [wreathPerm, Equiv.Perm.inv_def] }
  have hle : canonC48 ≤ S := by
    rw [canonC48, Subgroup.closure_le]
    intro τ hτ
    rcases hτ with rfl | rfl
    · refine ⟨1, ![1, 1, Equiv.swap 0 1], ?_⟩; decide
    · refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
        fun _ => 1, ?_⟩; decide
  exact hle hσ

private lemma wreath_e48_mem_canonC48 (op : alternatingGroup (Fin 3))
    (ip : Fin 3 → Equiv.Perm (Fin 2)) :
    wreathPerm e48 op.1 ip ∈ canonC48 := by
  let g1 := perm6OfFin 2
  let g2 := perm6OfFin 186
  have hg1 : g1 ∈ canonC48 := Subgroup.subset_closure (by simp [g1])
  have hg2 : g2 ∈ canonC48 := Subgroup.subset_closure (by simp [g2])
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hf0 : wreathPerm e48 1 ![Equiv.swap 0 1, 1, 1] ∈ canonC48 := by
    have hw : wreathPerm e48 1 ![Equiv.swap 0 1, 1, 1] = g2 * g1 * g2⁻¹ := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg2 hg1) (Subgroup.inv_mem _ hg2)
  have hf1 : wreathPerm e48 1 ![1, Equiv.swap 0 1, 1] ∈ canonC48 := by
    have hw : wreathPerm e48 1 ![1, Equiv.swap 0 1, 1] = g2⁻¹ * g1 * g2 := by decide
    rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg2) hg1) hg2
  have hf2 : wreathPerm e48 1 ![1, 1, Equiv.swap 0 1] ∈ canonC48 := by
    have hw : wreathPerm e48 1 ![1, 1, Equiv.swap 0 1] = g1 := by decide
    rw [hw]; exact hg1
  have hrot : wreathPerm e48 c3 (fun _ => 1) ∈ canonC48 := by
    have hw : wreathPerm e48 c3 (fun _ => 1) = g2 := by decide
    rw [hw]; exact hg2
  have hmul : ∀ (o1 o2 : Equiv.Perm (Fin 3)) (i1 i2 : Fin 3 → Equiv.Perm (Fin 2)),
      wreathPerm e48 o1 i1 * wreathPerm e48 o2 i2 =
        wreathPerm e48 (o1 * o2) (fun I => i1 (o2 I) * i2 I) := by
    intro o1 o2 i1 i2; apply Equiv.ext; intro x
    obtain ⟨⟨I, r⟩, rfl⟩ := e48.surjective x; simp [wreathPerm_apply]
  have hop : wreathPerm e48 op.1 (fun _ => 1) ∈ canonC48 := by
    have hcases : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
        σ = 1 ∨ σ = c3 ∨ σ = c3 * c3 := by decide
    rcases hcases op.1 op.2 with h | h | h <;> rw [h]
    · have : wreathPerm e48 1 (fun _ => 1) = 1 := by decide
      rw [this]; exact Subgroup.one_mem _
    · exact hrot
    · have : wreathPerm e48 (c3 * c3) (fun _ => 1) =
          wreathPerm e48 c3 (fun _ => 1) * wreathPerm e48 c3 (fun _ => 1) := by
        rw [hmul]; simp
      rw [this]; exact Subgroup.mul_mem _ hrot hrot
  have hip : wreathPerm e48 1 ip ∈ canonC48 := by
    have h0 := perm_fin2_cases (ip 0)
    have h1 := perm_fin2_cases (ip 1)
    have h2 := perm_fin2_cases (ip 2)
    have hfact : wreathPerm e48 1 ip =
        wreathPerm e48 1 ![ip 0, 1, 1] * wreathPerm e48 1 ![1, ip 1, 1] *
        wreathPerm e48 1 ![1, 1, ip 2] := by
      rw [hmul, hmul, one_mul, one_mul]; congr 1; funext I; fin_cases I <;> simp
    rw [hfact]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · rcases h0 with h | h <;> rw [h]
      · have : wreathPerm e48 1 ![1, 1, 1] = 1 := by decide
        rw [this]; exact Subgroup.one_mem _
      · exact hf0
    · rcases h1 with h | h <;> rw [h]
      · have : wreathPerm e48 1 ![1, 1, 1] = 1 := by decide
        rw [this]; exact Subgroup.one_mem _
      · exact hf1
    · rcases h2 with h | h <;> rw [h]
      · have : wreathPerm e48 1 ![1, 1, 1] = 1 := by decide
        rw [this]; exact Subgroup.one_mem _
      · exact hf2
  have hsplit : wreathPerm e48 op.1 ip = wreathPerm e48 op.1 (fun _ => 1) * wreathPerm e48 1 ip := by
    rw [hmul]; simp
  rw [hsplit]
  exact Subgroup.mul_mem _ hop hip

/-- Exact equivalence `A_3 × (Fin 3 → S_2) ≃ canonC48`. -/
noncomputable def equivC48 :
    (alternatingGroup (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2))) ≃ canonC48 :=
  Equiv.ofBijective
    (fun p => ⟨wreathPerm e48 p.1.1 p.2, wreath_e48_mem_canonC48 p.1 p.2⟩)
    ⟨fun a b h => by
       have hinj := @wreathPerm_injective 3 2 (by decide) e48 (a.1.1, a.2) (b.1.1, b.2)
         (congr_arg Subtype.val h)
       exact Prod.ext (Subtype.ext (Prod.mk.inj hinj).1) (Prod.mk.inj hinj).2,
     fun σ => by
       obtain ⟨op, ip, hσ⟩ := canonC48_pres_even σ.1 σ.2
       exact ⟨(op, ip), Subtype.ext hσ.symm⟩⟩

private lemma equivC48_coe (p : alternatingGroup (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2))) :
    (equivC48 p).1 = wreathPerm e48 p.1.1 p.2 := rfl

/-- Exact linear characters `#48 ch2` (`ω` on `A_3`, `+1` on flips) and `#48 ch4` (`isgn * ω`). -/
noncomputable def chi_C48_ch2 (σ : canonC48) : ℂ := c3OmegaHom (equivC48.symm σ).1
noncomputable def chi_C48_ch4 (σ : canonC48) : ℂ :=
  c3OmegaHom (equivC48.symm σ).1 * ∏ I : Fin 3, (((equivC48.symm σ).2 I).sign : ℂ)

private lemma equivC48_symm_one : equivC48.symm 1 = (1, fun _ => 1) := by
  apply equivC48.injective; rw [equivC48.apply_symm_apply]
  apply Subtype.ext; change (1 : Equiv.Perm (Fin 6)) = wreathPerm e48 1 (fun _ => 1); decide

private lemma d_c3_omega_le_perm {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B.PosSemidef) :
    (∑ op : alternatingGroup (Fin 3), c3OmegaHom op * ∏ I : Fin 3, B I (op.1 I)).re ≤
      B.permanent.re := by
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let fA3 : Fin 3 → alternatingGroup (Fin 3)
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => ⟨c3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    | ⟨2, _⟩ => ⟨c3 * c3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let eA3 : Fin 3 ≃ alternatingGroup (Fin 3) :=
    ⟨fA3, fun g => ⟨(g.1 0).1, (g.1 0).2⟩, by decide,
     fun g => Subtype.ext (by
       have h : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
           (fA3 ⟨(σ 0).1, (σ 0).2⟩).1 = σ := by decide
       exact h g.1 g.2)⟩
  have heval :
      ∑ op : alternatingGroup (Fin 3), c3OmegaHom op * ∏ I : Fin 3, B I (op.1 I) =
      B 0 0 * B 1 1 * B 2 2 + omega3 * (B 0 1 * B 1 2 * B 2 0) +
        star omega3 * (B 0 2 * B 2 1 * B 1 0) := by
    rw [← Fintype.sum_equiv eA3 _ _ (fun _ => rfl), Fin.sum_univ_three]
    have h0 : c3OmegaHom (fA3 0) = 1 := by simp [c3OmegaHom, fA3]
    have h1 : c3OmegaHom (fA3 1) = omega3 := by
      change omega3 ^ (c3 0).1 = omega3; have : (c3 0).1 = 1 := by decide
      rw [this, pow_one]
    have h2 : c3OmegaHom (fA3 2) = star omega3 := by
      change omega3 ^ ((c3 * c3) 0).1 = star omega3; have : ((c3 * c3) 0).1 = 2 := by decide
      rw [this, omega3_star_eq_sq]
    have h10 : c3 0 = 1 := by decide
    have h11 : c3 1 = 2 := by decide
    have h12 : c3 2 = 0 := by decide
    have h20 : (c3 * c3) 0 = 2 := by decide
    have h21 : (c3 * c3) 1 = 0 := by decide
    have h22 : (c3 * c3) 2 = 1 := by decide
    simp only [eA3, Equiv.coe_fn_mk, h0, h1, h2, Fin.prod_univ_three, fA3, Subgroup.coe_one,
      Equiv.Perm.one_apply, h10, h11, h12, h20, h21, h22]
    ring
  rw [heval]
  have h := order3_c3_cubic_dominance hB 1 (by norm_num)
  simpa [omega3] using h

private lemma wreath_e48_conj_e51 (op : Equiv.Perm (Fin 3)) (ip : Fin 3 → Equiv.Perm (Fin 2)) :
    wreathPerm e48 op ip = g_51_48 * wreathPerm e51 op ip * g_51_48⁻¹ := by
  apply Equiv.ext; intro x
  obtain ⟨⟨I, r⟩, rfl⟩ := e48.surjective x
  have hg : g_51_48⁻¹ (e48 (I, r)) = e51 (I, r) := by
    rw [← g_51_48_e51]; simp
  simp only [Equiv.Perm.mul_apply, wreathPerm_apply, hg, g_51_48_e51]

open scoped Classical in
/-- **Compound Reduction #1 (`#48 ch2 ≤ #51 ch0`):**
`d_{#48, ch2}(A) = d_ω^{C_3}(B_per_48) ≤ per(B_per_48) = d_1^{#51}(A.submatrix g_51_48 g_51_48)`. -/
theorem reduction_C48_ch2_le_C51_ch0 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 chi_C48_ch2 A).re ≤
      (d_chi_H canonC51 (fun _ => 1) (A.submatrix g_51_48 g_51_48)).re := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun I J =>
    ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), (1 : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (J, g.1 r))
  have hB_psd : B.PosSemidef := blockCompound_posSemidef (fun I r => e48 (I, r)) ⊤ 1 (fun _ => by simp) hA
  have hsum_top : ∀ I J : Fin 3,
      B I J = ∑ ip : Equiv.Perm (Fin 2), (1 : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (J, ip r)) := fun I J => by
    dsimp only [B, Matrix.of_apply]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ (fun _ => rfl)
  have hlhs : d_chi_H canonC48 chi_C48_ch2 A =
      ∑ op : alternatingGroup (Fin 3), c3OmegaHom op * ∏ I : Fin 3, B I (op.1 I) := by
    unfold d_chi_H
    have hc1 : chi_C48_ch2 1 = 1 := by simp [chi_C48_ch2, equivC48_symm_one]
    rw [hc1, inv_one, one_mul]
    simp_rw [hsum_top]
    have hcomp :
        ∑ op : alternatingGroup (Fin 3), c3OmegaHom op *
            ∏ I : Fin 3, (∑ ip : Equiv.Perm (Fin 2), (1 : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (op.1 I, ip r))) =
        ∑ p : alternatingGroup (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2)),
            (c3OmegaHom p.1 * ∏ _I : Fin 3, (1 : ℂ)) * permProd A (wreathPerm e48 p.1.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e48 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [hcomp, ← Fintype.sum_equiv equivC48 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C48_ch2, equivC48_coe]
  have hrhs : d_chi_H canonC51 (fun _ => 1) (A.submatrix g_51_48 g_51_48) = B.permanent := by
    unfold d_chi_H
    rw [inv_one, one_mul, permanent_eq_sum_permProd]
    conv_rhs => simp only [permProd, hsum_top]
    have hcomp :
        ∑ op : Equiv.Perm (Fin 3),
            ∏ I : Fin 3, (∑ ip : Equiv.Perm (Fin 2), (1 : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (op I, ip r))) =
        ∑ p : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2)),
            permProd A (wreathPerm e48 p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      simp only [one_mul]; unfold permProd
      rw [← Fintype.prod_equiv e48 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [hcomp, ← Fintype.sum_equiv equivC51 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [one_mul, equivC51_coe, permProd_submatrix, ← wreath_e48_conj_e51]
  rw [hlhs, hrhs]
  exact d_c3_omega_le_perm hB_psd

open scoped Classical in
/-- **Compound Reduction #2 (`#48 ch4 ≤ #51 ch2`):**
`d_{#48, ch4}(A) = d_ω^{C_3}(B_det_48) ≤ per(B_det_48) = d_{#51, ch2}(A.submatrix g_51_48 g_51_48)`. -/
theorem reduction_C48_ch4_le_C51_ch2 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC48 chi_C48_ch4 A).re ≤
      (d_chi_H canonC51 chi_C51_ch2 (A.submatrix g_51_48 g_51_48)).re := by
  let sgn2 : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℂ :=
    { toFun := fun g => (g.1.sign : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun I J =>
    ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), sgn2 g * ∏ r : Fin 2, A (e48 (I, r)) (e48 (J, g.1 r))
  have hB_psd : B.PosSemidef := blockCompound_posSemidef (fun I r => e48 (I, r)) ⊤ sgn2
    (fun g => by simp [sgn2]) hA
  have hsum_top : ∀ I J : Fin 3,
      B I J = ∑ ip : Equiv.Perm (Fin 2), (ip.sign : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (J, ip r)) := fun I J => by
    dsimp only [B, Matrix.of_apply]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Equiv.Perm (Fin 2) => Subgroup.mem_top _)) _ _ (fun _ => rfl)
  have hlhs : d_chi_H canonC48 chi_C48_ch4 A =
      ∑ op : alternatingGroup (Fin 3), c3OmegaHom op * ∏ I : Fin 3, B I (op.1 I) := by
    unfold d_chi_H
    have hc1 : chi_C48_ch4 1 = 1 := by simp [chi_C48_ch4, equivC48_symm_one]
    rw [hc1, inv_one, one_mul]
    simp_rw [hsum_top]
    have hcomp :
        ∑ op : alternatingGroup (Fin 3), c3OmegaHom op *
            ∏ I : Fin 3, (∑ ip : Equiv.Perm (Fin 2), (ip.sign : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (op.1 I, ip r))) =
        ∑ p : alternatingGroup (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2)),
            (c3OmegaHom p.1 * ∏ I : Fin 3, ((p.2 I).sign : ℂ)) * permProd A (wreathPerm e48 p.1.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e48 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [hcomp, ← Fintype.sum_equiv equivC48 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chi_C48_ch4, equivC48_coe]
  have hrhs : d_chi_H canonC51 chi_C51_ch2 (A.submatrix g_51_48 g_51_48) = B.permanent := by
    unfold d_chi_H
    have hc1 : chi_C51_ch2 1 = 1 := by simp [chi_C51_ch2, equivC51_symm_one]
    rw [hc1, inv_one, one_mul, permanent_eq_sum_permProd]
    conv_rhs => simp only [permProd, hsum_top]
    have hcomp :
        ∑ op : Equiv.Perm (Fin 3),
            ∏ I : Fin 3, (∑ ip : Equiv.Perm (Fin 2), (ip.sign : ℂ) * ∏ r : Fin 2, A (e48 (I, r)) (e48 (op I, ip r))) =
        ∑ p : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 2)),
            (∏ I : Fin 3, ((p.2 I).sign : ℂ)) * permProd A (wreathPerm e48 p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun op _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1; unfold permProd
      rw [← Fintype.prod_equiv e48 _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun r _ => by rw [wreathPerm_apply]
    rw [hcomp, ← Fintype.sum_equiv equivC51 _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [chi_C51_ch2, Equiv.symm_apply_apply, equivC51_coe, permProd_submatrix, ← wreath_e48_conj_e51]
  rw [hlhs, hrhs]
  exact d_c3_omega_le_perm hB_psd

/-! ### Index-2 Reduction #3 (`#52 ch0 = ½ (#54 ch0 + #54 ch1)`) -/

/-- Exact conjugating permutation `defs6_g52 = perm6OfFin 4` sending `canonC52` onto `canonC54 ∩ A_6`. -/
def defs6_g52 : Equiv.Perm (Fin 6) := perm6OfFin 4

lemma conj_canonC52_eq_C54_even :
    conjSubgroup defs6_g52 canonC52 = canonC54 ⊓ alternatingGroup (Fin 6) := by
  let g1 := perm6OfFin 10
  let g2 := perm6OfFin 148
  let K := conjSubgroup defs6_g52 canonC52
  have hg1 : g1 ∈ canonC54 := Subgroup.subset_closure (by simp [g1])
  have hg2 : g2 ∈ canonC54 := Subgroup.subset_closure (by simp [g2])
  have hk1 : g1 * g1 ∈ K := by
    have heq : g1 * g1 = defs6_g52 * perm6OfFin 7 * defs6_g52⁻¹ := by decide
    rw [heq]; exact ⟨perm6OfFin 7, Subgroup.subset_closure (by simp), rfl⟩
  have hk2 : g2 ∈ K := by
    have heq : g2 = defs6_g52 * perm6OfFin 148 * defs6_g52⁻¹ := by decide
    rw [heq]; exact ⟨perm6OfFin 148, Subgroup.subset_closure (by simp), rfl⟩
  have hK_le : K ≤ canonC54 ⊓ alternatingGroup (Fin 6) := by
    rw [le_inf_iff]
    constructor
    · dsimp only [K]; rw [conjSubgroup, canonC52, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro τ hτ
      rcases hτ with rfl | rfl
      · change (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 7) ∈ canonC54
        have heq : (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 7) = g1 * g1 := by decide
        rw [heq]; exact Subgroup.mul_mem _ hg1 hg1
      · change (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 148) ∈ canonC54
        have heq : (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 148) = g2 := by decide
        rw [heq]; exact hg2
    · dsimp only [K]; rw [conjSubgroup, canonC52, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro τ hτ
      rcases hτ with rfl | rfl
      · exact Equiv.Perm.mem_alternatingGroup.mpr (by decide)
      · exact Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  have hK_norm : ∀ x ∈ K, g1 * x * g1⁻¹ ∈ K ∧ g1⁻¹ * x * g1 ∈ K := by
    have hK_eq_cl : K = Subgroup.closure {g1 * g1, g2} := by
      refine le_antisymm ?_ ?_
      · dsimp only [K]; rw [conjSubgroup, canonC52, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro τ hτ
        rcases hτ with rfl | rfl
        · change (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 7) ∈ Subgroup.closure {g1 * g1, g2}
          have heq : (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 7) = g1 * g1 := by decide
          rw [heq]; exact Subgroup.subset_closure (by simp)
        · change (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 148) ∈ Subgroup.closure {g1 * g1, g2}
          have heq : (MulAut.conj defs6_g52).toMonoidHom (perm6OfFin 148) = g2 := by decide
          rw [heq]; exact Subgroup.subset_closure (by simp)
      · rw [Subgroup.closure_le]
        intro τ hτ
        rcases hτ with rfl | rfl
        · exact hk1
        · exact hk2
    intro x hx
    rw [hK_eq_cl] at hx ⊢
    refine Subgroup.closure_induction
      (p := fun y _ => g1 * y * g1⁻¹ ∈ Subgroup.closure {g1 * g1, g2} ∧
        g1⁻¹ * y * g1 ∈ Subgroup.closure {g1 * g1, g2}) ?_ ?_ ?_ ?_ hx
    · intro y hy
      have ha : g1 * g1 ∈ Subgroup.closure ({g1 * g1, g2} : Set (Equiv.Perm (Fin 6))) :=
        Subgroup.subset_closure (by simp)
      have hb : g2 ∈ Subgroup.closure ({g1 * g1, g2} : Set (Equiv.Perm (Fin 6))) :=
        Subgroup.subset_closure (by simp)
      rcases hy with rfl | rfl
      · constructor
        · have : g1 * (g1 * g1) * g1⁻¹ = g1 * g1 := by group
          rw [this]; exact ha
        · have : g1⁻¹ * (g1 * g1) * g1 = g1 * g1 := by group
          rw [this]; exact ha
      · constructor
        · have hw : g1 * g2 * g1⁻¹ = g2 * (g1 * g1) * g2⁻¹ * (g1 * g1) * g2 * (g1 * g1) := by decide
          rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (Subgroup.mul_mem _ (Subgroup.mul_mem _ hb ha) (Subgroup.inv_mem _ hb)) ha) hb) ha
        · have hw : g1⁻¹ * g2 * g1 = (g1 * g1) * g2 * (g1 * g1) * g2⁻¹ * (g1 * g1) * g2 := by decide
          rw [hw]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) ha) (Subgroup.inv_mem _ hb)) ha) hb
    · exact ⟨by simp, by simp⟩
    · intro u v _ _ ihu ihv
      constructor
      · have : g1 * (u * v) * g1⁻¹ = (g1 * u * g1⁻¹) * (g1 * v * g1⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ ihu.1 ihv.1
      · have : g1⁻¹ * (u * v) * g1 = (g1⁻¹ * u * g1) * (g1⁻¹ * v * g1) := by group
        rw [this]; exact Subgroup.mul_mem _ ihu.2 ihv.2
    · intro u _ ihu
      constructor
      · have : g1 * u⁻¹ * g1⁻¹ = (g1 * u * g1⁻¹)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ ihu.1
      · have : g1⁻¹ * u⁻¹ * g1 = (g1⁻¹ * u * g1)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ ihu.2
  have hcoset : ∀ σ ∈ canonC54, (Equiv.Perm.sign σ = 1 → σ ∈ K) ∧
      (Equiv.Perm.sign σ = -1 → g1⁻¹ * σ ∈ K) := by
    intro σ hσ
    refine Subgroup.closure_induction
      (p := fun x _ => (Equiv.Perm.sign x = 1 → x ∈ K) ∧ (Equiv.Perm.sign x = -1 → g1⁻¹ * x ∈ K))
      ?_ ?_ ?_ ?_ hσ
    · intro x hx
      rcases hx with rfl | rfl
      · have hs : Equiv.Perm.sign g1 = -1 := by decide
        exact ⟨fun h => by rw [hs] at h; simp at h, fun _ => by rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
      · have hs : Equiv.Perm.sign g2 = 1 := by decide
        exact ⟨fun _ => hk2, fun h => by rw [hs] at h; simp at h⟩
    · exact ⟨fun _ => Subgroup.one_mem _, fun h => by simp at h⟩
    · intro x y _ _ ihx ihy
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hx1 | hx1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign y) with hy1 | hy1
      · have hxy : Equiv.Perm.sign (x * y) = 1 := by simp [map_mul, hx1, hy1]
        exact ⟨fun _ => Subgroup.mul_mem _ (ihx.1 hx1) (ihy.1 hy1), fun h => by rw [hxy] at h; simp at h⟩
      · have hxy : Equiv.Perm.sign (x * y) = -1 := by simp [map_mul, hx1, hy1]
        refine ⟨fun h => by rw [hxy] at h; simp at h, fun _ => ?_⟩
        have : g1⁻¹ * (x * y) = (g1⁻¹ * x * g1) * (g1⁻¹ * y) := by group
        rw [this]; exact Subgroup.mul_mem _ (hK_norm x (ihx.1 hx1)).2 (ihy.2 hy1)
      · have hxy : Equiv.Perm.sign (x * y) = -1 := by simp [map_mul, hx1, hy1]
        refine ⟨fun h => by rw [hxy] at h; simp at h, fun _ => ?_⟩
        have : g1⁻¹ * (x * y) = (g1⁻¹ * x) * y := by group
        rw [this]; exact Subgroup.mul_mem _ (ihx.2 hx1) (ihy.1 hy1)
      · have hxy : Equiv.Perm.sign (x * y) = 1 := by simp [map_mul, hx1, hy1]
        refine ⟨fun _ => ?_, fun h => by rw [hxy] at h; simp at h⟩
        have : x * y = (g1 * g1) * (g1⁻¹ * (g1⁻¹ * x) * g1) * (g1⁻¹ * y) := by group
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hk1 (hK_norm _ (ihx.2 hx1)).2) (ihy.2 hy1)
    · intro x _ ihx
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hx1 | hx1
      · have hxi : Equiv.Perm.sign x⁻¹ = 1 := by simp [hx1]
        exact ⟨fun _ => Subgroup.inv_mem _ (ihx.1 hx1), fun h => by rw [hxi] at h; simp at h⟩
      · have hxi : Equiv.Perm.sign x⁻¹ = -1 := by simp [hx1]
        refine ⟨fun h => by rw [hxi] at h; simp at h, fun _ => ?_⟩
        have : g1⁻¹ * x⁻¹ = (g1⁻¹ * (g1⁻¹ * x)⁻¹ * g1) * (g1 * g1)⁻¹ := by group
        rw [this]; exact Subgroup.mul_mem _ (hK_norm _ (Subgroup.inv_mem _ (ihx.2 hx1))).2
          (Subgroup.inv_mem _ hk1)
  refine le_antisymm hK_le fun σ hσ => ?_
  exact (hcoset σ hσ.1).1 hσ.2

open scoped Classical in
/-- **Index-2 Reduction #3 (`#52 ch0 = ½ (#54 ch0 + #54 ch1)`):** -/
theorem reduction_C52_ch0_avg_C54 (A : Matrix (Fin 6) (Fin 6) ℂ) :
    d_chi_H canonC52 (fun _ => 1) A =
      (1 / 2 : ℂ) * (d_chi_H canonC54 (fun _ => 1)
          (A.submatrix (defs6_g52⁻¹ : Equiv.Perm (Fin 6)) (defs6_g52⁻¹ : Equiv.Perm (Fin 6))) +
        d_chi_H canonC54 (fun σ => (Equiv.Perm.sign σ.1 : ℂ))
          (A.submatrix (defs6_g52⁻¹ : Equiv.Perm (Fin 6)) (defs6_g52⁻¹ : Equiv.Perm (Fin 6)))) := by
  let B := A.submatrix (defs6_g52⁻¹ : Equiv.Perm (Fin 6)) (defs6_g52⁻¹ : Equiv.Perm (Fin 6))
  have hBA : B.submatrix defs6_g52 defs6_g52 = A := by
    ext i j
    simp only [B, Matrix.submatrix_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hconj := d_chi_H_conj defs6_g52 canonC52 (fun _ => 1) B
  rw [hBA] at hconj
  rw [← hconj]
  change d_chi_H (conjSubgroup defs6_g52 canonC52) (fun _ => 1) B =
    (1 / 2 : ℂ) * (d_chi_H canonC54 (fun _ => 1) B +
      d_chi_H canonC54 (fun σ => (Equiv.Perm.sign σ.1 : ℂ)) B)
  unfold d_chi_H
  simp only [Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, inv_one, one_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have hterm : ∀ σ : canonC54,
      (1 / 2 : ℂ) * (permProd B σ.1 + (Equiv.Perm.sign σ.1 : ℂ) * permProd B σ.1) =
        if Equiv.Perm.sign σ.1 = 1 then permProd B σ.1 else 0 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.1) with hs | hs <;> rw [hs]
    · simp; ring
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hsub : ∀ σ : Equiv.Perm (Fin 6),
      σ ∈ conjSubgroup defs6_g52 canonC52 ↔ σ ∈ canonC54 ∧ Equiv.Perm.sign σ = 1 := by
    intro σ; rw [conj_canonC52_eq_C54_even]; rfl
  refine Finset.sum_bij (fun τ _ => (⟨τ.1, (hsub τ.1).mp τ.2 |>.1⟩ : canonC54)) ?_ ?_ ?_ ?_
  · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub τ.1).mp τ.2 |>.2⟩
  · intro a _ b _ hab; exact Subtype.ext (congr_arg (Subtype.val : canonC54 → Equiv.Perm (Fin 6)) hab)
  · intro σ hσ
    have hs : Equiv.Perm.sign σ.1 = 1 := (Finset.mem_filter.mp hσ).2
    exact ⟨⟨σ.1, (hsub σ.1).mpr ⟨σ.2, hs⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro τ _; rfl

end LiebOrder6
